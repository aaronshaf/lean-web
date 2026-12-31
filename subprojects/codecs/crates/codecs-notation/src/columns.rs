//! H.264's tables: which names its values have, arrays that stand in rows, and variables that a table gives for the values of others. What kind each is says the text's
//! `Spec`, by section and table, for their heads have words.

use std::collections::BTreeMap;

use anyhow::{Context as _, Result, ensure};

use crate::constants::{self, Constant};
use crate::markdown::{Block, Kind, Section};
use crate::parse;
use crate::processes::meaning::between;
use crate::signs::{Form, Piece};
use crate::tree::{Expr, Function, Stmt};

/// A table by its section and its number there, from 1.
pub type Place = (&'static str, usize);

/// The table at a place.
pub fn table(sections: &[Section], (section, number): Place) -> Result<&Block> {
    let own = sections.iter().find(|own| own.number == section);
    let own = own.with_context(|| format!("no section {section}"))?;
    own.with(&[Kind::Table], number).with_context(|| format!("{section} has no table {number}"))
}

/// The rows of a table. The bar at the end of a line begins no cell.
fn rows(block: &Block) -> Vec<Vec<String>> {
    let mut rows = constants::rows(block);
    for row in rows.iter_mut().filter(|row| row.last().is_some_and(String::is_empty)) {
        row.pop();
    }
    rows
}

/// Whether a cell is one name, and not words.
fn is_name(own: &str) -> bool {
    parse::is_name(own) && own.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn expression(own: &str, line: usize) -> Result<Expr> {
    parse::expression(&Piece::cut(own, Form::Code, line)?.signs)
}

/// The names of the values of an element: which element it is, and for each name all of its values.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Names {
    pub element: String,
    pub values: BTreeMap<String, Vec<Expr>>,
}

/// What a table calls the values of the element in one of its columns, in another one. A cell begins with the name, and what stands behind that is for people.
pub fn names(block: &Block, value: usize, name: usize, is_used: &dyn Fn(&str) -> bool) -> Result<Names> {
    let rows = rows(block);
    let (head, rows) = rows.split_first().context("an empty table")?;
    let element = head.get(value - 1).filter(|own| is_name(own)).context("no element")?.clone();
    let mut values: BTreeMap<String, Vec<Expr>> = BTreeMap::new();
    for row in rows {
        let (Some(value), Some(name)) = (row.get(value - 1), row.get(name - 1)) else { continue };
        let name = name.split_whitespace().next().unwrap_or_default();
        if parse::is_name(name)
            && name.starts_with(|c: char| c.is_ascii_uppercase())
            && is_used(name)
            && parse::value(value).is_some()
        {
            values.entry(name.to_string()).or_default().push(expression(value, block.line)?);
        }
    }
    ensure!(!values.is_empty(), "a table without names");
    Ok(Names { element, values })
}

/// The constants of such a table: a name with several values has the first one, and what is compared with it is compared with all (`compared`).
pub fn constants(section: &str, table: usize, own: &Names) -> Vec<Constant> {
    let of = |(name, values): (&String, &Vec<Expr>)| Constant {
        name: name.clone(),
        section: section.into(),
        table,
        value: values[0].clone(),
    };
    own.values.iter().map(of).collect()
}

/// A comparison of an element with a name that several of its values have: one of them, or none.
pub fn compared(own: &mut Expr, all: &[Names]) {
    match own {
        Expr::Between(mark, a, b) if matches!(&**mark, "==" | "!=") => {
            let known = match (&**a, &**b) {
                (Expr::Name(element), Expr::Name(name)) => {
                    all.iter().find(|own| own.element == *element).and_then(|own| own.values.get(name))
                }
                _ => None,
            };
            if let Some([_, more @ ..]) = known.map(|own| &own[..])
                && !more.is_empty()
            {
                let (mark, element) = (mark.clone(), (**a).clone());
                let joins = if mark == "==" { "||" } else { "&&" };
                let first = own.clone();
                let every = more.iter().map(|one| between(&mark, element.clone(), one.clone()));
                *own = Expr::Paren(Box::new(every.fold(first, |all, one| between(joins, all, one))));
            }
        }
        Expr::Between(_, a, b) | Expr::At(a, b) | Expr::Set(a, b) => {
            [a, b].into_iter().for_each(|own| compared(own, all))
        }
        Expr::Paren(a) | Expr::Before(_, a) | Expr::After(a, _) | Expr::There(a) | Expr::Every(a) => {
            compared(a, all)
        }
        Expr::Choice(a, b, c) => [a, b, c].into_iter().for_each(|own| compared(own, all)),
        Expr::Call(_, inside) | Expr::List(inside, _) => inside.iter_mut().for_each(|own| compared(own, all)),
        Expr::Number(_) | Expr::Name(_) => {}
    }
}

/// How many rows of the tables of a section are arrays, or parts of one.
pub fn rows_of_arrays(section: &Section) -> usize {
    let own = section.blocks.iter().filter(|block| block.kind == Kind::Table).map(rows);
    own.filter_map(|rows| {
        let (head, rows) = rows.split_first()?;
        let index = head.first().filter(|own| is_name(own))?;
        let is_one =
            |row: &&Vec<String>| row.first().is_some_and(|own| own.ends_with(&format!("[ {index} ]")));
        Some(rows.iter().filter(is_one).count())
    })
    .sum()
}

/// The arrays that stand in the rows of the tables of a section: `| idx | 0 | 1 |` is the head, and `| A[ idx ] | 6 | 13 |` a row. One can go on in the next table.
pub fn arrays(section: &Section) -> Result<Vec<(String, Vec<Expr>)>> {
    let mut all: Vec<(String, BTreeMap<usize, Expr>)> = Vec::new();
    for block in section.blocks.iter().filter(|block| block.kind == Kind::Table) {
        let rows = rows(block);
        let Some((head, rows)) = rows.split_first() else { continue };
        let places: Option<Vec<usize>> = head.iter().skip(1).map(|own| own.parse().ok()).collect();
        let (Some(index), Some(places)) = (head.first().filter(|own| is_name(own)), places) else {
            continue;
        };
        for row in rows {
            let Some(name) = row.first().and_then(|own| own.strip_suffix(&format!("[ {index} ]"))) else {
                continue;
            };
            let at = all.iter().position(|(own, _)| own == name).unwrap_or_else(|| {
                all.push((name.to_string(), BTreeMap::new()));
                all.len() - 1
            });
            for (place, value) in places.iter().zip(&row[1..]) {
                let is_new = all[at].1.insert(*place, expression(value, block.line)?).is_none();
                ensure!(is_new, "{name} has two values at {place}");
            }
        }
    }
    let whole = |(name, values): (String, BTreeMap<usize, Expr>)| {
        ensure!(values.keys().copied().eq(0..values.len()), "{name} has no value in one of its places");
        Ok((name, values.into_values().collect()))
    };
    all.into_iter().map(whole).collect()
}

/// A table that says what variables are for the values of others, which are in its first columns: `count` of them. A variable without a value there has none, and a column
/// whose head is no name is for people.
pub fn chosen(block: &Block, count: usize) -> Result<Stmt> {
    let rows = rows(block);
    let (head, rows) = rows.split_first().context("an empty table")?;
    ensure!(head.len() > count && head[..count].iter().all(|own| is_name(own)), "no such columns");
    let mut chain: Option<Stmt> = None;
    for row in rows.iter().rev() {
        let mut test: Option<Expr> = None;
        for (name, value) in head[..count].iter().zip(row) {
            let own = between("==", Expr::Name(name.clone()), expression(value, block.line)?);
            test = Some(test.map_or(own.clone(), |all| between("&&", all, own)));
        }
        let mut steps = Vec::new();
        for (name, value) in head.iter().zip(row).skip(count).filter(|(name, _)| is_name(name)) {
            let to = Expr::Name(name.clone());
            steps.push(match &**value {
                "-" => Stmt::Forget(to),
                value => Stmt::Set(to, "=".into(), expression(value, block.line)?),
            });
        }
        chain = Some(Stmt::If(test.context("no column")?, Box::new(Stmt::Block(steps)), chain.map(Box::new)));
    }
    chain.context("a table without rows")
}

/// A function that calls for each value of an element what a table says: a column has the values, `1`, `16..18`, and another one the calls among its words.
pub fn calls(block: &Block, value: usize, call: usize, name: &str) -> Result<Function> {
    let rows = rows(block);
    let (head, rows) = rows.split_first().context("an empty table")?;
    let element = head.get(value - 1).filter(|own| is_name(own)).context("no element")?;
    let mut chain: Option<Stmt> = None;
    for row in rows.iter().rev() {
        let (Some(value), Some(says)) = (row.get(value - 1), row.get(call - 1)) else { continue };
        let Some(called) =
            says.split_whitespace().find_map(|own| own.strip_suffix("(")).filter(|own| is_name(own))
        else {
            continue;
        };
        let test = between("==", Expr::Name(element.clone()), expression(value, block.line)?);
        let step = Stmt::Do(Expr::Call(called.into(), vec![]));
        chain = Some(Stmt::If(test, Box::new(step), chain.map(Box::new)));
    }
    let body = vec![chain.context("a table without calls")?];
    Ok(Function { name: name.into(), parameters: vec![], body })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn block(source: &str) -> Block {
        Block { kind: Kind::Table, line: 1, depth: 0, source: source.into(), units: None }
    }

    fn signs(own: &Stmt) -> String {
        let mut signs = Vec::new();
        own.signs(&mut signs);
        signs.join(" ")
    }

    /// spec 068 FR9, FR21: a name that two values of an element have is a constant, and a comparison with it is one with both.
    #[test]
    fn values_have_names() {
        let own = names(
            &block(
                "| animal | Its name |\n| 0 | Ewe (a sheep) |\n| 1 | Doe |\n| 2 | Ewe |\n| 3 | reserved |\n",
            ),
            1,
            2,
            &|_| true,
        )
        .unwrap();
        assert_eq!((&*own.element, own.values.len(), own.values["Ewe"].len()), ("animal", 2, 2));
        assert_eq!(constants("7", 1, &own)[1].value, Expr::Number("0".into()));
        let of = |source: &str| {
            let mut one = expression(source, 1).unwrap();
            compared(&mut one, std::slice::from_ref(&own));
            signs(&Stmt::Do(one))
        };
        assert_eq!(of("wool && animal == Ewe"), "wool && ( animal == Ewe || animal == 2 )");
        assert_eq!(of("animal != Ewe"), "( animal != Ewe && animal != 2 )");
        assert_eq!(of("animal == Doe || other == Ewe"), "animal == Doe || other == Ewe");
    }

    /// spec 068 FR9, FR21: an array in rows goes on in the next table, and one with a gap is refused.
    #[test]
    fn arrays_stand_in_rows() {
        let section = |second: &str| {
            let mut own = crate::markdown::section("7.1", "Barns", "");
            own.blocks =
                vec![block("| i | 0 | 1 |\n| Wool[ i ] | 5 | 6 |\n| Horn[ i ] | 1 | 2 |\n"), block(second)];
            arrays(&own)
        };
        let all = section("| i | 2 | 3 |\n| Wool[ i ] | 7 | 8 |\n").unwrap();
        assert_eq!(
            all.iter().map(|(name, own)| (&**name, own.len())).collect::<Vec<_>>(),
            [("Wool", 4), ("Horn", 2)]
        );
        assert!(section("| i | 3 |\n| Wool[ i ] | 7 |\n").is_err());
    }

    /// spec 068 FR9, FR21: a table gives variables for the values of others, and none where it has a dash.
    #[test]
    fn variables_are_chosen_by_others() {
        let own =
            chosen(&block("| a | b | For people | Wool |\n| 0 | 1 | one | 7 |\n| 1 | 1 | two | - |\n"), 2)
                .unwrap();
        assert_eq!(
            signs(&own),
            "if ( a == 0 && b == 1 ) { Wool = 7 } else if ( a == 1 && b == 1 ) { forget Wool }"
        );
    }
}
