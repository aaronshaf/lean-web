//! The columns of tables by their numbers (spec 003 FR14).
//!
//! In the notation a step names a column by its heading, or by the number that it has in the text. What is generated has the number only:
//! `table-a:1:3` for a lookup, and a field `3` in the Record that a row is. Then the headings of a text whose words may not be here are not in
//! what is made from it, and nothing depends on whose text it is.
//!
//! The texts of the web are different in one thing (`Rows::ByHeading`): their rows have the headings as the names of their fields, `row.[[Initial value]]`. An operation there
//! gives a row to another one, puts a table's rows into a Record, or returns one, and which table a row is of can't be seen where a step reads it.

use std::collections::BTreeMap;

use anyhow::{Context, Result, ensure};

use crate::edition::Transcribed;
use crate::file::{Item, Table};
use crate::phrase::Looked;
use crate::term::{Line, SEVERAL, Term};

/// The number of each column in its text, by the id of the table and the heading.
type Numbers = BTreeMap<String, BTreeMap<String, String>>;

/// The heading of each column by its number, for the tables whose rows have fields with these names.
pub type Headings = BTreeMap<String, BTreeMap<String, String>>;

/// What the fields of a row are called.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rows {
    ByNumber,
    ByHeading,
}

/// The columns of the tables of some parts.
struct Columns {
    numbers: Numbers,
    rows: Rows,
}

/// The aliases for the rows of tables, with the tables.
type Known = BTreeMap<String, String>;

/// Say the numbers of the columns in the place of their headings, wherever steps, types and tables have these. This comes before everything that
/// looks something up. The headings come back for a text whose rows have them as the names of their fields.
pub fn numbered(parts: &mut [Transcribed], looked: &[Looked], rows: Rows) -> Result<Headings> {
    let mut numbers = Numbers::new();
    for item in parts.iter().flat_map(|part| &part.clauses).flat_map(|clause| &clause.items) {
        if let Some(table) = item.table() {
            numbers.insert(table.id.clone(), of_table(table, looked)?);
        }
    }
    let columns = Columns { numbers, rows };
    for item in parts.iter_mut().flat_map(|part| &mut part.clauses).flat_map(|clause| &mut clause.items) {
        match item {
            Item::Algorithm(header, steps) => {
                let terms = |terms: &[Term]| -> Result<Vec<Term>> {
                    terms.iter().map(|term| in_term(term, &columns, &mut Known::new())).collect()
                };
                header.params = terms(&header.params)?;
                header.returns =
                    header.returns.as_ref().map(|r| in_term(r, &columns, &mut Known::new())).transpose()?;
                *steps = lines(steps, &columns, &mut Known::new())?;
            }
            Item::Property(_, facts, steps) => {
                for fact in facts {
                    *fact = in_term(fact, &columns, &mut Known::new())?;
                }
                *steps = lines(steps, &columns, &mut Known::new())?;
            }
            Item::Rule(_, steps) => *steps = lines(steps, &columns, &mut Known::new())?,
            Item::Members(members) => {
                for member in &mut members.all {
                    *member = in_term(member, &columns, &mut Known::new())?;
                }
            }
            _ => {}
        }
        if let Item::Table(table) | Item::Members(crate::file::Members { table: Some(table), .. }) = item {
            let own = &columns.numbers[&table.id];
            table.columns = table.columns.iter().map(|heading| own[heading].clone()).collect();
        }
    }
    let headings =
        |own: BTreeMap<String, String>| own.into_iter().map(|(heading, number)| (number, heading)).collect();
    Ok(match columns.rows {
        Rows::ByNumber => Headings::new(),
        Rows::ByHeading => columns.numbers.into_iter().map(|(table, own)| (table, headings(own))).collect(),
    })
}

fn of_table(table: &Table, looked: &[Looked]) -> Result<BTreeMap<String, String>> {
    // `all` of its columns are looked up: each has its own number then.
    let looked = looked.iter().find(|looked| looked.id == table.id && !looked.columns.is_empty());
    let mut own = BTreeMap::new();
    for (i, heading) in table.columns.iter().enumerate() {
        let number = looked.map_or(Some(i), |looked| looked.columns.get(i).copied());
        let number = number.with_context(|| format!("{} has more columns than are looked up", table.id))? + 1;
        ensure!(
            own.insert(heading.clone(), number.to_string()).is_none(),
            "{} has two columns “{heading}”",
            table.id
        );
    }
    Ok(own)
}

/// What an alias is that has a row of a table on one way through the steps, and something else on another one.
const UNCLEAR: &str = "several tables";

/// The steps of a block. An alias for a row is known in what follows, and in what stands under the step that has it. After a block that gives it something
/// else, no column can be read from it.
fn lines(steps: &[Line], columns: &Columns, rows: &mut Known) -> Result<Vec<Line>> {
    let one = |line: &Line, rows: &mut Known| {
        let step = in_term(&line.step, columns, rows)?;
        // Steps that a correction puts in the place of one are no block.
        if line.step.is(SEVERAL) {
            return Ok(Line { label: line.label.clone(), step, body: lines(&line.body, columns, rows)? });
        }
        let mut within = rows.clone();
        let body = lines(&line.body, columns, &mut within)?;
        for alias in rows.keys().chain(within.keys()).cloned().collect::<Vec<_>>() {
            if rows.get(&alias) != within.get(&alias) {
                rows.insert(alias, UNCLEAR.to_string());
            }
        }
        Ok(Line { label: line.label.clone(), step, body })
    };
    steps.iter().map(|line| one(line, rows)).collect()
}

/// The table whose rows a term gives: all of them, or the one of which something holds.
fn table_of(term: &Term, rows: &Known) -> Option<String> {
    match term {
        Term::Node("prim", parts) if parts[0].text() == "tableRows" => Some(name(&parts[1].parts()[0])),
        Term::Node("find" | "filter", parts) => table_of(&parts[1], rows),
        Term::Node("var", parts) => rows.get(parts[0].text()).cloned(),
        _ => None,
    }
}

fn name(term: &Term) -> String {
    term.parts().first().map(Term::text).unwrap_or_default().to_string()
}

fn in_term(term: &Term, columns: &Columns, rows: &mut Known) -> Result<Term> {
    // An alias that gets something else is no row any more.
    let alias = |alias: &Term, of: &Term, rows: &mut Known| match table_of(of, rows) {
        Some(table) => drop(rows.insert(alias.text().to_string(), table)),
        None => drop(rows.remove(alias.text())),
    };
    match term {
        Term::Node("foreach" | "foreachif" | "foreachdo" | "foreachat" | "let", parts) => {
            alias(&parts[0], &parts[1], rows);
        }
        Term::Node("set", parts) if parts[0].is("var") => alias(&parts[0].parts()[0], &parts[1], rows),
        // The alias of a row is known in the condition alone.
        Term::Node(head @ ("find" | "filter" | "some" | "every" | "one"), parts) => {
            let of = in_term(&parts[1], columns, rows)?;
            let mut within = rows.clone();
            alias(&parts[0], &parts[1], &mut within);
            let condition = in_term(&parts[2], columns, &mut within)?;
            return Ok(Term::node(head, vec![parts[0].clone(), of, condition]));
        }
        Term::Node("field", parts) => {
            if let Some(table) = table_of(&parts[0], rows)
                && (table != UNCLEAR || columns.rows == Rows::ByNumber)
            {
                let base = in_term(&parts[0], columns, rows)?;
                let own = columns.numbers.get(&table);
                let own = own.with_context(|| format!("a column of {table}, “{}”", parts[1].text()))?;
                let number = own.get(parts[1].text());
                let number =
                    number.with_context(|| format!("{table} has no column “{}”", parts[1].text()))?;
                let name = match columns.rows {
                    Rows::ByNumber => Term::word(number),
                    Rows::ByHeading => parts[1].clone(),
                };
                return Ok(Term::node("field", vec![base, name]));
            }
        }
        // A column, a Record with the names that the first column has, and a lookup by two of the columns, or by one.
        Term::Node(head @ ("prim" | "pred"), parts)
            if matches!(parts[0].text(), "tableColumn" | "recordOfColumn" | "tableValue" | "isInTable")
                && (parts[1].parts().len() > 2 || parts[0].text() == "tableColumn") =>
        {
            let args = parts[1].parts();
            let at = usize::from(parts[0].text() == "recordOfColumn");
            let table = &args[at];
            // A table of another text is there when the program runs, and a step names its columns by their numbers.
            let own = columns.numbers.get(&name(table));
            let column = |column: &Term| -> Result<Term> {
                let said = name(column);
                let number = match own {
                    Some(own) if !column.is("math") => own.get(&said).cloned(),
                    Some(own) => own.values().find(|number| **number == said).cloned(),
                    None => column.is("math").then_some(said),
                };
                let number = number
                    .with_context(|| format!("{} has no column {} to look up", name(table), name(column)))?;
                Ok(Term::node("string", vec![Term::word(number)]))
            };
            let mut out = args.to_vec();
            for (i, arg) in out.iter_mut().enumerate().skip(at + 1) {
                // What is looked up stands between the columns.
                *arg = if i == 2 && at == 0 { in_term(arg, columns, rows)? } else { column(arg)? };
            }
            return Ok(Term::Node(head, vec![parts[0].clone(), Term::List(out)]));
        }
        _ => {}
    }
    let mut each =
        |parts: &[Term]| parts.iter().map(|part| in_term(part, columns, rows)).collect::<Result<Vec<_>>>();
    Ok(match term {
        Term::Node(head, parts) => Term::Node(head, each(parts)?),
        Term::List(parts) => Term::List(each(parts)?),
        Term::Word(_) | Term::Meta(_) => term.clone(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::file;

    const TABLE: &str = "clause sec-hats\n\n  table table-hats (\"Name\", \"Its Size\", \"Its Colour\")\n    \"cap\" => 1 => ~red~\n    \"top\" => 2 => ~blue~\n\nclause sec-steps\n\n";

    /// The steps, or why they are refused, with the columns 1, 2 and 4 of a table looked at.
    fn made(steps: &str) -> Result<String> {
        made_with(Rows::ByNumber, steps)
    }

    fn made_with(rows: Rows, steps: &str) -> Result<String> {
        let looked = [Looked {
            id: "table-hats".into(),
            columns: vec![0, 1, 3],
            by_name: true,
            has_plain_keys: false,
        }];
        let mut parts = vec![Transcribed {
            id: "sec-steps".into(),
            top: "sec-steps".into(),
            clauses: file::parse(&format!("{TABLE}  operation Wear(x: String): String\n{steps}"))
                .expect("it reads"),
            layout: String::new(),
            words: crate::layout::Words::default(),
        }];
        let headings = numbered(&mut parts, &looked, rows)?;
        assert_eq!(headings.contains_key("table-hats"), rows == Rows::ByHeading);
        let shown = file::show(&parts[0].clauses);
        assert!(shown.contains("table table-hats (\"1\", \"2\", \"4\")"), "{shown}");
        Ok(shown.split_once("): String\n").expect("an operation").1.to_string())
    }

    /// spec 003 FR14, spec 010 FR1: what is made from a text has its columns by their numbers in the text, in lookups, in columns and in the fields of a row, and none of their headings. A
    /// Record that is no row keeps a field with such a name.
    #[test]
    fn columns_have_numbers() {
        let steps = "    let a = #tableValue(~table-hats~, \"Name\", x, \"Its Colour\")\n    let b = #tableColumn(~table-hats~, \"Its Size\")\n    \
                     if #isInTable(~table-hats~, \"Its Colour\", a) then return x\n    for each row in #tableRows(~table-hats~)\n      let own = row\n      \
                     if own.[[Its Size]] = 2 then return row.[[Name]]\n    let hat = the r in #tableRows(~table-hats~) satisfying (r.[[Name]] is x)\n    \
                     if some r in #tableRows(~table-hats~) satisfies (r.[[Its Size]] = 2) then return x\n    \
                     let other = Hat Record { [[Name]]: hat.[[Its Colour]] }\n    return other.[[Name]]\n";
        let expected = "    let a = #tableValue(~table-hats~, \"1\", x, \"4\")\n    let b = #tableColumn(~table-hats~, \"2\")\n    \
                        if #isInTable(~table-hats~, \"4\", a) then return x\n    for each row in #tableRows(~table-hats~)\n      let own = row\n      \
                        if own.[[2]] = 2 then return row.[[1]]\n    let hat = the r in #tableRows(~table-hats~) satisfying (r.[[1]] is x)\n    \
                        if some r in #tableRows(~table-hats~) satisfies (r.[[2]] = 2) then return x\n    \
                        let other = Hat Record { [[Name]]: hat.[[4]] }\n    return other.[[Name]]\n";
        assert_eq!(made(steps).expect("it is made"), expected);
        // By the number, which is that of the text.
        assert_eq!(
            made("    return #tableValue(~table-hats~, 1, x, 4)\n").expect("it is made"),
            "    return #tableValue(~table-hats~, \"1\", x, \"4\")\n"
        );
    }

    /// spec 003 FR14, spec 010 FR1: a column that the table hasn't is refused, and so is one of an alias that is a row on one way through the steps and something else on another one. An alias
    /// that gets something else is no row any more.
    #[test]
    fn a_column_that_is_not_there_is_refused() {
        let why = |steps: &str| format!("{:#}", made(steps).expect_err("it is refused"));
        assert!(
            why("    return #tableValue(~table-hats~, 1, x, 3)\n").contains("table-hats has no column 3")
        );
        assert!(
            why("    return #tableValue(~table-hats~, \"Name\", x, \"Size\")\n").contains("no column Size")
        );
        assert!(
            why("    for each row in #tableRows(~table-hats~)\n      return row.[[Size]]\n")
                .contains("“Size”")
        );
        let ways = "    let hat = x\n    for each row in #tableRows(~table-hats~)\n      set hat = row\n    return hat.[[Name]]\n";
        assert!(why(ways).contains("several tables"), "{}", why(ways));
        let ways = "    if x is \"cap\" then\n      let hat = the r in #tableRows(~table-hats~) satisfying (r.[[Name]] is x)\n    else\n      let hat = x\n    return hat.[[Name]]\n";
        assert!(why(ways).contains("several tables"), "{}", why(ways));
        // What a row has by the headings is there whichever row it is.
        assert!(made_with(Rows::ByHeading, ways).expect("it is made").ends_with("return hat.[[Name]]\n"));
        let of_none = "    for each row in #tableRows(~table-hats~)\n      return row.[[Size]]\n";
        let why = format!("{:#}", made_with(Rows::ByHeading, of_none).expect_err("it is refused"));
        assert!(why.contains("“Size”"), "{why}");
        let later = "    let hat = the r in #tableRows(~table-hats~) satisfying (r.[[Name]] is x)\n    let hat = x\n    return hat.[[Name]]\n";
        assert!(made(later).expect("it is made").ends_with("return hat.[[Name]]\n"));
    }
}
