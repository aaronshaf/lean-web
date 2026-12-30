//! The names that AV1 gives to numbers: those of its table of symbols, and those of the tables that say what the values of a syntax element are
//! called.

use anyhow::{Context as _, Result, ensure};

use crate::markdown::{self, Block, Kind, Section};
use crate::parse;
use crate::signs::{Form, Piece};
use crate::tree::Expr;

/// A name for a number.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Constant {
    pub name: String,
    pub section: String,
    /// Which table of the section it is from, from 1.
    pub table: usize,
    pub value: Expr,
}

/// Every constant of these sections. A name that has two values is an error.
pub fn constants(sections: &[Section]) -> Result<Vec<Constant>> {
    let mut all: Vec<Constant> = Vec::new();
    for section in sections {
        for (at, block) in section.blocks.iter().filter(|block| block.kind == Kind::Table).enumerate() {
            let found = of_table(block).with_context(|| markdown::at(section, block))?;
            for (name, value) in found {
                let own = Constant { name, section: section.number.clone(), table: at + 1, value };
                match all.iter().find(|other| other.name == own.name) {
                    Some(other) => ensure!(other.value == own.value, "{} has two values", own.name),
                    None => all.push(own),
                }
            }
        }
    }
    Ok(all)
}

/// The rows of a table, each with its cells.
pub fn rows(block: &Block) -> Vec<Vec<String>> {
    let cells = |line: &str| {
        let line = line.trim();
        let line = line.strip_prefix('|').unwrap_or(line);
        let mut cells = vec![String::new()];
        let mut all = line.chars().peekable();
        while let Some(character) = all.next() {
            match character {
                '\\' if all.peek().is_some_and(char::is_ascii_punctuation) => {
                    cells.last_mut().into_iter().for_each(|cell| cell.extend(all.next()));
                }
                '|' => cells.push(String::new()),
                _ => cells.last_mut().into_iter().for_each(|cell| cell.push(character)),
            }
        }
        cells.iter().map(|cell| cell.trim().to_string()).collect::<Vec<_>>()
    };
    let is_rule = |line: &str| line.trim().chars().all(|c| matches!(c, '|' | '-' | ' ' | ':'));
    block.source.lines().filter(|line| !is_rule(line)).map(cells).collect()
}

/// What a table names; nothing when it is one of another kind.
pub fn of_table(block: &Block) -> Result<Vec<(String, Expr)>> {
    let rows = rows(block);
    let Some((head, rows)) = rows.split_first() else { return Ok(vec![]) };
    // Where the name is, and where its value. A table with two such columns says what the values of both are for one of a third.
    let names: Vec<usize> = (1..head.len()).filter(|&at| head[at].starts_with("Name of ")).collect();
    let is_of_names =
        |own: &String| matches!(&**own, "Symbol name" | "Symbol" | "Constant" | "Name of constant");
    let (name, value) = match (&head[..], &names[..]) {
        ([first, second, ..], [])
            if is_of_names(first) && matches!(&**second, "Value" | "Value of constant") =>
        {
            (0, 1)
        }
        (_, [name]) => (*name, *name - 1),
        _ => return Ok(vec![]),
    };
    let mut all = Vec::new();
    for row in rows {
        let (Some(name), Some(value)) = (row.get(name), row.get(value)) else { continue };
        // `NONE (…)`
        let name = name.split_once(" (").map_or(&**name, |(name, _)| name).trim_matches(['`', '.']);
        // The others say that a value is reserved, or what it is for.
        if is_constant(name) {
            let signs = Piece::cut(value, Form::Code, 1)?.signs;
            let own = parse::expression(&signs).with_context(|| format!("the value of {name}"))?;
            all.push((name.to_string(), own));
        }
    }
    Ok(all)
}

/// Whether a table of names says more than these, their values and what they are for: then nothing has its other columns yet.
pub fn has_more(block: &Block) -> bool {
    let rows = rows(block);
    let is_known = |own: &String| own.is_empty() || own == "Description";
    rows.first().is_some_and(|head| head.iter().filter(|own| !is_known(own)).count() > 2)
}

/// `NONE` is a constant as `KEY_FRAME` and `SCALABILITY_L2T1h` are, and `Reserved` is none.
pub fn is_constant(name: &str) -> bool {
    let is_capital = |c: char| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_';
    parse::is_name(name) && name.len() > 1 && name.chars().take(2).all(is_capital)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse::value;

    /// spec 068 FR21: names and values from both kinds of tables.
    #[test]
    fn tables_name_numbers() {
        let block = |source: &str| Block { kind: Kind::Table, line: 1, depth: 0, source: source.into() };
        let own = |source: &str| -> Vec<(String, Expr)> { of_table(&block(source)).unwrap() };
        let symbols = own(
            "| Symbol name | Value | Description |\n| --- |:--:| -- |\n| `AA_B` | 1\\<\\<2 | \\| no |\n| `CC1` | 0x10 |\n",
        );
        assert_eq!(symbols.len(), 2);
        assert!(matches!(&symbols[0], (name, Expr::Between(..)) if name == "AA_B"));
        assert!(matches!(&symbols[1].1, Expr::Number(own) if value(own) == Some(16)));
        let named =
            own("| a_b | Name of a_b |\n| -- | -- |\n| 0 | Reserved |\n| 1 | A_ONE. |\n| 2-3 | Reserved |\n");
        assert_eq!(named, [("A_ONE".to_string(), Expr::Number("1".into()))]);
        let third = own("| a | b | Name of b |\n| 0 | -1 | NONE (no) |\n| 0 | 2 | Reserved |\n");
        assert!(matches!(&third[..], [(name, Expr::Before(..))] if name == "NONE"), "{third:?}");
        assert!(own("| a | Name of b | Name of c |\n| 0 | B_1 | C_1 |\n").is_empty());
        assert!(own("| a | b |\n| 1 | A_B |\n").is_empty());
        for head in ["Symbol", "Constant"] {
            let own = own(&format!("| {head} | Value\n| -- | --\n| AB_1 | 7\n"));
            assert_eq!(own, [("AB_1".to_string(), Expr::Number("7".into()))]);
        }
        let more = |source: &str| has_more(&block(source));
        assert!(more("| a | b | Name of b |\n| 0 | 1 | B_1 |\n"));
        assert!(
            !more("| b | Name of b | Description |\n| 0 | B_1 | no |\n")
                && !more("| b | Name of b | |\n| 0 | B_1 |\n")
        );
    }

    /// spec 068 FR21: a name with two values stops the reader, and the same value twice does not.
    #[test]
    fn a_name_has_one_value() {
        let section = |values: [&str; 2]| {
            let block = |value: &str| {
                let source = format!("| Symbol | Value |\n| A_B | {value} |\n");
                Block { kind: Kind::Table, line: 1, depth: 0, source }
            };
            let blocks = values.map(block).to_vec();
            constants(&[Section { number: "3".into(), title: String::new(), file: "", blocks }])
        };
        assert_eq!(section(["1", "1"]).unwrap().len(), 1);
        assert!(section(["1", "2"]).is_err());
    }
}
