//! The tables of a text that steps look something up in: those that `[tables]` of its phrasebook names, `limits/table-1: all`. The unit's name is the name of the table
//! (spec 010 FR2). A pass over the whole text writes them, `bulk-tables.notation`, and the check reads the page again.
//!
//! A cell is a value: a number with its unit or without, `65536 bytes`; a name in the font of code or in quotation marks; several of these, a List; `4 × 4`, a List of two numbers;
//! `✓`, `✗`, `–` and nothing, which are `~yes~`, `~no~`, `~not applicable~` and `~empty~`; `If "x" is enabled`, the name of what has to be there; and any other words, a String. `"a" if "x" is
//! enabled` among others is a Record with [[Value]] and [[Feature]]. Where one cell of a column has a List, each has one. What a heading over all columns says with numbers of the
//! rows below it, “8 bits per component (1-byte …)”, is a column for each number, called by the words behind it. A row with one cell for all columns tells about the one above it.

use super::*;
use crate::file::Table;
use notation::whatwg::{EMPTY, OtherKind, Row};

/// What the names of the units of tables have behind their heading.
const KIND: &str = "/table-";

/// The table that a unit of the page is.
pub fn of_unit(page: &Standard, id: &str) -> Result<Table> {
    let (heading, number) = id.rsplit_once(KIND).with_context(|| format!("{id} is no table"))?;
    let number: usize = number.parse().with_context(|| format!("{id} is no table"))?;
    let mut tables =
        page.others().into_iter().filter(|one| one.kind == OtherKind::Table && one.heading == heading);
    let found = tables.nth(number.checked_sub(1).context("tables are counted from 1")?);
    let found = found.with_context(|| format!("the page has no {id}"))?;
    of_rows(id, &found.rows).with_context(|| format!("in {id}"))
}

/// The entry with a table: its words are those of its headings.
pub fn entry(page: &Standard, id: &str) -> Result<Entry> {
    let table = of_unit(page, id)?;
    Ok(Entry {
        source: Source::Clause,
        words: table.columns.join(", "),
        clause: Clause { id: id.to_string(), items: vec![Item::Table(table)], of: None },
        ignores: vec![],
        why: String::new(),
        chosen: String::new(),
    })
}

/// Whether two entries have the same table, as a file has them: a cell that is a Record is a Record whoever made it.
pub fn are_the_same(one: &Entry, other: &Entry) -> Result<bool> {
    let read = |entry: &Entry| parse(&show(std::slice::from_ref(entry)));
    Ok(read(one)? == read(other)?)
}

/// The table of an entry that is one.
pub fn table_of(entry: &Entry) -> Option<&Table> {
    match entry.clause.items.as_slice() {
        [Item::Table(table)] => Some(table),
        _ => None,
    }
}

fn of_rows(id: &str, rows: &[Row]) -> Result<Table> {
    let mut columns: Vec<String> = Vec::new();
    let mut titles: Vec<(String, Term)> = Vec::new();
    let mut found: Vec<Vec<Term>> = Vec::new();
    for Row { is_heading, is_title, cells } in rows {
        if *is_title {
            titles = numbers_in(cells.first().map_or("", |cell| cell));
        } else if *is_heading {
            // A second row of headings says what each of several columns of one heading is.
            let own: Vec<String> = cells.iter().map(|cell| heading(cell)).collect();
            columns = match columns.len() == own.len() {
                true => columns
                    .into_iter()
                    .zip(own)
                    .map(|(of, own)| if of == own { of } else { format!("{of} {own}") })
                    .collect(),
                false => own,
            };
        } else if cells.len() > 1 && cells.iter().all(|cell| **cell == *cells[0]) {
            ensure!(!found.is_empty(), "a remark about no row: {}", cells[0]);
        } else {
            ensure!(cells.len() == columns.len(), "{} cells under {} headings", cells.len(), columns.len());
            let own = cells
                .iter()
                .map(|cell| value(cell))
                .chain(titles.iter().map(|(_, number)| Ok(number.clone())));
            found.push(own.collect::<Result<_>>()?);
        }
    }
    columns.extend(titles.into_iter().map(|(words, _)| words));
    ensure!(
        !found.is_empty() && found.iter().all(|row| row.len() == columns.len()),
        "not each row has a cell in each column"
    );
    let same = columns.iter().enumerate().find(|(i, heading)| columns[..*i].contains(heading));
    ensure!(same.is_none(), "two columns are called {}", same.map_or("", |(_, heading)| heading));
    for column in 0..columns.len() {
        if found.iter().any(|row| row[column].is("list")) {
            for cell in found.iter_mut().map(|row| &mut row[column]).filter(|cell| !cell.is("list")) {
                let own = if *cell == named("empty") { vec![] } else { vec![cell.clone()] };
                *cell = list(own);
            }
        }
    }
    Ok(Table {
        id: id.to_string(),
        columns,
        rows: found.into_iter().map(|cells| Term::node("row", cells)).collect(),
    })
}

fn named(name: &str) -> Term {
    Term::node("enum", vec![Term::word(name)])
}

fn string(text: &str) -> Term {
    Term::node("string", vec![Term::word(text)])
}

fn list(items: Vec<Term>) -> Term {
    Term::node("list", vec![Term::List(items)])
}

/// The words of a heading, without the marks of its font: `*"write-only"*` is `write-only`.
fn heading(cell: &str) -> String {
    cell.chars().filter(|c| !"`*\"".contains(*c)).collect::<String>().trim().to_string()
}

/// `8 bits per component (1-byte alignment)`: 8 for `bits per component` and 1 for `byte alignment`.
fn numbers_in(title: &str) -> Vec<(String, Term)> {
    let mut out: Vec<(String, String)> = Vec::new();
    for c in title.chars() {
        match out.last_mut() {
            Some((words, digits)) if words.is_empty() && c.is_ascii_digit() => digits.push(c),
            _ if c.is_ascii_digit() => out.push((String::new(), c.to_string())),
            Some((words, _)) => words.push(c),
            None => {}
        }
    }
    let words = |text: &str| text.trim_matches(|c: char| !c.is_alphanumeric()).to_string();
    out.into_iter()
        .map(|(text, digits)| (words(&text), Term::node("math", vec![Term::word(digits)])))
        .collect()
}

/// A number with its unit, and what stands behind it in parentheses: `134217728 bytes (128 MiB)`, `0xFFFF`.
fn number(text: &str) -> Option<Term> {
    let (first, rest) = text.split_once(' ').unwrap_or((text, ""));
    let digits = first.strip_prefix("0x").map_or(first, |digits| digits);
    let is_number = !digits.is_empty()
        && match first.starts_with("0x") {
            true => digits.bytes().all(|b| b.is_ascii_hexdigit()),
            false => digits.bytes().all(|b| b.is_ascii_digit()),
        };
    let rest = rest.split_once('(').map_or(rest, |(rest, _)| rest).trim();
    (is_number && ["", "bytes", "byte"].contains(&rest)).then(|| {
        let number = u64::from_str_radix(digits, if first.starts_with("0x") { 16 } else { 10 });
        number.ok().map(|number| Term::node("math", vec![Term::word(number.to_string())]))
    })?
}

/// The names in a cell, each with the words in front of it, and the words behind the last one.
fn names(text: &str) -> (Vec<(String, String)>, String) {
    let mut out = Vec::new();
    let mut before = String::new();
    let mut rest = text;
    while let Some(c) = rest.chars().next() {
        let mark = [("*\"", "\"*"), ("`", "`")].into_iter().find(|(open, _)| rest.starts_with(open));
        if let Some((open, close)) = mark
            && let Some((name, after)) = rest[open.len()..].split_once(close)
        {
            out.push((std::mem::take(&mut before), name.to_string()));
            rest = after;
            continue;
        }
        before.push(c);
        rest = &rest[c.len_utf8()..];
    }
    (out, before)
}

fn value(cell: &str) -> Result<Term> {
    let text = cell.trim();
    for (sign, name) in [(EMPTY, "empty"), ("✓", "yes"), ("✗", "no"), ("–", "not applicable")] {
        if text == sign {
            return Ok(named(name));
        }
    }
    if let Some(points) = text.strip_prefix("• ") {
        return Ok(list(points.split(" • ").map(value).collect::<Result<_>>()?));
    }
    if let Some(number) = number(text) {
        return Ok(number);
    }
    for between in [" × ", " − "] {
        if let Some((a, b)) = text.split_once(between)
            && let (Some(a), Some(b)) = (number(a), number(b))
        {
            return Ok(list(vec![a, b]));
        }
    }
    let (found, behind) = names(text);
    match found.as_slice() {
        [] => return Ok(string(text)),
        [(before, name)] if before.is_empty() && behind.is_empty() => return Ok(string(name)),
        [(before, name)] if before == "If " && behind == " is enabled" => return Ok(string(name)),
        _ => {}
    }
    // `"float" if "float32-filterable" is enabled "unfilterable-float"`, `GPUTextureView (or GPUTexture as shorthand)`.
    let mut out: Vec<Term> = Vec::new();
    let afters = found.iter().skip(1).map(|(before, _)| before.as_str()).chain([behind.as_str()]);
    let mut names = found.iter().zip(afters).peekable();
    while let Some(((_, name), after)) = names.next() {
        if after == " if " {
            let Some(((_, feature), after)) = names.next() else { bail!("nothing behind “if”: {text}") };
            ensure!(
                after.trim() == "is enabled" || after.trim() == "is enabled,",
                "not what is enabled: {text}"
            );
            let field = |name: &str, value: Term| Term::node("field", vec![Term::word(name), value]);
            let fields = vec![field("Value", string(name)), field("Feature", string(feature))];
            out.push(Term::node("record", vec![Term::word("Record"), Term::List(fields)]));
            continue;
        }
        let is_between = ["", ",", "or", "(or", "as shorthand)"].contains(&after.trim());
        ensure!(is_between, "words between names that are not read: “{after}” in {text}");
        out.push(string(name));
    }
    Ok(list(out))
}

#[cfg(test)]
mod tests {
    use super::*;

    const PAGE: &str = "<h2 id=h>1. H</h2><table><thead><tr><th rowspan=2>Format<th rowspan=2>Types<th colspan=2><code>STORAGE</code><th rowspan=2>Size (Bytes)\
        <tr><th><code>\"read\"</code><th>write<tbody><tr><th colspan=5>8 bits per component (1-byte alignment)\
        <tr><td><code>r8</code><td><code>\"float\"</code>, <code>\"uint\"</code><td>✓<td><td>2048 bytes (2 KiB)\
        <tr><td colspan=5>The format with one component.\
        <tr><td><code>r8s</code><td><code>\"sint\"</code><td colspan=2>If <code>\"tier1\"</code> is enabled<td>4\
        <tr><td><code>r8f</code><td><code>\"float\"</code> if <code>\"tier2\"</code> is enabled <code>\"sint\"</code><td>✗<td>–<td>0xFF</table>\
        <table><tr><th>Block<th>Needs<tr><td>4 × 4<td><ul><li><code>\"a\"</code></ul></table>";

    /// spec 020 FR1, spec 010 FR2: a table that steps look something up in has a value in each cell, a List where one cell of its column has several, and a column for each number of
    /// a heading over all columns.
    #[test]
    fn a_table_has_the_values_of_its_cells() {
        let page = Standard::parse(PAGE).expect("the page reads");
        let shown = |id: &str| show(&[entry(&page, id).expect("the table reads")]);
        assert_eq!(
            shown("h/table-1"),
            "clause h/table-1: Format, Types, STORAGE read, STORAGE write, Size (Bytes), bits per component, byte alignment\n\n  \
             table h/table-1 (\"Format\", \"Types\", \"STORAGE read\", \"STORAGE write\", \"Size (Bytes)\", \"bits per component\", \"byte alignment\")\n    \
             \"r8\" => « \"float\", \"uint\" » => ~yes~ => ~empty~ => 2048 => 8 => 1\n    \
             \"r8s\" => « \"sint\" » => \"tier1\" => \"tier1\" => 4 => 8 => 1\n    \
             \"r8f\" => « Record { [[Value]]: \"float\", [[Feature]]: \"tier2\" }, \"sint\" » => ~no~ => ~not applicable~ => 255 => 8 => 1\n"
        );
        assert_eq!(
            shown("h/table-2"),
            "clause h/table-2: Block, Needs\n\n  table h/table-2 (\"Block\", \"Needs\")\n    « 4, 4 » => « \"a\" »\n"
        );
        assert!(entry(&page, "h/table-3").is_err() && entry(&page, "h").is_err());
    }

    /// spec 020 FR1, spec 010 FR2, FR3: words between names that nobody has looked at are an error, and no value.
    #[test]
    fn a_cell_that_is_not_read_is_an_error() {
        assert!(value("`a` with `b`").is_err() && value("*\"a\"* if *\"b\"*").is_err());
        assert_eq!(value("intrinsic width").expect("words are a String"), string("intrinsic width"));
    }
}
