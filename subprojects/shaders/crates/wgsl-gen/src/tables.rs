//! The tables of the text, read by the phrasebook and printed back.
//!
//! `[table <list> : <type>]` in the phrasebook says of some tables what each row is in Lean, and as what each column is read. Every table
//! of the text has to be one of these, and every cell is printed again from what was read of it. A cell that is `prose` has words that
//! nobody has given a meaning yet: it goes around as it is, and counts as open.

use std::collections::BTreeSet;

use anyhow::{Context as _, Result, bail, ensure};

use crate::book::{Entry, Part};
use crate::grid::{Cell, Grid, Row};
use crate::page::{CODE, squeezed};
use crate::phrases::{Phrases, Read, enclosed};

/// As what a column is read.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Column {
    /// One phrase of a kind.
    One(String),
    /// Several, one after the other.
    Many(String),
    /// One, or prose where no phrase has the words.
    OneOrProse(String),
    Prose,
    /// For the reader only.
    Aside,
}

/// How a table is laid out.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Layout {
    /// The first row has the headers.
    Across(Vec<(String, Column)>),
    /// The first column has them: each can be one of several, and can be left out.
    Down(Vec<(Vec<String>, bool, Column)>),
    /// There are none.
    Plain(Vec<Column>),
}

/// What the phrasebook says of some tables.
#[derive(Clone, Debug)]
struct Schema {
    /// The list in Lean that has the rows, by its number among `lists`, and what a row is there.
    list: Option<(usize, String)>,
    /// The only table that it is about: `arithmetic-expr/3`.
    place: Option<String>,
    caption: Option<String>,
    layout: Layout,
    line: usize,
}

/// A list of Lean: `rules : List Rule`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct List {
    pub name: String,
    pub of: String,
    /// What the phrasebook says about it.
    pub about: String,
    /// The tables that it is from, each with its rows.
    pub tables: Vec<Rows>,
}

/// The rows of a table in Lean.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rows {
    pub place: String,
    pub section: String,
    pub caption: String,
    pub rows: Vec<String>,
}

/// What became of a table.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Table {
    pub place: String,
    /// How many of its cells have a meaning in Lean.
    pub meant: usize,
    /// The cells that are prose and have no meaning in Lean by their words.
    pub open: Vec<Open>,
    /// How many are for the reader only, and how many notes there are.
    pub asides: usize,
}

/// A cell of prose.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Open {
    /// The words of its header.
    pub column: String,
    /// Its number among the cells of the table, from 1.
    pub cell: usize,
    pub words: String,
}

#[derive(Debug, Default)]
pub struct Tables {
    pub lists: Vec<List>,
    pub all: Vec<Table>,
    /// The lines of the phrasebook that the text has used.
    pub lines: BTreeSet<usize>,
}

/// Whether a part of the phrasebook is about tables.
pub fn is_schema(part: &Part) -> bool {
    part.name == "table" || part.name.starts_with("table ")
}

/// Read every table, in the order of the text.
pub fn read(grids: &[Grid], parts: &[Part], phrases: &Phrases) -> Result<Tables> {
    let mut out = Tables::default();
    let mut schemas = Vec::new();
    for part in parts.iter().filter(|part| is_schema(part)) {
        let name = part.name.trim_start_matches("table").trim();
        let list = match name.split_once(" : ") {
            Some((name, of)) => {
                out.lists.push(List {
                    name: name.to_string(),
                    of: of.to_string(),
                    about: part.about.clone(),
                    tables: vec![],
                });
                Some(out.lists.len() - 1)
            }
            None => None,
        };
        for entry in &part.entries {
            schemas.extend(read_schemas(entry, list, phrases)?);
        }
    }
    let mut wrong = Vec::new();
    for grid in grids {
        let table = schema_of(grid, &schemas).and_then(|schema| {
            out.lines.insert(schema.line);
            read_table(grid, schema, phrases, &mut out)
        });
        match table {
            Ok(table) => out.all.push(table),
            Err(why) => wrong.push(format!("in the table {}: {why:#}", grid.place)),
        }
    }
    ensure!(wrong.is_empty(), "{}", wrong.join("\n"));
    Ok(out)
}

/// What the phrasebook says of a table.
fn schema_of<'a>(grid: &Grid, schemas: &'a [Schema]) -> Result<&'a Schema> {
    let own: Vec<&Schema> = schemas.iter().filter(|schema| schema.is_of(grid)).collect();
    // One that names the table is meant, where another one has its headers too.
    let named: Vec<&Schema> = own.iter().copied().filter(|schema| schema.place.is_some()).collect();
    match (named.as_slice(), own.as_slice()) {
        ([one], _) | ([], [one]) => Ok(one),
        ([], []) => bail!("no `[table …]` has its headers: {}", heads(grid)),
        _ => bail!("two `[table …]` have its headers: {}", heads(grid)),
    }
}

fn heads(grid: &Grid) -> String {
    let across = grid
        .rows
        .first()
        .map(|row| row.cells.iter().map(|cell| plain(&cell.text)).collect::<Vec<_>>().join(" | "));
    let down = grid
        .rows
        .iter()
        .filter_map(|row| row.cells.first())
        .map(|cell| plain(&cell.text))
        .collect::<Vec<_>>()
        .join(" | ");
    format!("across `{}`, down `{down}`", across.unwrap_or_default())
}

/// The words of a header, on one line and without marks.
fn plain(text: &str) -> String {
    text.replace(CODE, "").split_whitespace().collect::<Vec<_>>().join(" ")
}

impl Column {
    fn read(text: &str, phrases: &Phrases) -> Result<Column> {
        let kind = |kind: &str| -> Result<String> {
            ensure!(phrases.has(kind), "no kind is `{kind}`");
            Ok(kind.to_string())
        };
        Ok(match text {
            "prose" => Column::Prose,
            "aside" => Column::Aside,
            _ => match (text.strip_suffix('*'), text.strip_suffix('?')) {
                (Some(text), _) => Column::Many(kind(text)?),
                (_, Some(text)) => Column::OneOrProse(kind(text)?),
                _ => Column::One(kind(text)?),
            },
        })
    }
}

fn read_schemas(entry: &Entry, list: Option<usize>, phrases: &Phrases) -> Result<Vec<Schema>> {
    let mut out = Vec::new();
    for (line, words) in &entry.words {
        let whole = || format!("line {line} of the phrasebook");
        let (place, words) = match words.strip_prefix('@').and_then(|rest| rest.split_once(' ')) {
            Some((place, rest)) => (Some(place.to_string()), rest),
            None => (None, words.as_str()),
        };
        let mut caption = None;
        let mut columns = Vec::new();
        let mut parts: Vec<&str> = words.split(" | ").collect();
        let first = parts[0];
        if matches!(first, "down" | "plain") {
            parts.remove(0);
        }
        for part in parts {
            if first == "plain" {
                columns.push((String::new(), Column::read(part, phrases).with_context(whole)?));
                continue;
            }
            let (head, kind) =
                part.rsplit_once(": ").with_context(|| format!("{}: `{part}` has no kind", whole()))?;
            if head == "caption" {
                ensure!(phrases.has(kind), "{}: no kind is `{kind}`", whole());
                caption = Some(kind.to_string());
                continue;
            }
            columns.push((head.to_string(), Column::read(kind, phrases).with_context(whole)?));
        }
        let layout = match first {
            "plain" => Layout::Plain(columns.into_iter().map(|(_, column)| column).collect()),
            "down" => Layout::Down(
                columns
                    .into_iter()
                    .map(|(head, column)| {
                        let inside = head.strip_prefix('[').and_then(|rest| rest.strip_suffix(']'));
                        let labels = inside.unwrap_or(&head).split('/').map(str::to_string).collect();
                        (labels, inside.is_some(), column)
                    })
                    .collect(),
            ),
            _ => Layout::Across(columns),
        };
        out.push(Schema {
            list: list.map(|list| (list, entry.meaning.clone())),
            place,
            caption,
            layout,
            line: *line,
        });
    }
    Ok(out)
}

impl Schema {
    /// Whether a table has these headers.
    fn is_of(&self, grid: &Grid) -> bool {
        if self.place.as_ref().is_some_and(|place| *place != grid.place) {
            return false;
        }
        let width = grid.rows[0].cells.len();
        match &self.layout {
            Layout::Across(columns) => {
                let heads = grid.rows[0].cells.iter().map(|cell| plain(&cell.text));
                columns.len() == width && heads.eq(columns.iter().map(|(head, _)| head.clone()))
            }
            Layout::Down(_) => width == 2 && self.down(grid).is_some(),
            // Nothing says what such a table is about, so its first column has to be what it is read as.
            Layout::Plain(columns) => {
                let is_code = |row: &Row| {
                    row.cells[0].text.starts_with(CODE[0]) && row.cells[0].text.ends_with(CODE[1])
                };
                columns.len() == width && grid.rows.iter().all(is_code)
            }
        }
    }

    /// The row of each label, and none for one that is left out.
    fn down(&self, grid: &Grid) -> Option<Vec<Option<usize>>> {
        let Layout::Down(columns) = &self.layout else { return None };
        let mut out = Vec::new();
        let mut at = 0;
        for (labels, is_optional, _) in columns {
            let is_there = grid.rows.get(at).is_some_and(|row| labels.contains(&plain(&row.cells[0].text)));
            match (is_there, is_optional) {
                (true, _) => {
                    out.push(Some(at));
                    at += 1;
                }
                (false, true) => out.push(None),
                (false, false) => return None,
            }
        }
        (at == grid.rows.len()).then_some(out)
    }
}

/// What was read of a cell: its Lean, and whether that is all of it.
struct Reading {
    lean: Option<String>,
    is_open: bool,
}

fn read_table(grid: &Grid, schema: &Schema, phrases: &Phrases, out: &mut Tables) -> Result<Table> {
    let mut table = Table { place: grid.place.clone(), meant: 0, open: vec![], asides: 0 };
    let mut seen = BTreeSet::new();
    let mut lines = BTreeSet::new();
    let mut read = |cell: &Cell, column: &Column, head: &str| -> Result<Reading> {
        let what = || format!("the cell `{}`", plain(&cell.text));
        let own = read_cell(cell, column, phrases, &mut lines).with_context(what)?;
        if seen.insert(cell.number) {
            table.asides += cell.asides.len();
            let is_empty = cell.text.is_empty();
            match (&own.lean, own.is_open) {
                (_, true) => table.open.push(Open {
                    column: head.to_string(),
                    cell: cell.number + 1,
                    words: plain(&cell.text),
                }),
                (Some(_), _) => table.meant += usize::from(!is_empty),
                (None, _) => table.asides += usize::from(!is_empty),
            }
        }
        Ok(own)
    };
    let caption = match &schema.caption {
        Some(kind) => {
            let read = phrases.one(kind, &grid.caption)?;
            out.lines.extend(read.lines);
            Some(read.lean)
        }
        None => None,
    };
    let mut rows = Vec::new();
    let mut add = |name: &str, holes: Vec<Option<String>>| -> Result<()> {
        let Some((_, meaning)) = &schema.list else { return Ok(()) };
        let mut lean = meaning.replace("{name}", &format!("{name:?}"));
        if let Some(caption) = &caption {
            lean = lean.replace("{c}", caption);
        }
        for (at, hole) in holes.iter().enumerate() {
            if let Some(hole) = hole {
                lean = lean.replace(&format!("{{{at}}}"), hole);
            }
        }
        // A number in braces by itself is none of Lean's.
        let holes = lean.split('{').skip(1).filter_map(|rest| rest.split_once('}')).map(|(inside, _)| inside);
        let is_hole = |inside: &str| inside == "name" || inside == "c" || inside.parse::<usize>().is_ok();
        let left = holes.into_iter().any(is_hole);
        ensure!(!left, "a hole of `{lean}` is empty");
        rows.push(lean);
        Ok(())
    };
    match &schema.layout {
        Layout::Across(columns) => {
            for row in &grid.rows[1..] {
                let mut holes = Vec::new();
                for (cell, (head, column)) in row.cells.iter().zip(columns) {
                    holes.push(read(cell, column, head)?.lean);
                }
                add(&row.name, holes)?;
            }
        }
        Layout::Plain(columns) => {
            for row in &grid.rows {
                let mut holes = Vec::new();
                for (cell, column) in row.cells.iter().zip(columns) {
                    holes.push(read(cell, column, "")?.lean);
                }
                add(&row.name, holes)?;
            }
        }
        Layout::Down(columns) => {
            let places = schema.down(grid).context("the headers are other ones")?;
            let mut holes = Vec::new();
            for ((labels, is_optional, column), place) in columns.iter().zip(places) {
                let own = match place {
                    Some(at) => Some(read(&grid.rows[at].cells[1], column, &labels[0])?),
                    None => None,
                };
                holes.push(match (own, is_optional, column) {
                    (Some(own), true, Column::One(_) | Column::OneOrProse(_)) => Some(format!(
                        "some {}",
                        own.lean.map_or(".described".to_string(), |lean| enclosed(&lean))
                    )),
                    (Some(own), ..) => own.lean,
                    (None, _, Column::Many(_)) => Some("[]".to_string()),
                    (None, ..) => Some("none".to_string()),
                });
            }
            add("", holes)?;
        }
    }
    out.lines.extend(lines);
    if let Some((list, _)) = &schema.list {
        out.lists[*list].tables.push(Rows {
            place: grid.place.clone(),
            section: grid.section.clone(),
            caption: plain(&grid.caption),
            rows,
        });
    }
    Ok(table)
}

fn read_cell(
    cell: &Cell,
    column: &Column,
    phrases: &Phrases,
    lines: &mut BTreeSet<usize>,
) -> Result<Reading> {
    let mut printed = |all: &[Read]| -> Result<()> {
        // What was read has to have the words of the page.
        let words: Vec<&str> = all.iter().map(|read| read.words.as_str()).collect();
        let (printed, text) = (squeezed(&words.join(" ")), squeezed(&cell.text.replace(CODE, "")));
        ensure!(printed == text, "it is printed as `{printed}`, and is `{text}`");
        lines.extend(all.iter().flat_map(|read| read.lines.iter().copied()));
        Ok(())
    };
    Ok(match column {
        Column::Prose => Reading { lean: None, is_open: !cell.text.is_empty() },
        Column::Aside => Reading { lean: None, is_open: false },
        Column::Many(kind) => {
            let all = phrases.all(kind, &cell.text)?;
            printed(&all)?;
            let lean = all.iter().map(|read| read.lean.as_str()).collect::<Vec<_>>().join(", ");
            Reading { lean: Some(format!("[{lean}]")), is_open: false }
        }
        Column::One(kind) => {
            let one = phrases.one(kind, &cell.text)?;
            printed(std::slice::from_ref(&one))?;
            Reading { lean: Some(one.lean), is_open: false }
        }
        Column::OneOrProse(kind) => match phrases.one(kind, &cell.text) {
            Ok(one) => {
                printed(std::slice::from_ref(&one))?;
                Reading { lean: Some(one.lean), is_open: false }
            }
            Err(_) => Reading { lean: None, is_open: true },
        },
    })
}

/// The names in the first column of a table, each once.
pub fn first_column(grids: &[Grid], place: &str) -> Result<Vec<String>> {
    let grid =
        grids.iter().find(|grid| grid.place == place).with_context(|| format!("no table is {place}"))?;
    let mut out: Vec<String> = Vec::new();
    for row in &grid.rows[1..] {
        let name = plain(&row.cells[0].text);
        if name.is_empty() || name.contains(' ') {
            bail!("`{name}` in {place} is no name");
        }
        if !out.contains(&name) {
            out.push(name);
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::book;
    use crate::page::{Kind, Page};

    const BOOK: &str = "[type]\n.i32\n  i32\n.u32\n  u32\n\n[table sizes : Ty × Nat]\n({0}, {1})\n  Type: type | Size: number | Notes: prose\n\n\
        [table rules : Rule]\n{ name := {name}, of := {0}, more := {1} }\n  down | Overload: type* | [Domain/Range]: type? | Description: prose\n\n\
        [table codes : Ty]\n{0}\n  @a/3 plain | type | aside\n";

    const TABLES: &str = "<h2 class=heading data-level=1 id=a>1. A</h2><table><caption>C</caption><tr><th>Type<th>Size<th>Notes<tr><td>i32<td>4<td>\
        <tr><td>u32<td>4<td>It is one.<p class=note>N</p></table><table data-algorithm=x><tr><td>Overload<td>i32<br>u32<tr><td>Range\
        <td>Finite<tr><td>Description<td>Says it.</table><table><tr><td><code>u32</code><td>An example</table>";

    fn read_all(book: &str, tables: &str) -> Result<Tables> {
        let page = Page::read(tables)?;
        let blocks = page.blocks()?;
        let grids: Vec<Grid> =
            blocks.of(Kind::Table).map(|block| Grid::read(&block)).collect::<Result<_>>()?;
        let parts = book::read(book)?;
        let kinds: Vec<Part> = parts.iter().filter(|part| !is_schema(part)).cloned().collect();
        read(&grids, &parts, &Phrases::new(&kinds, Default::default())?)
    }

    /// spec 067 FR3: a table is read by its headers, across, down or without any, and what is prose counts as open.
    #[test]
    fn tables_become_lists() {
        let tables = read_all(BOOK, TABLES).unwrap();
        let rows: Vec<(&str, Vec<String>)> =
            tables.lists.iter().map(|list| (list.name.as_str(), list.tables[0].rows.clone())).collect();
        let own = |rows: &[&str]| rows.iter().map(|row| row.to_string()).collect::<Vec<_>>();
        assert_eq!(
            rows,
            [
                ("sizes", own(&["(.i32, 4)", "(.u32, 4)"])),
                ("rules", own(&["{ name := \"\", of := [.i32, .u32], more := some .described }"])),
                ("codes", own(&[".u32"])),
            ]
        );
        let counts: Vec<_> = tables
            .all
            .iter()
            .map(|table| (table.place.as_str(), table.meant, table.open.len(), table.asides))
            .collect();
        assert_eq!(counts, [("a/1", 4, 1, 1), ("a/2", 1, 2, 0), ("a/3", 1, 0, 1)]);
        let open = &tables.all[1].open[0];
        assert_eq!((open.column.as_str(), open.words.as_str()), ("Domain", "Finite"));
        assert_eq!(tables.lines, BTreeSet::from([3, 5, 9, 13, 17]));
    }

    /// spec 067 FR3: a table that no schema has, one that two have, and a cell that has no meaning stop the reader.
    #[test]
    fn a_table_that_is_not_known_stops_it() {
        for (from, to) in [
            ("<th>Notes", "<th>Note"),
            ("<td>i32<td>4", "<td>i64<td>4"),
            ("<td>i32<td>4", "<td>i32<td>four"),
            ("<td>Overload", "<td>Over"),
            ("<code>u32</code>", "u32 i32"),
        ] {
            assert_eq!(TABLES.matches(from).count(), 1, "{from}");
            assert!(read_all(BOOK, &TABLES.replace(from, to)).is_err(), "{from}");
        }
        for (from, to) in [
            ("Size: number", "Size: size"),
            ("@a/3 ", ""),
            ("({0}, {1})", "({0}, {3})"),
            ("rules : Rule]", "rules : Rule]\n{0}\n  Type: type | Size: number | Notes: aside"),
        ] {
            assert_eq!(BOOK.matches(from).count(), 1, "{from}");
            assert!(read_all(&BOOK.replace(from, to), TABLES).is_err() == (from != "@a/3 "), "{from}");
        }
    }
}
