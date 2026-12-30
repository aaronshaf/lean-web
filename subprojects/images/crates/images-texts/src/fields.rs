//! Tables of fields: what stands in a piece of a file, name by name, and how many bytes each has.
//!
//! ```text
//! | Color types 2 and 6 ||
//! | Red | 2 bytes |
//! | Name | 1-79 bytes (character string) |
//! | Null separator | 1 byte (null character) |
//! | ...etc... | |
//! ```
//!
//! What is read is printed again and held to the table, so a word that nobody knows is refused.

use anyhow::{Context as _, Result, bail, ensure};

use crate::table::{Cell, Row, Table};

/// How many bytes a field has.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Size {
    /// `4 bytes`, `1 byte`
    Exactly(usize),
    /// `1 or 2 bytes`
    Either(usize, usize),
    /// `1-79 bytes`
    Between(usize, usize),
    /// `0 or more bytes`
    AtLeast(usize),
    /// `n bytes`: all that are left.
    Some,
}

/// What stands behind a size in parentheses.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Note {
    /// `(character string)`
    Text,
    /// `(null character)`
    Null,
    /// `(unsigned integer)`
    Unsigned,
    /// `(PNG four-byte unsigned integer)`, with the word for how many bytes that are.
    Png(String),
    /// `(0-59)`
    Range(u64, u64),
    /// Words that are for the reader, one of `REMARKS`.
    Remark(&'static str),
}

/// Remarks that say nothing of the bytes. Another one is refused, for it could.
const REMARKS: [&str; 2] = ["complete; for example, 1995, not 95", "to allow for leap seconds"];

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Field {
    pub name: String,
    pub size: Size,
    pub notes: Vec<Note>,
    /// What the value stands for is it times this.
    pub divisor: Option<String>,
}

/// Fields that follow one another.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Group {
    /// For what they are, where a table has several groups: `Color types 2 and 6`.
    pub title: Option<String>,
    pub fields: Vec<Field>,
    /// Whether they are said to go on, `...etc...`, and with which size.
    pub goes_on: Option<Option<Size>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Fields {
    /// The titles of its columns, `Name`, `Size` and `Divisor value`, for a table that has them.
    titles: Option<Vec<String>>,
    pub groups: Vec<Group>,
}

/// What stands for more of the same.
const AND_SO_ON: &str = "...etc...";

const TITLES: [&str; 3] = ["Name", "Size", "Divisor value"];

impl Size {
    pub fn read(text: &str) -> Result<Size> {
        let number = |text: &str| text.parse::<usize>().with_context(|| format!("`{text}` is no number"));
        let count = text.strip_suffix(" bytes").or_else(|| text.strip_suffix(" byte"));
        let count = count.with_context(|| format!("`{text}` says no number of bytes"))?;
        let size = if count == "n" {
            Size::Some
        } else if let Some(least) = count.strip_suffix(" or more") {
            Size::AtLeast(number(least)?)
        } else if let Some((one, other)) = count.split_once(" or ") {
            Size::Either(number(one)?, number(other)?)
        } else if let Some((least, most)) = count.split_once('-') {
            Size::Between(number(least)?, number(most)?)
        } else {
            Size::Exactly(number(count)?)
        };
        ensure!(size.print() == text, "`{text}` is read as `{}`", size.print());
        Ok(size)
    }

    pub fn print(self) -> String {
        match self {
            Size::Exactly(1) => "1 byte".to_string(),
            Size::Exactly(count) => format!("{count} bytes"),
            Size::Either(one, other) => format!("{one} or {other} bytes"),
            Size::Between(least, most) => format!("{least}-{most} bytes"),
            Size::AtLeast(least) => format!("{least} or more bytes"),
            Size::Some => "n bytes".to_string(),
        }
    }
}

impl Note {
    fn read(text: &str) -> Result<Note> {
        let range = || {
            let (least, most) = text.split_once('-')?;
            Some(Note::Range(least.parse().ok()?, most.parse().ok()?))
        };
        Ok(match text {
            "character string" => Note::Text,
            "null character" => Note::Null,
            "unsigned integer" => Note::Unsigned,
            _ => {
                let of_png =
                    text.strip_prefix("PNG ").and_then(|rest| rest.strip_suffix("-byte unsigned integer"));
                let remark = REMARKS.iter().find(|remark| **remark == text);
                let known = of_png.map(|count| Note::Png(count.to_string())).or_else(range);
                let known = known.or_else(|| remark.map(|remark| Note::Remark(remark)));
                known.with_context(|| format!("nobody knows what `({text})` says of a field"))?
            }
        })
    }

    pub fn print(&self) -> String {
        match self {
            Note::Text => "character string".to_string(),
            Note::Null => "null character".to_string(),
            Note::Unsigned => "unsigned integer".to_string(),
            Note::Png(count) => format!("PNG {count}-byte unsigned integer"),
            Note::Range(least, most) => format!("{least}-{most}"),
            Note::Remark(remark) => (*remark).to_string(),
        }
    }
}

impl Field {
    fn read(cells: &[&str]) -> Result<Field> {
        let (name, size, divisor) = match cells {
            [name, size] => (name, size, None),
            [name, size, divisor] => (name, size, Some((*divisor).to_string())),
            _ => bail!("{} cells are no field", cells.len()),
        };
        ensure!(!name.is_empty() && !name.contains(AND_SO_ON), "`{name}` is no name of a field");
        let (size, notes) = size.split_once(" (").map_or((*size, None), |(size, notes)| (size, Some(notes)));
        let notes = notes.map(|notes| {
            let inside = notes.strip_suffix(')').with_context(|| format!("`({notes}` has no end"))?;
            inside.split(") (").map(Note::read).collect::<Result<Vec<_>>>()
        });
        Ok(Field {
            name: (*name).to_string(),
            size: Size::read(size)?,
            notes: notes.transpose()?.unwrap_or_default(),
            divisor,
        })
    }

    /// What the table says of its size.
    pub fn says(&self) -> String {
        let notes = self.notes.iter().map(|note| format!(" ({})", note.print()));
        self.size.print() + &notes.collect::<String>()
    }
}

impl Fields {
    pub fn read(table: &Table) -> Result<Fields> {
        let is_titles = |row: &Row| row.is_title && row.cells.len() == table.rows[0].width();
        let titles = Some(&table.rows[0]).filter(|row| is_titles(row)).map(Row::texts);
        if let Some(titles) = &titles {
            ensure!(titles[..] == TITLES[..titles.len().min(3)], "{titles:?} are no titles of fields");
        }
        let mut groups: Vec<Group> = Vec::new();
        for row in &table.rows[usize::from(titles.is_some())..] {
            if row.is_title {
                let [title] = &row.cells[..] else {
                    bail!("titles in the middle of the table: {:?}", row.texts())
                };
                groups.push(Group { title: Some(title.text.clone()), fields: Vec::new(), goes_on: None });
                continue;
            }
            if groups.is_empty() {
                groups.push(Group { title: None, fields: Vec::new(), goes_on: None });
            }
            let group = groups.last_mut().context("there is one")?;
            ensure!(group.goes_on.is_none(), "a field behind `{AND_SO_ON}`");
            let cells = row.texts();
            match cells[..] {
                [AND_SO_ON, ""] => group.goes_on = Some(None),
                [AND_SO_ON, size] => group.goes_on = Some(Some(Size::read(size)?)),
                _ => group.fields.push(Field::read(&cells)?),
            }
        }
        let titles = titles.map(|titles| titles.into_iter().map(str::to_string).collect());
        let fields = Fields { titles, groups };
        let printed = fields.print();
        ensure!(printed == *table, "the fields are printed as {:#?}", printed.print());
        let is_filled = |group: &Group| !group.fields.is_empty();
        ensure!(!fields.groups.is_empty() && fields.groups.iter().all(is_filled), "a group without fields");
        Ok(fields)
    }

    fn print(&self) -> Table {
        let mut rows = Vec::new();
        if let Some(titles) = &self.titles {
            rows.push(Row::of(true, &titles.iter().map(String::as_str).collect::<Vec<_>>()));
        }
        for group in &self.groups {
            if let Some(title) = &group.title {
                rows.push(Row { is_title: true, cells: vec![Cell { text: title.clone(), columns: 2 }] });
            }
            for field in &group.fields {
                let size = field.says();
                let cells: Vec<&str> =
                    [field.name.as_str(), &size].into_iter().chain(field.divisor.as_deref()).collect();
                rows.push(Row::of(false, &cells));
            }
            if let Some(size) = group.goes_on {
                rows.push(Row::of(false, &[AND_SO_ON, &size.map(Size::print).unwrap_or_default()]));
            }
        }
        Table { rows }
    }

    /// The only group of a table that has one.
    pub fn only(&self) -> Result<&Group> {
        match &self.groups[..] {
            [group] if group.title.is_none() => Ok(group),
            groups => bail!("the table has {} groups of fields", groups.len()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rfc_text::pages::Paragraph;

    fn read(rows: &str) -> Result<Fields> {
        let lines = rows.lines().map(|line| {
            let is_title = line.ends_with("||") || line.starts_with("| Name | Size");
            let width = line.matches('|').count() - 1;
            format!("{line}\n+{}", if is_title { "===+" } else { "---+" }.repeat(width))
        });
        let width = rows.lines().next().unwrap().matches('|').count() - 1;
        let text = format!("+{}\n{}", "---+".repeat(width), lines.collect::<Vec<_>>().join("\n"));
        Fields::read(&Table::read(&Paragraph::of(text.lines().map(str::to_string).collect()))?)
    }

    /// spec 066 FR18, spec 003 FR8: every form of a size and of what stands behind it is read, and printed as it is.
    #[test]
    fn fields_have_sizes() {
        let fields = read(
            "| Name | Size |\n| Color type 0 ||\n| Name | 1-79 bytes (character string) |\n| Null separator | 1 byte (null character) |\n\
             | Second | 1 byte (0-60) (to allow for leap seconds) |\n| X axis | 4 bytes (PNG four-byte unsigned integer) |\n\
             | Color types 2 and 3 ||\n| Red | 1 or 2 bytes |\n| Text | 0 or more bytes |\n| Data | n bytes |\n| ...etc... | 1 byte |",
        );
        let fields = fields.unwrap();
        assert!(fields.only().is_err());
        let [one, two] = &fields.groups[..] else { panic!("{fields:?}") };
        assert_eq!(
            (one.title.as_deref(), two.title.as_deref()),
            (Some("Color type 0"), Some("Color types 2 and 3"))
        );
        let sizes: Vec<Size> = one.fields.iter().chain(&two.fields).map(|field| field.size).collect();
        let expected = [
            Size::Between(1, 79),
            Size::Exactly(1),
            Size::Exactly(1),
            Size::Exactly(4),
            Size::Either(1, 2),
            Size::AtLeast(0),
            Size::Some,
        ];
        assert_eq!(sizes, expected);
        assert_eq!(one.fields[2].notes, [Note::Range(0, 60), Note::Remark("to allow for leap seconds")]);
        assert_eq!(one.fields[3].notes, [Note::Png("four".into())]);
        assert_eq!((one.goes_on, two.goes_on), (None, Some(Some(Size::Exactly(1)))));
    }

    /// spec 066 FR18: a word that is not known, a field behind the last one, and titles of other tables are refused.
    #[test]
    fn other_tables_are_refused() {
        for rows in [
            "| Red | 2 octets |",
            "| Red | two bytes |",
            "| Red | 1 bytes |",
            "| Red | 02 bytes |",
            "| Red | 2 bytes (signed integer) |",
            "| Red | 2 bytes (unsigned integer |",
            "| Red | 2 bytes, signed |",
            "| ...etc... | |\n| Red | 2 bytes |",
            "| Name | Size |",
            "| Color type 0 ||",
            "| Red | 2 bytes | 0.1 | more |",
            "| | 2 bytes |",
        ] {
            assert!(read(rows).is_err(), "{rows}");
        }
        assert!(read("| Red | 2 bytes |\n| ...etc... | |").unwrap().only().unwrap().goes_on == Some(None));
    }
}
