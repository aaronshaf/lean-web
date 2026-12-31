//! What the text has wrong, with what stands there instead: `spec-data/khronos-data-format/<version>/corrections.txt`. Each has a page in `docs/spec-issues/`.
//!
//! ```text
//! correction khronos-data-format-slips
//!   table bptcP2subset, row 23, column 18
//!     *_1_*
//!   becomes
//!     1
//!
//! correction khronos-data-format-slips
//!   code 23.14.2/4
//!     int shamt = (modeval >> 1) ^ 3;
//!   becomes
//!     int shamt = (mode >> 1) ^ 3;
//! ```
//!
//! A cell is named by its table, and by its row and its column there, both from 1 on; a line of code by its section and the number of the piece of code in that.

use anyhow::{Context as _, Result, ensure};

use crate::adoc::{Is, Section};

#[derive(Clone, Debug, PartialEq, Eq)]
enum Place {
    Cell(String, usize, usize),
    Code(String, usize),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Correction {
    /// The page in `docs/spec-issues/`.
    pub page: String,
    place: Place,
    old: String,
    new: String,
}

/// The corrections of a file.
pub fn parse(text: &str) -> Result<Vec<Correction>> {
    let lines: Vec<&str> = text.lines().filter(|line| !line.starts_with('#') && !line.is_empty()).collect();
    let mut out = Vec::new();
    for own in lines.chunks(5) {
        let [page, place, old, becomes, new] = own else {
            anyhow::bail!("a correction has five lines: {own:?}")
        };
        let page =
            page.strip_prefix("correction ").with_context(|| format!("`{page}` begins no correction"))?;
        ensure!(*becomes == "  becomes", "`{becomes}` stands in the place of `becomes`");
        let place = place.trim();
        let of = |own: &str, word: &str| -> Result<usize> {
            let number = own.trim().strip_prefix(word).map(str::trim).and_then(|own| own.parse().ok());
            number.with_context(|| format!("no `{word}` in {place}"))
        };
        let place = if let Some(own) = place.strip_prefix("table ") {
            let mut parts = own.split(',');
            let mut part = || parts.next().unwrap_or_default();
            Place::Cell(part().to_string(), of(part(), "row")?, of(part(), "column")?)
        } else {
            let own = place.strip_prefix("code ").and_then(|own| own.split_once('/'));
            let (section, number) = own.with_context(|| format!("`{place}` is no place"))?;
            Place::Code(section.to_string(), of(number, "")?)
        };
        out.push(Correction {
            page: page.to_string(),
            place,
            old: old.trim().to_string(),
            new: new.trim().to_string(),
        });
    }
    Ok(out)
}

/// Puts the corrections into the text. What one takes the place of has to be there, once.
pub fn apply(sections: &mut [Section], all: &[Correction]) -> Result<()> {
    for own in all {
        let count = match &own.place {
            Place::Cell(id, row, column) => {
                let blocks = sections.iter_mut().flat_map(|section| &mut section.blocks);
                let mut blocks = blocks.filter(|block| block.ids.contains(id));
                let table = blocks
                    .find_map(|block| if let Is::Table(own) = &mut block.is { Some(own) } else { None });
                let row = table.and_then(|table| table.rows.get_mut(row - 1));
                match row.and_then(|row| row.get_mut(column - 1)) {
                    Some(cell) if cell.text == own.old => {
                        cell.text.clone_from(&own.new);
                        1
                    }
                    _ => 0,
                }
            }
            Place::Code(section, number) => {
                let blocks =
                    sections.iter_mut().filter(|own| own.number == *section).flat_map(|own| &mut own.blocks);
                let code = blocks.filter(|block| block.is == Is::Code).nth(number - 1);
                code.map_or(0, |code| {
                    let count = code.words.matches(&own.old).count();
                    code.words = code.words.replace(&own.old, &own.new);
                    count
                })
            }
        };
        ensure!(count == 1, "`{}` stands {count} times in {:?}", own.old, own.place);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 067 FR17, spec 002 FR1: every correction has a page in docs/spec-issues, a row in its list, and an entry in DIFFERENCES.md.
    #[test]
    fn corrections_of_formats_have_a_page_and_an_entry() -> Result<()> {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../..");
        let file =
            |path: &str| std::fs::read_to_string(root.join(path)).with_context(|| format!("reading {path}"));
        let (list, differences) = (file("docs/spec-issues/README.md")?, file("DIFFERENCES.md")?);
        for version in std::fs::read_dir(root.join(crate::DATA))? {
            let all = parse(&std::fs::read_to_string(version?.path().join("corrections.txt"))?)?;
            ensure!(!all.is_empty(), "no corrections");
            for page in all.iter().map(|own| &own.page) {
                file(&format!("docs/spec-issues/{page}.md"))?;
                assert!(list.contains(&format!("\n| [{page}]({page}.md) | ")), "no row for {page}");
                assert!(
                    differences.contains(&format!("([{page}](docs/spec-issues/{page}.md))")),
                    "no entry for {page}"
                );
            }
        }
        Ok(())
    }
    use crate::adoc::sections;

    /// spec 067 FR17: a correction takes the place of what is there, and one of something else is refused.
    #[test]
    fn a_correction_changes_one_place() -> Result<()> {
        let text = "== One\n[[a]]\n|====\n| 1 | *2*\n|====\n----\nx = y;\n----\n";
        let read = || sections(&text.lines().map(str::to_string).collect::<Vec<_>>());
        let all = "correction p\n  table a, row 1, column 2\n    *2*\n  becomes\n    2\n\ncorrection p\n  code 1/1\n    y;\n  becomes\n    z;\n";
        let mut own = read()?;
        apply(&mut own, &parse(all)?)?;
        let Is::Table(table) = &own[1].blocks[0].is else { anyhow::bail!("no table") };
        assert_eq!((table.rows[0][1].text.as_str(), own[1].blocks[1].words.as_str()), ("2", "x = z;"));
        assert!(apply(&mut own, &parse(all)?).is_err());
        Ok(())
    }
}
