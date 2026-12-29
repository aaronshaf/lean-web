//! What the pages give formally: the rows of every table that describes a structure, with what an offset leads to and where it counts
//! from, and those of every table that gives numbers a meaning.

use fonts_pages::{Page, descriptions, digits, is_of_tags, structures, values};

use crate::data::{Place, is_offset, is_version};

/// The tables in the order of the pages, each with its rows.
pub type InOrder = Vec<(Place, Vec<Vec<String>>)>;

/// The structures of all pages. A row is a type and a name, and for an offset what is there and from where it counts, both in the words
/// of the page.
pub fn of_structures(pages: &[Page]) -> InOrder {
    let mut found = InOrder::new();
    for page in pages {
        for entry in structures(page).0 {
            let says = descriptions(&page.tables[entry.tables[0]]);
            let row = |((type_, name), says): (&(String, String), String)| {
                let mut row = vec![type_.clone(), name.clone()];
                if is_offset(type_) {
                    let (to, from) = leads_to(&says);
                    row.extend([to.to_string(), from.to_string()]);
                } else if is_version(type_, name) {
                    row.push(versions(&says));
                }
                row
            };
            let rows = entry.rows.iter().zip(says).map(row).collect();
            found.push(((page.name.clone(), entry.name), rows));
        }
    }
    found
}

/// The tables of numbers of all pages. A row is a number, or the first and the last one, as Lean writes them, or a tag between two marks,
/// and what it stands for.
pub fn of_numbers(pages: &[Page]) -> InOrder {
    let mut found = InOrder::new();
    for page in pages {
        for entry in values(page).0 {
            let table = &page.tables[entry.tables[0]];
            let digits = digits(table);
            let number = |n: i64| match is_of_tags(table) {
                true => {
                    let bytes = [24, 16, 8, 0].map(|shift| char::from((n >> shift & 0xFF) as u8));
                    format!("'{}'", bytes.iter().collect::<String>())
                }
                false => digits.map_or_else(|| n.to_string(), |least| even(format!("{n:0least$X}"))),
            };
            let row = |(first, last, words): &(i64, i64, String)| {
                let last = if first == last { String::new() } else { format!(" to {}", number(*last)) };
                vec![format!("{}{last}", number(*first)), words.clone()]
            };
            found.push(((page.name.clone(), entry.name), entry.rows.iter().map(row).collect()));
        }
    }
    found
}

/// A number in whole bytes: 0x0C22.
fn even(digits: String) -> String {
    if digits.len().is_multiple_of(2) { format!("0x{digits}") } else { format!("0x0{digits}") }
}

/// The numbers that a description has for a version, one after the other: the major one alone, `= 1` or `set to 1`, or both parts in one,
/// `0x00010000 for version 1.0`, of which some can follow each other without a space. Nothing for words that say none in this way.
fn versions(says: &str) -> String {
    let digits = |text: &str, radix: u32| text.chars().take_while(|c| c.is_digit(radix)).collect::<String>();
    let packed = says.match_indices("0x").filter_map(|(at, _)| {
        let number = digits(&says[at + 2..], 16);
        (number.len() == 8 && says[at + 10..].starts_with(" for version")).then(|| format!("0x{number}"))
    });
    let major = ["= ", "set to "].iter().flat_map(|words| says.split(words).skip(1));
    let major = major.map(|after| digits(after, 10)).filter(|number| !number.is_empty());
    packed.chain(major).collect::<Vec<_>>().join(" ")
}

/// What an offset leads to, and from where it counts, in the words of its description; nothing where the description does not say it.
fn leads_to(says: &str) -> (&str, &str) {
    if says.starts_with("Reserved") {
        return ("", "");
    }
    let starts = [" beginning of ", " beginnning of ", " start of "];
    let from = starts.iter().filter_map(|start| says.find(start).map(|at| (at, at + start.len()))).min();
    let base = from
        .map_or("", |(_, at)| up_to(without_the(&says[at..]), &[" to ", " in ", " (", ",", ";", ".", " —"]));
    // `Offset from the start of A to B`, or `Offset to B, from the start of A`
    let after = |at: usize| says[at..].find(" to ").map(|to| at + to + 4);
    let to = match (after(0), from) {
        (Some(to), Some((start, _))) if to < start => Some(to),
        (_, Some((_, base))) => after(base),
        (to, None) => to,
    };
    let there = to.map_or("", |at| without_the(&says[at..]));
    let there = without_the(there.strip_prefix("start of ").unwrap_or(there));
    (up_to(there, &[" from ", " relative ", " in ", " (", ",", ";", ".", " —"]), base)
}

fn without_the(words: &str) -> &str {
    ["the ", "a ", "an "].iter().find_map(|article| words.strip_prefix(article)).unwrap_or(words)
}

fn up_to<'a>(words: &'a str, ends: &[&str]) -> &'a str {
    let end = ends.iter().filter_map(|end| words.find(end)).min().unwrap_or(words.len());
    words[..end].trim()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 064 FR23: what an offset leads to and where it counts from, in every order in which the pages say it.
    #[test]
    fn offsets_say_where_they_lead() {
        for (says, to, from) in [
            (
                "Offset to Coverage table, from beginning of PairPos subtable.",
                "Coverage table",
                "PairPos subtable",
            ),
            (
                "Offset from the beginning of CPAL table to the Palette Types Array. Set to 0 …",
                "Palette Types Array",
                "CPAL table",
            ),
            (
                "Array of offsets to PairSet tables. Offsets are from beginning of PairPos subtable, ordered …",
                "PairSet tables",
                "PairPos subtable",
            ),
            (
                "Offset in bytes from the beginning of the STAT table to the start of the design axes array.",
                "design axes array",
                "STAT table",
            ),
            (
                "Offset to the extension subtable, of lookup type x, relative to the start of the X subtable.",
                "extension subtable",
                "X subtable",
            ),
            (
                "Array of offsets to coverage tables for the input sequence.",
                "coverage tables for the input sequence",
                "",
            ),
            ("Reserved—set to NULL.", "", ""),
        ] {
            assert_eq!(leads_to(says), (to, from), "{says}");
        }
    }

    /// spec 064 FR23: the major versions that a page has, however it says them.
    #[test]
    fn versions_are_numbers() {
        for (says, numbers) in [
            ("Major version of the A table, = 1.", "1"),
            ("Major version number of A — set to 2", "2"),
            ("Format major version (set to 3).", "3"),
            ("0x00005000 for version 0.5", "0x00005000"),
            ("0x00010000 for version 1.00x00020000 for version 2.0", "0x00010000 0x00020000"),
            ("Version 1.0 of the table", ""),
            ("0x0001000g for version 1.0, 0x00010000", ""),
            ("", ""),
        ] {
            assert_eq!(versions(says), numbers, "{says}");
        }
    }

    /// spec 064 FR23: the rows of a page, with where offsets lead and with as many digits as the page writes.
    #[test]
    fn pages_give_rows() {
        let page = fonts_pages::page(
            "head",
            "# head\n\n*A table*\n\n| Type | Name | Description |\n|---|---|---|\n| uint16 | n | how many |\n\
             | Offset16 | aOffset | Offset to B table, from beginning of A table. |\n\n## F\n\n\
             | Mask | Name |\n|---|---|\n| 0x01 | X |\n| 0x02 | Y |\n\n## C\n\n| Bit | Meaning |\n|---|---|\n| 3 – 5 | z |\n\n\
             ## T\n\n| Tag | Name |\n|---|---|\n| ['abc '](ab) | One |\n",
        );
        let place = |caption: &str| ("head".to_string(), caption.to_string());
        let pages = [page];
        let (structures, numbers) = (of_structures(&pages), of_numbers(&pages));
        let rows = |rows: &[&[&str]]| -> Vec<Vec<String>> {
            rows.iter().map(|row| row.iter().map(|cell| (*cell).to_string()).collect()).collect()
        };
        let own = rows(&[&["uint16", "n"], &["Offset16", "aOffset", "B table", "A table"]]);
        assert_eq!(structures, [(place("A table"), own)]);
        let flags = (place("F"), rows(&[&["0x01", "X"], &["0x02", "Y"]]));
        let tags = (place("T"), rows(&[&["'abc '", "One"]]));
        assert_eq!(numbers, [flags, (place("C"), rows(&[&["3 to 5", "z"]])), tags]);
    }
}
