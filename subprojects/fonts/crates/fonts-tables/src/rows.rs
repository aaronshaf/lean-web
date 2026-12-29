//! What the pages give formally: the rows of every table that describes a structure, with what an offset leads to and where it counts
//! from, and those of every table that gives numbers a meaning.

use std::collections::BTreeMap;

use fonts_pages::{Page, descriptions, digits, structures, values};

/// A table of the pages: its page and its caption, and its rows, each as cells.
pub type Place = (String, String);
pub type Tables = BTreeMap<Place, Vec<Vec<String>>>;

/// The structures of all pages. A row is a type and a name, and for an offset what is there and from where it counts, both in the words
/// of the page.
pub fn of_structures(pages: &[Page]) -> Tables {
    let mut found = Tables::new();
    for page in pages {
        for entry in structures(page).0 {
            let says = descriptions(&page.tables[entry.tables[0]]);
            let row = |((type_, name), says): (&(String, String), String)| {
                let mut row = vec![type_.clone(), name.clone()];
                // `Offset16`, and not `GlyphIdOffsetPair`, which is a record.
                if type_.starts_with("Offset") {
                    let (to, from) = leads_to(&says);
                    row.extend([to.to_string(), from.to_string()]);
                }
                row
            };
            let rows = entry.rows.iter().zip(says).map(row).collect();
            found.insert((page.name.clone(), entry.name), rows);
        }
    }
    found
}

/// The tables of numbers of all pages. A row is a number, or the first and the last one, as Lean writes them, and what it stands for.
pub fn of_numbers(pages: &[Page]) -> Tables {
    let mut found = Tables::new();
    for page in pages {
        for entry in values(page).0 {
            let digits = digits(&page.tables[entry.tables[0]]);
            let number = |n: i64| digits.map_or_else(|| n.to_string(), |least| even(format!("{n:0least$X}")));
            let row = |(first, last, words): &(i64, i64, String)| {
                let last = if first == last { String::new() } else { format!(" to {}", number(*last)) };
                vec![format!("{}{last}", number(*first)), words.clone()]
            };
            found.insert((page.name.clone(), entry.name), entry.rows.iter().map(row).collect());
        }
    }
    found
}

/// A number in whole bytes: 0x0C22.
fn even(digits: String) -> String {
    if digits.len().is_multiple_of(2) { format!("0x{digits}") } else { format!("0x0{digits}") }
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

    /// spec 064 FR23: the rows of a page, with where offsets lead and with as many digits as the page writes.
    #[test]
    fn pages_give_rows() {
        let page = fonts_pages::page(
            "head",
            "# head\n\n*A table*\n\n| Type | Name | Description |\n|---|---|---|\n| uint16 | n | how many |\n\
             | Offset16 | aOffset | Offset to B table, from beginning of A table. |\n\n## F\n\n\
             | Mask | Name |\n|---|---|\n| 0x01 | X |\n| 0x02 | Y |\n\n## C\n\n| Bit | Meaning |\n|---|---|\n| 3 – 5 | z |\n",
        );
        let place = |caption: &str| ("head".to_string(), caption.to_string());
        let pages = [page];
        let (structures, numbers) = (of_structures(&pages), of_numbers(&pages));
        assert_eq!(structures.len(), 1);
        assert_eq!(
            structures[&place("A table")],
            [vec!["uint16", "n"], vec!["Offset16", "aOffset", "B table", "A table"]]
        );
        assert_eq!(numbers.len(), 2);
        assert_eq!(numbers[&place("F")], [["0x01", "X"], ["0x02", "Y"]]);
        assert_eq!(numbers[&place("C")], [["3 to 5", "z"]]);
    }
}
