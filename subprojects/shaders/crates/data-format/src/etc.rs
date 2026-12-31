//! The layouts and tables of ETC2 and EAC, §22, and what ETC1 has of them, §21.

use std::collections::BTreeMap;

use anyhow::{Context as _, Result, ensure};

use crate::adoc::words;
use crate::lean::{Module, Text, number, numbered, plain, range, shown};
use crate::table::{Cell, Table};

/// A variable with the places of its bits, the highest first.
struct Field {
    name: String,
    places: Vec<(usize, usize)>,
    /// The lowest bit of it that has come, if its bits are in several places.
    lowest: Option<usize>,
}

/// The fields of a layout, whose names stand under the numbers of the bits: `5+^| _R_ 3+^| _R_~d~`.
pub fn fields(numbers: &[&[Cell]], names: &[&[Cell]]) -> Result<Vec<String>> {
    let mut found: Vec<Field> = Vec::new();
    for (numbers, names) in numbers.iter().zip(names) {
        let mut at = 0;
        for (count, cell) in Table::once(names) {
            let [high, low] = [at, at + count - 1].map(|i| number(&numbers[i]).map(|own| own as usize));
            let (high, low) = (high?, low?);
            at += count;
            // What has no name is a constant, or says something of the mode.
            if !plain(cell).starts_with(char::is_alphabetic) {
                continue;
            }
            // `_R_^3..2^`: a part of the variable, which goes on further behind.
            let (name, raised) = cell.text.split_once('^').unwrap_or((&cell.text, ""));
            let name = words(name).replace(['_', ' '], "");
            let known = found.iter().position(|own| own.name == name);
            let i = known.unwrap_or(found.len());
            if known.is_none() {
                found.push(Field { name, places: vec![], lowest: None });
            }
            let own = &mut found[i];
            if raised.is_empty() {
                ensure!(known.is_none(), "{} is there twice", own.name);
            } else {
                let (last, first) = range(raised.trim_end_matches('^'))?;
                let goes_on = own.lowest.is_none_or(|next| next == last + 1);
                ensure!(goes_on && last - first == high - low, "the parts of {} do not go on", own.name);
                own.lowest = Some(first);
            }
            own.places.push((high, low));
        }
    }
    let of = |own: &Field| {
        ensure!(own.lowest.is_none_or(|last| last == 0), "{} has no lowest bits", own.name);
        let places: Vec<String> = own.places.iter().map(|(high, low)| format!("({high}, {low})")).collect();
        Ok(format!("({:?}, {})", own.name, shown(&places)))
    };
    found.iter().map(of).collect()
}

/// The parts of a table of layouts, by the letters of their titles.
fn layouts(table: &Table) -> Result<BTreeMap<String, Vec<String>>> {
    let mut out = BTreeMap::new();
    let mut rows = table.rows.iter().map(Vec::as_slice).peekable();
    while let Some(title) = rows.next() {
        ensure!(Table::once(title).len() == 1, "a part of {} has no title", table.caption);
        let letter = plain(&title[0]).split(')').next().unwrap_or_default().trim().to_string();
        let (mut numbers, mut names) = (Vec::new(), Vec::new());
        while let Some(row) = rows.next_if(|row| Table::once(row).len() > 1) {
            let is_numbers = row.iter().all(|cell| plain(cell).parse::<usize>().is_ok());
            if is_numbers { &mut numbers } else { &mut names }.push(row);
        }
        ensure!(numbers.len() == names.len(), "part {letter} of {} has bits without names", table.caption);
        out.insert(letter, fields(&numbers, &names)?);
    }
    Ok(out)
}

pub fn write(text: &Text, out: &mut Module) -> Result<()> {
    let (section, table) = text.table("Table-etc2-dataformat")?;
    let all = layouts(table)?;
    let of = |all: &BTreeMap<String, Vec<String>>, letter: &str| {
        all.get(letter).map(|own| shown(own)).with_context(|| format!("no part {letter})"))
    };
    let parts = [
        ("a", "etc2Selection", "the bits that say which mode a block has"),
        ("b", "etc2Individual", "the mode `individual`"),
        ("c", "etc2Differential", "the mode `differential`"),
        ("d", "etc2T", "the mode `T`"),
        ("e", "etc2H", "the mode `H`"),
        ("f", "etc2Indices", "the index of each pixel, in all modes but `planar`"),
        ("g", "etc2Planar", "the mode `planar`"),
    ];
    for (letter, name, about) in parts {
        let about = format!("§{section}, Table-etc2-dataformat, part {letter}: {about}.");
        out.define(&about, &format!("def {name} : Fields := {}", of(&all, letter)?));
    }
    // With a bit for the alpha a format has the same layouts but for the mode `individual`, and that bit in the place of the one that is always set.
    let punch = layouts(text.table("Table-etc2punch-dataformat")?.1)?;
    for (letter, own) in [("a", "a"), ("b", "c"), ("c", "d"), ("d", "e"), ("e", "f"), ("f", "g")] {
        let without = |all: String, name: &str| {
            let own = format!("({name:?}, [(33, 33)])");
            all.replace(&format!("{own}, "), "").replace(&format!(", {own}"), "")
        };
        let (one, two) = (without(of(&punch, letter)?, "Op"), without(of(&all, own)?, "D"));
        ensure!(
            one == two,
            "part {letter} with punchthrough alpha is {one}, and part {own} without it {two}"
        );
    }
    let tables = [
        ("Table-etc2-modifiers", "etc2Modifiers", "by the table codeword"),
        (
            "Table-etc2punch-modifiers-b",
            "etc2ModifiersWithAlpha",
            "by the table codeword, where the bit `opaque` is not set",
        ),
        ("Table-etc2eac-modifiers", "eacModifiers", "by the table index"),
    ];
    for (id, name, about) in tables {
        let (section, table) = text.table(id)?;
        let rows: Vec<String> = numbered(table)?.iter().map(|row| shown(&row[1..])).collect();
        out.list(&format!("§{section}, {id}, {about}."), name, "List Int", &rows);
    }
    let own = numbered(text.table("Table-etc2-modifiers")?.1)?;
    for id in ["ETC1modifiersets", "Table-etc2punch-modifiers-a"] {
        ensure!(numbered(text.table(id)?.1)? == own, "{id} has others than Table-etc2-modifiers");
    }
    order(text, out)?;
    etc1(text, &all)?;
    let (section, table) = text.table("Table-etc2-distancetable")?;
    let distances: Vec<i64> = numbered(table)?.iter().map(|row| row[1]).collect();
    let about = format!("§{section}, Table-etc2-distancetable, by the distance index.");
    out.define(&about, &format!("def etc2Distances : List Int := {}", shown(&distances)));
    alpha(text, out)
}

/// ETC1's layouts, which say in words what the fields are: “Base color 2 R₂ (4 bits)”. They have to be those of ETC2 for the same modes.
fn etc1(text: &Text, all: &BTreeMap<String, Vec<String>>) -> Result<()> {
    let table = text.table("ETC1format")?.1;
    let named = |cell: &Cell| {
        let own = plain(cell);
        let own = own.split(" (").next().unwrap_or_default();
        let known = [
            ("Table codeword 1", "table1"),
            ("Table codeword 2", "table2"),
            ("diff bit", "D"),
            ("flip bit", "FB"),
        ];
        let known = known.iter().find(|(words, _)| *words == own).map(|(_, name)| *name);
        let text =
            known.map_or_else(|| own.rsplit(' ').next().unwrap_or_default().replace('_', ""), str::to_string);
        Cell { number: cell.number, text }
    };
    let rows: Vec<Vec<Cell>> = table.rows.iter().map(|row| row.iter().map(named).collect()).collect();
    ensure!(rows.len() == 17, "ETC1format has {} rows", rows.len());
    for (first, letter) in [(1, "b"), (6, "c")] {
        let own =
            fields(&[&table.rows[first], &table.rows[first + 2]], &[&rows[first + 1], &rows[first + 3]])?;
        let own = shown(&own).replace(", (\"D\", [(33, 33)])", "");
        let other =
            all.get(letter).map(|own| shown(own)).unwrap_or_default().replace(", (\"D\", [(33, 33)])", "");
        ensure!(own == other, "a layout of ETC1 is {own}, and part {letter} of ETC2 {other}");
    }
    // The indices stand under two titles there, which part `f` of ETC2 has not.
    let own = fields(&[&table.rows[12], &table.rows[15]], &[&table.rows[13], &table.rows[16]])?;
    let other = all.get("f").map(|own| shown(own)).unwrap_or_default();
    ensure!(shown(&own) == other, "the indices of ETC1 are {own:?}, and those of ETC2 {other}");
    Ok(())
}

/// Which column of the modifiers the index of a pixel stands for: `-b`, `-a`, `+a` or `+b`, in the order that they have in the table.
fn order(text: &Text, out: &mut Module) -> Result<()> {
    let of = |id: &str| -> Result<Vec<String>> {
        let rows = &text.table(id)?.1.rows[2..];
        let mut found = vec![String::new(); rows.len()];
        for row in rows {
            let index = 2 * number(&row[0])? + number(&row[1])?;
            let own = plain(&row[2]);
            let slot = found.get_mut(index as usize).with_context(|| format!("the index {index}"))?;
            *slot = own.split(' ').next().unwrap_or_default().to_string();
        }
        Ok(found)
    };
    let own = of("Table-etc2-pixelindices")?;
    let same = ["ETC1modifiermapping", "Table-etc2punch-pixelindices-a"].map(of);
    ensure!(
        same.into_iter().all(|other| other.is_ok_and(|other| other == own)),
        "the indices have several meanings"
    );
    // Where a pixel can be transparent, the two smaller ones are 0, as they are in the table of the modifiers.
    let zeros: Vec<String> =
        own.iter().map(|own| if own.ends_with('a') { "0".to_string() } else { own.clone() }).collect();
    ensure!(
        of("Table-etc2punch-pixelindices-b")? == zeros,
        "the indices without `opaque` have another order"
    );
    let place = |own: &String| ["-b", "-a", "+a", "+b"].iter().position(|name| name == own);
    let places = own.iter().map(place).collect::<Option<Vec<_>>>().context("what an index stands for")?;
    let about = "§22.1, Table-etc2-pixelindices, by the index of a pixel: the column of the modifiers.";
    out.define(about, &format!("def etc2Order : List Nat := {}", shown(&places)));
    Ok(())
}

/// The layout of a block of EAC.
fn alpha(text: &Text, out: &mut Module) -> Result<()> {
    let (section, table) = text.table("Table-etc2eac-dataformat")?;
    let own = fields(&[&table.rows[1]], &[&table.rows[2]])?;
    let about = format!("§{section}, Table-etc2eac-dataformat, part a.");
    out.define(&about, &format!("def eacFields : Fields := {}", shown(&own)));
    // `_a_~{alpha}~^2^`: the bits of the pixels' indices, the highest first, in three rows.
    let mut bits: Vec<(String, usize, usize)> = Vec::new();
    for pair in table.rows[4..].chunks(2) {
        for (place, own) in pair[0].iter().zip(&pair[1]) {
            let own = plain(own);
            let (letter, bit) =
                own.split_once("_α_").with_context(|| format!("{own} is no bit of an index"))?;
            bits.push((letter.to_string(), bit.parse()?, number(place)? as usize));
        }
    }
    let mut indices = Vec::new();
    for own in bits.chunks(3) {
        let [(letter, 2, high), (_, 1, _), (_, 0, low)] = own else { anyhow::bail!("the index {own:?}") };
        let is_one = own.iter().enumerate().all(|(i, (name, _, place))| name == letter && *place == high - i);
        ensure!(is_one, "the index of {letter} is not in one piece");
        indices.push(format!("({letter:?}, [({high}, {low})])"));
    }
    ensure!(indices.len() == 16, "{} indices", indices.len());
    let about = format!("§{section}, Table-etc2eac-dataformat, part b: the index of each pixel.");
    out.define(&about, &format!("def eacIndices : Fields := {}", shown(&indices)));
    Ok(())
}
