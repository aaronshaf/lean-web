//! The tables of ASTC for blocks in two dimensions, §23.

use anyhow::{Context as _, Result, ensure};

use crate::lean::{Module, Text, number, plain, range, shown};
use crate::table::{Cell, Table};

pub fn write(text: &Text, out: &mut Module) -> Result<()> {
    packing(text, out, "tritPieces", 'T', &["astc-trit-based-packing"])?;
    packing(text, out, "quintPieces", 'Q', &["astc-quint-based-packing", "astc-quint-based-packing-2"])?;
    let (section, table) = text.table("astc_footprint_2D")?;
    let mut rows = Vec::new();
    for row in &table.rows[2..] {
        rows.push(format!("({}, {})", number(&row[0])?, number(&row[1])?));
    }
    let about = format!("§{section}, astc_footprint_2D: the width and the height of a block.");
    out.define(&about, &format!("def footprints : List (Nat × Nat) := {}", shown(&rows)));
    weight_ranges(text, out)?;
    block_modes(text, out)?;
    endpoint_modes(text, out)?;
    let of = "Range × Unquantization";
    let id = "astc-color-unquantization-parameters";
    let about = "for a color: which bit of the value each bit of A and B is, the highest first, and C.";
    out.list(&format!("§23.13, {id}, {about}"), "colorUnquantization", of, &unquantization(text, id)?);
    let id = "astc-weight-unquantization-parameters";
    out.list(
        &format!("§23.16, {id}, the same for a weight."),
        "weightUnquantization",
        of,
        &unquantization(text, id)?,
    );
    let (section, table) = text.table("astc-weight-unquantization-values")?;
    let mut rows = Vec::new();
    for row in &table.rows[1..] {
        let own = plain(&row[0]);
        let (_, last) = range(&own)?;
        let values = row[1..last + 2].iter().map(number).collect::<Result<Vec<_>>>()?;
        rows.push(format!(
            "({}, {})",
            range_of(&own, [i64::from(last == 2), i64::from(last == 4), 0])?,
            shown(&values)
        ));
    }
    let about = format!("§{section}, astc-weight-unquantization-values, by the value.");
    out.list(&about, "weightsWithoutBits", "Range × List Nat", &rows);
    Ok(())
}

/// How many bits of the packed trits or quints stand behind the bits of each value, in an example with four bits for each. The highest bits come first in the tables.
fn packing(text: &Text, out: &mut Module, name: &str, letter: char, ids: &[&str]) -> Result<()> {
    let mut bits = Vec::new();
    let mut section = "";
    for id in ids {
        let table;
        (section, table) = text.table(id)?;
        for pair in table.rows.chunks(2) {
            for (place, own) in pair[0].iter().zip(&pair[1]).filter(|(place, _)| !place.text.is_empty()) {
                bits.push((number(place)?, plain(own)));
            }
        }
    }
    bits.reverse();
    ensure!(
        bits.iter().enumerate().all(|(i, (place, _))| *place == i as i64),
        "the bits of {name} are not counted"
    );
    let (mut pieces, mut next) = (Vec::<usize>::new(), 0);
    for own in bits.chunk_by(|(_, one), (_, two)| one == two) {
        if own[0].1 == format!("m_{}", pieces.len()) {
            ensure!(own.len() == 4, "a value with {} bits", own.len());
            pieces.push(0);
        } else {
            ensure!(
                own.len() == 1 && own[0].1 == format!("{letter}_{next}"),
                "{} comes behind {letter}_{next}",
                own[0].1
            );
            next += 1;
            *pieces.last_mut().context("a value stands first")? += 1;
        }
    }
    let about =
        format!("§{section}, {}: how many bits of {letter} stand behind the bits of each value.", ids[0]);
    out.define(&about, &format!("def {name} : List Nat := {}", shown(&pieces)));
    Ok(())
}

/// `0..11` with its trits, quints and bits, which have to give as many numbers.
fn range_of(numbers: &str, [trits, quints, bits]: [i64; 3]) -> Result<String> {
    let (first, last) = range(numbers)?;
    let count = (3usize.pow(trits as u32) * 5usize.pow(quints as u32)) << bits;
    ensure!(first == 0 && last + 1 == count, "the range {numbers} has {count} numbers");
    Ok(format!("{{ trits := {trits}, quints := {quints}, bits := {bits} }}"))
}

fn weight_ranges(text: &Text, out: &mut Module) -> Result<()> {
    let (section, table) = text.table("astc-weight-range-encodings")?;
    let mut ranges = [Vec::new(), Vec::new()];
    for (i, row) in table.rows[2..].iter().enumerate() {
        ensure!(plain(&row[0]) == format!("{i:03b}"), "the ranges are not counted");
        for (own, cells) in ranges.iter_mut().zip([&row[1..5], &row[5..9]]) {
            let numbers = plain(&cells[0]);
            own.push(if numbers == "Invalid" {
                "none".to_string()
            } else {
                format!(
                    "some {}",
                    range_of(&numbers, [number(&cells[1])?, number(&cells[2])?, number(&cells[3])?])?
                )
            });
        }
    }
    let about = format!("§{section}, astc-weight-range-encodings, by the bit P and by ρ.");
    out.list(&about, "weightRanges", "List (Option Range)", &ranges.map(|own| shown(&own)));
    Ok(())
}

/// `W+4`, `12`, `-`: the size of the weight grid, with whether the bits of the layout are added to it.
fn extent(cell: &Cell, letter: &str) -> Result<String> {
    let own = plain(cell);
    Ok(match own.strip_prefix(letter) {
        Some(rest) => format!("some ({}, true)", rest.trim_start_matches('+').parse::<usize>()?),
        None if own == "-" => "none".to_string(),
        None => format!("some ({}, false)", own.parse::<usize>()?),
    })
}

fn block_modes(text: &Text, out: &mut Module) -> Result<()> {
    let (section, table) = text.table("astc-2d-block-mode-layout")?;
    let mut rows = Vec::new();
    for row in &table.rows[1..] {
        let mut bits = Vec::new();
        for (count, cell) in Table::once(&row[..11]) {
            let own = plain(cell);
            for bit in (0..count).rev() {
                bits.push(match own.as_str() {
                    "0" | "1" => format!(".is {}", own == "1"),
                    "x" => ".any".to_string(),
                    "D_P" => ".dual".to_string(),
                    "P" => ".precision".to_string(),
                    "W" => format!(".width {bit}"),
                    "H" => format!(".height {bit}"),
                    _ => format!(
                        ".range {}",
                        own.strip_prefix("ρ_").with_context(|| format!("no bit is {own}"))?
                    ),
                });
            }
        }
        let (width, height, note) = (extent(&row[11], "W")?, extent(&row[13], "H")?, plain(&row[15]));
        let has_grid = width != "none" && height != "none";
        let is_right = match &*note {
            "" => has_grid && bits.contains(&".dual".to_string()),
            // They are 0 where the layout has no bits for them.
            "D_P=0, P=0" => has_grid && !bits.contains(&".dual".to_string()),
            "Void-extent" | "Reserved*" | "Reserved" => !has_grid,
            _ => false,
        };
        ensure!(is_right, "a block mode has the note {note}");
        let is_void = note == "Void-extent";
        rows.push(format!(
            "{{ bits := {}, width := {width}, height := {height}, isVoidExtent := {is_void} }}",
            shown(&bits)
        ));
    }
    let about = format!("§{section}, astc-2d-block-mode-layout: the bits 10 to 0, and the size of the grid.");
    out.list(&about, "blockModes", "BlockMode", &rows);
    Ok(())
}

/// The color endpoint modes, which two tables have.
fn endpoint_modes(text: &Text, out: &mut Module) -> Result<()> {
    let classes = text.table("astc-color-endpoint-modes")?.1;
    let (section, table) = text.table("astc-color-endpoint-values-by-mode")?;
    let mut rows = Vec::new();
    for (i, (own, class)) in table.rows[1..].iter().zip(&classes.rows[1..]).enumerate() {
        let [own, class] = [own, class].map(|row| row.iter().map(plain).collect::<Vec<_>>());
        let count = 2 * (i / 4) + 2;
        ensure!(own[0] == i.to_string() && class[0] == own[0], "the endpoint modes are not counted");
        ensure!(
            class[2] == (i / 4).to_string() && own[3] == count.to_string(),
            "endpoint mode {i} is of class {}",
            class[2]
        );
        ensure!(class[1].starts_with(&own[1]), "endpoint mode {i} has two ranges");
        rows.push(format!("({}, {count})", own[1] == "HDR"));
    }
    ensure!(rows.len() == 16, "{} endpoint modes", rows.len());
    let about = format!(
        "§{section}, astc-color-endpoint-values-by-mode, by the number of the mode: whether it is one of HDR, and how many values it has."
    );
    out.list(&about, "endpointModes", "Bool × Nat", &rows);
    Ok(())
}

/// The letters of `cb000cbcb`, each as the bit of the value that it stands for by the layout `cba`.
fn letters(layout: &str, text: &str) -> Result<String> {
    let of = |c: char| match c {
        '0' => Ok("none".to_string()),
        c => {
            let place = layout.chars().rev().position(|own| own == c);
            Ok(format!("some {}", place.with_context(|| format!("no bit is called {c}"))?))
        }
    };
    Ok(shown(&text.chars().map(of).collect::<Result<Vec<_>>>()?))
}

fn unquantization(text: &Text, id: &str) -> Result<Vec<String>> {
    let mut rows = Vec::new();
    for row in &text.table(id)?.1.rows[1..] {
        let own: Vec<String> = row.iter().map(plain).collect();
        let range = range_of(&own[0], [number(&row[1])?, number(&row[2])?, number(&row[3])?])?;
        let digit = if own[1] == "1" { "Trit value" } else { "Quint value" };
        ensure!(own[8] == digit, "D of the range {} is {}", own[0], own[8]);
        let (a, b, c) = (letters(&own[4], &own[5])?, letters(&own[4], &own[6])?, &own[7]);
        rows.push(format!("({range}, {{ a := {a}, b := {b}, c := {c} }})"));
    }
    Ok(rows)
}
