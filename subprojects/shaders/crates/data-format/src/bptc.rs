//! The tables of BPTC, §20. The text says most of them twice, and both have to say the same.

use std::collections::BTreeMap;

use anyhow::{Context as _, Result, bail, ensure};

use crate::adoc::words;
use crate::lean::{Module, Text, number, numbered, plain, range, shown};
use crate::table::{Cell, Table};

pub fn write(text: &Text, out: &mut Module) -> Result<()> {
    modes_of_bc7(text, out)?;
    fields_of_bc7(text, out)?;
    sources_of_bc7(text, out)?;
    partitions(text, out)?;
    weights(text, out)?;
    modes_of_bc6h(text, out)
}

/// The modes of BC7. How many bits each kind of field has in a block has to be what the parameters say.
fn modes_of_bc7(text: &Text, out: &mut Module) -> Result<()> {
    let (section, table) = text.table("table-bptcmodes")?;
    let head: Vec<String> = table.rows[0].iter().map(plain).collect();
    let names = "Mode NS PB RB ISB CB AB EPB SPB IB IB_2 . M CB AB EPB SPB IB IB_2";
    let names: Vec<&str> = names.split(' ').map(|own| if own == "." { "" } else { own }).collect();
    ensure!(head == names, "the columns of the modes of BC7 are {head:?}");
    let mut rows = Vec::new();
    for (i, own) in numbered(table)?.iter().enumerate() {
        let [_, ns, pb, rb, isb, cb, ab, epb, spb, ib, second] = own[..11] else { bail!("too few columns") };
        // “CB = 3 × 2 × NS × CB”, “AB = 2 × NS × AB”, “{IB, IB2} = 16 × {IB, IB2} − NS”.
        let index = |bits: i64| if bits == 0 { 0 } else { 16 * bits - ns };
        let whole =
            [i as i64 + 1, 6 * ns * cb, 2 * ns * ab, 2 * ns * epb, ns * spb, index(ib), index(second)];
        ensure!(
            own[12..] == whole,
            "mode {i} of BC7 has {:?} bits, and by its parameters {whole:?}",
            &own[12..]
        );
        let all = pb + rb + isb + whole.iter().sum::<i64>();
        ensure!(all == 128, "a block of mode {i} has {all} bits");
        rows.push(format!(
            "{{ subsets := {ns}, partition := {pb}, rotation := {rb}, selection := {isb}, color := {cb}, alpha := {ab}, \
             ownParity := {epb}, sharedParity := {spb}, index := {ib}, second := {second} }}"
        ));
    }
    let about = format!("§{section}, table-bptcmodes, by the number of the mode.");
    out.list(&about, "bc7Modes", "Bc7Mode", &rows);
    Ok(())
}

/// Where each field stands in a block.
fn fields_of_bc7(text: &Text, out: &mut Module) -> Result<()> {
    let (section, table) = text.table("table-bptcmodebits")?;
    let mut layout: BTreeMap<usize, BTreeMap<usize, String>> = BTreeMap::new();
    for row in &table.rows {
        let mode: usize =
            plain(&row[0]).trim_start_matches("Mode").trim().parse().context("the number of a mode")?;
        for (_, cell) in Table::once(&row[1..]).into_iter().filter(|(_, cell)| !cell.text.is_empty()) {
            let text = plain(cell);
            let (places, name) = text.split_once(':').with_context(|| format!("no places in {text}"))?;
            let (first, last) = range(places)?;
            let name = name.trim().split(" =").next().unwrap_or_default().replace('_', " ");
            // `R 0 0..3`: the bits 0 to 3 of R 0.
            let (name, bits) = name.rsplit_once(' ').with_context(|| format!("no bits in {name}"))?;
            ensure!(range(bits)? == (0, last - first), "in {text}, the places are others than the bits");
            let own = format!("({:?}, {first}, {last})", name.replace(' ', ""));
            layout.entry(mode).or_default().insert(first, own);
        }
    }
    let rows: Vec<String> = layout.values().map(|own| shown(&own.values().collect::<Vec<_>>())).collect();
    let about = format!(
        "§{section}, table-bptcmodebits, by the number of the mode: each field with its first and its last bit."
    );
    out.list(&about, "bc7Fields", "List (String × Nat × Nat)", &rows);
    Ok(())
}

/// Where the bits of the endpoints come from.
fn sources_of_bc7(text: &Text, out: &mut Module) -> Result<()> {
    let (mut mode, mut names, mut rows) = (0, Vec::new(), Vec::new());
    for id in ["table-bptcsourcebits", "table-bptcsourcebits2"] {
        // The four channels of an endpoint stand in rows of their own, one below the other.
        let mut channel = 0;
        for row in &text.table(id)?.1.rows {
            let cells = Table::once(row);
            if let [(32, own)] = &cells[..] {
                let own = plain(own);
                if own == "255" {
                    continue;
                }
                mode = own
                    .trim_start_matches("Mode")
                    .trim()
                    .parse()
                    .with_context(|| format!("the mode {own}"))?;
            } else if row[0].text.contains("_E_") {
                names = cells
                    .iter()
                    .map(|(_, own)| plain(own).replace("7..0", "").replace(['E', '_'], ""))
                    .collect();
                channel = 0;
            } else {
                let _ = &mut channel;
                let mut at = 0;
                for (name, own) in names.iter().zip(row.chunks(8)) {
                    at += own.len();
                    let bits: Vec<String> = Table::once(own).iter().map(|(_, own)| plain(own)).collect();
                    // Where nothing is stored, the alpha is 255.
                    if bits == ["255"] {
                        continue;
                    }
                    ensure!(bits.len() == 8, "{name} of mode {mode} has the bits {bits:?}");
                    let places: Vec<usize> = bits.iter().map(|own| own.parse()).collect::<Result<_, _>>()?;
                    rows.push(format!("({mode}, {name:?}, {})", shown(&places)));
                }
                ensure!(at == 32, "a row of mode {mode} has {at} places");
            }
        }
    }
    let about = "§20.1, table-bptcsourcebits and table-bptcsourcebits2: in a mode, where the bits 7 to 0 of a channel of an endpoint come from.";
    out.list(about, "bc7Sources", "Nat × String × List Nat", &rows);
    Ok(())
}

/// The texels that are bold, by the number of subsets, the partition and the subset, each with its row and its column in the table, from 1 on.
type Anchors = BTreeMap<(usize, usize, i64), Vec<(i64, (usize, usize))>>;

/// The partitions with 2 and 3 subsets, and the anchors, which are bold there and stand in tables of their own as well.
fn partitions(text: &Text, out: &mut Module) -> Result<()> {
    let mut bold = Anchors::new();
    for (id, name, count) in [("bptcP2subset", "partitions2", 2), ("bptcP3subset", "partitions3", 3)] {
        let (section, table) = text.table(id)?;
        let mut found = Vec::new();
        for (first, group) in table.rows.chunks(5).enumerate() {
            for own in 0..8 {
                let cells: Vec<&Cell> =
                    group[1..].iter().flat_map(|row| &row[own * 5..own * 5 + 4]).collect();
                ensure!(
                    number(&group[0][own * 5])? == found.len() as i64,
                    "the partitions of {id} are not counted"
                );
                let subsets = cells.iter().map(|cell| number(cell)).collect::<Result<Vec<_>>>()?;
                for (at, subset) in subsets.iter().enumerate().filter(|(at, _)| cells[*at].text.contains('*'))
                {
                    let place = (first * 5 + at / 4 + 2, own * 5 + at % 4 + 1);
                    bold.entry((count, found.len(), *subset)).or_default().push((at as i64, place));
                }
                found.push(shown(&subsets));
            }
        }
        ensure!(found.len() == 64, "{id} has {} partitions", found.len());
        let about = format!(
            "§{section}, {id}, by the number of the partition: the subset of each texel, along the rows."
        );
        out.list(&about, name, "List Nat", &found);
    }
    let mut of_the_first = bold.iter().filter(|((_, _, subset), _)| *subset == 0);
    let is_first = |own: &[(i64, (usize, usize))]| matches!(own, [(0, _)]);
    ensure!(
        of_the_first.all(|(_, own)| is_first(own)),
        "an anchor of the first subset is not the first texel"
    );
    let mut wrong = Vec::new();
    let anchors = [
        ("bptcA2index", "anchors2", (2, 1)),
        ("bptcA32index", "anchors3Second", (3, 1)),
        ("bptcA33index", "anchors3Third", (3, 2)),
    ];
    for (id, name, of) in anchors {
        let (section, table) = text.table(id)?;
        let mut all = Vec::new();
        for pair in table.rows.chunks(2) {
            for (i, own) in pair[0].iter().zip(&pair[1]) {
                ensure!(number(i)? == all.len() as i64, "the anchors of {id} are not counted");
                all.push(number(own)?);
            }
        }
        for (i, own) in all.iter().enumerate() {
            let there = bold.get(&(of.0, i, of.1)).map_or(&[][..], Vec::as_slice);
            if !matches!(there, [(at, _)] if at == own) {
                wrong.push(format!("{id} has texel {own} for partition {i}, and bold there, with row and column, are {there:?}"));
            }
        }
        let about = format!(
            "§{section}, {id}, by the number of the partition: the texel whose index has one bit less."
        );
        out.define(&about, &format!("def {name} : List Nat := {}", shown(&all)));
    }
    ensure!(wrong.is_empty(), "the anchors are said in two ways: {}", wrong.join("; "));
    Ok(())
}

fn weights(text: &Text, out: &mut Module) -> Result<()> {
    let (section, table) = text.table("BPTCInterpolation")?;
    let mut rows = Vec::new();
    for pair in table.rows.chunks(2) {
        let [counts, own] = [&pair[0], &pair[1]].map(|row| {
            let own = Table::once(&row[3..]);
            own.iter().map(|(_, cell)| number(cell)).collect::<Result<Vec<_>>>()
        });
        let (bits, counts, own) = (number(&pair[0][0])?, counts?, own?);
        let is_counted = counts.iter().enumerate().all(|(i, own)| *own == i as i64);
        ensure!(is_counted && own.len() == 1 << bits, "the weights for {bits} bits are {own:?}");
        rows.push(format!("({bits}, {})", shown(&own)));
    }
    let about = format!("§{section}, BPTCInterpolation, by the number of bits of an index.");
    out.list(&about, "weights", "Nat × List Nat", &rows);
    Ok(())
}

/// `_G_~2~^4^`, `_R_~0~^9..0^`: the variable `G2`, and its last and its first bit of these.
fn element(text: &str) -> Result<(String, usize, usize)> {
    let own = words(text).replace('_', " ");
    let (name, bits) = own.rsplit_once(' ').with_context(|| format!("`{own}` has no bits"))?;
    let (last, first) = range(bits)?;
    Ok((name.replace(' ', ""), last, first))
}

/// What `table-bptcblockmodes` says of a mode.
struct Parameters {
    is_transformed: bool,
    partition: usize,
    endpoint: usize,
    deltas: Vec<usize>,
    mode_bits: usize,
}

fn parameters_of_bc6h(text: &Text) -> Result<BTreeMap<usize, Parameters>> {
    let mut found = BTreeMap::new();
    for row in text
        .table("table-bptcblockmodes")?
        .1
        .rows
        .iter()
        .filter(|row| plain(&row[0]).parse::<usize>().is_ok())
    {
        let mode: usize = plain(&row[0]).parse()?;
        // `{5, 4, 4}`, or `-`.
        let of = |cell: &Cell| -> Result<Vec<usize>> {
            let own = plain(cell);
            match own.strip_prefix('{').and_then(|own| own.strip_suffix('}')) {
                Some(own) => own.split(',').map(|own| Ok(own.trim().parse()?)).collect(),
                None => Ok(vec![0; 3]),
            }
        };
        let (is_transformed, partition) = (!plain(&row[1]).is_empty(), number(&row[2])? as usize);
        let (ends, deltas) = (of(&row[3])?, of(&row[4])?);
        ensure!(ends.iter().all(|own| *own == ends[0]), "the channels of mode {mode} have different bits");
        ensure!(
            is_transformed == (deltas != [0, 0, 0]),
            "whether mode {mode} is transformed is said in two ways"
        );
        let subsets = if partition == 0 { 1 } else { 2 };
        // The bits of the first endpoint and of the others as differences to it, or those of all endpoints.
        let expected = if is_transformed {
            [3 * ends[0], (2 * subsets - 1) * deltas.iter().sum::<usize>()]
        } else {
            [6 * subsets * ends[0], 0]
        };
        let totals = row[6..9].iter().map(|cell| Ok(number(cell)? as usize)).collect::<Result<Vec<_>>>()?;
        ensure!(
            totals[1..] == expected,
            "mode {mode} has {totals:?} bits, and by its parameters {expected:?}"
        );
        let own = Parameters { is_transformed, partition, endpoint: ends[0], deltas, mode_bits: totals[0] };
        found.insert(mode, own);
    }
    Ok(found)
}

/// The modes of BC6H, each with the elements of a block. Two more tables have these bit by bit, and have to say the same.
fn modes_of_bc6h(text: &Text, out: &mut Module) -> Result<()> {
    let mut parameters = parameters_of_bc6h(text)?;
    let (section, table) = text.table("table-bptcblockformat")?;
    let (mut rows, mut places) = (Vec::new(), BTreeMap::new());
    for row in &table.rows[1..] {
        let mode: usize = plain(&row[0]).parse()?;
        let own = parameters.remove(&mode).with_context(|| format!("mode {mode} has no parameters"))?;
        let elements = row[1].text.split(',').map(element).collect::<Result<Vec<_>>>()?;
        let mut bits = Vec::new();
        for (name, last, first) in &elements {
            // Where the first bit is above the last one, they are reversed.
            let all: Vec<usize> =
                if last >= first { (*first..=*last).collect() } else { (*last..=*first).rev().collect() };
            bits.extend(all.iter().map(|bit| format!("{name} {bit}")));
        }
        ensure!(elements[0].0 == "M" && elements[0].1 + 1 == own.mode_bits, "the number of mode {mode}");
        ensure!(
            bits.len() == if own.partition == 0 { 65 } else { 82 },
            "mode {mode} describes {} bits",
            bits.len()
        );
        places.insert(mode, bits);
        let elements: Vec<String> =
            elements[1..].iter().map(|(name, last, first)| format!("({name:?}, {last}, {first})")).collect();
        let Parameters { is_transformed, partition, endpoint, deltas, mode_bits } = own;
        rows.push(format!(
            "{{ number := {mode}, modeBits := {mode_bits}, isTransformed := {is_transformed}, partition := {partition}, \
             endpoint := {endpoint}, deltas := {}, elements := {} }}",
            shown(&deltas),
            shown(&elements)
        ));
    }
    ensure!(parameters.is_empty(), "modes without a description");
    let about = format!(
        "§{section}, table-bptcblockmodes and table-bptcblockformat. An element is a variable with the last and the first of its bits, which come from the first one on."
    );
    out.list(&about, "bc6hModes", "Bc6hMode", &rows);
    for id in ["table-bptcbc6hbits", "table-bptcbc6hbits2"] {
        let table = text.table(id)?.1;
        let modes =
            table.rows[1][1..].iter().map(|own| Ok(plain(own).parse()?)).collect::<Result<Vec<usize>>>()?;
        for row in &table.rows[2..] {
            let bit: usize = plain(&row[0]).parse()?;
            for (mode, cell) in modes.iter().zip(&row[1..]) {
                let own = plain(cell);
                let Some(expected) = places[mode].get(bit) else {
                    ensure!(own.starts_with("IB_"), "bit {bit} of mode {mode} is {own}, where no element is");
                    continue;
                };
                // `M 0: 1` has the value of the bit besides.
                let (name, value) =
                    own.split_once(": ").map_or((&*own, None), |(name, own)| (name, Some(own)));
                let is_same = name.replace('_', " ").replacen(
                    ' ',
                    if name.matches('_').count() == 2 { "" } else { " " },
                    1,
                );
                ensure!(
                    is_same == *expected,
                    "bit {bit} of mode {mode} is {is_same} in {id}, and {expected} in the description"
                );
                let is_right = value.is_none_or(|value| value == (mode >> bit & 1).to_string());
                ensure!(is_right, "bit {bit} of the number of mode {mode} is {value:?}");
            }
        }
    }
    Ok(())
}
