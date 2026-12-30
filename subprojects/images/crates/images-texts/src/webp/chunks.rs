//! The chunks: what is drawn below a ruler of 32 bits, held to the list of the fields below it (RFC 9649 §2).

use anyhow::{Context as _, Result, bail, ensure};
use rfc_text::reading::Reading;

use crate::lean::{Module, camel, comment};

/// A field of a drawing, with its bits, or none for the data behind the others.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Cell {
    words: String,
    bits: Option<u64>,
}

/// What a line has between its sides.
struct Parts {
    /// Each with its bits, two signs wide each.
    all: Vec<(String, usize)>,
    /// Whether the first one goes on from the line before.
    begins: bool,
    /// Whether the last one goes on in the next line.
    ends: bool,
}

fn parts(line: &str) -> Result<Parts> {
    let (begins, ends) = (line.starts_with("..."), line.ends_with("..."));
    ensure!((begins || line.starts_with('|')) && (ends || line.ends_with('|')), "`{line}` has no sides");
    // The dots stand in the place of the side, and before or behind it.
    let inside = if begins { format!("  {}", &line[3..]) } else { line[1..].to_string() };
    let inside = if ends { format!("{:<63}|", &inside[..inside.len() - 3]) } else { inside };
    let mut all = Vec::new();
    for part in inside.split('|').take(inside.matches('|').count()) {
        ensure!(part.len() % 2 == 1, "`{}` in `{line}` has no whole bits", part.trim());
        all.push((part.trim().to_string(), part.len().div_ceil(2)));
    }
    Ok(Parts { all, begins, ends })
}

/// The two lines above a drawing: the bits of a word.
const TENS: &str = "0                   1                   2                   3";
const ONES: &str = "0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1";
const WORD: usize = 32;

/// The fields of a drawing. One that is cut at the end of a line, `...`, goes on in the next.
fn cells(lines: &[String]) -> Result<Vec<Cell>> {
    let lines: Vec<&str> = lines.iter().map(|line| line.trim()).collect();
    let [TENS, ONES, box_ @ ..] = &lines[..] else { bail!("no ruler above a box") };
    let mut rows: Vec<Vec<&str>> = Vec::new();
    let mut sides = Vec::new();
    for line in box_ {
        if line.starts_with("+-") {
            sides.push(line.len() / 2);
            ensure!(*line == format!("+{}", "-+".repeat(line.len() / 2)), "`{line}` is no side of a box");
            rows.push(Vec::new());
        } else {
            rows.last_mut().context("a line before the box")?.push(line);
        }
    }
    ensure!(rows.pop().is_some_and(|row| row.is_empty()), "the box has no lower side");
    let mut found: Vec<Cell> = Vec::new();
    let mut cut: Option<Cell> = None;
    // How many bits each row has.
    let mut widths = Vec::new();
    for row in rows {
        ensure!(!row.is_empty(), "a side of the box has nothing below it");
        if row[0].starts_with(':') || row.len() > 1 {
            // A field of several words, or data of any length.
            let side = if row[0].starts_with(':') { ':' } else { '|' };
            let inside = |line: &str| -> Result<String> {
                let own = line.strip_prefix(side).and_then(|own| own.strip_suffix(side));
                Ok(own
                    .filter(|own| own.len() == 2 * WORD - 1)
                    .with_context(|| format!("`{line}` is no whole line"))?
                    .trim()
                    .to_string())
            };
            let words = row.iter().map(|line| inside(line)).collect::<Result<Vec<_>>>()?.concat();
            // The words stand in the middle.
            let middle = row.get((row.len() - 1) / 2).context("a row has lines")?;
            ensure!(inside(middle)? == words && !words.is_empty(), "`{words}` stands in another line");
            found.push(Cell { words, bits: (side == '|').then_some((WORD * row.len()) as u64) });
            ensure!(
                cut.is_none() && (side == '|' || row.len() == 1),
                "`{}` begins inside of another field",
                row[0]
            );
            widths.push(WORD);
            continue;
        }
        let Parts { all, begins, ends } = parts(row[0])?;
        widths.push(all.iter().map(|(_, bits)| bits).sum());
        for (i, (words, bits)) in all.iter().enumerate() {
            let (begins, is_last) = (begins && i == 0, ends && i + 1 == all.len());
            // `Alpha Bitstream...` goes on to the end of the chunk.
            let (own, is_open) = words.strip_suffix("...").map_or((words.as_str(), false), |own| (own, true));
            let bits = *bits as u64;
            let mut cell = Cell { words: own.to_string(), bits: (!is_open).then_some(bits) };
            if begins {
                let before = cut.take().context("a field goes on that nobody has begun")?;
                ensure!(before.words.is_empty() || cell.words.is_empty(), "a field has two names");
                cell = Cell { words: before.words + &cell.words, bits: before.bits.map(|own| own + bits) };
            }
            if is_last {
                cut = Some(cell);
            } else {
                found.push(cell);
            }
        }
    }
    ensure!(cut.is_none(), "a field has no end");
    // A side is as long as the longer one of the rows beside it.
    for (i, side) in sides.iter().enumerate() {
        let beside = [i.checked_sub(1).map(|i| widths[i]), widths.get(i).copied()];
        ensure!(
            beside.iter().flatten().max() == Some(side),
            "side {i} of the box has {side} bits, and the rows beside it {beside:?}"
        );
    }
    Ok(found)
}

/// The fields of a chunk behind its header: as the drawing calls them, and the sentence with their bits.
type Fields = &'static [(&'static str, &'static str)];

/// Every chunk that is drawn, with the sections, and the fields for those that have more than data.
const CHUNKS: [(&str, &str, Fields); 9] = [
    ("§2.5", "VP8 ", &[]),
    ("§2.6", "VP8L", &[]),
    (
        "§2.7",
        "VP8X",
        &[
            ("Rsv", "Reserved (Rsv): {n} bits MUST be 0."),
            ("I", "ICC profile (I): {n} bit Set if the file contains an 'ICCP' Chunk."),
            (
                "L",
                "Alpha (L): {n} bit Set if any of the frames of the image contain transparency information (\"alpha\").",
            ),
            ("E", "Exif metadata (E): {n} bit Set if the file contains Exif metadata."),
            ("X", "XMP metadata (X): {n} bit Set if the file contains XMP metadata."),
            ("A", "Animation (A): {n} bit Set if this is an animated image."),
            ("R", "Reserved (R): {n} bit MUST be 0."),
            ("Reserved", "Reserved: {n} bits MUST be 0."),
            (
                "Canvas Width Minus One",
                "Canvas Width Minus One: {n} bits _1-based_ width of the canvas in pixels.",
            ),
            (
                "Canvas Height Minus One",
                "Canvas Height Minus One: {n} bits _1-based_ height of the canvas in pixels.",
            ),
        ],
    ),
    (
        "§2.7.1.1",
        "ANIM",
        &[
            (
                "Background Color",
                "Background Color: {n} bits (_uint32_) The default background color of the canvas in [Blue, Green, Red, Alpha] byte order.",
            ),
            ("Loop Count", "Loop Count: {n} bits (_uint16_) The number of times to loop the animation."),
        ],
    ),
    (
        "§2.7.1.1",
        "ANMF",
        &[
            (
                "Frame X",
                "Frame X: {n} bits (_uint24_) The X coordinate of the upper left corner of the frame is Frame X * 2.",
            ),
            (
                "Frame Y",
                "Frame Y: {n} bits (_uint24_) The Y coordinate of the upper left corner of the frame is Frame Y * 2.",
            ),
            (
                "Frame Width Minus One",
                "Frame Width Minus One: {n} bits (_uint24_) The _1-based_ width of the frame.",
            ),
            (
                "Frame Height Minus One",
                "Frame Height Minus One: {n} bits (_uint24_) The _1-based_ height of the frame.",
            ),
            (
                "Frame Duration",
                "Frame Duration: {n} bits (_uint24_) The time to wait before displaying the next frame, in 1-millisecond units.",
            ),
            ("Reserved", "Reserved: {n} bits MUST be 0."),
            (
                "B",
                "Blending method (B): {n} bit Indicates how transparent pixels of _the current frame_ are to be blended with corresponding pixels of the previous canvas:",
            ),
            (
                "D",
                "Disposal method (D): {n} bit Indicates how _the current frame_ is to be treated after it has been displayed (before rendering the next frame) on the canvas:",
            ),
            ("Frame Data", "Frame Data: _Chunk Size_ bytes - 16"),
        ],
    ),
    (
        "§2.7.1.2",
        "ALPH",
        &[
            ("Rsv", "Reserved (Rsv): {n} bits MUST be 0."),
            (
                "P",
                "Preprocessing (P): {n} bits These informative bits are used to signal the preprocessing that has been performed during compression.",
            ),
            ("F", "Filtering method (F): {n} bits The filtering methods used are described as follows:"),
            ("C", "Compression method (C): {n} bits The compression method used:"),
            ("Alpha Bitstream", "Alpha bitstream: _Chunk Size_ bytes - 1 Encoded alpha bitstream."),
        ],
    ),
    ("§2.7.1.4", "ICCP", &[]),
    ("§2.7.1.5", "EXIF", &[]),
    ("§2.7.1.5", "XMP ", &[]),
];

/// What the chunks without fields have, as the drawings call it.
const DATA: [(&str, &str); 5] = [
    ("VP8 ", "VP8 data"),
    ("VP8L", "VP8L data"),
    ("ICCP", "Color Profile"),
    ("EXIF", "Exif Metadata"),
    ("XMP ", "XMP Metadata"),
];

/// A field as Lean has it.
struct Member {
    name: String,
    about: String,
    bits: Option<u64>,
}

/// The structure of a chunk's data. What a byte has several of stands there from its highest bit on ("Bit numbering in chunk diagrams starts at 0 for
/// the most significant bit"), and a number of several bytes has the least significant one first.
fn structure(name: &str, section: &str, members: &[Member]) -> Result<String> {
    let mut out = format!("/-- The data of a `{name}` chunk ({section}). -/\nstructure {name} where\n");
    let is_flag = |own: &Member| own.bits == Some(1);
    for own in members {
        let of = if is_flag(own) {
            "Bool"
        } else if own.bits.is_none() {
            "ByteArray"
        } else {
            "Nat"
        };
        out += &format!("{}\n  {} : {of}\n", comment(&own.about, 2), own.name);
    }
    let (mut layouts, mut names, mut values, mut left) = (Vec::new(), Vec::new(), Vec::new(), members);
    while !left.is_empty() {
        let mut bits = 0;
        let count = left.iter().take_while(|own| {
            let goes_on = bits == 0 || bits % 8 != 0;
            bits += if goes_on { own.bits.unwrap_or(0) } else { 0 };
            goes_on
        });
        let (group, rest) = left.split_at(count.count());
        let value = |own: &Member| format!("x.{}", own.name);
        if let [one] = group {
            layouts.push(one.bits.map_or(".rest".to_string(), |bits| format!(".little {}", bits / 8)));
            ensure!(one.bits.is_none_or(|bits| bits % 8 == 0), "`{}` ends inside of a byte", one.name);
            names.push(one.name.clone());
            values.push(value(one));
        } else {
            ensure!(bits % 8 == 0, "fields of {name} end inside of a byte");
            let own: Vec<String> = group
                .iter()
                .map(|own| {
                    own.bits.map_or(String::new(), |bits| {
                        if bits == 1 { ".flag".into() } else { format!("(.number {bits})") }
                    })
                })
                .collect();
            let (last, before) = own.split_last().context("there is one")?;
            let last = last.trim_matches(['(', ')']);
            layouts.push(format!(
                ".bigBits ({}{last})",
                before.iter().map(|own| format!(".pair {own} <| ")).collect::<String>()
            ));
            names.push(format!(
                "({})",
                group.iter().map(|own| own.name.as_str()).collect::<Vec<_>>().join(", ")
            ));
            values.push(format!("({})", group.iter().map(value).collect::<Vec<_>>().join(", ")));
        }
        left = rest;
    }
    let (last, before) = layouts.split_last().context("a chunk without a field")?;
    let layout = before.iter().map(|own| format!(".pair ({own}) <|\n    ")).collect::<String>() + last;
    let all: Vec<&str> = members.iter().map(|own| own.name.as_str()).collect();
    let extent = if members.iter().any(|own| own.bits.is_none()) { ".rest" } else { ".own" };
    let bytes: u64 = members.iter().filter_map(|own| own.bits).sum::<u64>() / 8;
    out += &format!(
        "deriving Repr, DecidableEq\n\n/-- Its bytes: {bytes}{}. -/\ndef {name}.layout : Layout {extent} {name} :=\n  .map (\n    {layout})\n    (fun ({}) => ⟨{}⟩)\n    fun x => ({})",
        if extent == ".rest" { ", and what follows" } else { "" },
        names.join(", "),
        all.join(", "),
        values.join(", ")
    );
    Ok(out)
}

pub fn module(rfc: &mut Reading) -> Result<Module> {
    let about = "The chunks of a WebP file by their drawings (RFC 9649 §2).";
    let mut out = Module::new("Webp.Chunks", "RFC 9649", about, &["Raster.Layout"]);
    let next = |rfc: &mut Reading, section: &str| -> Result<Vec<Cell>> {
        // Titles of figures and items of lists stand between the drawings. They have marks.
        let own = rfc.example(section, "0                   1")?;
        cells(&own.lines).with_context(|| format!("the drawing in {section}: {}", own.text()))
    };
    let cell = |words: &str, bits: Option<u64>| Cell { words: words.to_string(), bits };
    let chunk = [cell("Chunk FourCC", Some(32)), cell("Chunk Size", Some(32)), cell("Chunk Payload", None)];
    ensure!(next(rfc, "§2.3")? == chunk, "a chunk has other fields");
    let header = next(rfc, "§2.4")?;
    let letters: Vec<String> = header
        .iter()
        .filter(|own| own.bits == Some(8))
        .map(|own| own.words.trim_matches('\'').to_string())
        .collect();
    ensure!(
        header.len() == 9 && header[4] == cell("File Size", Some(32)) && letters.concat() == "RIFFWEBP",
        "the file header has other fields: {header:?}"
    );
    let mut names = Vec::new();
    let mut structures = Vec::new();
    for (section, four, fields) in CHUNKS {
        let mut own = next(rfc, section)?;
        // A file with a simple layout is drawn whole, and then its only chunk. That of the extended layout is drawn up to its first chunk.
        let header = cell("WebP file header (12 bytes)", Some(96));
        if matches!(section, "§2.5" | "§2.6") {
            ensure!(
                own == [header, cell(&format!("'{four}' Chunk"), None)],
                "{section} draws no file: {own:?}"
            );
            own = next(rfc, section)?;
        } else if section == "§2.7" {
            ensure!(own.remove(0) == header, "{section} draws no header");
        }
        ensure!(
            own[0] == cell(&format!("ChunkHeader('{four}')"), Some(64)),
            "{section} draws no {four}: {own:?}"
        );
        let name = four.trim();
        names.push((name.to_string(), four, section));
        if fields.is_empty() {
            let words = DATA.iter().find(|(own, _)| *own == four).context("data without a name")?.1;
            ensure!(own[1..] == [cell(words, None)], "{four} has more than data: {own:?}");
            continue;
        }
        ensure!(own.len() == fields.len() + 1, "{four} has {} fields: {own:?}", own.len() - 1);
        let mut members: Vec<Member> = Vec::new();
        for (drawn, (words, sentence)) in own[1..].iter().zip(fields) {
            ensure!(drawn.words == *words, "`{}` is drawn where `{words}` is", drawn.words);
            let said = rfc.says(section, sentence)?;
            let bits = said.first().map(|bits| bits.parse::<u64>()).transpose()?;
            ensure!(bits == drawn.bits, "`{words}` has {bits:?} bits, and is drawn with {:?}", drawn.bits);
            let about = said.first().map_or(sentence.to_string(), |bits| sentence.replacen("{n}", bits, 1));
            let plain = camel(sentence.split(':').next().unwrap_or_default());
            let same =
                members.iter().filter(|own| own.name.trim_end_matches(char::is_numeric) == plain).count();
            let name = if same == 0 { plain } else { format!("{plain}{}", same + 1) };
            members.push(Member { name, about: format!("\"{about}\" ({section})"), bits });
        }
        structures.push(structure(name, section, &members)?);
    }
    let mut kinds = "/-- The chunks that the text describes. -/\ninductive ChunkType where\n".to_string();
    names.iter().for_each(|(name, _, section)| kinds += &format!("  /-- {section} -/\n  | {name}\n"));
    out.put(&(kinds + "deriving Repr, DecidableEq"));
    let arms: String = names.iter().map(|(name, four, _)| format!("\n  | .{name} => \"{four}\"")).collect();
    out.put(&format!(
        "/-- The four characters of its header. -/\ndef ChunkType.fourCC : ChunkType → String{arms}"
    ));
    let all: Vec<String> = names.iter().map(|(name, ..)| format!(".{name}")).collect();
    out.define(
        "chunkTypes",
        "All of them, in the order in which they are described.",
        "List ChunkType",
        &format!("[{}]", all.join(", ")),
    );
    structures.iter().for_each(|own| out.put(own));
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 066 FR18: a drawing has its fields with their bits, also where one goes on in the next line, and one without an end is refused.
    #[test]
    fn cut_fields_are_put_together() {
        let line = format!("+{}", "-+".repeat(32));
        let own = |rows: &[&str]| {
            let text =
                format!("  {TENS}\n  {ONES}\n  {line}\n{}\n  {line}", rows.join(&format!("\n  {line}\n")));
            cells(&text.lines().map(str::to_string).collect::<Vec<_>>())
        };
        let (wide, rest) =
            (format!("|{:^47}|  Two        ...", "One"), format!("...{:^13}|{:^47}|", "", "Three"));
        let found = own(&[&wide, &rest]).unwrap();
        let found: Vec<(&str, Option<u64>)> =
            found.iter().map(|own| (own.words.as_str(), own.bits)).collect();
        assert_eq!(found, [("One", Some(24)), ("Two", Some(16)), ("Three", Some(24))]);
        // Without its end or its beginning, with a bar at an odd place, with two names, and a row that is shorter than its sides.
        let odd = format!("|{:^46}|{:^16}|", "One", "Two");
        let named = format!("... More    {:>4}{:^47}|", "|", "Three");
        for wrong in [&[&*wide][..], &[&rest], &[&odd], &[&wide, &named], &[&format!("|{:^47}|", "One")]] {
            assert!(own(wrong).is_err(), "{wrong:?}");
        }
    }
}
