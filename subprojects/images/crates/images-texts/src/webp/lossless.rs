//! What RFC 9649 §3 says in tables and lists: the transforms, the predictors, how many pixels one has together, the values of prefix codes, the neighbors that short distances name, and the
//! numbers of its alphabets and of its color cache.

use anyhow::{Context as _, Result, bail, ensure};
use rfc_text::reading::Reading;
use rfc_text::tables::Boxed;

use crate::lean::Module;

/// The names in the expressions of table 2, by those that they have in Lean. The first four are pixels.
const NAMES: [(&str, &str, usize); 8] = [
    ("L", "L", 0),
    ("T", "T", 0),
    ("TR", "TR", 0),
    ("TL", "TL", 0),
    ("Average2", "average2", 2),
    ("Select", "select", 3),
    ("ClampAddSubtractFull", "clampAddSubtractFull", 3),
    ("ClampAddSubtractHalf", "clampAddSubtractHalf", 2),
];

/// An expression of table 2 as Lean: `Average2(Average2(L, TR), T)`. What is left of the text stays in `rest`.
fn expression(rest: &mut &str) -> Result<String> {
    let end = rest.find(|c: char| !c.is_ascii_alphanumeric()).unwrap_or(rest.len());
    let (word, behind) = rest.split_at(end);
    let (_, name, count) = NAMES
        .iter()
        .find(|(own, ..)| *own == word)
        .with_context(|| format!("nobody knows `{word}` in `{rest}`"))?;
    *rest = behind;
    if *count == 0 {
        return Ok((*name).to_string());
    }
    let mut out = format!("({name}");
    for i in 0..*count {
        let sign = if i == 0 { "(" } else { ", " };
        *rest = rest.strip_prefix(sign).with_context(|| format!("`{sign}` is missing at `{rest}`"))?;
        out += &format!(" {}", expression(rest)?);
    }
    *rest = rest.strip_prefix(')').with_context(|| format!("`)` is missing at `{rest}`"))?;
    Ok(out + ")")
}

/// The numbers of `5..6`, or twice that of `4`.
fn range(text: &str) -> Result<(u64, u64)> {
    let (first, last) = text.split_once("..").unwrap_or((text, text));
    Ok((first.parse()?, last.parse()?))
}

/// Pairs like `(-1, 2),`.
fn pairs(text: &str) -> Result<Vec<(i64, i64)>> {
    let all: String = text.split_whitespace().collect();
    let inside = all.strip_prefix('(').and_then(|own| own.strip_suffix(')')).context("no list of pairs")?;
    inside
        .split("),(")
        .map(|pair| {
            let (x, y) = pair.split_once(',').with_context(|| format!("`{pair}` is no pair"))?;
            Ok((x.parse()?, y.parse()?))
        })
        .collect()
}

/// The code that stands around `kCodeLengthCodeOrder`, which `Images.Webp.normalLengths` does.
const BEFORE: &str = "int kCodeLengthCodes = 19; int kCodeLengthCodeOrder[kCodeLengthCodes] = {";
const BEHIND: &str = "}; int code_length_code_lengths[kCodeLengthCodes] = { 0 }; // All zeros for (i = 0; i < num_code_lengths; ++i) { code_length_code_lengths[kCodeLengthCodeOrder[i]] = ReadBits(3); }";

/// The next table of a section, whose first row is this one. What stands before it has marks.
fn table(rfc: &mut Reading, section: &str, head: &[&str]) -> Result<Boxed> {
    let table = Boxed::read(&rfc.example(section, "+=")?)?;
    ensure!(table.head == head, "{section} has the table {:?}", table.head);
    Ok(table)
}

pub fn module(rfc: &mut Reading) -> Result<Module> {
    let about = "The tables and lists of the lossless format (RFC 9649 §3).";
    let mut out = Module::new("Webp.Lossless", "RFC 9649", about, &["Images.Webp.Pixels"]);

    out.put("open Images.Webp");

    let transforms = table(rfc, "§3.5", &["Transform", "Bit"])?;
    let names = ["predictor", "color", "subtractGreen", "colorIndexing"];
    for (i, (row, name)) in transforms.rows.iter().zip(names).enumerate() {
        let own: String = name
            .chars()
            .flat_map(|c| if c.is_uppercase() { vec!['_', c] } else { vec![c.to_ascii_uppercase()] })
            .collect();
        ensure!(row == &[format!("{own}_TRANSFORM"), i.to_string()], "transform {i} is {row:?}");
    }
    ensure!(transforms.rows.len() == names.len(), "there are {} transforms", transforms.rows.len());
    out.put(&format!(
        "/-- The transforms. -/\ninductive TransformType where{}\nderiving Repr, DecidableEq, Inhabited",
        names.iter().map(|name| format!("\n  | {name}")).collect::<String>()
    ));
    out.define(
        "transformTypes",
        "Each by its number: table 1.",
        "Array TransformType",
        &format!("#[{}]", names.map(|name| format!(".{name}")).join(", ")),
    );

    let modes = table(rfc, "§3.5.1", &["Mode", "Predicted Value of Each Channel of the Current Pixel"])?;
    let mut arms = String::new();
    for (i, row) in modes.rows.iter().enumerate() {
        let [mode, value] = &row[..] else { bail!("mode {i} has another form") };
        ensure!(mode == &i.to_string(), "mode {mode} stands in the place of {i}");
        let lean = match value.strip_suffix(" (represents solid black color in ARGB)") {
            Some(black) => {
                ensure!(black == "0xff000000", "{black} is no black");
                "black".to_string()
            }
            None => {
                let mut rest = value.as_str();
                let lean = expression(&mut rest)?;
                ensure!(rest.is_empty(), "`{rest}` is left of `{value}`");
                lean.strip_prefix('(').and_then(|own| own.strip_suffix(')')).unwrap_or(&lean).to_string()
            }
        };
        arms += &format!("\n  | {i} => {lean}");
    }
    ensure!(modes.rows.len() == 14, "there are {} modes", modes.rows.len());
    out.define("modeCount", "How many modes of prediction there are.", "Nat", &modes.rows.len().to_string());
    out.put(&format!(
        "/-- What a mode predicts for a pixel, from the ones to its left (`L`), above it (`T`), and above it to the right (`TR`) and to the left (`TL`): table 2. No mode has another number, and it is \
         black then (`docs/open-points.md`). -/\ndef predicted (mode : UInt32) (L T TR TL : UInt32) : UInt32 := match mode with{arms}\n  | _ => black"
    ));

    let widths = table(rfc, "§3.5.4", &["color_table_size", "width_bits value"])?;
    let mut steps = String::new();
    let mut next = 1;
    for (i, row) in widths.rows.iter().enumerate() {
        let ((first, last), bits) = (range(&row[0])?, &row[1]);
        ensure!(first == next && last >= first, "`{}` does not follow {next}", row[0]);
        next = last + 1;
        steps += &if i + 1 == widths.rows.len() {
            bits.clone()
        } else {
            format!("if colors ≤ {last} then {bits} else ")
        };
    }
    ensure!(next == 257, "the table ends with {} colors", next - 1);
    out.put(&format!(
        "/-- Into how many pixels one is divided by the number of colors, as a power of two: table 3. -/\ndef widthBits (colors : Nat) : Nat := {steps}"
    ));

    let ranges = table(rfc, "§3.6.2.2", &["Value Range", "Prefix Code", "Extra Bits"])?;
    let mut rows = Vec::new();
    for row in ranges.rows.iter().filter(|row| row.iter().any(|own| own != "...")) {
        let (first, last) = range(&row[0])?;
        rows.push(format!("({first}, {last}, {}, {})", row[1].parse::<u64>()?, row[2].parse::<u64>()?));
    }
    ensure!(rows.len() == 11, "table 4 has {} rows with numbers", rows.len());
    out.define(
        "valueRanges",
        "The rows of table 4 that it prints: the first and the last value that a prefix code has, the code, and how many bits follow it.",
        "List (Nat × Nat × Nat × Nat)",
        &format!("[{}]", rows.join(", ")),
    );

    let [near, by] = rfc.numbers(
        "§3.6.2.2.1",
        "Distance codes larger than {n} denote the pixel distance in scan-line order, offset by {n}.",
    )?;
    let map = pairs(&rfc.example("§3.6.2.2.1", "(0, 1),")?.text())?;
    ensure!(
        map.len() as u64 == near && near == by,
        "the map has {} neighbors, and {near} are named",
        map.len()
    );
    for (i, (x, y)) in map.iter().enumerate() {
        let is_near = *y == 0 && (1..=8).contains(x) || (1..=7).contains(y) && (-7..=8).contains(x);
        ensure!(is_near && !map[..i].contains(&(*x, *y)), "({x}, {y}) is no neighbor, or is there twice");
    }
    out.define(
        "distanceMap",
        "How far to the left and how far above a neighbor is, by the distance code that names it, less 1: figure 20.",
        "Array (Int × Nat)",
        &format!("#[{}]", map.iter().map(|(x, y)| format!("({x}, {y})")).collect::<Vec<_>>().join(", ")),
    );

    let code = rfc.example("§3.7.2.1.2", "int kCodeLengthCodes = 19;")?.text();
    let code = code.split_whitespace().collect::<Vec<_>>().join(" ");
    let list = code.strip_prefix(BEFORE).and_then(|own| own.strip_suffix(BEHIND));
    let list = list.with_context(|| format!("the code around the order of the lengths is `{code}`"))?;
    let order: Vec<u64> = list.split(',').map(|own| Ok(own.trim().parse()?)).collect::<Result<_>>()?;
    let mut sorted = order.clone();
    sorted.sort_unstable();
    ensure!(sorted == (0..19).collect::<Vec<_>>(), "{order:?} is no order of 19 codes");
    out.define(
        "codeLengthCodeOrder",
        "In which order the lengths of the codes for lengths stand (`kCodeLengthCodeOrder`).",
        "Array Nat",
        &format!("#[{}]", order.iter().map(u64::to_string).collect::<Vec<_>>().join(", ")),
    );

    // Lines of a list, each with a number: `*  Distance code: 40`.
    let mut count = |before: &str, behind: &str| -> Result<u64> {
        let line = rfc.example("§3.7.2.1.2", before)?.text();
        let number = line.trim().strip_prefix(before).and_then(|own| own.strip_suffix(behind));
        Ok(number.with_context(|| format!("`{line}` has another form"))?.parse()?)
    };
    let lengths = count("*  G channel: 256 + ", " + color_cache_size")?;
    let literals = count("*  Other literals (A, R, and B): ", "")?;
    let distances = count("*  Distance code: ", "")?;
    ensure!(literals == 256 && distances == 40, "there are {literals} literals and {distances} distances");
    ensure!(lengths == 24, "there are {lengths} lengths");
    out.define("lengthCodes", "How many prefix codes there are for lengths.", "Nat", &lengths.to_string());
    out.define("distanceCodes", "How many there are for distances.", "Nat", &distances.to_string());
    rfc.later("§3.6.2.3", "int color_cache_code_bits")?;
    let [factor, bits] = rfc.numbers(
        "§3.6.2.3",
        "Colors are looked up by indexing them by ({n} * color) >> ({n} - color_cache_code_bits).",
    )?;
    ensure!(bits == 32, "a color has {bits} bits");
    out.define(
        "cacheFactor",
        "By which a color is multiplied for its place in the color cache.",
        "UInt32",
        &format!("0x{factor:08x}"),
    );
    let text = rfc.example("§3.4", "6.")?.text();
    let signature = text.trim().strip_prefix("6.  1-byte signature 0x").and_then(|own| own.strip_suffix('.'));
    let signature = signature.with_context(|| format!("`{text}` is no signature"))?;
    ensure!(rfc.example("§3.4", "6.").is_err(), "the signature is there twice");
    let signature = u8::from_str_radix(signature, 16)?;
    out.define("signature", "With which byte the lossless data begin.", "Nat", &format!("0x{signature:02x}"));
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 066 FR18: the expressions of table 2 are read whole, and one with a name or a sign too few is refused.
    #[test]
    fn predictors_are_read() {
        let read = |text: &str| {
            let mut rest = text;
            let lean = expression(&mut rest)?;
            ensure!(rest.is_empty(), "`{rest}` is left");
            Ok(lean)
        };
        assert_eq!(read("Average2(Average2(L, TR), T)").unwrap(), "(average2 (average2 L TR) T)");
        assert_eq!(read("Select(L, T, TL)").unwrap(), "(select L T TL)");
        for wrong in ["Average2(L)", "Average2(L, T", "Average3(L, T)", "L T", "Average2(L, T, TL)"] {
            assert!(read(wrong).is_err(), "{wrong}");
        }
    }

    /// spec 066 FR18: ranges and pairs have their numbers.
    #[test]
    fn lists_have_their_numbers() {
        assert_eq!((range("5..6").unwrap(), range("4").unwrap()), ((5, 6), (4, 4)));
        assert_eq!(pairs("(0, 1),  (-1, 0),\n (2, 3)").unwrap(), [(0, 1), (-1, 0), (2, 3)]);
        assert!(pairs("(0, 1, 2)").is_err() && pairs("0, 1").is_err());
    }
}
