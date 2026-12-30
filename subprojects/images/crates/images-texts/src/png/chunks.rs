//! What a chunk is (PNG 3, §5.1 to §5.4), and which types of chunks there are (§11).

use anyhow::{Context as _, Result, bail, ensure};
use rfc_text::phrases;
use rfc_text::reading::Reading;
use units::sentences::Form;

use super::{table, word};
use crate::lean::{self, Module};

/// A type of chunk that the text defines, by the section that does.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Chunk {
    /// `IHDR`
    pub name: String,
    /// `Image header`
    pub title: String,
    /// `§11.2.1`
    pub section: String,
    pub bytes: [u8; 4],
}

/// The bytes that a line of hexadecimal digits shows, `49 48 44 52`.
pub fn hexadecimal(line: &str) -> Result<Vec<u8>> {
    let byte = |digits: &str| {
        ensure!(digits.len() == 2, "`{digits}` is no byte");
        u8::from_str_radix(digits, 16).with_context(|| format!("`{digits}` is no byte"))
    };
    line.split(' ').map(byte).collect()
}

/// Every type of chunk: each has a section that says which bytes stand for it.
pub fn types(png: &mut Reading) -> Result<Vec<Chunk>> {
    let sections: Vec<(String, String)> =
        png.sections().iter().map(|section| (format!("§{}", section.name), section.title.clone())).collect();
    let mut found = Vec::new();
    for (section, title) in sections {
        let sentence = "The four-byte chunk type field contains the hexadecimal values";
        if png.says(&section, sentence).is_err() {
            continue;
        }
        let code = png.next(&section, Form::Code)?.text();
        let bytes: [u8; 4] = hexadecimal(&code)?.try_into().ok().context("a chunk type has four bytes")?;
        let (name, title) = title.split_once(' ').with_context(|| format!("{section} names no chunk"))?;
        ensure!(name.as_bytes() == bytes, "{section} has the bytes of {:?}", String::from_utf8_lossy(&bytes));
        found.push(Chunk { name: name.to_string(), title: title.to_string(), section, bytes });
    }
    ensure!(!found.is_empty(), "no section says which bytes stand for a chunk type");
    Ok(found)
}

/// The number of a word: `first` is 0.
fn place(word: &str) -> Result<usize> {
    let found = ["first", "second", "third", "fourth"].iter().position(|own| *own == word);
    found.with_context(|| format!("`{word}` is no place"))
}

/// The module about chunks as a whole.
pub fn module(png: &mut Reading, types: &[Chunk]) -> Result<Module> {
    let about = "What a PNG datastream is made of: its signature, chunks, and the types of chunks that the text defines (PNG 3 §5.1 to \
                 §5.4, §11).";
    let mut out = Module::new("Png.Chunk", "PNG 3", about, &["Raster.Layout"]);
    signature(png, &mut out)?;
    chunk(png, &mut out)?;
    properties(png, &mut out)?;
    out.part("The types of chunks (§11)");
    let names = lean::Names {
        name: "ChunkType",
        about: "The types of chunks that the text defines, by its sections.".to_string(),
        values: types
            .iter()
            .map(|chunk| (chunk.name.clone(), format!("{} ({}).", chunk.title, chunk.section)))
            .collect(),
    };
    out.put(&names.lean());
    let bytes: Vec<String> = types.iter().map(|chunk| lean::bytes(&chunk.bytes)).collect();
    out.put(&names.function(
        "bytes",
        "\"The four-byte chunk type field contains\" these.",
        "ByteArray",
        &bytes,
    ));
    let all: Vec<String> = types.iter().map(|chunk| format!(".{}", chunk.name)).collect();
    out.define(
        "ChunkType.all",
        "All of them, in the order of their sections.",
        "List ChunkType",
        &lean::list(&all),
    );
    out.put(
        "/-- The type that has these bytes, if the text defines it. -/\ndef ChunkType.of? (bytes : ByteArray) : Option ChunkType := \
         ChunkType.all.find? (·.bytes = bytes)\n\ntheorem ChunkType.of?_iff (bytes : ByteArray) (type : ChunkType) : ChunkType.of? \
         bytes = some type ↔ type.bytes = bytes := by\n  constructor\n  · intro h\n    exact of_decide_eq_true (List.find?_some (p := fun type : ChunkType => decide (type.bytes = bytes)) h)\n  \
         · rintro rfl\n    cases type <;> decide",
    );
    Ok(out)
}

/// The signature (§5.2), and what follows it (§5.1).
fn signature(png: &mut Reading, out: &mut Module) -> Result<()> {
    let sentence = "The first {w} bytes of a PNG datastream always contain the following hexadecimal values:";
    let count = word(&png.says("§5.2", sentence)?[0])?;
    let bytes = hexadecimal(&png.next("§5.2", Form::Code)?.text())?;
    ensure!(bytes.len() == count, "the signature has {} bytes, and not {count}", bytes.len());
    let about = png.quote("§5.2", &["This signature indicates", "This signature differentiates"])?;
    out.define("signature", &format!("The PNG signature. {about}"), "ByteArray", &lean::bytes(&bytes));
    Ok(())
}

/// The fields of a chunk (§5.3, table 5). The cells of the table are sentences, and each says how many bytes a field has.
fn chunk(png: &mut Reading, out: &mut Module) -> Result<()> {
    let table = table(png, "§5.3", Some("Table 5 Chunk fields"))?;
    let rows = table.below(&["Name", "Description"])?;
    let expected = [
        ("Length", "A PNG {w}-byte unsigned integer giving the number of bytes in the chunk's data field."),
        ("Chunk Type", "A sequence of {w} bytes defining the chunk type."),
        ("Chunk Data", "The data bytes appropriate to the chunk type, if any."),
        (
            "CRC",
            "A {w}-byte CRC calculated on the preceding bytes in the chunk, including the chunk type field and chunk data \
                 fields, but not including the length field.",
        ),
    ];
    ensure!(rows.len() == expected.len(), "a chunk has {} fields", rows.len());
    let mut sizes = Vec::new();
    for (row, (name, sentence)) in rows.iter().zip(expected) {
        let [own, description] = row[..] else { bail!("{} cells are no field of a chunk", row.len()) };
        ensure!(own == name, "a chunk has the field `{own}`, and not `{name}`");
        let said = phrases::says(description, sentence).with_context(|| name.to_string())?;
        ensure!(said.place.start == 0, "{name} does not begin with its size");
        sizes.push(said.values.iter().map(|value| word(value)).collect::<Result<Vec<_>>>()?);
    }
    let [length, kind, data, crc] = &sizes[..] else { bail!("a chunk has {} fields", sizes.len()) };
    ensure!(data.is_empty(), "the data have a size");
    let about = |i: usize| format!("{}: \"{}\" (§5.3)", rows[i][0], rows[i][1]);
    let most = &phrases::says(rows[0][1], "its value shall not exceed 2^{{n}}-1 bytes.")?.values[0];
    let ranges =
        "Each byte of a chunk type is restricted to the hexadecimal values {w} to {w} and {w} to {w}.";
    let restricted = phrases::says(rows[1][1], ranges)?;
    let ranges: Vec<String> = restricted
        .values
        .iter()
        .map(|digits| Ok(format!("0x{:02x}", hexadecimal(digits)?[0])))
        .collect::<Result<_>>()?;
    out.part("Chunks (§5.3)");
    out.put(&format!(
        "{}\nstructure Chunk where\n{}\n  chunkType : ByteArray\n{}\n  chunkData : ByteArray\n{}\n  crc : Nat\nderiving Repr, DecidableEq",
        lean::comment("A chunk.", 0),
        lean::comment(&about(1), 2),
        lean::comment(&about(2), 2),
        lean::comment(&about(3), 2),
    ));
    out.put(&format!(
        "{}\ndef Chunk.layout : Layout .own Chunk :=\n  .counted (.number {}) (fun length => .map (.pair (.bytes {}) <| .pair (.bytes \
         length) (.number {}))\n      (fun (chunkType, chunkData, crc) => {{ chunkType, chunkData, crc }})\n      fun x => (x.chunkType, \
         x.chunkData, x.crc))\n    (fun x => x.chunkData.size)\n    fun _ _ h => of_decide_eq_true (Bool.and_eq_true_iff.1 \
         (Bool.and_eq_true_iff.1 h).2).1",
        lean::comment(&format!("The bytes of a chunk. The first ones are no field of it, for they count its data. {}", about(0)), 0),
        length[0],
        kind[0],
        crc[0],
    ));
    let sentence = "PNG four-byte unsigned integers are limited to the range 0 to 2^{{n}}-1 to accommodate languages that have difficulty with \
                    unsigned four-byte values.";
    let [bits] = png.numbers::<1>("§7.1", sentence)?;
    out.define(
        "mostInteger",
        &format!(
            "The largest number that stands in four bytes: \"{}\" (§7.1).",
            sentence.replacen("{n}", &bits.to_string(), 1)
        ),
        "Nat",
        &format!("2 ^ {bits} - 1"),
    );
    out.define(
        "mostLength",
        "The most bytes that the data of a chunk may have: \"its value shall not exceed 2^{31}-1 bytes\" (§5.3).",
        "Nat",
        &format!("2 ^ {most} - 1"),
    );
    out.define(
        "ofChunkType",
        &format!(
            "The bytes that a chunk type may have, from the first to the last of each pair: \"{}\" (§5.3).",
            &rows[1][1][restricted.place]
        ),
        "List (Nat × Nat)",
        &format!("[({}, {}), ({}, {})]", ranges[0], ranges[1], ranges[2], ranges[3]),
    );
    let about = png.quote("§5.1", &["The PNG datastream consists"])?;
    out.put(&format!(
        "{}\ndef datastream : Layout .rest (Array Chunk) := .map (.pair (.exactly signature) (.many Chunk.layout)) (·.2) fun x => ((), x)",
        lean::comment(&about, 0)
    ));
    Ok(())
}

/// The property bits of a chunk type (§5.4, table 6).
fn properties(png: &mut Reading, out: &mut Module) -> Result<()> {
    out.part("The property bits of a chunk type (§5.4)");
    let sentence = "Four bits of the chunk type, the property bits, namely bit {n} (value {n}) of each byte, are used to convey chunk \
                    properties.";
    let [bit, value] = png.numbers::<2>("§5.4", sentence)?;
    ensure!(1 << bit == value, "bit {bit} has the value {value}");
    let sentence = "whether the letter corresponding to each byte of the chunk type is uppercase (bit {n} is {n}) or lowercase (bit {n} \
                    is {n}).";
    ensure!(png.numbers::<4>("§5.4", sentence)? == [bit, 0, bit, 1], "an uppercase letter has another bit");
    let table = table(png, "§5.4", Some("Table 6 Semantics of property bits"))?;
    let mut names = Vec::new();
    for row in table.below(&["Name & location", "Definition", "Description"])? {
        let [name, definition, description] = row[..] else { bail!("{} cells are no property", row.len()) };
        let (name, at) = name.split_once(": ").with_context(|| format!("`{name}` says no byte"))?;
        let at = place(at.strip_suffix(" byte").with_context(|| format!("`{at}` is no byte"))?)?;
        ensure!(at == names.len(), "the property bits are in another order");
        let (zero, one) = definition.split_once('\n').context("a bit has two values")?;
        ensure!(zero.starts_with("0 (uppercase) "), "`{zero}` does not say what 0 means");
        let says_one = one.starts_with("1 (lowercase) = ")
            || one.starts_with(&format!("If the {} is 1, ", name.to_lowercase()));
        ensure!(says_one, "`{one}` does not say what 1 means");
        let about = format!("{name}: {} {} (§5.4)", lean::quoted(definition), lean::quoted(description));
        out.define(
            &format!("{} (chunkType : ByteArray)", lean::camel(name)),
            &about,
            "Bool",
            &format!("chunkType[{at}]!.toNat.testBit {bit}"),
        );
        names.push(name.to_string());
    }
    example(png, out, bit, &names)
}

/// The type `cHNk` with its bits, which the text draws as an example.
fn example(png: &mut Reading, out: &mut Module, bit: u64, names: &[String]) -> Result<()> {
    let kind = png.says("§5.4", "The hypothetical chunk type \"{w}\" has the property bits:")?[0].clone();
    let drawn = png.next("§5.4", Form::Code)?;
    let mut lines = drawn.lines.iter();
    let first = format!("{kind}  <-- 32 bit chunk type represented in text form");
    ensure!(
        lines.next() == Some(&first) && lines.next().is_some_and(|line| line == "||||"),
        "the bits are drawn in another way"
    );
    let mut bits = Vec::new();
    for (i, line) in lines.enumerate() {
        let at = names.len().checked_sub(i + 1).context("more lines than property bits")?;
        let value = u64::from(kind.as_bytes()[at].is_ascii_lowercase());
        let case = if value == 1 { "lower" } else { "upper" };
        let said = format!(
            "{}+{} {} is {value} ({case} case letter; bit {bit} is {value})",
            "|".repeat(at),
            "-".repeat(i + 1),
            names[at]
        );
        let words = |line: &str| line.split_whitespace().collect::<Vec<_>>().join(" ");
        ensure!(words(line) == words(&said), "`{line}` is not `{said}`");
        bits.push((value == 1).to_string());
    }
    ensure!(bits.len() == names.len(), "{} of {} bits are drawn", bits.len(), names.len());
    bits.reverse();
    let bytes: Vec<u8> = kind.bytes().collect();
    out.define(
        "exampleOfProperties",
        &format!(
            "The text's example of a chunk type, `{kind}`, and its property bits in their order (§5.4)."
        ),
        "ByteArray × List Bool",
        &format!("({}, [{}])", lean::bytes(&bytes), bits.join(", ")),
    );
    Ok(())
}
