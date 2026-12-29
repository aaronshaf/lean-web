//! RFC 1952, for what it says formally (spec 062 FR1, FR8, FR18): the bytes of a member (§2.3) and of the subfields of its extra field
//! (§2.3.1.1), the values of its fields (§2.3.1), and the code of CRC-32 (§8).

use anyhow::{Context as _, Result, ensure};
use rfc_text::c::Source;
use rfc_text::phrases::number;
use rfc_text::reading::Reading;
use rfc_text::tables::Parts;

use crate::lean::{Module, field, list};
use crate::ranges::conventions;
use crate::reasons::*;

/// The Lean files, by their names in the directory. Each section is read from top to bottom.
pub fn files(rfc: &mut Reading) -> Result<Vec<(String, String)>> {
    let module = |name, about| Module::new("Gzip", name, "1952", about);
    let mut examples = module("Examples", "The example of RFC 1952 (§2.1).").within("Examples");
    let stored = conventions(rfc, "§2.1", true)?;
    let about = "Two bytes, and the number that they are stored for (§2.1).";
    examples.define("stored", about, "List UInt8 × Nat", stored);
    let mut out =
        module("Format", "The bytes of a member of a gzip file, and what they say (RFC 1952 §2.3).");
    out = out.import("Compression.Fields");
    member(rfc, &mut out)?;
    values(rfc, &mut out)?;
    subfields(rfc, &mut out)?;
    let mut crc = module("Crc32", "The code of CRC-32 (RFC 1952 §8).");
    crc.put(&Source::read(&rfc.passage("§8", "/* Table of CRCs", None)?)?.lean(&[], |_| None)?);
    left_out(rfc)?;
    Ok(vec![out.file(), crc.file(), examples.file()])
}

/// What the text says and the library does not.
fn left_out(rfc: &mut Reading) -> Result<()> {
    rfc.skip(
        "§1.1",
        PURPOSE,
        &[
            "* Compresses data with efficiency",
            "* Can be implemented readily",
            "The data format defined by this",
            "* Provide random access",
            "* Compress specialized data",
        ],
    )?;
    rfc.skip_section("§1.2", AUDIENCE)?;
    rfc.skip_words(
        "§1.4",
        COMPRESSOR,
        "a compliant compressor must produce files that conform to all the specifications presented here.",
    )?;
    rfc.skip("§1.5", REFERS, &["See below"])?;
    rfc.skip_section("§1.6", HISTORY)?;
    rfc.skip("§2.1", INTRODUCES, &["In the diagrams below, a box like this:"])?;
    rfc.skip("§2.2", INTRODUCES, &["The format of each member is specified"])?;
    rfc.skip("§2.3", INTRODUCES, &["Each member has the following structure:"])?;
    rfc.skip("§2.3.1", INTRODUCES, &["FLG (FLaGs)", "The currently defined values are"])?;
    rfc.skip("§2.3.1", REFERS, &["See below for details.", "(See http://www.iso.ch", "See gopher://"])?;
    rfc.skip("§2.3.1.1", REFERS, &["Jean-Loup Gailly <gzip@prep.ai.mit.edu> is maintaining"])?;
    rfc.skip("§2.3.1.1", INTRODUCES, &["The following IDs are currently defined:"])?;
    rfc.skip(
        "§2.3.1.2",
        COMPRESSOR,
        &["A compliant compressor", "The compressor must set all reserved bits"],
    )?;
    rfc.skip(
        "§4",
        REASONS,
        &["Any data compression method", "Consequently, any corruption", "Uncompressed text"],
    )?;
    rfc.skip(
        "§7",
        "what the program gzip does with files besides: \"implementations need not follow it to be compliant\"",
        &[
            "The most widely used implementation",
            "Since this implementation is a de facto standard",
            "Again, the material in this section",
            "When compressing or decompressing a file",
            "Since the file format includes a modification time",
        ],
    )?;
    let hints = [
        "The following sample code represents",
        "The sample code is in the ANSI C",
        "Non C users",
        "& Bitwise AND",
        "^ Bitwise exclusive-OR",
        ">> Bitwise right shift",
        "When applied to an unsigned quantity",
        "Logical NOT",
        "++ \"n++\"",
        "0xNNN 0x",
        "Suffix L",
    ];
    rfc.skip("§8", OF_C, &hints)?;
    rfc.skip("§8", REFERS, &["(See also ISO 3309"])
}

/// The parts of a member after the first bytes, in their order: the flag that each one needs, the names of its bytes, and how many they
/// are, but for those whose number something else says.
const PARTS: [(Option<&str>, Parts); 6] = [
    (Some("FEXTRA"), &[("XLEN", Some(2)), ("...XLEN bytes of \"extra field\"...", None)]),
    (Some("FNAME"), &[("...original file name, zero-terminated...", None)]),
    (Some("FCOMMENT"), &[("...file comment, zero-terminated...", None)]),
    (Some("FHCRC"), &[("CRC16", Some(2))]),
    (None, &[("...compressed blocks...", None)]),
    (None, &[("CRC32", Some(4)), ("ISIZE", Some(4))]),
];

/// The drawings of §2.3 in their order. What is between them are the conditions.
fn member(rfc: &mut Reading, out: &mut Module) -> Result<()> {
    let all = rfc.parts("§2.3", "+---+---+", None)?;
    let ((condition, first), rest) = all.split_first().context("no drawings")?;
    let names = ["ID1", "ID2", "CM", "FLG", "MTIME", "XFL", "OS"];
    ensure!(
        condition.is_none() && first.parts.iter().map(|(name, _)| name.as_str()).eq(names),
        "a member begins with {first:?}"
    );
    let mut start = 0;
    for (name, count) in &first.parts {
        let count = count.context("a part without a length")?;
        let about = format!("{name}, among the first bytes of a member as a number (§2.3).");
        out.define(name, &about, "Field", field(8 * start, 8 * (start + count as u64) - 1));
        start += count as u64;
    }
    out.define("headBytes", "How many bytes these are (§2.3).", "Nat", start);
    ensure!(rest.len() == PARTS.len(), "a member has {} parts after its first bytes", rest.len());
    for ((condition, bytes), (flag, parts)) in rest.iter().zip(PARTS) {
        let own = flag.map(|flag| format!("FLG.{flag} set"));
        ensure!(*condition == own && bytes.has(parts), "a member has {bytes:?} if {condition:?}");
    }
    // Behind all but CRC16 and the last bytes stands `(more-->)`, and only the last ones have their numbers above them.
    let has_more = all.iter().map(|(_, bytes)| bytes.has_more());
    let numbered = all.iter().position(|(_, bytes)| bytes.has_numbers());
    ensure!(
        has_more.eq([true, true, true, true, false, true, false]) && numbered == Some(PARTS.len()),
        "the drawings have other signs"
    );
    for (name, count) in PARTS.iter().flat_map(|(_, parts)| *parts) {
        if let Some(count) = count {
            let own = format!("{}Bytes", name.to_lowercase());
            out.define(&own, &format!("How many bytes {name} has (§2.3)."), "Nat", count);
        }
    }
    Ok(())
}

/// The extra field (§2.3.1.1).
fn subfields(rfc: &mut Reading, out: &mut Module) -> Result<()> {
    let subfield = rfc.bytes("§2.3.1.1", &["SI1", "SI2", "LEN", "... LEN bytes of subfield data ..."])?;
    ensure!(!subfield.has_numbers() && !subfield.has_more(), "the drawing of a subfield has other signs");
    for name in ["SI1", "SI2", "LEN"] {
        let (start, count) = subfield.place(name)?;
        let bits = field(8 * start as u64, 8 * (start + count) as u64 - 1);
        out.define(
            name,
            &format!("{name}, among the first bytes of a subfield as a number (§2.3.1.1)."),
            "Field",
            bits,
        );
    }
    let mut ids = Vec::new();
    for row in &rfc.columns("§2.3.1.1", &["SI1", "SI2", "Data"])?.rows {
        // `0x41 ('A')`: a number and its letter. Erratum 7517, verified, has `('p')` for 0x70, where the text has a capital.
        let id = |cell: &str, corrected: Option<(&str, &str)>| -> Result<u64> {
            let cell = corrected.filter(|(own, _)| *own == cell).map_or(cell, |(_, other)| other);
            let (value, letter) = cell.split_once(' ').with_context(|| format!("`{cell}` has no letter"))?;
            let value = number(value)?;
            let own = u8::try_from(value).ok().map(|own| format!("('{}')", char::from(own)));
            ensure!(own.as_deref() == Some(letter), "{value} is not the letter {letter}");
            Ok(value)
        };
        let second = id(&row[1], Some(("0x70 ('P')", "0x70 ('p')")))?;
        ids.push(format!("({}, {second}, \"{}\")", id(&row[0], None)?, row[2]));
    }
    let about = "The subfields that are defined: SI1, SI2, and what they are (§2.3.1.1). The text calls the letter of 0x70 a capital, and \
                 erratum 7517, verified, has `p`.";
    out.define("subfields", about, "List (Nat × Nat × String)", list(&ids, 1));
    let [initial] = rfc.numbers::<1>(
        "§2.3.1.1",
        "LEN gives the length of the subfield data, excluding the {n} initial bytes.",
    )?;
    ensure!(
        subfield.parts[..3].iter().filter_map(|(_, count)| *count).sum::<usize>() as u64 == initial,
        "{initial} bytes"
    );
    out.define(
        "subfieldBytes",
        "How many bytes these are, which LEN does not count (§2.3.1.1).",
        "Nat",
        initial,
    );
    Ok(())
}

/// "This flag byte is divided into individual bits as follows" (§2.3.1).
fn flags(rfc: &mut Reading, out: &mut Module) -> Result<()> {
    let table = rfc.paragraph("§2.3.1", "bit 0   FTEXT")?;
    let mut reserved = Vec::new();
    for (i, line) in table.lines.iter().enumerate() {
        let [of, bit, name] = line.split_whitespace().collect::<Vec<_>>()[..] else {
            anyhow::bail!("`{line}`")
        };
        ensure!(of == "bit" && number(bit)? == i as u64, "`{line}` is not the bit {i}");
        if name == "reserved" {
            reserved.push(i as u64);
        } else {
            ensure!(reserved.is_empty(), "a bit after the reserved ones");
            out.define(
                name,
                &format!("The flag {name}, in FLG (§2.3.1)."),
                "Field",
                field(i as u64, i as u64),
            );
        }
    }
    let (first, last) = (reserved.first().context("no reserved bits")?, reserved.last().context("none")?);
    ensure!(*last == 7, "FLG has {} bits", last + 1);
    out.define("reserved", "\"Reserved FLG bits must be zero\" (§2.3.1).", "Field", field(*first, *last));
    Ok(())
}

fn values(rfc: &mut Reading, out: &mut Module) -> Result<()> {
    let fixed = "ID1 (IDentification 1) ID2 (IDentification 2) These have the fixed values ID1 = {n} ({n}, \\037), ID2 = {n} ({n}, \\213), to identify the file as being in gzip \
                 format.";
    let [id1, hex1, id2, hex2] = rfc.numbers::<4>("§2.3.1", fixed)?;
    ensure!(
        (id1, id2) == (hex1, hex2) && (id1, id2) == (0o37, 0o213),
        "the values of ID1 and ID2 are not one each"
    );
    let about = "\"These have the fixed values ID1 = 31 (0x1f, \\037), ID2 = 139 (0x8b, \\213), to identify the file as being in gzip \
                 format\" (§2.3.1).";
    out.define("identification", about, "Nat × Nat", format!("({id1}, {id2})"));
    let [first, last] = rfc.numbers::<2>("§2.3.1", "CM = {n}-{n} are reserved.")?;
    let [method] = rfc.numbers::<1>("§2.3.1", "CM = {n} denotes the \"deflate\" compression method")?;
    ensure!(
        (first, last + 1) == (0, method),
        "the methods {first} to {last} are reserved, and not those before {method}"
    );
    out.define("deflate", "\"CM = 8 denotes the \"deflate\" compression method\" (§2.3.1).", "Nat", method);

    flags(rfc, out)?;
    let extra = rfc.numbers::<2>(
        "§2.3.1",
        "XFL = {n} - compressor used maximum compression, slowest algorithm XFL = {n} - compressor used fastest algorithm",
    )?;
    out.define(
        "maximumXFL",
        "XFL when the \"compressor used maximum compression, slowest algorithm\" (§2.3.1).",
        "Nat",
        extra[0],
    );
    out.define("fastestXFL", "XFL when the \"compressor used fastest algorithm\" (§2.3.1).", "Nat", extra[1]);
    let mut systems = Vec::new();
    for line in &rfc.paragraph("§2.3.1", "0 - FAT filesystem")?.lines {
        let (value, name) = line.split_once(" - ").with_context(|| format!("`{line}` is no value of OS"))?;
        systems.push(format!("({}, \"{}\")", number(value)?, name.trim()));
    }
    let about = "OS: \"the type of file system on which compression took place\" (§2.3.1).";
    out.define("systems", about, "List (Nat × String)", list(&systems, 4));
    Ok(())
}
