//! RFC 1952, for what it says formally (spec 062 FR1, FR8, FR18): the bytes of a member (§2.3) and of the subfields of its extra field
//! (§2.3.1.1), the values of its fields (§2.3.1), and the code of CRC-32 (§8).

use anyhow::{Context as _, Result, ensure};
use rfc_text::c::Source;
use rfc_text::phrases::number;
use rfc_text::reading::Reading;

use crate::lean::{Module, field, list};
use crate::ranges::conventions;

/// The Lean files, by their names in the directory.
pub fn files(text: &str) -> Result<Vec<(String, String)>> {
    let mut rfc = Reading::new(text);
    let mut out = Module::new(
        "Gzip",
        "Format",
        "1952",
        "The bytes of a member of a gzip file, and what they say (RFC 1952 §2.3).",
    );
    out = out.import("Compression.Fields");
    member(&mut rfc, &mut out)?;
    flags(&mut rfc, &mut out)?;
    values(&mut rfc, &mut out)?;
    let mut crc = Module::new("Gzip", "Crc32", "1952", "The code of CRC-32 (RFC 1952 §8).");
    crc.put(&Source::read(&rfc.passage("8", "/* Table of CRCs", None)?)?.lean(&[], |_| None)?);
    let mut examples =
        Module::new("Gzip", "Examples", "1952", "The example of RFC 1952 (§2.1).").within("Examples");
    let stored = conventions(&mut rfc, "2.1", true)?;
    examples.define(
        "stored",
        "Two bytes, and the number that they are stored for (§2.1).",
        "List UInt8 × Nat",
        stored,
    );
    rfc.end()?;
    Ok(vec![out.file(), crc.file(), examples.file()])
}

/// The drawings of §2.3 in their order. What is between them are the conditions.
fn member(rfc: &mut Reading, out: &mut Module) -> Result<()> {
    let first = rfc.bytes("2.3", &["ID1", "ID2", "CM", "FLG", "MTIME", "XFL", "OS"])?;
    let mut start = 0;
    for (name, count) in &first.parts {
        let count = count.context("a part without a length")?;
        let about = format!("{name}, among the first bytes of a member as a number (§2.3).");
        out.define(name, &about, "Field", field(8 * start, 8 * (start + count as u64) - 1));
        start += count as u64;
    }
    out.define("headBytes", "How many bytes these are (§2.3).", "Nat", start);
    rfc.paragraph("2.3", "(if FLG.FEXTRA set)")?;
    let extra = rfc.bytes("2.3", &["XLEN", "...XLEN bytes of \"extra field\"..."])?.place("XLEN")?.1;
    out.define("xlenBytes", "How many bytes XLEN has (§2.3).", "Nat", extra);
    rfc.paragraph("2.3", "(if FLG.FNAME set)")?;
    rfc.bytes("2.3", &["...original file name, zero-terminated..."])?;
    rfc.paragraph("2.3", "(if FLG.FCOMMENT set)")?;
    rfc.bytes("2.3", &["...file comment, zero-terminated..."])?;
    rfc.paragraph("2.3", "(if FLG.FHCRC set)")?;
    let check = rfc.bytes("2.3", &["CRC16"])?.place("CRC16")?.1;
    out.define("crc16Bytes", "How many bytes CRC16 has (§2.3).", "Nat", check);
    rfc.bytes("2.3", &["...compressed blocks..."])?;
    let last = rfc.bytes("2.3", &["CRC32", "ISIZE"])?;
    ensure!(last.place("ISIZE")? == (4, 4), "ISIZE is not behind four bytes");
    out.define("crc32Bytes", "How many bytes CRC32 has (§2.3).", "Nat", last.place("CRC32")?.1);
    out.define("isizeBytes", "How many bytes ISIZE has (§2.3).", "Nat", last.place("ISIZE")?.1);

    let subfield = rfc.bytes("2.3.1.1", &["SI1", "SI2", "LEN", "... LEN bytes of subfield data ..."])?;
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
    let [initial] = rfc.numbers::<1>(
        "2.3.1.1",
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
    let mut ids = Vec::new();
    for row in &rfc.columns("2.3.1.1", &["SI1", "SI2", "Data"])?.rows {
        let id = |cell: &str| number(cell.split(' ').next().unwrap_or_default());
        ids.push(format!("({}, {}, \"{}\")", id(&row[0])?, id(&row[1])?, row[2]));
    }
    let about = "The subfields that are defined: SI1, SI2, and what they are (§2.3.1.1).";
    out.define("subfields", about, "List (Nat × Nat × String)", list(&ids, 1));
    Ok(())
}

/// "This flag byte is divided into individual bits as follows".
fn flags(rfc: &mut Reading, out: &mut Module) -> Result<()> {
    let table = rfc.paragraph("2.3.1", "bit 0   FTEXT")?;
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
    let fixed = "These have the fixed values ID1 = {n} ({n}, \\037), ID2 = {n} ({n}, \\213), to identify the file as being in gzip \
                 format.";
    let [id1, hex1, id2, hex2] = rfc.numbers::<4>("2.3.1", fixed)?;
    ensure!(
        (id1, id2) == (hex1, hex2) && (id1, id2) == (0o37, 0o213),
        "the values of ID1 and ID2 are not one each"
    );
    let about = "\"These have the fixed values ID1 = 31 (0x1f, \\037), ID2 = 139 (0x8b, \\213), to identify the file as being in gzip \
                 format\" (§2.3.1).";
    out.define("identification", about, "Nat × Nat", format!("({id1}, {id2})"));
    let [method] = rfc.numbers::<1>("2.3.1", "CM = {n} denotes the \"deflate\" compression method")?;
    out.define("deflate", "\"CM = 8 denotes the \"deflate\" compression method\" (§2.3.1).", "Nat", method);

    let extra = rfc.numbers::<2>(
        "2.3.1",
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
    for line in &rfc.paragraph("2.3.1", "0 - FAT filesystem")?.lines {
        let (value, name) = line.split_once(" - ").with_context(|| format!("`{line}` is no value of OS"))?;
        systems.push(format!("({}, \"{}\")", number(value)?, name.trim()));
    }
    let about = "OS: \"the type of file system on which compression took place\" (§2.3.1).";
    out.define("systems", about, "List (Nat × String)", list(&systems, 4));
    Ok(())
}
