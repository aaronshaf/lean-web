//! RFC 1950, for what it says formally (spec 062 FR1, FR8, FR18): the bytes of a stream and the bits of its first two (§2.2), and the
//! code of Adler-32 (§9).

use anyhow::{Result, ensure};
use rfc_text::c::Source;
use rfc_text::phrases::number;
use rfc_text::reading::Reading;

use crate::lean::{Module, field};
use crate::ranges::conventions;

/// The names of the values of FLEVEL here, and what the text says of each.
const LEVELS: [(&str, &str); 4] = [
    ("fastest", "compressor used fastest algorithm"),
    ("fast", "compressor used fast algorithm"),
    ("normal", "compressor used default algorithm"),
    ("maximum", "compressor used maximum compression, slowest algorithm"),
];

/// The Lean files, by their names in the directory.
pub fn files(text: &str) -> Result<Vec<(String, String)>> {
    let mut rfc = Reading::new(text);
    let mut out =
        Module::new("Zlib", "Format", "1950", "The bytes and bits of a zlib stream (RFC 1950 §2.2).");
    out = out.import("Compression.Fields");
    let first = rfc.bytes("2.2", &["CMF", "FLG"])?;
    ensure!(
        first.place("CMF")? == (0, 1) && first.place("FLG")? == (1, 1),
        "CMF and FLG are not the first two bytes"
    );
    rfc.paragraph("2.2", "(if FLG.FDICT set)")?;
    let dictionary = rfc.bytes("2.2", &["DICTID"])?.place("DICTID")?.1;
    let last = rfc.bytes("2.2", &["...compressed data...", "ADLER32"])?;
    let check = last.parts[1].1.unwrap_or_default();

    for (name, bits, about) in [
        ("CM", "bits {n} to {n} CM", "CM: the compression method, in CMF"),
        ("CINFO", "bits {n} to {n} CINFO", "CINFO: the compression info, in CMF"),
        ("FCHECK", "bits {n} to {n} FCHECK", "FCHECK: \"check bits for CMF and FLG\", in FLG"),
        ("FLEVEL", "bits {n} to {n} FLEVEL", "FLEVEL: the compression level, in FLG"),
    ] {
        let [low, high] = rfc.numbers::<2>("2.2", bits)?;
        out.define(name, &format!("{about} (§2.2)."), "Field", field(low, high));
    }
    let [bit] = rfc.numbers::<1>("2.2", "bit {n} FDICT (preset dictionary)")?;
    out.define(
        "FDICT",
        "FDICT: whether there is a preset dictionary, in FLG (§2.2).",
        "Field",
        field(bit, bit),
    );
    let [method] = rfc.numbers::<1>("2.2", "CM = {n} denotes the \"deflate\" compression method")?;
    out.define("deflate", "\"CM = 8 denotes the \"deflate\" compression method\" (§2.2).", "Nat", method);
    let [most] = rfc.numbers::<1>("2.2", "Values of CINFO above {n} are not allowed")?;
    out.define(
        "mostCINFO",
        "\"Values of CINFO above 7 are not allowed in this version of the specification\" (§2.2).",
        "Nat",
        most,
    );
    let of_check = "The FCHECK value must be such that CMF and FLG, when viewed as a 16-bit unsigned integer stored in MSB order \
                    (CMF*{n} + FLG), is a multiple of {n}.";
    let [byte, multiple] = rfc.numbers::<2>("2.2", of_check)?;
    ensure!(byte == 256, "a byte has {byte} values");
    let about = "What CMF and FLG are a multiple of, \"when viewed as a 16-bit unsigned integer stored in MSB order\" (§2.2).";
    out.define("checkMultiple", about, "Nat", multiple);
    out.define("dictidBytes", "How many bytes DICTID has (§2.2).", "Nat", dictionary);
    out.define("adler32Bytes", "How many bytes ADLER32 has (§2.2).", "Nat", check);
    let mut levels = Vec::new();
    for (i, (name, says)) in LEVELS.iter().enumerate() {
        let value = &rfc.says("2.2", &format!("{{n}} - {says}"))?[0];
        ensure!(number(value)? == i as u64, "`{says}` is {value}");
        levels.push(((*name).to_string(), format!("\"{value} - {says}\"")));
    }
    out.enumerate("Level", "What FLEVEL says for the \"deflate\" method (§2.2).", &levels);

    let mut adler = Module::new("Zlib", "Adler32", "1950", "The code of Adler-32 (RFC 1950 §9).");
    let code = Source::read(&rfc.passage("9", "#define BASE", None)?)?;
    adler
        .put(&code.lean(&[], |name| {
            (name == "BASE").then(|| "\"largest prime smaller than 65536\"".to_string())
        })?);
    let mut examples =
        Module::new("Zlib", "Examples", "1950", "The example of RFC 1950 (§2.1).").within("Examples");
    let stored = conventions(&mut rfc, "2.1", true)?;
    examples.define(
        "stored",
        "Two bytes, and the number that they are stored for (§2.1).",
        "List UInt8 × Nat",
        stored,
    );
    rfc.end()?;
    Ok(vec![out.file(), adler.file(), examples.file()])
}
