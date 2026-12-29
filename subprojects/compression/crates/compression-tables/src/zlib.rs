//! RFC 1950, for what it says formally (spec 062 FR1, FR8, FR18): the bytes of a stream and the bits of its first two (§2.2), and the
//! code of Adler-32 (§9).

use anyhow::{Result, ensure};
use rfc_text::c::Source;
use rfc_text::phrases::number;
use rfc_text::reading::Reading;

use crate::lean::{Module, field};
use crate::ranges::conventions;
use crate::reasons::*;

/// The names of the values of FLEVEL here, and what the text says of each.
const LEVELS: [(&str, &str); 4] = [
    ("fastest", "compressor used fastest algorithm"),
    ("fast", "compressor used fast algorithm"),
    ("normal", "compressor used default algorithm"),
    ("maximum", "compressor used maximum compression, slowest algorithm"),
];

/// The Lean files, by their names in the directory.
pub fn files(rfc: &mut Reading) -> Result<Vec<(String, String)>> {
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

    let cmf = rfc.numbers::<4>(
        "2.2",
        "bits {n} to {n} CM Compression method bits {n} to {n} CINFO Compression info",
    )?;
    let divided = "CMF (Compression Method and flags) This byte is divided into a {n}-bit compression method and a {n}-bit \
                   information field depending on the compression method.";
    let bits = rfc.numbers::<2>("2.2", divided)?;
    ensure!(bits == [cmf[1] + 1 - cmf[0], cmf[3] + 1 - cmf[2]], "CMF is divided in another way: {bits:?}");
    let flg = "bits {n} to {n} FCHECK (check bits for CMF and FLG) bit {n} FDICT (preset dictionary) bits {n} to {n} FLEVEL \
               (compression level)";
    let [check_from, check_to, bit, level_from, level_to] = rfc.numbers::<5>("2.2", flg)?;
    for (name, low, high, about) in [
        ("CM", cmf[0], cmf[1], "CM: the compression method, in CMF"),
        ("CINFO", cmf[2], cmf[3], "CINFO: the compression info, in CMF"),
        ("FCHECK", check_from, check_to, "FCHECK: \"check bits for CMF and FLG\", in FLG"),
        ("FLEVEL", level_from, level_to, "FLEVEL: the compression level, in FLG"),
    ] {
        out.define(name, &format!("{about} (§2.2)."), "Field", field(low, high));
    }
    out.define(
        "FDICT",
        "FDICT: whether there is a preset dictionary, in FLG (§2.2).",
        "Field",
        field(bit, bit),
    );
    let [method, kilobytes] = rfc.numbers::<2>(
        "2.2",
        "CM = {n} denotes the \"deflate\" compression method with a window size up to {n}K.",
    )?;
    out.define("deflate", "\"CM = 8 denotes the \"deflate\" compression method\" (§2.2).", "Nat", method);
    let [most] = rfc.numbers::<1>(
        "2.2",
        "Values of CINFO above {n} are not allowed in this version of the specification.",
    )?;
    let window = "CINFO (Compression info) For CM = {n}, CINFO is the base-2 logarithm of the LZ77 window size, minus eight \
                  (CINFO={n} indicates a {n}K window size).";
    let window = rfc.numbers::<3>("2.2", window)?;
    ensure!(
        window == [method, most, kilobytes] && 1 << (most + 8) == kilobytes << 10,
        "the largest window: {window:?}"
    );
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
    let about = rfc.quote(
        "2.2",
        &["FLEVEL (Compression level)", "The \"deflate\" method", "The information in FLEVEL"],
    )?;
    out.enumerate("Level", &format!("What FLEVEL says. {about}."), &levels);

    let mut adler = Module::new("Zlib", "Adler32", "1950", "The code of Adler-32 (RFC 1950 §9).");
    let code = Source::read(&rfc.passage("9", "#define BASE", None)?)?;
    adler
        .put(&code.lean(&[], |name| {
            (name == "BASE").then(|| "\"largest prime smaller than 65536\"".to_string())
        })?);
    let mut examples =
        Module::new("Zlib", "Examples", "1950", "The example of RFC 1950 (§2.1).").within("Examples");
    let stored = conventions(rfc, "2.1", true)?;
    examples.define(
        "stored",
        "Two bytes, and the number that they are stored for (§2.1).",
        "List UInt8 × Nat",
        stored,
    );
    left_out(rfc)?;
    Ok(vec![out.file(), adler.file(), examples.file()])
}

/// What the text says and the library does not.
fn left_out(rfc: &mut Reading) -> Result<()> {
    rfc.skip("1.1", PURPOSE, &["* Can be implemented readily", "The data format defined by this"])?;
    rfc.skip_section("1.2", AUDIENCE)?;
    rfc.skip("1.4", COMPRESSOR, &["Unless otherwise indicated below"])?;
    rfc.skip("1.5", REFERS, &["See below"])?;
    rfc.skip_section("1.6", HISTORY)?;
    rfc.skip("2.1", INTRODUCES, &["In the diagrams below, a box like this:"])?;
    rfc.skip("2.2", INTRODUCES, &["A zlib stream has the following structure:", "FLG (FLaGs)"])?;
    rfc.skip("2.2", REFERS, &["(See reference [3]", "See references [4]"])?;
    rfc.skip(
        "2.3",
        COMPRESSOR,
        &[
            "A compliant compressor",
            "When the zlib data format is used as part",
            "If this other format does not",
        ],
    )?;
    rfc.skip_section("4", REFERS)?;
    rfc.skip(
        "8.1",
        REASONS,
        &["A preset dictionary is specially useful", "The compressor can take advantage"],
    )?;
    rfc.skip(
        "8.1",
        COMPRESSOR,
        &["The compressor and the decompressor must use exactly the same dictionary."],
    )?;
    rfc.skip(
        "8.2",
        REASONS,
        &[
            "The Adler-32 algorithm is much faster",
            "The modulo on unsigned long accumulators",
            "That 65521 is prime is important",
            "(The Fletcher checksum uses 255",
            "The sum s1 is initialized to 1",
            "(Any sequence of zeroes",
        ],
    )?;
    let hints = [
        "The following C code computes",
        "It is written for clarity",
        "The sample code is in the ANSI C",
        "Non C users",
        "& Bitwise AND",
        ">> Bitwise right shift",
        "When applied to an unsigned quantity",
        "<< Bitwise left shift",
        "Left shift inserts",
        "++ \"n++\"",
        "% modulo operator",
    ];
    rfc.skip("9", OF_C, &hints)
}
