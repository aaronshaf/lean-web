//! RFC 1950, for what it says formally (spec 062 FR1, FR8, FR18): the bytes of a stream and the bits of its first two (§2.2), and the
//! code of Adler-32 (§9).

use anyhow::{Context as _, Result, ensure};
use rfc_text::c::Source;
use rfc_text::phrases::number;
use rfc_text::reading::Reading;
use rfc_text::tables::{Bytes, Parts};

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
    let mut examples =
        Module::new("Zlib", "Examples", "1950", "The example of RFC 1950 (§2.1).").within("Examples");
    let stored = conventions(rfc, "§2.1", true)?;
    examples.define(
        "stored",
        "Two bytes, and the number that they are stored for (§2.1).",
        "List UInt8 × Nat",
        stored,
    );
    let mut out =
        Module::new("Zlib", "Format", "1950", "The bytes and bits of a zlib stream (RFC 1950 §2.2).");
    out = out.import("Compression.Fields");
    // What a stream has, in this order.
    let parts = rfc.parts("§2.2", "0   1", Some("Any data which may appear"))?;
    let expected: [(Option<&str>, Parts); 3] = [
        (None, &[("CMF", Some(1)), ("FLG", Some(1))]),
        (Some("FLG.FDICT set"), &[("DICTID", Some(4))]),
        (None, &[("...compressed data...", None), ("ADLER32", Some(4))]),
    ];
    ensure!(parts.len() == expected.len(), "a stream has {} parts", parts.len());
    for ((condition, bytes), (own, parts)) in parts.iter().zip(expected) {
        ensure!(condition.as_deref() == own && bytes.has(parts), "a stream has {bytes:?} if {condition:?}");
    }
    // The numbers of the bytes are above the first two drawings, and behind both stands `(more-->)`.
    let signs = |bytes: &Bytes| (bytes.has_numbers(), bytes.has_more());
    ensure!(
        parts.iter().map(|(_, bytes)| signs(bytes)).eq([(true, true), (true, true), (false, false)]),
        "the drawings have other signs"
    );
    let count = |part: usize, i: usize| parts[part].1.parts[i].1.context("bytes without a number");
    let (dictionary, check) = (count(1, 0)?, count(2, 1)?);

    let divided = "CMF (Compression Method and flags) This byte is divided into a {n}-bit compression method and a {n}-bit \
                   information field depending on the compression method.";
    let bits = rfc.numbers::<2>("§2.2", divided)?;
    let sentence = "bits {n} to {n} CM Compression method bits {n} to {n} CINFO Compression info";
    let cmf = rfc.numbers::<4>("§2.2", sentence)?;
    ensure!(bits == [cmf[1] + 1 - cmf[0], cmf[3] + 1 - cmf[2]], "CMF is divided in another way: {bits:?}");
    let sentence = "CM = {n} denotes the \"deflate\" compression method with a window size up to {n}K.";
    let [method, kilobytes] = rfc.numbers::<2>("§2.2", sentence)?;
    let window = "CINFO (Compression info) For CM = {n}, CINFO is the base-2 logarithm of the LZ77 window size, minus eight \
                  (CINFO={n} indicates a {n}K window size). Values of CINFO above {n} are not allowed in this version of the specification.";
    let [of, info, size, most] = rfc.numbers::<4>("§2.2", window)?;
    ensure!(
        [of, info, size] == [method, most, kilobytes] && 1 << (most + 8) == kilobytes << 10,
        "the largest window has {size} KB and {kilobytes} KB"
    );
    let flg = "bits {n} to {n} FCHECK (check bits for CMF and FLG) bit {n} FDICT (preset dictionary) bits {n} to {n} FLEVEL \
               (compression level)";
    let [check_from, check_to, bit, level_from, level_to] = rfc.numbers::<5>("§2.2", flg)?;
    for (name, low, high, about) in [
        ("CM", cmf[0], cmf[1], "CM: the compression method, in CMF"),
        ("CINFO", cmf[2], cmf[3], "CINFO: the compression info, in CMF"),
        ("FCHECK", check_from, check_to, "FCHECK: \"check bits for CMF and FLG\", in FLG"),
        ("FDICT", bit, bit, "FDICT: whether there is a preset dictionary, in FLG"),
        ("FLEVEL", level_from, level_to, "FLEVEL: the compression level, in FLG"),
    ] {
        out.define(name, &format!("{about} (§2.2)."), "Field", field(low, high));
    }
    out.define("deflate", "\"CM = 8 denotes the \"deflate\" compression method\" (§2.2).", "Nat", method);
    let about = "\"Values of CINFO above 7 are not allowed in this version of the specification\" (§2.2).";
    out.define("mostCINFO", about, "Nat", most);
    let of_check = "The FCHECK value must be such that CMF and FLG, when viewed as a 16-bit unsigned integer stored in MSB order \
                    (CMF*{n} + FLG), is a multiple of {n}.";
    let [byte, multiple] = rfc.numbers::<2>("§2.2", of_check)?;
    ensure!(byte == 256, "a byte has {byte} values");
    let about = "What CMF and FLG are a multiple of, \"when viewed as a 16-bit unsigned integer stored in MSB order\" (§2.2).";
    out.define("checkMultiple", about, "Nat", multiple);
    out.define("dictidBytes", "How many bytes DICTID has (§2.2).", "Nat", dictionary);
    out.define("adler32Bytes", "How many bytes ADLER32 has (§2.2).", "Nat", check);
    let mut about = rfc.quote("§2.2", &["FLEVEL (Compression level)", "The \"deflate\" method"])?;
    let mut levels = Vec::new();
    for (i, (name, says)) in LEVELS.iter().enumerate() {
        let value = &rfc.says("§2.2", &format!("{{n}} - {says}"))?[0];
        ensure!(number(value)? == i as u64, "`{says}` is {value}");
        levels.push(((*name).to_string(), format!("\"{value} - {says}\"")));
    }
    about = format!("{about} {}", rfc.quote("§2.2", &["The information in FLEVEL"])?);
    out.enumerate("Level", &format!("What FLEVEL says. {about}."), &levels);

    let mut adler = Module::new("Zlib", "Adler32", "1950", "The code of Adler-32 (RFC 1950 §9).");
    let code = Source::read(&rfc.passage("§9", "#define BASE", None)?)?;
    adler.put(&code.lean(&[], |_| None)?);
    left_out(rfc)?;
    Ok(vec![out.file(), adler.file(), examples.file()])
}

/// What the text says and the library does not.
fn left_out(rfc: &mut Reading) -> Result<()> {
    rfc.skip("§1.1", PURPOSE, &["* Can be implemented readily", "The data format defined by this"])?;
    rfc.skip_section("§1.2", AUDIENCE)?;
    rfc.skip_words(
        "§1.4",
        COMPRESSOR,
        "a compliant compressor must produce data sets that conform to all the specifications presented here.",
    )?;
    rfc.skip("§1.5", REFERS, &["See below"])?;
    rfc.skip_section("§1.6", HISTORY)?;
    rfc.skip("§2.1", INTRODUCES, &["In the diagrams below, a box like this:"])?;
    rfc.skip("§2.2", INTRODUCES, &["A zlib stream has the following structure:", "FLG (FLaGs)"])?;
    rfc.skip("§2.2", REFERS, &["(See reference [3]", "See references [4]"])?;
    rfc.skip(
        "§2.3",
        COMPRESSOR,
        &[
            "A compliant compressor",
            "When the zlib data format is used as part",
            "If this other format does not",
        ],
    )?;
    rfc.skip_section("§4", REFERS)?;
    rfc.skip(
        "§8.1",
        REASONS,
        &["A preset dictionary is specially useful", "The compressor can take advantage"],
    )?;
    rfc.skip(
        "§8.2",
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
    rfc.skip("§9", OF_C, &hints)
}
