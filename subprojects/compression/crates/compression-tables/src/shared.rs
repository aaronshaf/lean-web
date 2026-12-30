//! RFC 9841, for what it says formally (spec 062 FR1, FR9): the operations on words, the numbers of the stream that describes a shared
//! dictionary and of large windows, and the chunks of the framing format with their fields.

use std::fmt::Write as _;

use anyhow::{Context as _, Result, bail, ensure};
use rfc_text::phrases::number;
use rfc_text::reading::Reading;

use crate::brotli::{ELEMENTARY, elements};
use crate::lean::{Module, list, wrapped};
use crate::reasons::*;

/// The Lean files, by their names in the directory.
pub fn files(rfc: &mut Reading) -> Result<Vec<(String, String)>> {
    let about = "Shared dictionaries, large windows and the framing format of Brotli (RFC 9841).";
    let mut out =
        Module::new("Brotli", "Shared", "9841", about).within("Shared").import("Compression.Fields");
    let mut examples = Module::new("Brotli", "SharedExamples", "9841", "The examples of RFC 9841 (§1.5).")
        .within("SharedExamples");
    elements(rfc, &mut examples)?;
    operations(rfc, &mut out)?;
    words(rfc)?;
    varints(rfc, &mut out)?;
    dictionaries(rfc, &mut out)?;
    large_windows(rfc, &mut out)?;
    container(rfc, &mut out)?;
    chunks(rfc, &mut out)?;
    metadata(rfc, &mut out)?;
    // §8.4.12 has the values of this bit the other way round than §8.1 and §8.4.11, which are followed (`docs/open-points.md`).
    let sentence = "If bit {n} of the container flags is set, there may be only a single resource, no metadata chunks of any type, no \
                    central directory, and no final footer. If bit {n} of the container flags is not set, there must be exactly {n} final \
                    footer chunk, and it must be the last chunk in the file.";
    ensure!(rfc.numbers::<3>("§8.4.12", sentence)? == [2, 2, 1], "§8.4.12 says something else of bit 2");
    left_out(rfc)?;
    Ok(vec![out.file(), examples.file()])
}

fn bytes(bytes: &[u64]) -> String {
    let shown: Vec<String> = bytes.iter().map(|byte| format!("0x{byte:02X}")).collect();
    list(&shown, 16)
}

/// §3.1.1: the table of the operations, the patterns of scalars, and the numbers of an addend.
fn operations(rfc: &mut Reading, out: &mut Module) -> Result<()> {
    let table = rfc.boxed("§3.1.1", &["ID", "Operation"])?;
    rfc.leave("§3.1.1", "Table 1", DRAWN)?;
    let [of_brotli] =
        rfc.numbers::<1>("§3.1.1", "Operations 0 to {n} are specified in Section 8 of [RFC7932].")?;
    let of_brotli = usize::try_from(of_brotli)? + 1;
    let mut own = Vec::new();
    let mut shifts = Vec::new();
    for (i, row) in table.rows.iter().enumerate() {
        ensure!(number(&row[0])? == i as u64, "the operation {} stands in the row {i}", row[0]);
        if i < of_brotli {
            let place = ELEMENTARY.iter().position(|name| *name == row[1]);
            own.push(place.with_context(|| format!("RFC 7932 has no operation `{}`", row[1]))?);
        } else {
            shifts.push(
                row[1]
                    .strip_suffix(" (by PARAMETER)")
                    .context("an operation without its parameter")?
                    .to_string(),
            );
        }
    }
    ensure!(shifts == ["ShiftFirst", "ShiftAll"], "the last operations are {shifts:?}");
    let about = "The operations that \"are specified in Section 8 of [RFC7932]\" (§3.1.1, table 1), by their numbers in its appendix B.";
    out.define("operations", about, "Array Nat", format!("#{}", list(&own, 24)));
    for (name, i) in shifts.iter().zip(of_brotli..) {
        out.define(name, "An operation that has a parameter (§3.1.1, table 1).", "Nat", i);
    }
    out.define("operationCount", "How many operations there are (§3.1.1, table 1).", "Nat", table.rows.len());

    let sentence = "A SCALAR is a {w} {w} {w} or {n}-bit unsigned integer encoded with {n}, {n}, {n}, or {n} bytes, respectively, with the \
                    following bit contents:";
    let said = rfc.says("§3.1.1", sentence)?;
    let bits: Vec<u64> = said[..4]
        .iter()
        .map(|own| number(own.trim_end_matches(',').trim_end_matches('-')))
        .collect::<Result<_>>()?;
    let counts: Vec<u64> = said[4..].iter().map(|own| number(own)).collect::<Result<_>>()?;
    let mut scalars = Vec::new();
    for (bits, count) in bits.iter().zip(&counts) {
        let drawn = rfc.bits("§3.1.1")?;
        let above: Vec<&str> = drawn.above.iter().map(|line| line.trim()).collect();
        ensure!(
            above == [format!("{bits}-bit SCALAR:")] && drawn.below.is_empty(),
            "the pattern is of {above:?}"
        );
        ensure!(
            drawn.bytes.len() as u64 == *count,
            "a scalar of {bits} bits has {} bytes",
            drawn.bytes.len()
        );
        let mut widths = Vec::new();
        let mut first = 0;
        for (i, byte) in drawn.bytes.iter().enumerate() {
            let fixed = byte.trim_end_matches('s');
            // The first byte tells the pattern, and in the others the upper bits can be anything.
            if i == 0 {
                first =
                    u64::from_str_radix(fixed, 2).with_context(|| format!("`{byte}` begins no pattern"))?;
            } else {
                ensure!(fixed == "XX", "`{byte}` has other upper bits");
            }
            widths.push(byte.len() - fixed.len());
        }
        ensure!(widths.iter().sum::<usize>() as u64 == *bits, "{widths:?} are not {bits} bits");
        scalars.push(format!("({first}, {})", list(&widths, 8)));
    }
    let about = "The patterns of scalars (§3.1.1): the bits of the first byte before its \"s\" bits, as a number, and how many \"s\" bits each \
                 byte has.";
    out.define("scalars", about, "List (Nat × List Nat)", list(&scalars, 4));
    let [bits] = rfc.numbers::<1>(
        "§3.1.1",
        "An ADDEND is defined as the result of limited sign extension of a {n}-bit unsigned PARAMETER:",
    )?;
    let [more, from] = rfc.numbers::<2>(
        "§3.1.1",
        "After this, {n} is added if the resulting value is greater or equal than {n}.",
    )?;
    ensure!(from == 1 << (bits - 1), "a PARAMETER of {bits} bits is negative from {from} on");
    out.define(
        "signedFrom",
        "The first PARAMETER that is \"greater or equal than 0x8000\" (§3.1.1).",
        "Nat",
        format!("0x{from:X}"),
    );
    out.define("signExtension", "What \"is added\" then (§3.1.1).", "Nat", format!("0x{more:X}"));
    Ok(())
}

/// §3.2: the formulas for references into an LZ77 dictionary. The library has them in other terms, and quotes the sentences around them.
fn words(rfc: &mut Reading) -> Result<()> {
    let own = |text: &str| text.split_whitespace().collect::<Vec<_>>().join(" ");
    let word_id = rfc.paragraph("§3.2", "word_id =")?.text();
    ensure!(
        own(&word_id) == "word_id = distance - (max allowed distance + 1 + LZ77_DICTIONARY_LENGTH)",
        "word_id is `{word_id}`"
    );
    let address = rfc.paragraph("§3.2", "LZ77_DICTIONARY_LENGTH + max")?.text();
    ensure!(
        own(&address) == "LZ77_DICTIONARY_LENGTH + max allowed distance - distance",
        "dictionary_address is `{address}`"
    );
    Ok(())
}

/// §4.
fn varints(rfc: &mut Reading, out: &mut Module) -> Result<()> {
    let [base] =
        rfc.numbers::<1>("§4", "A varint is encoded in base {n} in one or more bytes as follows:")?;
    let drawing = rfc.paragraph("§4", "+--------+--------+")?;
    let [above, row, below] = &drawing.lines[..] else {
        bail!("the varint is drawn in {} lines", drawing.lines.len())
    };
    let rule = "+--------+--------+             +--------+";
    ensure!(above.trim() == rule && below.trim() == rule, "the varint has other edges");
    let between = row
        .trim()
        .strip_prefix("|1xxxxxxx|1xxxxxxx| {")
        .and_then(|row| row.strip_suffix(" times} |0xxxxxxx|"));
    let (least, most) =
        between.and_then(|own| own.split_once('-')).with_context(|| format!("`{row}` is another varint"))?;
    let (least, most) = (number(least)?, number(most)?);
    let sentence = "The maximum allowed amount of bits to read is {n} bits; if the {w} byte is present and has its MSB set, then the stream \
                    must be considered as invalid.";
    let said = rfc.says("§4", sentence)?;
    let last = number(said[1].trim_end_matches("th"))?;
    // The drawing has one byte that goes on before those that may be there or not, and the last one behind them.
    ensure!(
        base == 1 << 7 && number(&said[0])? == 7 * last && least == 0 && most == last - 1,
        "a varint of {most} bytes and {last}"
    );
    out.define("varintBytes", "\"if the 9th byte is present and has its MSB set, then the stream must be considered as invalid\" (§4).", "Nat", last);
    Ok(())
}

/// §5: the numbers of the stream that describes a shared dictionary.
fn dictionaries(rfc: &mut Reading, out: &mut Module) -> Result<()> {
    let said = rfc.says("§5", "2 bytes: File signature in hexadecimal format (bytes {w} and {w}")?;
    let signature: Vec<u64> = said
        .iter()
        .map(|own| {
            u64::from_str_radix(own.trim_end_matches([')', '.']), 16)
                .with_context(|| format!("`{own}` is no byte"))
        })
        .collect::<Result<_>>()?;
    ensure!(
        signature.len() == 2 && signature.iter().all(|byte| *byte < 256),
        "the signature is {signature:?}"
    );
    out.define(
        "dictionarySignature",
        "\"File signature in hexadecimal format (bytes 91 and 0)\" (§5).",
        "List UInt8",
        bytes(&signature),
    );
    let [words] =
        rfc.numbers::<1>("§5", "1 byte: NUM_CUSTOM_WORD_LISTS. May have a value in range 0 to {n}.")?;
    out.define(
        "mostWordLists",
        "NUM_CUSTOM_WORD_LISTS \"[m]ay have a value in range 0 to 64\" (§5).",
        "Nat",
        words,
    );
    let sentence = "{n} bytes: SIZE_BITS_BY_LENGTH. An array of {n} unsigned 8-bit integers, indexed by word lengths {n} to {n}.";
    let [count, again, least, most] = rfc.numbers::<4>("§5", sentence)?;
    ensure!(count == again && most + 1 - least == count, "{count} numbers for the lengths {least} to {most}");
    out.define(
        "wordLengths",
        "\"An array of 28 unsigned 8-bit integers, indexed by word lengths 4 to 31\" (§5).",
        "Nat",
        count,
    );
    out.define("leastWord", "The first of these lengths (§5).", "Nat", least);
    let [bits] = rfc.numbers::<1>("§5", "The max allowed length value is {n} bits.")?;
    out.define("mostSizeBits", "\"The max allowed length value is 15 bits\" (§5).", "Nat", bits);
    let [transforms] =
        rfc.numbers::<1>("§5", "1 byte: NUM_CUSTOM_TRANSFORM_LISTS. May have a value in range 0 to {n}.")?;
    out.define(
        "mostTransformLists",
        "NUM_CUSTOM_TRANSFORM_LISTS \"[m]ay have a value in range 0 to 64\" (§5).",
        "Nat",
        transforms,
    );
    let sentence = "NUM_PREFIX_SUFFIX is the number of stringlets parsed and must be in range {w}";
    let said = rfc.says("§5", sentence)?;
    let (first, last) = said[0].trim_end_matches('.').split_once("..").context("no range")?;
    ensure!(number(first)? == 1, "there may be {first} stringlets");
    out.define("mostStringlets", "NUM_PREFIX_SUFFIX \"must be in range 1..256\" (§5).", "Nat", number(last)?);
    let [least, most] =
        rfc.numbers::<2>("§5", "1 byte: NUM_DICTIONARIES. May have a value in range {n} to {n}.")?;
    ensure!(least == 1, "there may be {least} dictionaries");
    out.define(
        "mostDictionaries",
        "NUM_DICTIONARIES \"[m]ay have a value in range 1 to 64\" (§5).",
        "Nat",
        most,
    );
    Ok(())
}

/// §6.
fn large_windows(rfc: &mut Reading, out: &mut Module) -> Result<()> {
    let [all] = rfc.numbers::<1>(
        "§6",
        "In the encoding of WBITS in the stream header, the following new pattern of {n} bits is supported:",
    )?;
    let said = rfc.says("§6", "{n} bits: Value {w} to indicate a large window brotli stream.")?;
    let (width, pattern) = (number(&said[0])?, u64::from_str_radix(&said[1], 2)?);
    ensure!(said[1].len() as u64 == width, "`{}` has not {width} bits", said[1]);
    let [bits, least, most] =
        rfc.numbers::<3>("§6", "{n} bits: WBITS. Must have value in range {n} to {n}.")?;
    ensure!(all == width + bits && most < 1 << bits, "{width} and {bits} bits are not {all}");
    out.define(
        "largeWindow",
        "\"Value 00010001 to indicate a large window brotli stream\" (§6), and how many bits it has.",
        "Nat × Nat",
        format!("(0b{pattern:0w$b}, {width})", w = said[1].len()),
    );
    out.define("windowField", "How many bits the WBITS of a large window has (§6).", "Nat", bits);
    out.define(
        "leastWindowBits",
        "The WBITS of a large window \"[m]ust have value in range 10 to 62\" (§6).",
        "Nat",
        least,
    );
    out.define("mostWindowBits", "The last one of these values (§6).", "Nat", most);
    let sentence = "Distance alphabet: If the stream is a large window brotli stream, the maximum number of extra bits is {n} and the \
                    theoretical maximum size of the distance alphabet is (16 + NDIRECT + ({n} << NPOSTFIX)).";
    let [extra, symbols] = rfc.numbers::<2>("§6", sentence)?;
    // Two symbols for each number of extra bits, from one on.
    ensure!(symbols == 2 * extra, "{symbols} symbols for {extra} numbers of extra bits");
    out.define(
        "distanceSymbols",
        "\"the theoretical maximum size of the distance alphabet is (16 + NDIRECT + (124 << NPOSTFIX))\" (§6).",
        "Nat",
        symbols,
    );
    let sentence = "An additional limitation to distances, despite the large allowed alphabet size, is that the alphabet is not allowed to \
                    contain a distance symbol able to represent a distance larger than ((1 << {n}) - {n}) when its extra bits have their \
                    maximum value.";
    let [power, less] = rfc.numbers::<2>("§6", sentence)?;
    out.define(
        "mostDistance",
        "\"a distance larger than ((1 << 63) - 4)\" has no symbol (§6).",
        "Nat",
        format!("1 <<< {power} - {less}"),
    );
    let sentence = "A decoder that does not support 64-bit integers may reject a stream if WBITS is higher than {n} or a distance symbol from \
                    the distance alphabet is able to encode a distance larger than {n}.";
    let [bits, distance] = rfc.numbers::<2>("§6", sentence)?;
    let about = "\"A decoder that does not support 64-bit integers may reject a stream if WBITS is higher than 30 or a distance symbol from the \
                 distance alphabet is able to encode a distance larger than 2147483644\" (§6).";
    out.define("narrow", about, "Nat × Nat", format!("({bits}, {distance})"));
    Ok(())
}

/// The name of a kind of chunk in Lean: `firstPartialDataChunk`.
fn name_of(words: &str) -> String {
    let mut name = String::new();
    for word in words.split_whitespace() {
        let (first, rest) = word.split_at(1);
        name +=
            &if name.is_empty() { word.to_lowercase() } else { format!("{}{rest}", first.to_uppercase()) };
    }
    name
}

/// Values of a byte that have names, not all of them, as an `inductive` with the one for a number.
fn named(out: &mut Module, name: &str, about: &str, values: &[(String, String)]) {
    let mut lean = format!("\n/-- {} -/\ninductive {name} where\n", wrapped(about));
    for (own, what) in values {
        let _ = writeln!(lean, "  /-- {what} -/\n  | {own}");
    }
    let _ = write!(
        lean,
        "deriving Repr, DecidableEq\n\n/-- The one with a number, if there is one. -/\ndef {name}.of? : Nat → Option {name}\n"
    );
    for (i, (own, _)) in values.iter().enumerate() {
        let _ = writeln!(lean, "  | {i} => some .{own}");
    }
    let _ = write!(lean, "  | _ => none\n\n/-- Its number. -/\ndef {name}.number : {name} → Nat\n");
    for (i, (own, _)) in values.iter().enumerate() {
        let _ = writeln!(lean, "  | .{own} => {i}");
    }
    out.put(&lean);
}

/// `0:   padding chunk`, one in each line, from 0 on.
fn numbered(lines: &[String]) -> Result<Vec<String>> {
    let mut found = Vec::new();
    for (i, line) in lines.iter().enumerate() {
        let (own, words) = line.trim().split_once(':').with_context(|| format!("`{line}` has no number"))?;
        ensure!(number(own)? == i as u64, "`{line}` is not the number {i}");
        found.push(words.trim().to_string());
    }
    Ok(found)
}

/// §8.1.
fn container(rfc: &mut Reading, out: &mut Module) -> Result<()> {
    let said = rfc.numbers::<4>(
        "§8.1",
        "4 bytes: File signature in hexadecimal format (bytes {n}, {n}, {n}, and {n}).",
    )?;
    out.define(
        "containerSignature",
        "\"File signature in hexadecimal format\" of a container (§8.1).",
        "List UInt8",
        bytes(&said),
    );
    rfc.says("§8.1", "bits 0 and 1: Version indicator that must be b'00.")?;
    out.define("version", "\"bits 0 and 1: Version indicator that must be b'00\" (§8.1).", "Field", "⟨0, 2⟩");
    rfc.says("§8.1", "bit 2: If 0, the file contains no final footer,")?;
    out.define(
        "hasFooter",
        "The bit of the container flags that says that the file has a final footer (§8.1, §8.4.11).",
        "Field",
        "⟨2, 1⟩",
    );
    Ok(())
}

/// §8.2 and §8.4.3: the header of a chunk.
fn chunks(rfc: &mut Reading, out: &mut Module) -> Result<()> {
    let is = |rfc: &mut Reading, section: &str, text: &str| -> Result<()> {
        let found = rfc.paragraph(section, text)?.text();
        ensure!(found.trim() == text, "{section} has `{found}`, and not `{text}`");
        Ok(())
    };
    is(rfc, "§8.2", "1 byte:  CHUNK_TYPE")?;
    let types = numbered(&rfc.paragraph("§8.2", "0:   padding chunk")?.lines)?;
    let values: Vec<_> = types.iter().map(|own| (name_of(own), format!("\"{own}\""))).collect();
    named(out, "ChunkType", "CHUNK_TYPE (§8.2).", &values);
    is(rfc, "§8.2", "1 byte:  CODEC:")?;
    let codecs = numbered(&rfc.paragraph("§8.2", "0:  uncompressed")?.lines)?;
    let values: Vec<_> = codecs.iter().map(|own| (name_of(own), format!("\"{own}\""))).collect();
    named(out, "Codec", "CODEC (§8.2).", &values);
    let sentence = "Multiple dictionary references are possible with the following restrictions: there can be {n} serialized dictionary and {n} \
                    prefix dictionaries maximum";
    let [serialized, prefixes] = rfc.numbers::<2>("§8.2", sentence)?;
    out.define("mostSerialized", "\"there can be 1 serialized dictionary\" (§8.2).", "Nat", serialized);
    out.define("mostPrefixes", "\"and 15 prefix dictionaries maximum\" (§8.2).", "Nat", prefixes);
    is(rfc, "§8.2", "1 byte:  Flags:")?;
    let mut field =
        |rfc: &mut Reading, name: &str, words: &str, values: &[(&str, &str, &str)]| -> Result<()> {
            let said = rfc.says("§8.2", &format!("bits {{n}} and {{n}}: {words}:"))?;
            let (low, high) = (number(&said[0])?, number(&said[1])?);
            ensure!(high == low + 1, "{words} has the bits {low} and {high}");
            out.define(
                name,
                &format!("The field of the flags for the {} (§8.2).", words.to_lowercase()),
                "Field",
                format!("⟨{low}, 2⟩"),
            );
            for (i, (own, beginning, about)) in values.iter().enumerate() {
                let bits = format!("{i:02b}");
                if own.is_empty() {
                    is(rfc, "§8.2", &format!("{bits}:  Invalid bit combination"))?;
                } else {
                    rfc.says("§8.2", &format!("{bits}: {beginning}"))?;
                    out.define(own, about, "Nat", i);
                }
            }
            Ok(())
        };
    field(
        rfc,
        "source",
        "Dictionary source",
        &[
            (
                "fromResource",
                "Internal dictionary reference to a full resource by pointer,",
                "The dictionary is a resource of the container (§8.2).",
            ),
            (
                "fromChunk",
                "Internal dictionary reference to single chunk contents by pointer.",
                "It is what one chunk has (§8.2).",
            ),
            (
                "fromHash",
                "Reference to a dictionary by hash code of a resource.",
                "It is found by its hash code (§8.2).",
            ),
            ("", "", ""),
        ],
    )?;
    field(
        rfc,
        "kind",
        "Dictionary type",
        &[
            (
                "isPrefix",
                "Prefix dictionary, set in front of the sliding window",
                "The dictionary is one of bytes (§8.2).",
            ),
            (
                "isSerialized",
                "Serialized dictionary in the shared brotli format as specified in Section 5.",
                "It is one of §5 (§8.2).",
            ),
            ("", "", ""),
            ("", "", ""),
        ],
    )?;
    is(rfc, "§8.2", "bits 4-7:  Must be 0")?;
    out.define("noReference", "\"bits 4-7: Must be 0\" (§8.2).", "Field", "⟨4, 4⟩");
    is(rfc, "§8.2", "If hash-based:")?;
    let hash = |rfc: &mut Reading, section: &str, of: &str| -> Result<[u64; 2]> {
        let [kind] = rfc.numbers::<1>(
            section,
            "1 byte: Type of hash used. Only supported value: {n}, indicating 256-bit HighwayHash [HWYHASH].",
        )?;
        let [bytes] =
            rfc.numbers::<1>(section, &format!("{{n}} bytes: 256-bit HighwayHash checksum {of}"))?;
        ensure!(8 * bytes == 256, "{bytes} bytes are not 256 bits");
        Ok([kind, bytes])
    };
    let own = hash(rfc, "§8.2", "to refer to dictionary.")?;
    is(rfc, "§8.4.3", "1 byte:  Flags:")?;
    rfc.says("§8.4.3", "bit 0: If true, indicates this is not a resource that should be output implicitly")?;
    out.define(
        "isHidden",
        "The flag of data that is \"not a resource that should be output implicitly\" (§8.4.3).",
        "Field",
        "⟨0, 1⟩",
    );
    rfc.says("§8.4.3", "bit 1: If true, hash code is given.")?;
    out.define("hasHash", "\"If true, hash code is given\" (§8.4.3).", "Field", "⟨1, 1⟩");
    rfc.says("§8.4.3", "bits 2-7: Must be zero.")?;
    out.define("noFlag", "\"bits 2-7: Must be zero\" (§8.4.3).", "Field", "⟨2, 6⟩");
    ensure!(hash(rfc, "§8.4.3", "of the uncompressed data.")? == own, "§8.4.3 has another hash");
    out.define("hashType", "The type of hash that is the \"[o]nly supported value: 3, indicating 256-bit HighwayHash\" (§8.2, §8.4.3).", "Nat", own[0]);
    out.define("hashBytes", "How many bytes such a hash has (§8.2, §8.4.3).", "Nat", own[1]);
    Ok(())
}

/// §8.3 and §8.4.2: the fields of metadata.
fn metadata(rfc: &mut Reading, out: &mut Module) -> Result<()> {
    let [code] = rfc.numbers::<1>("§8.3", "Per field: {n} bytes: Code to identify this metadata field.")?;
    out.define("codeBytes", "\"2 bytes: Code to identify this metadata field\" (§8.3).", "Nat", code);
    let name = &rfc.says("§8.4.2", "{w} (N bytes): Name field.")?[0];
    let said = rfc.says("§8.4.2", "{w} ({n} bytes): Modification type.")?;
    let ascii = |own: &str| -> Result<String> {
        ensure!(
            own.len() as u64 == code && own.bytes().all(|b| b.is_ascii_lowercase()),
            "`{own}` is no code"
        );
        Ok(bytes(&own.bytes().map(u64::from).collect::<Vec<_>>()))
    };
    out.define(
        "name",
        &format!("The code of the \"[n]ame field\" of a resource, `{name}` (§8.4.2)."),
        "List UInt8",
        ascii(name)?,
    );
    let about = format!(
        "The code of the \"[m]odification type\", `{}`, and how many bytes it has (§8.4.2).",
        said[0]
    );
    out.define(
        "modified",
        &about,
        "List UInt8 × Nat",
        format!("({}, {})", ascii(&said[0])?, number(&said[1])?),
    );
    Ok(())
}

/// The conventions are RFC 7932's in other words, and the library quotes them from there or from RFC 1951.
pub fn same(rfc: &mut Reading, brotli: &Reading) -> Result<()> {
    let words = [
        ("\"bit order\" since they", "\"bit order\", since they"),
        (
            "a most significant bit (MSB) and least significant bit (LSB)",
            "a most and least significant bit (lsb)",
        ),
        ("bytes with the MSB on the left", "bytes with the most significant bit (msb) on the left"),
        (
            "below, the bits of a byte are written so that bit 0 is the LSB",
            "below, we number the bits of a byte so that bit 0 is the least significant bit",
        ),
        ("the bits are numbered as follows:", "the bits are numbered:"),
        ("are unsigned and stored", "are stored"),
        ("byte- rather than bit-oriented", "byte rather than bit oriented"),
        (
            "However, the compressed block format is described below as",
            "However, we describe the compressed block format below as",
        ),
        ("starting with the LSB of", "starting with the least significant bit of"),
        ("to here as integer values and", "to here as \"integer values\" and"),
        ("starting with the MSB of", "starting with the most significant bit of"),
        ("bytes starting with the first", "bytes, starting with the first"),
        ("with the MSB of each byte", "with the most significant bit of each byte"),
        ("to left with fixed-width", "to left, with fixed-width"),
        ("MSB-to-LSB", "msb-to-lsb"),
        ("relative LSB", "relative lsb"),
    ];
    for (section, other, beginnings) in [
        (
            "§1.5",
            "§1.5",
            &[
                "Byte: 8 bits",
                "For this specification, a byte",
                "Bytes stored within",
                "However, a byte considered",
                "In the diagrams below",
                "Within a computer",
            ][..],
        ),
        (
            "§1.5.1",
            "§1.5.1",
            &[
                "This document does not address",
                "However, the compressed block",
                "Therefore, we must specify",
                "* Data elements are packed",
                "* Data elements other than",
                "These are referred to",
                "* Prefix codes are packed",
                "In other words, if one were",
            ],
        ),
    ] {
        rfc.same(section, beginnings, (brotli, other), &words)?;
    }
    Ok(())
}

/// What the text says and the library does not.
fn left_out(rfc: &mut Reading) -> Result<()> {
    rfc.skip_section("§1.2", AUDIENCE)?;
    rfc.skip("§1.5", REFERS, &["See below"])?;
    rfc.skip("§1.5", NAMES, &["String:"])?;
    let all: &[(&str, &str, &[&str])] = &[
        (
            "§1.1",
            PURPOSE,
            &[
                "The purpose of this specification",
                "* Shared dictionaries allow",
                "* Large window brotli allows",
                "This document is the authoritative",
                "This document also defines",
                "* The data format of serialized",
                "* The data format of the framing",
                "* The encoding of window bits",
                "* The encoding of shared dictionary",
            ],
        ),
        ("§1.3", PURPOSE, &["This specification defines"]),
        ("§8.2", INTRODUCES, &["The uncompressed data in the chunk content", "Per dictionary reference"]),
        ("§8.4.2", INTRODUCES, &["The following field types"]),
        ("§8.4.3", INTRODUCES, &["This chunk has the following extra"]),
        (
            "§8.4.9",
            INTRODUCES,
            &["This chunk has an extra header byte", "The fields contained in this metadata chunk"],
        ),
        ("§8.4.10", PURPOSE, &["The central directory chunk along with"]),
        ("§8.4.10", INTRODUCES, &["per chunk listed"]),
        ("§8.4.12", REFERS, &["Repeat metadata chunks must follow"]),
    ];
    for (section, why, beginnings) in all {
        rfc.skip(section, why, beginnings)?;
    }
    rfc.skip_section("§9", "it is advice for those who choose what to compress and with which dictionaries, and asks nothing of the format")?;
    rfc.skip_section("§10", "it asks IANA for nothing")
}
