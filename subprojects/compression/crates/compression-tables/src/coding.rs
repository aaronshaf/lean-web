//! RFC 9659, for what it says formally (spec 062 FR1, FR16): the largest window of the content coding `zstd`.

use anyhow::{Result, ensure};
use rfc_text::phrases::number;
use rfc_text::reading::Reading;

use crate::lean::Module;
use crate::ranges::hundredths;
use crate::reasons::*;

/// The Lean file, by its name in the directory. "KB" and "MB" are those of RFC 8878, whose least window, "1 KB", has 1,024 bytes.
pub fn files(rfc: &mut Reading) -> Result<Vec<(String, String)>> {
    let about = "The window of the content coding of HTTP (RFC 9659 §3, §5.1).";
    let mut out = Module::new("Zstd", "Coding", "9659", about);
    let sentence = "when using the \"{w} content coding, decoders MUST support a Window_Size of up to and including {n} MB,";
    let values = rfc.says("§3", sentence)?;
    let name = values[0].trim_end_matches('"');
    let megabytes = number(&values[1])?;
    let again = rfc.says("§5.1", "Name: {w} Description: A stream of bytes compressed using the Zstandard protocol with a Window_Size of \
                                 not more than {n} MB. Reference: This document and [RFC8878]")?;
    ensure!(again[0] == name && number(&again[1])? == megabytes, "§5.1 registers another coding: {again:?}");
    out.define("coding", "The name of the content coding (§5.1).", "String", format!("\"{name}\""));
    let about = format!(
        "\"a Window_Size of up to and including {megabytes} MB\" (§3), which is what decoders of the coding must support."
    );
    out.define("mostCodingWindow", &about, "Nat", megabytes << 20);
    // What §1 says of the window is what RFC 8878 says.
    let limits = "The minimum Window_Size is {n} KB. The maximum Window_Size is (1<<{n}) + {n}*(1<<{n}) bytes, where \"<<\" denotes a \
                  bitwise left shift, which is {w} TB.";
    let values = rfc.says("§1", limits)?;
    let own: Vec<u64> = values[..4].iter().map(|value| number(value)).collect::<Result<_>>()?;
    let [least, a, b, c] = own[..] else { unreachable!("four numbers") };
    ensure!(
        ((1 << a) + b * (1 << c)) * 100 == hundredths(&values[4])? << 40,
        "the largest window is not {} TB",
        values[4]
    );
    out.define("leastWindow", "\"The minimum Window_Size is 1 KB\" (§1).", "Nat", least << 10);
    out.define(
        "mostWindow",
        "\"The maximum Window_Size is (1<<41) + 7*(1<<38) bytes\" (§1).",
        "Nat",
        format!("(1 <<< {a}) + {b} * (1 <<< {c})"),
    );
    left_out(rfc)?;
    Ok(vec![out.file()])
}

/// What the text says and the library does not.
fn left_out(rfc: &mut Reading) -> Result<()> {
    rfc.skip(
        "§1",
        REFERS,
        &["Zstandard, or \"zstd\"", "[RFC8878], Section 3.1.1.1.2 recommends", "However, it imposes"],
    )?;
    rfc.skip(
        "§1",
        REASONS,
        &[
            "Larger Window_Size values",
            "To protect against unreasonable memory usage",
            "This causes failures to decode",
            "This document updates [RFC8878]",
        ],
    )?;
    rfc.skip("§2", NAMES, &["The key words"])?;
    rfc.skip("§4", REFERS, &["This document introduces no new"])?;
    rfc.skip("§5.1", INTRODUCES, &["This document updates the following entry"])
}

/// RFC 9842, for its sections 4 and 5: the headers and the windows of `dcb` and `dcz`. The other sections are about HTTP (spec 069).
pub fn dictionaries(rfc: &mut Reading) -> Result<Vec<(String, String)>> {
    let mut brotli =
        Module::new("Brotli", "Coding", "9842", "The content coding `dcb` of HTTP (RFC 9842 §4).");
    let mut zstd =
        Module::new("Zstd", "DictionaryCoding", "9842", "The content coding `dcz` of HTTP (RFC 9842 §5).");
    for (section, name, what, out) in [
        ("§4", "dcb", "Dictionary-Compressed Brotli", &mut brotli),
        ("§5", "dcz", "Dictionary-Compressed Zstandard", &mut zstd),
    ] {
        let said = rfc.says(section, "The \"{w} content encoding identifies a resource that is a")?;
        ensure!(said[0].trim_end_matches('"') == name, "{section} is about {said:?}");
        let about = format!("The name of the content coding \"{what}\" ({section}).");
        out.define(name, &about, "String", format!("\"{name}\""));
    }
    let [header, hash] = {
        let [count, bytes] =
            rfc.numbers::<2>("§4", "The header consists of a fixed {n}-byte sequence and a {n}-byte hash of the external dictionary that was used.")?;
        [count + bytes, bytes]
    };
    let [most] = rfc.numbers::<1>(
        "§4",
        "The Shared Brotli stream is created using the referenced external dictionary and a compression window that is at most {n} MB in size.",
    )?;
    let [size] = rfc.numbers::<1>("§4", "The {n}-byte fixed header is as follows:")?;
    let magic = rfc.numbers::<5>("§4", "Magic_Number: {n} fixed bytes -- {n}, {n}, {n}, {n}.")?;
    let [digest] =
        rfc.numbers::<1>("§4", "SHA_256_Hash: {n} bytes. SHA-256 hash digest of the dictionary [SHA-256].")?;
    ensure!(
        size == header && digest == hash && magic[0] + hash == header,
        "the header of `dcb` has {size} bytes"
    );
    brotli.define("dcbMagic", "Magic_Number (§4).", "List UInt8", hexadecimal(&magic[1..])?);
    brotli.define("dictionaryHashBytes", "How many bytes SHA_256_Hash has (§4).", "Nat", hash);
    let [again] = rfc.numbers::<1>(
        "§4",
        "Clients that announce support for dcb content encoding MUST be able to decompress resources that were compressed with a window size of \
         up to {n} MB.",
    )?;
    ensure!(again == most, "a window of {again} MB, and not of {most}");
    brotli.define(
        "dcbWindow",
        "\"a compression window that is at most 16 MB in size\" (§4).",
        "Nat",
        most << 20,
    );

    let [size] =
        rfc.numbers::<1>("§5", "stream is a binary stream that starts with a {n}-byte fixed header")?;
    let [header, count, hash] = rfc.numbers::<3>(
        "§5",
        "The {n}-byte header consists of a fixed {n}-byte sequence followed by the {n}-byte SHA-256 hash of the external dictionary that was used to \
         compress the resource:",
    )?;
    let magic =
        rfc.numbers::<9>("§5", "Magic_Number: {n} fixed bytes -- {n}, {n}, {n}, {n}, {n}, {n}, {n}, {n}.")?;
    let [digest] =
        rfc.numbers::<1>("§5", "SHA_256_Hash: {n} bytes. SHA-256 hash digest of the dictionary [SHA-256].")?;
    ensure!(
        size == header && magic[0] == count && count + hash == header && digest == hash,
        "the header of `dcz` has {size} bytes"
    );
    zstd.define("dczMagic", "Magic_Number (§5).", "List UInt8", hexadecimal(&magic[1..])?);
    let frame = "The {n}-byte header is a Zstandard skippable frame (little-endian {n}) with a {n}-byte length (little-endian {n}) that is \
                 compatible with existing Zstandard decoders.";
    let [size, first, length, second] = rfc.numbers::<4>("§5", frame)?;
    let bytes: Vec<u64> =
        (0..4).map(|i| first >> (8 * i) & 255).chain((0..4).map(|i| second >> (8 * i) & 255)).collect();
    ensure!(
        size == header && length == hash && second == hash && bytes == magic[1..],
        "the header of `dcz` is no skippable frame"
    );
    let said = rfc.says(
        "§5",
        "Clients that announce support for dcz content encoding MUST be able to decompress resources that were compressed with a window size of \
         at least {n} MB or {w} times the size of the dictionary, whichever is greater, up to a maximum of {n} MB.",
    )?;
    let (least, times, most) = (number(&said[0])?, hundredths(&said[1])?, number(&said[2])?);
    zstd.define("leastDczWindow", "\"a window size of at least 8 MB\" (§5).", "Nat", least << 20);
    let about = "\"1.25 times the size of the dictionary\" (§5), in hundredths.";
    zstd.define("dczWindowHundredths", about, "Nat", times);
    zstd.define("mostDczWindow", "\"up to a maximum of 128 MB\" (§5).", "Nat", most << 20);
    let said = rfc.says("§5", "Using a compression window that is {w} times the size of the dictionary allows for full delta compression of resources")?;
    ensure!(hundredths(&said[0])? == times, "another window is good for {said:?}");
    rfc.skip("§4", REASONS, &["With Brotli compression, the full"])?;
    rfc.skip(
        "§5",
        REASONS,
        &["With Zstandard compression, the full", "Beyond that point", "Using a compression window that is"],
    )?;
    others(rfc)?;
    Ok(vec![brotli.file(), zstd.file()])
}

/// Bytes, each written with two digits.
fn hexadecimal(bytes: &[u64]) -> Result<String> {
    ensure!(bytes.iter().all(|byte| *byte < 256), "{bytes:?} are no bytes");
    Ok(crate::lean::list(&bytes.iter().map(|byte| format!("0x{byte:02X}")).collect::<Vec<_>>(), 16))
}

/// The sections that spec 069 has.
fn others(rfc: &mut Reading) -> Result<()> {
    let names: Vec<String> = rfc
        .sections()
        .iter()
        .filter(|section| {
            !["4", "5"].contains(&section.name.as_str())
                && !section.paragraphs.is_empty()
                && !rfc_text::units::is_apart(section)
        })
        .map(|section| format!("§{}", section.name))
        .collect();
    for name in names {
        rfc.skip_section(&name, OF_NET)?;
    }
    Ok(())
}
