//! RFC 9659, for what it says formally (spec 062 FR1, FR16): the largest window of the content coding `zstd`.

use anyhow::{Result, ensure};
use rfc_text::phrases::number;
use rfc_text::reading::Reading;

use crate::lean::Module;
use crate::reasons::*;

/// The Lean file, by its name in the directory. "KB" and "MB" are those of RFC 8878, whose least window, "1 KB", has 1,024 bytes.
pub fn files(rfc: &mut Reading) -> Result<Vec<(String, String)>> {
    let about = "The window of the content coding of HTTP (RFC 9659 §3, §5.1).";
    let mut out = Module::new("Zstd", "Coding", "9659", about);
    // What it says of encoders waits for one (`left_out`).
    let sentence = "when using the \"{w} content coding, decoders MUST support a Window_Size of up to and including {n} MB, and encoders \
                    MUST NOT generate frames requiring a Window_Size larger than {n} MB";
    let values = rfc.says("3", sentence)?;
    let name = values[0].trim_end_matches('"');
    let megabytes = number(&values[1])?;
    ensure!(megabytes == number(&values[2])?, "encoders have another limit than decoders");
    let again = rfc.says("5.1", "Name: {w} Description: A stream of bytes compressed using the Zstandard protocol with a Window_Size of \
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
    let values = rfc.says("1", limits)?;
    let own: Vec<u64> = values[..4].iter().map(|value| number(value)).collect::<Result<_>>()?;
    let [least, a, b, c] = own[..] else { unreachable!("four numbers") };
    // In hundredths, as the text has two digits behind the point.
    let terabytes = number(&values[4].replace('.', ""))?;
    ensure!(((1 << a) + b * (1 << c)) * 100 == terabytes << 40, "the largest window is not {} TB", values[4]);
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
        "1",
        REFERS,
        &["Zstandard, or \"zstd\"", "[RFC8878], Section 3.1.1.1.2 recommends", "However, it imposes"],
    )?;
    rfc.skip(
        "1",
        REASONS,
        &[
            "Larger Window_Size values",
            "To protect against unreasonable memory usage",
            "This causes failures to decode",
            "This document updates [RFC8878]",
        ],
    )?;
    rfc.skip("2", NAMES, &["The key words"])?;
    rfc.skip("3", COMPRESSOR, &["To ensure interoperability"])?;
    rfc.skip("4", REFERS, &["This document introduces no new"])?;
    rfc.skip("5.1", INTRODUCES, &["This document updates the following entry"])
}
