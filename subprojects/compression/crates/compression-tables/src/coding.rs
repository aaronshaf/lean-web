//! RFC 9659, for what it says formally (spec 062 FR1, FR16): the largest window of the content coding `zstd`.

use anyhow::{Result, ensure};
use rfc_text::phrases::number;
use rfc_text::reading::Reading;

use crate::lean::Module;

/// The Lean file, by its name in the directory. "KB" and "MB" are those of RFC 8878, whose least window, "1 KB", has 1,024 bytes.
pub fn file(text: &str) -> Result<(String, String)> {
    let mut rfc = Reading::new(text);
    let about = "The window of the content coding of HTTP (RFC 9659 §3, §5.1).";
    let mut out = Module::new("Zstd", "Coding", "9659", about);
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
    let limits =
        "The minimum Window_Size is {n} KB. The maximum Window_Size is (1<<{n}) + {n}*(1<<{n}) bytes";
    let [least, a, b, c] = rfc.numbers::<4>("1", limits)?;
    out.define("leastWindow", "\"The minimum Window_Size is 1 KB\" (§1).", "Nat", least << 10);
    out.define(
        "mostWindow",
        "\"The maximum Window_Size is (1<<41) + 7*(1<<38) bytes\" (§1).",
        "Nat",
        format!("(1 <<< {a}) + {b} * (1 <<< {c})"),
    );
    rfc.end()?;
    Ok(out.file())
}
