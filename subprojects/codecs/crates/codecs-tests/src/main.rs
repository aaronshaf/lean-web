#![forbid(unsafe_code)]
//! The suites of codecs: `cargo xtask conformance codecs/<suite>`.

mod av1;
mod frames;
mod ivf;
mod meson;
mod notation;

use std::process::ExitCode;

fn main() -> ExitCode {
    conformance::main(&[&notation::Notation, &av1::Av1, &frames::VP8, &frames::VP9])
}
