#![forbid(unsafe_code)]
//! The suites of codecs: `cargo xtask conformance codecs/<suite>`.

mod av1;
mod ivf;
mod meson;
mod notation;
mod vp8;

use std::process::ExitCode;

fn main() -> ExitCode {
    conformance::main(&[&notation::Notation, &av1::Av1, &vp8::Vp8])
}
