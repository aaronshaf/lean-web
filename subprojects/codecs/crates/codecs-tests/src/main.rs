#![forbid(unsafe_code)]
//! The suites of codecs: `cargo xtask conformance codecs/<suite>`; and FFmpeg, which `cargo xtask examples <text> --ask` asks for the answers of examples.

mod av1;
mod examples;
mod ffmpeg;
mod frames;
mod ivf;
mod meson;
mod notation;

use std::process::ExitCode;

fn main() -> ExitCode {
    conformance::examples::main(
        &[&notation::Notation, &av1::Av1, &frames::VP8, &frames::VP9, &examples::Examples],
        &|source| Ok(Box::new(ffmpeg::Ffmpeg::of(source)?)),
    )
}
