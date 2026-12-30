#![forbid(unsafe_code)]
//! The suites of WebAssembly (spec 016 FR8): `wasm-tests <suite> …`, as `cargo xtask conformance wasm/<suite>` calls it.

mod core;
mod pattern;
mod script;
mod words;

use std::process::ExitCode;

fn main() -> ExitCode {
    conformance::main(&[&core::Core])
}
