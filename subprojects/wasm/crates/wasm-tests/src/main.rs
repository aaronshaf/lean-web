#![forbid(unsafe_code)]
//! The suites of WebAssembly (spec 016 FR8): `wasm-tests <suite> …`, as `cargo xtask conformance wasm/<suite>` calls it.

mod pattern;
mod script;
mod scripts;
mod words;

use std::process::ExitCode;

use scripts::{CORE, CUSTOM, LEGACY, PROPOSALS, THREADS};

fn main() -> ExitCode {
    conformance::main(&[&CORE, &CUSTOM, &LEGACY, &PROPOSALS, &THREADS])
}
