#![forbid(unsafe_code)]
//! `wasm-texts`: the units of WebAssembly's texts beside the core (spec 016 FR4). Its commands are those of every reader (`units::run`).

use anyhow::Result;

fn main() -> Result<()> {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    units::run(env!("CARGO_PKG_NAME"), &arguments, |inputs, _| wasm_texts::texts::read(inputs))
}
