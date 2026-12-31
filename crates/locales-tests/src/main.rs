#![forbid(unsafe_code)]
//! The data of every locale, held to what ECMA-402 asks of them (spec 017 FR4).
//!
//! `locales-tests locales …` runs the suite, as `cargo xtask conformance locales` calls it.

mod locales;

use std::process::ExitCode;

fn main() -> ExitCode {
    conformance::main(&[&locales::Locales])
}
