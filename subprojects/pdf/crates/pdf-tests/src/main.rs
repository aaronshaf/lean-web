#![forbid(unsafe_code)]
//! The suites of PDF (spec 070 FR21): `cargo xtask conformance pdf/<suite>`, and `pdf-tests compare <name> …`, as `cargo xtask differential pdf/<name>`
//! calls it.

mod encryption;
mod files;
mod itu;
mod jbig2;
mod objects;

use std::process::ExitCode;

fn main() -> ExitCode {
    let mut arguments = std::env::args().skip(1).peekable();
    if arguments.next_if(|first| first == "compare").is_some() {
        return jbig2::main(arguments);
    }
    conformance::main(&[&encryption::Encryption, &files::Files, &itu::Itu])
}
