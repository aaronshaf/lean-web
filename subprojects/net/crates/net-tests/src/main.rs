#![forbid(unsafe_code)]
//! The network protocols of spec 069 against programs that others have written.
//!
//! `net-tests compare <comparison> …` runs a comparison, as `cargo xtask differential net/<comparison>` calls it. `openssl` is that of TLS: its client here against
//! the server that Node has from OpenSSL, and beside Node's own client.

mod case;
mod compare;
mod sides;

use std::process::ExitCode;

fn main() -> ExitCode {
    let mut arguments = std::env::args().skip(1).peekable();
    if arguments.next_if(|first| first == "compare").is_some() {
        return compare::main(arguments);
    }
    eprintln!("net-tests compare <comparison> …");
    ExitCode::from(2)
}
