#![forbid(unsafe_code)]
//! WebGPU's conformance suite, for what it asks of shaders (spec 067 FR15): `shaders-tests cts …`, as `cargo xtask conformance shaders/cts` calls it; and the suite `profiles`, which holds the
//! profiles of browsers to the cases of `tests/profiles/wgsl/` (spec 004 FR20). `shaders-tests compare second-decoder …`, as `cargo xtask differential shaders/second-decoder` calls it, holds the
//! compressed textures to decoders that are read from the same text by somebody else (spec 067 FR8).
//!
//! `shaders-tests show <case> …` runs some of its cases one by one, and prints each question of the case, the answer of the Lean program, and what the suite says at the end.

mod cts;
mod decoder;
mod profiles;

use std::process::ExitCode;

fn main() -> ExitCode {
    let mut arguments = std::env::args().skip(1).peekable();
    if arguments.next_if(|first| first == "show").is_some() {
        return match arguments.try_for_each(|case| cts::show(&case)) {
            Ok(()) => ExitCode::SUCCESS,
            Err(why) => {
                eprintln!("{why:#}");
                ExitCode::from(2)
            }
        };
    }
    if arguments.next_if(|first| first == "compare").is_some() {
        return decoder::main(arguments);
    }
    conformance::main(&[&cts::Cts::default(), &profiles::Profiles])
}
