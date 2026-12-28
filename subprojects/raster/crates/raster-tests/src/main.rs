#![forbid(unsafe_code)]
//! The rasterizer of spec 065 against browsers: `raster-tests compare <browser> …`, as `cargo xtask differential
//! raster/<browser>` calls it.

mod compare;
mod random;
mod scene;
mod shapes;
mod shrink;
mod sides;

use std::process::ExitCode;

fn main() -> ExitCode {
    let mut arguments = std::env::args().skip(1).peekable();
    if arguments.next_if(|first| first == "compare").is_some() {
        return compare::main(arguments);
    }
    eprintln!("raster-tests compare <browser> …");
    ExitCode::from(2)
}
