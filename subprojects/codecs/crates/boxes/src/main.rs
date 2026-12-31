#![forbid(unsafe_code)]
//! `boxes`: the classes by which ISO/IEC 14496-12 and the binding of AV1 to it say what stands in the boxes of a file, as Lean (spec 068 FR1; spec 003 FR8).
//!
//! - `gen` writes the modules from the texts, and `gen --check` compares them.
//! - `show <text> [<section> …]` prints the pieces of code, for the eyes of whoever has the text.

use std::path::Path;
use std::process::ExitCode;

use anyhow::{Context as _, Result, bail};
use boxes::texts::{Text, generate};
use versions::{DEFAULT_SET, Versions};

const TEXTS: &[Text] = &[
    Text {
        input: "iso14496-12",
        module: "Iso14496_12",
        files: &["iso14496-12.pdf"],
        title: "ISO/IEC 14496-12, the ISO base media file format",
    },
    Text {
        input: "av1-isobmff",
        module: "Av1Isobmff",
        files: &["index.html"],
        title: "AV1 Codec ISO Media File Format Binding",
    },
];

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    match run(&arguments.iter().map(String::as_str).collect::<Vec<_>>()) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(why) => {
            eprintln!("boxes: {why:#}");
            ExitCode::from(2)
        }
    }
}

/// Run a command at the root of the repository; `false` when it found something wrong.
fn run(arguments: &[&str]) -> Result<bool> {
    let versions = Versions::load(Path::new("."))?;
    let set = versions.set(DEFAULT_SET)?;
    let gen_ = |is_check| {
        generate(
            TEXTS,
            &set,
            include_str!("corrections.txt"),
            "Mp4.Gen",
            Path::new("subprojects/codecs/lean/Mp4/Gen"),
            is_check,
        )
    };
    match arguments {
        ["gen"] => gen_(false),
        ["gen", "--check"] => gen_(true),
        ["show", input, sections @ ..] => {
            let own = TEXTS.iter().find(|own| own.input == *input).context("no such text")?;
            for piece in own
                .pieces(&set)?
                .iter()
                .filter(|own| sections.is_empty() || sections.contains(&&*own.section))
            {
                println!("## {}\n{}", piece.section, piece.source);
            }
            Ok(true)
        }
        _ => bail!("the commands are `gen [--check]` and `show <text> [<section> …]`"),
    }
}
