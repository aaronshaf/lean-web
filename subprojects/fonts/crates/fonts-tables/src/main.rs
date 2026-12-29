#![forbid(unsafe_code)]
//! `fonts-tables gen [--check]`: the structures and the tables of numbers of the OpenType specification, as Lean (spec 064 FR23; spec 003
//! FR8). The rows come from the pages in `external/opentype/` each time, for nothing of the pages may be in the repository; what they say
//! in prose is in `prose.txt`, in our own words. The suites `fonts/structures` and `fonts/values` compare what the modules say with the
//! pages again.

mod lean;
mod model;
mod prose;
mod rows;

use std::path::Path;
use std::process::ExitCode;

use anyhow::{Context as _, Result, bail, ensure};
use fonts_pages::Page;
use versions::{DEFAULT_SET, Versions};

/// Where the modules are, from the root of the repository.
const OUT: &str = "subprojects/fonts/lean/Fonts/Gen/";

const PROSE: &str = include_str!("prose.txt");

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    match run(&arguments) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(why) => {
            eprintln!("fonts-tables: {why:#}");
            ExitCode::from(2)
        }
    }
}

/// Run a command at the root of the repository; `false` when it found something wrong.
fn run(arguments: &[String]) -> Result<bool> {
    let is_check = match arguments.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        ["gen"] => false,
        ["gen", "--check"] => true,
        _ => bail!("the command is `fonts-tables gen [--check]`"),
    };
    let versions = Versions::load(Path::new("."))?;
    let directory = versions.set(DEFAULT_SET)?.directory("opentype")?;
    ensure!(
        directory.is_dir(),
        "{} is not there. `cargo xtask fetch` brings it as long as its server has these pages; then somebody who has them does",
        directory.display()
    );
    let modules = modules(&fonts_pages::pages(&directory)?, PROSE)?;
    let out = Path::new(OUT);
    if is_check {
        let is_written = |(name, text): &&(String, String)| {
            std::fs::read_to_string(out.join(name)).is_ok_and(|written| written == *text)
        };
        let wrong: Vec<_> = modules.iter().filter(|module| !is_written(module)).collect();
        wrong.iter().for_each(|(name, _)| eprintln!("{OUT}{name} is not what `fonts-tables gen` writes"));
        return Ok(wrong.is_empty());
    }
    std::fs::create_dir_all(out)?;
    for (name, text) in &modules {
        std::fs::write(out.join(name), text).with_context(|| format!("writing {OUT}{name}"))?;
    }
    println!("fonts-tables: {} modules written", modules.len());
    Ok(true)
}

/// The modules, by their names, from the pages and from what is said of them by hand.
fn modules(pages: &[Page], prose: &str) -> Result<Vec<(String, String)>> {
    let all = model::library(&prose::prose(prose)?, &rows::of_structures(pages), &rows::of_numbers(pages))?;
    let own = all.iter().filter(|own| !own.items.is_empty());
    let mut modules: Vec<_> = own.map(|own| (format!("{}.lean", own.name), lean::module(own))).collect();
    modules.push(("Numbers.lean".to_string(), lean::numbers(&all)));
    modules.push(("Index.lean".to_string(), lean::index(&all)));
    Ok(modules)
}

#[cfg(test)]
mod tests {
    use super::*;

    const PAGE: &str = "# aaaa\n\n*Header, version 1.0*\n\n| Type | Name | Description |\n|---|---|---|\n\
        | uint16 | majorVersion | |\n| uint16 | minorVersion | |\n| uint16 | setCount | |\n\
        | Offset16 | setOffsets[setCount] | Offsets to Set tables, from beginning of aaaa table. |\n\n\
        *Header, version 1.1*\n\n| Type | Name | Description |\n|---|---|---|\n\
        | uint16 | majorVersion | |\n| uint16 | minorVersion | |\n| uint16 | setCount | |\n\
        | Offset16 | setOffsets[setCount] | Offsets to Set tables, from beginning of aaaa table. |\n\
        | Offset32 | dataOffset | Offset to the data, from beginning of aaaa table (may be NULL). |\n\n\
        *SetFormat1 table*\n\n| Type | Name | Description |\n|---|---|---|\n| uint16 | format | |\n\
        | EntryRecord | entries[count] | |\n\n\
        *SetFormat2 table*\n\n| Type | Name | Description |\n|---|---|---|\n| uint16 | format | |\n| Tag | (reserved) | |\n\n\
        *EntryRecord*\n\n| Type | Name | Description |\n|---|---|---|\n| uint16 | flags | |\n\
        | Offset16 | entryOffset | Offset to Entry table, from beginning of the Set table. |\n\n\
        *Entry table*\n\n| Type | Name | Description |\n|---|---|---|\n| uint8 | end | |\n\n\
        ## Flags\n\n| Mask | Name |\n|---|---|\n| 0x01 | Is wide |\n| 0xFE | Reserved |\n";

    const SAID: &str = "module Aaaa in Fonts.Aaaa\n> # A table\nwords \"data\" = \"data\"\n\n\
        aaaa | Header, version 1.0\naaaa | Header, version 1.1\n  name Header\n  > The start.\n\n\
        formats Set by uint16\n  > A set.\n\n\
        aaaa | SetFormat1 table\n  > One kind.\n  entries count length / 4\n\naaaa | SetFormat2 table\n\n\
        aaaa | EntryRecord\n  entryOffset if flags = 1\n  flags > What it has.\n\naaaa | Entry table\n\n\
        aaaa | Flags\n  numbers Flag\n  0x01 > In both directions.\n";

    const MODULE: &str = r#"
record Entry in "aaaa" "Entry table" where
  end_ "end" : uint8

record EntryRecord (table : Bytes) in "aaaa" "EntryRecord" where
  /-- What it has. -/
  flags : uint16
  entryOffset : Offset16 → Entry from table if (flags = 1)

/-- One kind. -/
record SetFormat1 (length : Nat) in "aaaa" "SetFormat1 table" where
  format : uint16
  entries "entries[count]" : EntryRecord(here)[length / 4]

record SetFormat2 in "aaaa" "SetFormat2 table" where
  format : uint16
  reserved "(reserved)" : Tag

/-- A set. -/
variants Set (length : Nat) by uint16 where
  | 1 => format1 : SetFormat1(length)
  | 2 => format2 : SetFormat2

/-- The start. -/
record Header (length : Nat) in "aaaa" "Header, version 1.0" to setOffsets,
    "aaaa" "Header, version 1.1" where
  majorVersion : uint16
  minorVersion : uint16
  setCount : uint16
  setOffsets : Offset16[setCount] → Set(length)
  dataOffset : Offset32 → "data" if (minorVersion ≥ 1)

end Fonts.Aaaa
"#;

    fn written(page: &str, said: &str) -> Result<Vec<(String, String)>> {
        modules(&[fonts_pages::page("aaaa", page)], said)
    }

    /// spec 064 FR23: what a page has of structures and of numbers is Lean with what is said by hand: an offset with its target and its
    /// start, what a structure needs of the one that it is in, the fields of a later version, formats by their names, and names that Lean
    /// has for itself.
    #[test]
    fn pages_become_lean() {
        let modules = written(PAGE, SAID).unwrap();
        let of =
            |name: &str| modules.iter().find(|(own, _)| own == name).map(|(_, text)| text.as_str()).unwrap();
        let own = of("Aaaa.lean").split_once("namespace Fonts.Aaaa\n").unwrap().1;
        assert_eq!(own, MODULE);
        let numbers = of("Numbers.lean").split_once("namespace Fonts.Aaaa\n").unwrap().1;
        assert_eq!(
            numbers,
            "\ntable_of Flag in \"aaaa\" \"Flags\" where\n  /-- In both directions. -/\n  isWide \"Is wide\" := 0x01\n  \
             reserved \"Reserved\" := 0xFE\n\nend Fonts.Aaaa\n"
        );
        let index = of("Index.lean");
        assert_eq!(index.matches(".layouts").count(), 5);
        assert_eq!(index.matches("Fonts.Aaaa.Flag.tables").count(), 1);
    }

    /// spec 064 FR23: nothing is left out without a word, and nothing is guessed: a structure or a table of numbers that nobody says anything
    /// of, words of an offset that lead to nothing known, a start that is not said to be this structure, and lines that say nothing.
    #[test]
    fn what_is_not_said_is_refused() {
        let refused = |page: &str, said: &str| format!("{:#}", written(page, said).unwrap_err());
        for (from, to, why) in [
            ("aaaa | Entry table\n\n", "", "says nothing of aaaa | Entry table"),
            ("words \"data\" = \"data\"\n", "", "`data` is nothing known here"),
            ("aaaa | Entry table", "aaaa | Entry", "Entry"),
            ("  entries count", "  entry count", "no field `entry`"),
            ("  0x01 > In both", "  0x02 > In both", "no row `0x02`"),
            (
                "entryOffset if flags",
                "entryOffset when flags",
                "`when` is nothing that can be said of a field",
            ),
        ] {
            assert_eq!(SAID.matches(from).count(), 1, "{from}");
            let why_not = refused(PAGE, &SAID.replace(from, to));
            assert!(why_not.contains(why), "{from}: {why_not}");
        }
        let other = PAGE.replace(
            "Offsets to Set tables, from beginning of aaaa table",
            "Offsets to Set tables, from beginning of bbbb table",
        );
        assert!(refused(&other, SAID).contains("counts from `bbbb table`, which is not said to be this"));
    }
}
