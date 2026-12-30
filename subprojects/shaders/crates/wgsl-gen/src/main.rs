#![forbid(unsafe_code)]
//! `wgsl-gen`: WGSL's grammar, type rules, built-in functions and tables in Lean, from its text (spec 067 FR3).
//!
//! ```text
//! wgsl-gen gen [--check] [--coverage]
//! wgsl-gen coverage --input wgsl=<directory>
//! wgsl-gen units [--open | --partial | --unread] [<unit or heading> …]
//! wgsl-gen mark <file>
//! wgsl-gen agree <lane> [<unit or heading> …]
//! ```
//!
//! `gen` reads the pinned page, and every rule of the grammar, every list of words, every table and every declaration is printed back
//! and compared with the page as it is read. What the words of the tables mean is in `phrasebook.txt`; words that it does not have are
//! an error, and what is prose and has no meaning yet is counted. With `--check` it writes nothing and holds the modules that are there
//! to what it would write. With `--coverage` it lists every cell that is open.
//!
//! `coverage` prints every unit of the text, a JSON object in a line of its own, with what holds it back (spec 004 FR25).
//!
//! `units` prints them for people: a line for each, with its words, or for named ones and those under a heading everything that a second
//! agent reads. `--open` has only those that nothing is tied to, `--partial` those that the library quotes in part, with the words that are
//! missing, and `--unread` those that wait for a second reader. `mark` puts marks into `marks.txt`, from lines `<unit> <mark>`; `agree` says
//! that a lane has read units with what makes them true here (`marks.rs`).
//!
//! Exit status: 0 all is well, 1 something was found, 2 could not run.

mod book;
mod corrections;
mod coverage;
mod examples;
mod grammar;
mod grid;
mod identifiers;
mod lalr;
mod lean;
mod marks;
mod names;
mod page;
mod pattern;
mod phrases;
mod tables;
mod text;
mod tokens;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use anyhow::{Context as _, Result, bail, ensure};
use versions::{DEFAULT_SET, VersionSet, Versions};

use text::{Files, Text};

/// Where the modules go, from the root of the repository.
const OUT: &str = "subprojects/shaders/lean/Shaders/Wgsl/Gen";

/// Whose comments quote the text.
const LIBRARY: &str = "subprojects/shaders/lean/Shaders/Wgsl";

/// Whose definitions a mark can name.
const LEAN: &str = "subprojects/shaders/lean";

/// Where the phrasebook of each version of the text is.
const DATA: &str = "subprojects/shaders/spec-data/wgsl";

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    match run(&arguments) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(1),
        Err(why) => {
            eprintln!("wgsl-gen: {why:#}");
            ExitCode::from(2)
        }
    }
}

/// Run a command at the root of the repository; `false` when it found something wrong.
fn run(arguments: &[String]) -> Result<bool> {
    let (mut is_check, mut is_coverage) = (false, false);
    match arguments.split_first() {
        Some((command, flags)) if command == "gen" => {
            for flag in flags {
                match flag.as_str() {
                    "--check" => is_check = true,
                    "--coverage" => is_coverage = true,
                    _ => bail!("`gen` has no option {flag}"),
                }
            }
        }
        Some((command, _)) if command == "coverage" => return count(arguments),
        Some((command, names)) if command == "units" => return show(names),
        Some((command, [file])) if command == "mark" => return mark(file),
        Some((command, [lane, names @ ..])) if command == "agree" => return agree(lane, names),
        _ => bail!(
            "the commands: gen [--check] [--coverage], coverage --input wgsl=<directory>, units [--open | --partial | --unread] [<unit> …], mark <file>, and agree <lane> [<unit> …]"
        ),
    }
    let versions = Versions::load(Path::new("."))?;
    let set = versions.set(DEFAULT_SET)?;
    let version = set.version("wgsl")?;
    let text = read(&set)?;
    say(version, &text);
    if is_coverage {
        for table in &text.tables.all {
            for open in &table.open {
                println!("open {} {}: {}", table.place, open.column, open.words);
            }
        }
    }
    write(&modules(&text)?, is_check)
}

/// Read the version of a set.
fn read(set: &VersionSet) -> Result<Text> {
    let data = Path::new(DATA).join(set.version("wgsl")?);
    Text::read(&Files {
        page: &set.directory("wgsl")?.join("spec.html"),
        phrasebook: &data.join("phrasebook.txt"),
        corrections: &data.join("corrections.txt"),
        letters: &set.directory("unicode-identifiers")?.join("DerivedCoreProperties.txt"),
    })
}

/// Where the phrasebook, the marks and the readings of the pinned version are, and its units, with what is in `marks.txt` or in the place of it.
fn units_of(versions: &Versions, marked: Option<&str>) -> Result<(PathBuf, Vec<coverage::Read>)> {
    let set = versions.set(DEFAULT_SET)?;
    let data = Path::new(DATA).join(set.version("wgsl")?);
    let page = std::fs::read_to_string(set.directory("wgsl")?.join("spec.html"))?;
    let text = read(&set)?;
    let known = marks::Known::read(Path::new("."), Path::new(LEAN), &modules(&text)?)?;
    let quotations = marks::Quotations::read(Path::new(LIBRARY))?;
    let mut marks = marks::Marks::read(&data, marked, known, quotations)?;
    let units = coverage::units(&page, &text, &mut marks)?;
    for read in &units {
        if let Some(tied) = &read.tied
            && marks.was_read(&read.unit.unit, tied.number)
        {
            eprintln!("wgsl: {} is something else since somebody read it", read.unit.unit);
        }
    }
    Ok((data, units))
}

/// Print the units of the text for `cargo xtask coverage`.
fn count(arguments: &[String]) -> Result<bool> {
    let (inputs, others) = units::inputs(arguments)?;
    let versions = Versions::load(Path::new("."))?;
    let directory = versions.set(DEFAULT_SET)?.directory("wgsl")?;
    let is_asked = matches!(inputs.as_slice(), [(name, own)] if name == "wgsl" && own.canonicalize()? == directory.canonicalize()?);
    ensure!(others == ["coverage"] && is_asked, "the only input is `wgsl={}`", directory.display());
    let (_, all) = units_of(&versions, None)?;
    println!("{}", units::read_line("wgsl", &[("spec.html".to_string(), all.len())].into()));
    for read in all {
        println!("{}", read.unit.line()?);
    }
    Ok(true)
}

/// Whether a unit is one of some, or under one of the headings.
fn is_asked(unit: &str, names: &[&str]) -> bool {
    names.is_empty() || names.iter().any(|name| unit == *name || unit.split('/').next() == Some(name))
}

/// Print units for people.
fn show(arguments: &[String]) -> Result<bool> {
    let (options, names): (Vec<&str>, Vec<&str>) =
        arguments.iter().map(String::as_str).partition(|word| word.starts_with("--"));
    let (_, all) = units_of(&Versions::load(Path::new("."))?, None)?;
    let is_wanted = |read: &coverage::Read| -> Result<bool> {
        Ok(match options[..] {
            [] => true,
            // A table waits for its cells.
            ["--open"] => {
                read.tied.is_none() && !read.unit.waits.is_empty() && read.unit.kind != units::Kind::Table
            }
            ["--partial"] => read.missing.is_some(),
            ["--unread"] => read.tied.as_ref().is_some_and(|tied| !tied.is_read),
            _ => bail!("`units` has no options {options:?}"),
        })
    };
    let mut before = "";
    for read in all.iter().filter(|read| is_asked(&read.unit.unit, &names)) {
        if !is_wanted(read)? {
            continue;
        }
        let state =
            read.unit.excluded.as_ref().map_or_else(|| read.unit.waits.join("; "), |why| format!("({why})"));
        match (&read.tied, &read.missing) {
            (Some(tied), _) if !names.is_empty() => {
                // Many steps of an algorithm have the same Lean.
                let shown = if tied.as_ == before { "the same" } else { tied.as_.as_str() };
                let shown = shown.replace('\n', "\n    ");
                println!("== {}: {state}\n{}\n  → {shown}\n", read.unit.unit, read.says.trim_end());
                before = &tied.as_;
            }
            (_, Some(missing)) if options == ["--partial"] => println!("{}: {missing}", read.unit.unit),
            (tied, _) => println!(
                "{}\t{state}\t{}\t{}",
                read.unit.unit,
                tied.as_ref().and_then(|tied| tied.mark.as_deref()).unwrap_or("-"),
                read.says.split_whitespace().collect::<Vec<_>>().join(" ")
            ),
        }
    }
    Ok(true)
}

/// Put the marks of a file into `marks.txt`. The ones that are there may be wrong by now, and everything that the new ones name has to be there.
fn mark(file: &str) -> Result<bool> {
    let versions = Versions::load(Path::new("."))?;
    let (data, all) = units_of(&versions, Some(""))?;
    let says: Vec<(String, String)> = all.into_iter().map(|read| (read.unit.unit, read.says)).collect();
    let new = std::fs::read_to_string(file).with_context(|| format!("reading {file}"))?;
    let (count, text) = marks::mark(&marks::written(&data)?, &says, &new)?;
    units_of(&versions, Some(&text))?;
    let path = data.join(marks::FILE);
    std::fs::write(&path, text).with_context(|| format!("writing {}", path.display()))?;
    println!("{count} marks");
    Ok(true)
}

/// Say that a lane has read units.
fn agree(lane: &str, names: &[String]) -> Result<bool> {
    let (data, all) = units_of(&Versions::load(Path::new("."))?, None)?;
    let names: Vec<&str> = names.iter().map(String::as_str).collect();
    let read: Vec<(String, u64)> = all
        .iter()
        .filter(|read| is_asked(&read.unit.unit, &names))
        .filter_map(|read| Some((read.unit.unit.clone(), read.tied.as_ref()?)))
        .filter(|(_, tied)| !tied.is_read)
        .map(|(unit, tied)| (unit, tied.number))
        .collect();
    ensure!(!read.is_empty(), "nothing of these waits for a second reader");
    marks::agree(&data, lane, &read, &all.iter().map(|read| read.unit.unit.clone()).collect())?;
    println!("{} units read by {lane}", read.len());
    Ok(true)
}

/// How much was read.
fn say(version: &str, text: &Text) {
    let tables = &text.tables.all;
    let meant: usize = tables.iter().map(|table| table.meant).sum();
    let open: usize = tables.iter().map(|table| table.open.len()).sum();
    let asides: usize = tables.iter().map(|table| table.asides).sum();
    println!(
        "wgsl {version}: {} rules of the grammar, {} of them corrected, and {} reserved words; {} tokens and {} states of the parser, without a conflict",
        text.rules.0,
        text.rules.1,
        text.tokens.reserved.len(),
        text.plain.tokens.len(),
        text.states.len()
    );
    println!(
        "wgsl {version}: {} tables and {} pieces of code, each printed back as it is",
        tables.len(),
        text.codes.len()
    );
    println!(
        "  {meant} cells have a meaning in Lean, {open} are prose that is open, {asides} are notes and references"
    );
    let mut columns: BTreeMap<&str, usize> = BTreeMap::new();
    tables
        .iter()
        .flat_map(|table| &table.open)
        .for_each(|open| *columns.entry(&open.column).or_default() += 1);
    for (column, count) in columns {
        println!("  {count:5} open under {}", if column.is_empty() { "no header" } else { column });
    }
}

/// The modules by the names of their files.
fn modules(text: &Text) -> Result<Vec<(String, String)>> {
    let mut out = vec![
        ("Names.lean".to_string(), lean::names(&text.enumerations, &text.tokens)),
        ("Grammar.lean".to_string(), lean::grammar(&text.plain, &text.grammar, &text.tokens)?),
        ("States.lean".to_string(), lean::states(&text.plain, &text.grammar, &text.tokens, &text.states)?),
        ("Letters.lean".to_string(), lean::letters(&text.letters)),
        ("ExamplesTest.lean".to_string(), lean::examples(&text.examples)),
    ];
    out.extend(text.modules.iter().map(|module| (format!("{}.lean", module.name), lean::tables(module))));
    Ok(out)
}

/// Write the modules, or say which ones are not there as they should be.
fn write(modules: &[(String, String)], is_check: bool) -> Result<bool> {
    let out = Path::new(OUT);
    let there: Vec<PathBuf> = match std::fs::read_dir(out) {
        Ok(entries) => entries.map(|entry| Ok(entry?.path())).collect::<Result<_>>()?,
        Err(_) => vec![],
    };
    let paths: Vec<(PathBuf, &String)> = modules.iter().map(|(name, lean)| (out.join(name), lean)).collect();
    // Lake would build what another version of the text or of this program wrote.
    let old: Vec<&PathBuf> = there.iter().filter(|path| !paths.iter().any(|(own, _)| own == *path)).collect();
    let stale: Vec<&(PathBuf, &String)> = paths
        .iter()
        .filter(|(path, lean)| !std::fs::read_to_string(path).is_ok_and(|own| own == **lean))
        .collect();
    if is_check {
        stale.iter().for_each(|(path, _)| println!("{} is not what the text gives", path.display()));
        old.iter().for_each(|path| println!("{}: nothing of the text gives this", path.display()));
        return Ok(stale.is_empty() && old.is_empty());
    }
    std::fs::create_dir_all(out).with_context(|| format!("creating {OUT}"))?;
    for (path, lean) in &stale {
        std::fs::write(path, lean).with_context(|| format!("writing {}", path.display()))?;
    }
    for path in &old {
        std::fs::remove_file(path).with_context(|| format!("removing {}", path.display()))?;
    }
    println!("{OUT}: {} Lean files, {} changed, {} removed", modules.len(), stale.len(), old.len());
    Ok(true)
}
