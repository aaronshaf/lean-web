#![forbid(unsafe_code)]
//! `wasm-gen`: the core language of WebAssembly, from its source in SpecTec (spec 016 FR1).
//!
//! ```text
//! wasm-gen gen [--check] [--coverage] [--times]
//! wasm-gen coverage --input wasm=<directory>
//! wasm-gen source <file>
//! ```
//!
//! `gen` reads the source and writes the language in Lean, a module for each file, unless nothing has changed since the
//! last time. With `--check` it writes nothing: it holds the modules that are there to what it would write, and what it read
//! to what the official tool says of the same source. With `--coverage` it lists every definition that is not generated,
//! with the reason.
//!
//! `coverage` prints every unit of the text, a JSON object in a line of its own, with what holds it back (spec 004 FR25).
//!
//! `source` prints a file of the source as `gen` reads it: with its corrections, and with the clauses that come from the document.
//!
//! Exit status: 0 all is well, 1 something was found, 2 could not run.

mod corrections;
mod coverage;
mod formulas;
mod given;
mod lean;
mod marks;
mod numerics;
mod official;
mod source;
mod written;

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use anyhow::{Context, Result, anyhow, bail, ensure};
use versions::Versions;

use coverage::Unit;
use lean::{Examples, Generated, Noticed, Of, Status};
use marks::Marked;
use source::Source;
use written::Written;

/// Where the generated modules are.
const OUT: &str = "subprojects/wasm/lean/Wasm/Gen";

/// Where the corrections of each version of the source are.
const CORRECTIONS: &str = "subprojects/wasm/spec-data/wasm";

/// Where `gen` keeps a hash of what it read and wrote.
const RECORD: &str = "target/wasm-gen/written.txt";

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    // The evaluator goes as deep as values are nested.
    let run = std::thread::Builder::new().stack_size(lean::STACK).spawn(move || run(&args));
    match run.map_err(anyhow::Error::from).and_then(|t| t.join().map_err(|_| anyhow!("it panicked"))?) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(1),
        Err(e) => {
            eprintln!("wasm-gen: {e:#}");
            ExitCode::from(2)
        }
    }
}

/// Run a command; `false` when it found something wrong.
fn run(args: &[String]) -> Result<bool> {
    if let [command, file] = args
        && command == "source"
    {
        let versions = Versions::load(Path::new("."))?;
        let latest = versions.set(versions::DEFAULT_SET)?;
        let corrections = Path::new(CORRECTIONS).join(latest.version("wasm")?).join("corrections.txt");
        let texts = Source::completed(&latest.directory("wasm")?, &read_corrections(&corrections)?)?;
        let found = texts.iter().find(|(path, _)| path.rsplit('/').next() == Some(file));
        print!("{}", found.with_context(|| format!("the source has no file {file}"))?.1);
        return Ok(true);
    }
    let (mut check, mut coverage, mut times) = (false, false, false);
    match args {
        [command, flags @ ..] if command == "gen" => {
            for flag in flags {
                match flag.as_str() {
                    "--check" => check = true,
                    "--coverage" => coverage = true,
                    "--times" => times = true,
                    _ => bail!("`gen` has no option {flag}"),
                }
            }
        }
        [command, input, directory] if command == "coverage" && input == "--input" => {
            let directory = directory.strip_prefix("wasm=").context("the input is wasm=<directory>")?;
            return show_units(Path::new(directory));
        }
        [command, rest @ ..] if command == "units" => {
            let (flags, names): (Vec<&str>, Vec<&str>) =
                rest.iter().map(String::as_str).partition(|word| word.starts_with("--"));
            ensure!(flags.iter().all(|flag| *flag == "--lean"), "`units` has no other option than --lean");
            let (units, _, marked) = marked_units(&latest_input()?)?;
            marked.print(&units, &names, !flags.is_empty())?;
            return Ok(true);
        }
        [command, by, lane, names @ ..] if command == "read" && by == "--by" && !names.is_empty() => {
            let (units, _, mut marked) = marked_units(&latest_input()?)?;
            let names: Vec<&str> = names.iter().map(String::as_str).collect();
            println!("{} read", marked.second(&units, lane, &names)?);
            return Ok(true);
        }
        _ => bail!(
            "the commands: gen [--check] [--coverage] [--times], coverage --input wasm=<directory>, source <file>, units [--lean] \
             [<unit>...], and read --by <lane> <unit>...; units are named by how they start"
        ),
    }
    let versions = Versions::load(Path::new("."))?;
    let latest = versions.set(versions::DEFAULT_SET)?;
    let directory = latest.directory("wasm")?;
    let version = latest.version("wasm")?;
    let mut from = written::files(&directory.join(source::FILES))?;
    let corrections = Path::new(CORRECTIONS).join(version).join("corrections.txt");
    from.push(corrections.clone());
    from.push(directory.join(numerics::PAGE));
    from.push(std::env::current_exe().context("finding this program")?);
    let written = Written::new(from, Path::new(OUT), Path::new(RECORD))?;
    if !check && !coverage && !times && written.is_current()? {
        println!("wasm {version}: {OUT} is what this program wrote from the same source");
        return Ok(true);
    }
    let corrections = read_corrections(&corrections)?;
    let source = Source::read(&directory, &corrections)?;
    println!("wasm {version}: {} corrections", corrections.len());
    let again = || Source::read(&directory, &corrections);
    // What the official tool says is compared at the same time. It reads the source as it is written, without the corrections.
    let compare = || {
        let written = Source::written(&directory)?;
        official::check(&written, &directory).context("comparing with the official tool")
    };
    let (generated, official) = std::thread::scope(|scope| {
        let official =
            check.then(|| std::thread::Builder::new().stack_size(lean::STACK).spawn_scoped(scope, compare));
        let generated = lean::generate(&source, &again, check || coverage).context("writing Lean");
        let official =
            official.map(|found| found.context("a thread")?.join().map_err(|_| anyhow!("it panicked"))?);
        (generated, official)
    });
    let generated = generated?;
    println!("wasm {version}: {} definitions in {} files", generated.all.len(), source.files.0.len() - 1);
    for (status, count) in counts(&generated) {
        println!("  {count:4} {status}");
    }
    println!("  {} functions have a theorem that their clauses are tried in order", generated.tried);
    let Examples { count, functions, without, fates, not_seen, choices, not_used, .. } = &generated.examples;
    println!("  {count} examples of {functions} functions; {} functions have none", without.len());
    println!(
        "  they show {} of the {fates} things that can become of these functions' clauses, and have {} of the {choices} choices for their arguments",
        fates - not_seen.len(),
        choices - not_used.len()
    );
    let Examples { mutants, not_found, repeated, too_large, .. } = &generated.examples;
    println!(
        "  they find {} of {mutants} single mistakes in these functions",
        mutants - not_found.len() - repeated - too_large
    );
    println!(
        "  {repeated} more are in clauses that repeat what others give, and {too_large} lead to results that are too large to compute"
    );
    if times {
        let mut all = generated.examples.times.clone();
        all.sort_by_key(|(_, time, _)| std::cmp::Reverse(*time));
        println!(
            "the search took {:.1} s, by functions:",
            all.iter().map(|(_, time, _)| time.as_secs_f64()).sum::<f64>()
        );
        for (x, time, count) in all.iter().take(40) {
            println!("  {:6.2} s ${x}, {count} examples", time.as_secs_f64());
        }
    }
    generated.errors.iter().for_each(|e| println!("{e}"));
    let mut good = generated.errors.is_empty();
    if let Some(Noticed { constructors, untouched, of, not }) = &generated.noticed {
        println!(
            "  {constructors} constructors are held to the source; of single changes in them, this notices"
        );
        for (of, (all, missed)) in of {
            println!("  {:6} of {all} {}", all - missed, of.name());
        }
        if *untouched > 0 {
            println!("no change is about {untouched} words of them");
            good = false;
        }
        for (_, what) in not.iter().filter(|(of, _)| *of != Of::Type) {
            println!("no difference to the source in {what}");
            good = false;
        }
    }
    if check {
        good &= is_written(&generated)?;
        let (is_same, said) = official.context("it was compared")??;
        println!("{said}");
        good &= is_same;
    } else {
        write(&generated)?;
        // With an error, it says so again the next time.
        if good {
            written.record()?;
        }
    }
    if coverage {
        show_coverage(&generated);
    }
    Ok(good)
}

fn read_corrections(path: &Path) -> Result<Vec<corrections::Correction>> {
    let text = fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
    corrections::parse(&text).with_context(|| format!("in {}", path.display()))
}

fn show_units(directory: &Path) -> Result<bool> {
    let (units, read, _) = marked_units(directory)?;
    println!("{}", serde_json::json!({"text": "wasm", "read": read}));
    for unit in units {
        let waits: Vec<&str> = unit.waits.into_iter().collect();
        let line = serde_json::json!({
            "text": "wasm", "unit": unit.name, "kind": unit.kind, "waits": waits, "uses": unit.uses,
        });
        println!("{line}");
    }
    Ok(true)
}

/// Where the text is.
fn latest_input() -> Result<PathBuf> {
    Versions::load(Path::new("."))?.set(versions::DEFAULT_SET)?.directory("wasm")
}

/// The units of the text with what each waits for, how many are from each file, and the marks of the document's.
fn marked_units(directory: &Path) -> Result<(Vec<Unit>, coverage::Read, Marked)> {
    let versions = Versions::load(Path::new("."))?;
    let data = Path::new(CORRECTIONS).join(versions.set(versions::DEFAULT_SET)?.version("wasm")?);
    // The units are those of the text as it is written, and what is done is what `gen` writes, with the corrections.
    let written = Source::written(directory)?;
    let corrected = Source::read(directory, &read_corrections(&data.join("corrections.txt"))?)?;
    let generated = lean::language(&corrected)?;
    let (mut units, read) = coverage::units(&written, &corrected, &generated, directory)?;
    let marked = Marked::read(&data, Path::new("."), &generated.modules)?;
    marked.apply(&mut units)?;
    Ok((units, read, marked))
}

/// How many definitions there are of each kind.
fn counts(generated: &Generated) -> Vec<(String, usize)> {
    let mut out: BTreeMap<Status, usize> = BTreeMap::new();
    generated.all.iter().for_each(|(_, _, status)| *out.entry(*status).or_default() += 1);
    let word = |s| match s {
        Status::Generated(kind) => format!("{kind}, generated"),
        Status::Replaced(why) => format!("not generated: {why}"),
        Status::NotYet(what) => format!("not there yet: {what}"),
        Status::LeftOut(why) => format!("left out: {why}"),
    };
    out.into_iter().map(|(status, n)| (word(status), n)).collect()
}

fn show_coverage(generated: &Generated) {
    for (name, file, status) in &generated.all {
        let (word, why) = match status {
            Status::Generated(_) => continue,
            Status::Replaced(why) => ("replaced", why),
            Status::NotYet(why) => ("not yet", why),
            Status::LeftOut(why) => ("left out", why),
        };
        println!("{word:10} {name} ({file}): {why}");
    }
    let Examples { without, not_seen, not_used, .. } = &generated.examples;
    without.iter().for_each(|(name, why)| println!("no example {name}: {why}"));
    not_seen.iter().for_each(|(fate, why)| println!("no example where {}: {why}", lean::show(fate)));
    not_used.iter().for_each(|(name, choice)| println!("no example of {name} with {choice}"));
    for (name, i, what) in &generated.examples.not_found {
        let why = lean::not_found(name, *i).map_or("", |(_, why)| why);
        println!("no example finds in clause {} of {name}: {what} ({why})", i + 1);
    }
}

fn write(generated: &Generated) -> Result<()> {
    let out = Path::new(OUT);
    fs::create_dir_all(out).with_context(|| format!("creating {OUT}"))?;
    let mut written = 0;
    for (name, text) in &generated.modules {
        let path = out.join(name);
        // Lake builds what is newer than its result.
        if fs::read_to_string(&path).ok().as_ref() != Some(text) {
            fs::write(&path, text).with_context(|| format!("writing {}", path.display()))?;
            written += 1;
        }
    }
    // Lake would build what another version of the source or of this program wrote.
    let old = written::others(out, &generated.modules)?;
    for path in &old {
        fs::remove_file(path).with_context(|| format!("removing {}", path.display()))?;
    }
    println!("{OUT}: {} Lean files, {written} changed, {} removed", generated.modules.len(), old.len());
    Ok(())
}

/// Whether the modules that are there are what the source gives.
fn is_written(generated: &Generated) -> Result<bool> {
    let mut good = true;
    for (name, text) in &generated.modules {
        let path = Path::new(OUT).join(name);
        let there = fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
        if there != *text {
            println!("{}: not what the source gives", path.display());
            good = false;
        }
    }
    for path in written::others(Path::new(OUT), &generated.modules)? {
        println!("{}: nothing of the source gives this", path.display());
        good = false;
    }
    Ok(good)
}
