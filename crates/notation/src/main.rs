#![forbid(unsafe_code)]
//! `notation`: standards as data (spec 010). The notation is described in `docs/notation.md`.
//!
//! ```text
//! notation gen [--check] [--coverage]
//! notation draft [--edition <name>] [--write | --problems] <clause number or id> …
//! notation units [--lean] <clause id or unit> …
//! notation mark <file>
//! notation read --by <lane> <unit or clause id> …
//! ```
//!
//! `gen` writes the Lean of every edition of ECMA-262 that `spec-data/` has, and that of ECMA-404's grammar, which it takes
//! from the standard's source (`json.rs`). With `--check` it writes nothing, and compares each transcription with the
//! standard instead. With `--coverage` it lists
//! what is not transcribed.
//!
//! `draft` reads clauses of the standard with the edition's phrasebook, and prints their notation,
//! writes their files, or lists what it could not read.
//!
//! `units` prints the units of ECMA-262 with their text and their marks, `mark` writes marks into the layouts, and `read` says that a
//! lane has read them (`notation::marks`).
//!
//! Exit status: 0 all is well, 1 something was found, 2 could not run.

mod alternatives;
mod annex;
mod check;
mod clauses;
mod closures;
mod code;
mod constants;
mod corrections;
mod coverage;
mod draft;
mod edition;
mod file;
mod json;
mod known;
mod layout;
mod lean;
mod lex;
mod marking;
mod members;
mod names;
mod parse;
mod phrase;
mod print;
mod program;
mod read;
mod realm;
mod spec;
mod term;
mod terms;

use std::path::Path;
use std::process::ExitCode;

use anyhow::{Context, Result, bail, ensure};
use notation::{grammar, prose};
use versions::Versions;

use check::Status;
use edition::{Edition, Transcribed};
use program::{Files, Target};

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match run(&args) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(1),
        Err(e) => {
            eprintln!("notation: {e:#}");
            ExitCode::from(2)
        }
    }
}

/// Run a command; `false` when it found something wrong.
fn run(args: &[String]) -> Result<bool> {
    let (command, rest) = args.split_first().context("a command: gen or draft")?;
    let mut flags = Vec::new();
    let mut names = Vec::new();
    let mut chosen = None;
    let mut reader = None;
    let mut rest = rest.iter();
    while let Some(arg) = rest.next() {
        match arg.as_str() {
            "--edition" => chosen = Some(rest.next().context("--edition needs a name")?),
            "--by" => reader = Some(rest.next().context("--by needs a lane")?),
            flag if flag.starts_with("--") => flags.push(flag),
            name => names.push(name),
        }
    }
    let known = |known: &[&str]| -> Result<()> {
        match flags.iter().find(|f| !known.contains(f)) {
            Some(flag) => bail!("`{command}` has no option {flag}"),
            None => Ok(()),
        }
    };
    let versions = Versions::load(Path::new("."))?;
    match command.as_str() {
        "gen" => {
            known(&["--check", "--coverage"])?;
            ensure!(names.is_empty() && chosen.is_none(), "`gen` is for every edition");
            let mut ok = true;
            for (name, source) in versions.every("ecma262")? {
                let edition = Edition::new(name, &source);
                match edition.data.is_dir() {
                    true => {
                        let check = flags.contains(&"--check");
                        ok &= generate(&edition, check, flags.contains(&"--coverage"))?;
                        ok &=
                            !check || marking::check(&edition, &clauses::Library::of(&versions, &edition)?)?;
                    }
                    false => println!("{name}: not transcribed"),
                }
            }
            ok &= json::generate(&versions, flags.contains(&"--check"))?;
            Ok(ok)
        }
        "draft" => {
            known(&["--write", "--problems", "--lose"])?;
            let latest = versions.set(versions::DEFAULT_SET)?.version("ecma262")?;
            let name = chosen.map_or(latest, String::as_str);
            draft_parts(&Edition::new(name, &versions.fetched("ecma262", name)?), &names, &flags)
        }
        "coverage" => {
            known(&["--input"])?;
            coverage::print(&versions, &names)?;
            Ok(true)
        }
        "units" | "mark" | "read" => {
            known(&["--lean"])?;
            let latest = versions.set(versions::DEFAULT_SET)?.version("ecma262")?;
            let name = chosen.map_or(latest, String::as_str);
            let edition = Edition::new(name, &versions.directory("ecma262", name));
            let mut library = clauses::Library::of(&versions, &edition)?;
            match (command.as_str(), names.as_slice()) {
                ("units", _) => marking::print(&edition, &library, &names, flags.contains(&"--lean"))?,
                ("mark", [file]) => marking::mark(&edition, &library, &edition::read(Path::new(file))?)?,
                ("mark", _) => bail!("`mark` needs a file with a unit and its mark on each line"),
                _ => {
                    let lane = reader.context("`read` needs the lane of the reader: --by <lane>")?;
                    marking::read(&edition, &mut library, lane, &names)?;
                }
            }
            Ok(true)
        }
        _ => bail!("no command `{command}`"),
    }
}

fn generate(edition: &Edition, check: bool, coverage: bool) -> Result<bool> {
    let book = edition.phrasebook()?;
    let transcribed = edition.read()?;
    let items: usize = transcribed.iter().flat_map(|t| &t.clauses).map(|c| c.items.len()).sum();
    println!("{}: {} parts, {items} items", edition.name, transcribed.len());
    let files = lean_of(edition, &book, &transcribed)?;
    println!("{} corrections (docs/spec-issues/)", edition.corrections()?.len());
    let mut ok = true;
    if check {
        if lean_of(edition, &book, &edition.read()?)? != files {
            println!("generating twice gives two results");
            ok = false;
        }
    } else {
        let written = edition.write_lean(&files)?;
        println!("{}: {} Lean files, {written} changed", edition.lean.display(), files.len());
    }
    if check || coverage {
        let spec = spec::Spec::read(&edition.source.join("spec.html"))?;
        if check {
            let names = names::Names::new(&spec, &book)?;
            let wrong = check::check(&book, &names, &spec, &transcribed);
            for message in &wrong {
                println!("{message}");
            }
            let equal = transcribed.len() - wrong.len();
            println!("round trip: {equal} of {} parts equal the standard", transcribed.len());
            ok &= wrong.is_empty();
            let missing = check::missing(&spec, &transcribed);
            if missing != edition.missing()? {
                println!("missing.txt does not list what is missing: `notation draft --write` writes it");
                ok = false;
            }
        }
        if coverage {
            show_coverage(&spec, &transcribed)?;
        }
    }
    Ok(ok)
}

/// The parts of an edition's program, and those of Annex B, which changes the grammar and the rules of the
/// others.
fn main_and_annex(transcribed: &[Transcribed]) -> (Vec<&Transcribed>, Vec<&Transcribed>) {
    transcribed.iter().partition(|t| !t.in_annex())
}

/// The Lean files of an edition, with its corrections.
fn lean_of(edition: &Edition, book: &phrase::Phrasebook, transcribed: &[Transcribed]) -> Result<Files> {
    let target = Target { namespace: &edition.namespace, title: &edition.title, types: &[] };
    let corrections = edition.corrections()?;
    let corrected = corrections::apply(transcribed.to_vec(), &corrections)?;
    let (main, annex) = main_and_annex(&corrected);
    let mut files = program::generate(&target, book, &main, &annex)?;
    let names = corrections::by_profile(&corrections)?;
    files.insert("Corrections.lean".to_string(), corrections::module(&edition.namespace, &names));
    Ok(files)
}

fn show_coverage(spec: &spec::Spec, transcribed: &[Transcribed]) -> Result<()> {
    let statuses = check::coverage(spec, transcribed);
    let count = |f: &dyn Fn(Status) -> bool| statuses.iter().filter(|(_, s)| f(*s)).count();
    for (clause, status) in &statuses {
        let word = match status {
            Status::Transcribed => "transcribed".to_string(),
            Status::Text => "text".to_string(),
            Status::Missing(n) => format!("missing {n}"),
        };
        println!("{word:12} {} {}", clause.number, clause.id);
    }
    println!(
        "{} clauses: {} transcribed, {} text only, {} missing",
        statuses.len(),
        count(&|s| s == Status::Transcribed),
        count(&|s| s == Status::Text),
        count(&|s| matches!(s, Status::Missing(_))),
    );
    Ok(())
}

/// Whether a part is asked for: by id, by number, or by the start of a number (`7.*`).
fn asked(part: &edition::Part, name: &str) -> bool {
    part.id == name
        || part.number == name
        || name.strip_suffix('*').is_some_and(|start| part.number.starts_with(start))
}

fn draft_parts(edition: &Edition, names: &[&str], flags: &[&str]) -> Result<bool> {
    let book = edition.phrasebook()?;
    let spec = spec::Spec::read(&edition.source.join("spec.html"))?;
    let operations = names::Names::new(&spec, &book)?;
    let (mut lines, mut items, mut problems) = (0, 0, 0);
    let parts = edition::parts(&spec);
    for name in names {
        ensure!(parts.iter().any(|p| asked(p, name)), "no part of the standard is `{name}`");
    }
    let write = flags.contains(&"--write");
    let before = if edition.data.join("contents.txt").exists() { edition.read()? } else { vec![] };
    let mut new = Vec::new();
    for part in parts.iter().filter(|p| names.iter().any(|n| asked(p, n))) {
        let text = part.text(&spec);
        lines += text.len();
        let draft = draft::draft(&book, &operations, text);
        items += draft.clauses.iter().map(|c| c.items.len()).sum::<usize>();
        problems += draft.problems.len();
        for problem in &draft.problems {
            println!("{}: {}", problem.line, problem.message);
        }
        if draft.clauses.is_empty() {
            continue;
        }
        let old = before.iter().find(|known| known.id == part.id).map_or("", |known| known.layout.as_str());
        let layout = clauses::keep_marks(old, &draft.layout.join("\n"));
        let transcribed = Transcribed {
            id: part.id.clone(),
            top: part.top.clone(),
            clauses: draft.clauses,
            layout,
            words: draft.words,
        };
        if write {
            new.push((part, transcribed));
        } else if !flags.contains(&"--problems") {
            println!("{}", file::show(&transcribed.clauses));
        }
    }
    println!("{lines} lines, {items} items, {problems} problems");
    if write && !write_parts(edition, &spec, &new, flags.contains(&"--lose"))? {
        return Ok(false);
    }
    Ok(problems == 0)
}

/// Write drafted parts over those of the edition; not when something that was transcribed is not any
/// more, unless that is asked for.
fn write_parts(
    edition: &Edition,
    spec: &spec::Spec,
    new: &[(&edition::Part, Transcribed)],
    lose: bool,
) -> Result<bool> {
    let before = if edition.data.join("contents.txt").exists() { edition.read()? } else { vec![] };
    let mut now = before.clone();
    now.retain(|part| new.iter().all(|(_, drafted)| drafted.id != part.id));
    now.extend(new.iter().map(|(_, drafted)| drafted.clone()));
    let (before, now) = (check::missing(spec, &before), check::missing(spec, &now));
    let lost = check::lost(&before, &now);
    if !lost.is_empty() && !lose {
        println!("lost: {}", lost.join(", "));
        println!(
            "nothing is written, because these clauses would have less than they have; `--lose` writes it"
        );
        return Ok(false);
    }
    edition.write_contents(spec)?;
    for (part, drafted) in new {
        edition.write(part, drafted)?;
    }
    edition.write_missing(&now)?;
    Ok(true)
}
