#![forbid(unsafe_code)]
//! `notation`: standards as data (spec 010). The notation is described in `docs/notation.md`.
//!
//! ```text
//! notation gen [--check] [--coverage] [<name>] …
//! notation draft [--edition <name>] [--write | --problems] <clause number or id> …
//! notation words --edition <name>
//! notation places --edition <name> <file>
//! notation units [--lean] <clause id or unit> …
//! notation mark <file>
//! notation read --by <lane> <unit or clause id> …
//! ```
//!
//! `gen` writes the Lean of every edition of ECMA-262 that `spec-data/` has, with the texts that came after it (`later.rs`), and that of
//! ECMA-404's grammar, which it takes from the standard's source (`json.rs`). With names of texts it does those only. With `--check` it
//! writes nothing, and compares each transcription with the standard instead. With `--coverage` it lists what is not transcribed.
//!
//! `draft` reads clauses of the standard with the edition's phrasebook, and prints their notation,
//! writes their files, or lists what it could not read.
//!
//! `words` prints the phrasebook of a later text with the words that it has by their place, and `places` takes one with words and gives
//! it by places (`places.rs`).
//!
//! `units` prints the units of ECMA-262 with their text and their marks, `mark` writes marks into the layouts, and `read` says that a
//! lane has read them (`units::marks`).
//!
//! Exit status: 0 all is well, 1 something was found, 2 could not run.

mod aliases;
mod alternatives;
mod annex;
mod before;
mod bulk;
mod calls;
mod check;
mod clauses;
mod closures;
mod constants;
mod corrections;
mod coverage;
mod dictionary;
mod draft;
mod edition;
mod file;
mod instances;
mod json;
mod known;
mod later;
mod layout;
mod lean;
mod lex;
mod loops;
mod marking;
mod members;
mod names;
mod once;
mod parse;
mod phrase;
mod places;
mod print;
mod program;
mod read;
mod realm;
mod said;
mod spec;
mod term;
mod terms;
mod texts;
mod todo;
mod trace;
mod vocabulary;
mod web;
mod wording;

use std::collections::BTreeSet;
use std::path::Path;
use std::process::ExitCode;

use anyhow::{Context, Result, bail, ensure};
use notation::code;
use versions::Versions;

use check::Status;
use clauses::Units;
use edition::{Edition, LaterText, Transcribed};
use later::Later;
use program::{Files, LaterTexts, Target};
use texts::Read;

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
            ensure!(chosen.is_none(), "`gen` takes the names of texts, and none for all");
            let mut ok = true;
            // What is generated from ECMA-262 in all its editions and from ECMA-404, by the paths in the one directory.
            let mut ecma = generated::Files::new();
            // Every text that is transcribed says which intrinsic objects ECMA-262's program has to have.
            let named = web::named_intrinsics(&versions)?;
            let mut known = Vec::new();
            for (name, source) in versions.every("ecma262")? {
                let edition = Edition::new(name, &source);
                let check = flags.contains(&"--check");
                let later = match edition.data.is_dir() {
                    true => later_of(&edition, &versions, !check && names.is_empty())?,
                    false => vec![],
                };
                let own: Vec<String> =
                    [&edition].into_iter().chain(&later).map(|text| text.name.clone()).collect();
                known.extend(own.clone());
                if !names.is_empty() && !own.iter().any(|name| names.contains(&name.as_str())) {
                    continue;
                }
                match edition.data.is_dir() {
                    true => {
                        let coverage = flags.contains(&"--coverage");
                        let files = generate(&edition, &later, &named, check, coverage, &mut ok)?;
                        if names.is_empty() {
                            let inside = edition.lean.strip_prefix(ECMA);
                            let inside =
                                inside.context("an edition is in the directory of ECMA-262")?.display();
                            let own =
                                files.into_iter().map(|(path, text)| (format!("{inside}/{path}"), text));
                            ecma.extend(own);
                        } else {
                            // The others stay as they are.
                            ok &= written(&edition.lean, &files, check)?;
                        }
                        if check {
                            let project = clauses::project(&versions)?;
                            for text in [&edition].into_iter().chain(&later) {
                                ok &= marking::check(&Units::new(&project, text)?)?;
                            }
                        }
                    }
                    false => println!("{name}: not transcribed"),
                }
            }
            if let Some(other) = names.iter().find(|name| !known.iter().any(|known| known == *name)) {
                bail!("no text `{other}` among {}", known.join(", "));
            }
            if names.is_empty() {
                let check = flags.contains(&"--check");
                let (path, module) = json::generate(&versions)?;
                ecma.insert(path, module);
                ok &= written(Path::new(ECMA), &ecma, check)?;
                let web = web::generate(&versions, check, &mut ok)?;
                ok &= written(Path::new(web::LEAN), &web, check)?;
            }
            Ok(ok)
        }
        "draft" => {
            known(&["--write", "--problems", "--lose"])?;
            let latest = versions.set(versions::DEFAULT_SET)?.version("ecma262")?;
            let name = chosen.map_or(latest, String::as_str);
            draft_parts(&Edition::named(&versions, name)?, &names, &flags)
        }
        "words" | "places" => {
            known(&[])?;
            let name = chosen.context("`words` and `places` are about a later text: --edition <name>")?;
            let edition = Edition::named(&versions, name)?;
            match (command.as_str(), names.as_slice()) {
                ("words", []) => print!("{}", edition.own_phrasebook()?),
                ("places", [file]) => {
                    print!("{}", places::places(&edition::read(Path::new(file))?, &edition.text()?)?);
                }
                _ => bail!("`words` takes nothing, and `places` a phrasebook with words"),
            }
            Ok(true)
        }
        "web" => web::run(&versions, &names),
        "coverage" => {
            known(&["--input"])?;
            coverage::print(&versions, &names)
        }
        "units" | "mark" | "read" => {
            known(&["--lean"])?;
            let latest = versions.set(versions::DEFAULT_SET)?.version("ecma262")?;
            let name = chosen.map_or(latest, String::as_str);
            let mut units = Units::new(&clauses::project(&versions)?, &Edition::named(&versions, name)?)?;
            match (command.as_str(), names.as_slice()) {
                ("units", _) => marking::print(&units, &names, flags.contains(&"--lean"))?,
                ("mark", [file]) => marking::mark(&units, &edition::read(Path::new(file))?)?,
                ("mark", _) => bail!("`mark` needs a file with a unit and its mark on each line"),
                _ => {
                    let lane = reader.context("`read` needs the lane of the reader: --by <lane>")?;
                    marking::read(&mut units, lane, &names)?;
                }
            }
            Ok(true)
        }
        _ => bail!("no command `{command}`"),
    }
}

/// The later texts of an edition. Whoever writes everything `can_do_without` one that is not fetched: the rest is the same without it. Whoever
/// checks, or asks for one text, cannot.
fn later_of(edition: &Edition, versions: &Versions, can_do_without: bool) -> Result<Vec<Edition>> {
    let mut out = Vec::new();
    for text in edition.later_texts(versions)? {
        match text {
            LaterText::NotFetched { title, input, .. } if can_do_without => {
                println!("without {title}, which is not fetched (`cargo xtask fetch {input}`)");
            }
            text => out.push(text.or_else_fetch()?),
        }
    }
    Ok(out)
}

/// Where the Lean of ECMA-262 and ECMA-404 is, which nothing else writes.
const ECMA: &str = "lean/Ecma/Gen";

/// Have a directory have these files and no others, or say what in it is not so.
fn written(directory: &Path, files: &generated::Files, check: bool) -> Result<bool> {
    if !check {
        println!("{}: {}", directory.display(), generated::write(directory, files)?);
        return Ok(true);
    }
    generated::is_right(directory, files)
}

/// The Lean of an edition with the texts that came after it. What is wrong with it is printed, and `ok` is not true then.
fn generate(
    edition: &Edition,
    later: &[Edition],
    named: &BTreeSet<String>,
    check: bool,
    coverage: bool,
    ok: &mut bool,
) -> Result<Files> {
    let read = || Ok::<_, anyhow::Error>(Read { named: named.clone(), ..Read::new(edition)? });
    let own = read()?;
    let later: Vec<Read> = later.iter().map(Read::new).collect::<Result<_>>()?;
    [&own].into_iter().chain(&later).try_for_each(|read| read.show())?;
    // Making it a second time needs nothing of the first.
    let (files, again) = std::thread::scope(|scope| {
        let again = check.then(|| scope.spawn(|| lean_of(&read()?, &later)));
        (lean_of(&own, &later), again.map(|made| made.join().expect("no thread ends early")))
    });
    let files = files?;
    if let Some(again) = again
        && again? != files
    {
        println!("generating twice gives two results");
        *ok = false;
    }
    for read in [&own].into_iter().chain(&later).filter(|_| check || coverage) {
        let spec = read.edition.text()?;
        if check {
            *ok &= read.check(&spec)?;
        }
        if coverage {
            show_coverage(&spec, &read.transcribed)?;
        }
    }
    Ok(files)
}

/// The parts of an edition's program, and those of Annex B, which changes the grammar and the rules of the
/// others.
fn main_and_annex(transcribed: &[Transcribed]) -> (Vec<&Transcribed>, Vec<&Transcribed>) {
    transcribed.iter().partition(|t| !t.in_annex())
}

/// The Lean files of an edition, with its corrections and with the texts that came after it.
fn lean_of(own: &Read, later: &[Read]) -> Result<Files> {
    let edition = &own.edition;
    let target = Target { namespace: &edition.namespace, title: &edition.title };
    let mut corrections = edition.corrections()?;
    let mut corrected = corrections::apply(own.transcribed.clone(), &corrections)?;
    program::implement(&mut corrected, &own.book.implementation)?;
    let (main, annex) = main_and_annex(&corrected);
    let mut texts = LaterTexts { named: own.named.clone(), ..LaterTexts::default() };
    for read in later {
        let (more, instead) = (read.edition.corrections()?, read.edition.instead()?);
        later::keeps_corrections(&read.transcribed, &instead, &corrections, &more)
            .with_context(|| format!("in the text {}", read.edition.name))?;
        let mut parts = corrections::apply(read.transcribed.clone(), &more)?;
        // Its phrasebook has what the edition's has first.
        program::implement(&mut parts, &read.book.implementation[own.book.implementation.len()..])?;
        parts.extend(program::own_operations(&read.book.operations[own.book.operations.len()..]));
        corrections.extend(more);
        texts.texts.push(Later { name: read.edition.name.clone(), parts, instead });
    }
    if !later.is_empty() {
        let editions: Vec<&Edition> = later.iter().map(|read| &read.edition).collect();
        texts.book = Some(edition.phrasebook_with(&editions)?);
    }
    let mut files = program::generate(&target, &own.book, &main, &annex, &texts)?;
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
    let spec = edition.text()?;
    let operations = edition.names(&spec, &book)?;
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
            println!("{}: {}", problem.place, problem.message);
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
