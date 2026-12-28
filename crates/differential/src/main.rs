#![forbid(unsafe_code)]
//! `differential --lean <program> --node <program> [--spidermonkey <directory>] [--javascriptcore <directory>]
//! --programs <directory> --directory <directory> [--seed <n>] [--seconds <n>] [--jobs <n>] [--case <file>]...`:
//! programs that nobody wrote, on the semantics and on Node (spec 004 FR6). Where they differ, the shells of the
//! other engines, if they are given, say what they do.
//!
//! It writes a program for each seed from the first one on, as long as `--seconds`, and compares what the two do
//! with it. One that shows a difference is made as small as it gets and stays in the directory, as `<seed>.js`.
//! With `--case` it runs only those files.
//!
//! Before that it runs the programs that are kept, on every engine there is. Each says in its comments which engines
//! do something else than the semantics, `// differs: V8, SpiderMonkey`, and all others have to do the same.

mod compare;
mod grammar;
mod tree;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

use anyhow::{Context as _, Result, bail};
use conformance::{Limits, Program};

use compare::{Difference, Found, Sides};
use grammar::{Grammar, Writer};
use tree::Node;

/// The engines' side of the protocol, and what runs before each program.
const ENGINE: &str = include_str!("engine.js");
const PRELUDE: &str = include_str!("prelude.js");

/// What stops a program that nobody wrote. Most of them take less than a million steps, of which the prelude is the
/// larger part.
const LIMITS: Limits = Limits { steps: 3_000_000, time: Duration::from_secs(30), memory: 2048 };
/// What stops one that somebody chose.
const CHOSEN: Limits = Limits { steps: 30_000_000, time: Duration::from_secs(120), memory: 4096 };

/// How many differences are made small, and in how many tries each.
const REDUCED: usize = 10;
const TRIES: usize = 600;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match run(&args) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(1),
        Err(e) => {
            eprintln!("differential: {e:#}");
            ExitCode::from(2)
        }
    }
}

#[derive(Default)]
struct Settings {
    lean: PathBuf,
    node: PathBuf,
    spidermonkey: Option<PathBuf>,
    javascriptcore: Option<PathBuf>,
    programs: PathBuf,
    directory: PathBuf,
    seed: u64,
    seconds: u64,
    jobs: usize,
    cases: Vec<PathBuf>,
}

fn settings(args: &[String]) -> Result<Settings> {
    let mut settings = Settings { jobs: 1, ..Settings::default() };
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        let value = args.next().with_context(|| format!("{arg} needs a value"))?;
        match arg.as_str() {
            "--node" => settings.node = value.into(),
            "--lean" => settings.lean = value.into(),
            "--spidermonkey" => settings.spidermonkey = Some(value.into()),
            "--javascriptcore" => settings.javascriptcore = Some(value.into()),
            "--programs" => settings.programs = value.into(),
            "--directory" => settings.directory = value.into(),
            "--seed" => settings.seed = value.parse()?,
            "--seconds" => settings.seconds = value.parse()?,
            "--jobs" => settings.jobs = value.parse()?,
            "--case" => settings.cases.push(value.into()),
            _ => bail!("no option {arg}"),
        }
    }
    let needed = [&settings.node, &settings.lean, &settings.programs, &settings.directory];
    if needed.into_iter().any(|path| path.as_os_str().is_empty()) {
        bail!("--node, --lean, --programs and --directory have to be there");
    }
    Ok(settings)
}

fn run(args: &[String]) -> Result<bool> {
    let settings = settings(args)?;
    let work = settings.directory.join("work");
    std::fs::create_dir_all(&work).with_context(|| format!("creating {}", work.display()))?;
    let write = |name: &str, text: &str| -> Result<String> {
        let path = work.join(name);
        std::fs::write(&path, text).with_context(|| format!("writing {}", path.display()))?;
        Ok(path.to_str().context("a path is not UTF-8")?.to_string())
    };
    let (adapter, prelude) = (write("engine.js", ENGINE)?, write("prelude.js", PRELUDE)?);
    let engines = engines(&settings, &adapter);
    let ours = Program {
        path: settings.lean.clone(),
        args: ["--host", "test262", "--batch"].map(str::to_string).to_vec(),
    };
    let sides = |thread: usize, limits: Limits| {
        let file = work.join(format!("{thread}.js"));
        Sides::new(ours.clone(), &engines, limits, prelude.clone(), file)
    };
    if !settings.cases.is_empty() {
        return cases(&settings.cases, sides(0, CHOSEN));
    }
    let are_kept = kept(&settings.programs, sides(0, CHOSEN))?;
    let grammar = Grammar::load()?;
    if settings.seconds == 0 {
        return Ok(are_kept);
    }
    // What an earlier run left would pass for this one's.
    for path in programs(&settings.directory)? {
        std::fs::remove_file(&path).with_context(|| format!("removing {}", path.display()))?;
    }
    let search = Search {
        settings: &settings,
        grammar,
        started: Instant::now(),
        next: AtomicU64::new(settings.seed),
        tally: Mutex::default(),
    };
    std::thread::scope(|scope| {
        let (search, sides) = (&search, &sides);
        let threads: Vec<_> =
            (0..settings.jobs.max(1)).map(|i| scope.spawn(move || search.run(sides(i, LIMITS)))).collect();
        threads.into_iter().try_for_each(|thread| thread.join().expect("no thread panicked"))
    })?;
    Ok(search.report() && are_kept)
}

/// The engines, by the names that programs have for them.
const ENGINES: [&str; 3] = ["V8", "SpiderMonkey", "JavaScriptCore"];

/// The engines that are there, each with the adapter that makes it a runner.
fn engines(settings: &Settings, adapter: &str) -> Vec<(String, Program)> {
    let args = |words: &[String]| words.iter().cloned().chain([adapter.to_string()]).collect();
    let [v8, spidermonkey, javascriptcore] = ENGINES.map(str::to_string);
    let mut engines = vec![(v8, Program { path: settings.node.clone(), args: args(&[]) })];
    if let Some(shell) = &settings.spidermonkey {
        // Its libraries are beside it.
        let words = [format!("LD_LIBRARY_PATH={}", shell.display()), shell.join("js").display().to_string()];
        engines.push((spidermonkey, Program { path: "env".into(), args: args(&words) }));
    }
    if let Some(shell) = &settings.javascriptcore {
        engines.push((javascriptcore, Program { path: shell.join("jsc"), args: args(&[]) }));
    }
    engines
}

/// The programs in a directory.
fn programs(directory: &Path) -> Result<Vec<PathBuf>> {
    let entries = std::fs::read_dir(directory).with_context(|| format!("reading {}", directory.display()))?;
    let mut paths: Vec<PathBuf> = entries.map(|entry| Ok(entry?.path())).collect::<Result<_>>()?;
    paths.retain(|path| path.extension().is_some_and(|extension| extension == "js"));
    paths.sort();
    Ok(paths)
}

/// A program that is kept, and what the comments at its top say of it.
struct Kept {
    /// The engines that do something else than the semantics.
    differs: Vec<String>,
    /// Since when nobody has said who is right.
    open_since: Option<String>,
}

impl Kept {
    fn read(text: &str) -> Result<Kept> {
        let head = |key: &str| {
            let lines = text.lines().take_while(|line| line.starts_with("//"));
            lines.filter_map(|line| line.strip_prefix(key)).next().map(str::trim)
        };
        let names = head("// differs:").map_or(Vec::new(), |names| names.split(", ").collect());
        for name in &names {
            if !ENGINES.contains(name) {
                bail!("no engine `{name}`");
            }
        }
        if !text.starts_with(STRICT) && !text.starts_with(SLOPPY) {
            bail!("it does not start with `{STRICT}` or `{SLOPPY}`");
        }
        let differs = names.into_iter().map(str::to_string).collect();
        Ok(Kept { differs, open_since: head("// open since:").map(str::to_string) })
    }
}

/// Whether the programs that are kept do what they say. A difference that is no more, because the engine has changed
/// or its profile does the same now, is one that the generator avoids for nothing. And that they are seen shows that
/// a difference is seen at all.
fn kept(directory: &Path, mut sides: Sides) -> Result<bool> {
    let paths = programs(directory)?;
    if paths.is_empty() {
        bail!("no programs are kept in {}", directory.display());
    }
    let (mut wrong, mut differ, mut open) = (0, 0, Vec::new());
    for path in &paths {
        let text = std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
        let Kept { differs, open_since } =
            Kept::read(&text).with_context(|| format!("reading {}", path.display()))?;
        differ += usize::from(!differs.is_empty() && open_since.is_none());
        open.extend(open_since);
        for (engine, found) in sides.compare_all(&text, is_strict(&text))? {
            let is_as_said = match found {
                Found::Different(_) => differs.contains(&engine),
                Found::Same => !differs.contains(&engine),
                _ => false,
            };
            if !is_as_said {
                wrong += 1;
                let said = if differs.contains(&engine) { "differ" } else { "do the same" };
                let did = match found {
                    Found::Different(Difference { what, ours, theirs, .. }) => {
                        format!("{what}: the semantics: {ours}; {engine}: {theirs}")
                    }
                    found => format!("{found:?}"),
                };
                println!("{}: {engine} and the semantics should {said}, and\n  {did}", path.display());
            }
        }
    }
    let since = open.iter().min().map_or(String::new(), |date| format!(", the oldest since {date}"));
    println!(
        "{} programs are kept: {differ} for what an engine's profile does not do yet, {} that are open{since}",
        paths.len(),
        open.len()
    );
    Ok(wrong == 0)
}

/// What came of the programs.
#[derive(Default)]
struct Tally {
    same: usize,
    refused: usize,
    too_long: usize,
    unsupported: BTreeMap<String, usize>,
    different: Vec<Different>,
}

/// A program that shows a difference, as small as it got.
struct Different {
    seed: u64,
    text: String,
    difference: Difference,
}

struct Search<'a> {
    settings: &'a Settings,
    grammar: Grammar,
    started: Instant,
    next: AtomicU64,
    tally: Mutex<Tally>,
}

impl Search<'_> {
    /// Go on with the next seeds until the time is over.
    fn run(&self, mut sides: Sides) -> Result<()> {
        while self.started.elapsed() < Duration::from_secs(self.settings.seconds) {
            let seed = self.next.fetch_add(1, Ordering::Relaxed);
            let (program, is_strict) = Writer::program(&self.grammar, seed);
            let found = sides.compare(&program.to_string(), is_strict)?;
            let mut tally = self.tally.lock().expect("no thread panicked");
            let difference = match found {
                Found::Different(difference) => difference,
                other => {
                    match other {
                        Found::Refused => tally.refused += 1,
                        Found::TooLong => tally.too_long += 1,
                        Found::Unsupported(what) => *tally.unsupported.entry(what).or_default() += 1,
                        _ => tally.same += 1,
                    }
                    continue;
                }
            };
            let at = tally.different.len();
            tally.different.push(Different { seed, text: String::new(), difference: difference.clone() });
            drop(tally);
            let (program, mut difference) = match at < REDUCED {
                true => reduce(&mut sides, program, is_strict, difference),
                false => (program, difference),
            };
            sides.ask_others(&program.to_string(), is_strict, &mut difference)?;
            let text = format!("{}\n{program}\n", if is_strict { STRICT } else { SLOPPY });
            let path = self.file(seed);
            std::fs::write(&path, &text).with_context(|| format!("writing {}", path.display()))?;
            self.tally.lock().expect("no thread panicked").different[at] =
                Different { seed, text, difference };
        }
        Ok(())
    }

    fn file(&self, seed: u64) -> PathBuf {
        self.settings.directory.join(format!("{seed}.js"))
    }

    /// Say what came of it; whether nothing differs.
    fn report(self) -> bool {
        let last = self.next.load(Ordering::Relaxed).saturating_sub(1);
        let mut tally = std::mem::take(&mut *self.tally.lock().expect("no thread panicked"));
        let not_there: usize = tally.unsupported.values().sum();
        println!("seeds {} to {last}, in {} s", self.settings.seed, self.settings.seconds);
        println!(
            "{} programs did the same, {not_there} the same until something is not there yet, {} took too long, {} are \
             no programs; {} did something else",
            tally.same,
            tally.too_long,
            tally.refused,
            tally.different.len()
        );
        let mut unsupported: Vec<(String, usize)> = tally.unsupported.into_iter().collect();
        unsupported.sort_by_key(|(_, count)| std::cmp::Reverse(*count));
        for (what, count) in unsupported.iter().take(12) {
            println!("  {count} need {what}");
        }
        tally.different.sort_by_key(|different| different.text.len());
        for Different { seed, text, difference } in tally.different.iter().take(REDUCED) {
            show(&self.file(*seed), text, difference);
        }
        if tally.different.len() > REDUCED {
            let more = tally.different.len() - REDUCED;
            println!("\n… and {more} more, in {}", self.settings.directory.display());
        }
        tally.different.is_empty()
    }
}

/// The smallest program that shows the same kind of difference, and that difference.
fn reduce(sides: &mut Sides, program: Node, is_strict: bool, first: Difference) -> (Node, Difference) {
    let mut last = first.clone();
    let mut is_wanted = |node: &Node| match sides.compare(&node.to_string(), is_strict) {
        Ok(Found::Different(found)) if found.what == first.what => {
            last = found;
            true
        }
        _ => false,
    };
    let program = tree::reduce(program, TRIES, &mut is_wanted);
    (program, last)
}

fn show(file: &Path, text: &str, difference: &Difference) {
    let Difference { what, line, ours, theirs, others } = difference;
    let line = line.map_or(String::new(), |line| format!(", in line {line} of the output"));
    println!("\n{what}{line}; {}: {}", difference.verdict(), file.display());
    text.lines().for_each(|line| println!("    {line}"));
    let engines = others.iter().map(|(name, said)| (name.as_str(), said.as_str()));
    for (name, said) in [("the semantics", ours.as_str()), ("V8", theirs)].into_iter().chain(engines) {
        println!("  {:<16}{said}", format!("{name}:"));
    }
}

/// The first line of a program's file.
const STRICT: &str = "// mode: strict";
const SLOPPY: &str = "// mode: non-strict";

fn is_strict(text: &str) -> bool {
    text.starts_with(STRICT)
}

/// Run these files, and say what each does.
fn cases(files: &[PathBuf], mut sides: Sides) -> Result<bool> {
    let mut is_same = true;
    for file in files {
        let text = std::fs::read_to_string(file).with_context(|| format!("reading {}", file.display()))?;
        match sides.compare(&text, is_strict(&text))? {
            Found::Different(mut difference) => {
                sides.ask_others(&text, is_strict(&text), &mut difference)?;
                show(file, &text, &difference);
                is_same = false;
            }
            found => println!("{}: {found:?}", file.display()),
        }
    }
    Ok(is_same)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR6: what a kept program says of itself is read, and a name that is none is no program without
    /// differences.
    #[test]
    fn kept_programs_say_who_differs() {
        let kept =
            Kept::read("// mode: strict\n// differs: V8, JavaScriptCore\n// open since: 2026-12-28\n1;\n");
        let kept = kept.unwrap();
        assert_eq!(kept.differs, ["V8", "JavaScriptCore"]);
        assert_eq!(kept.open_since.as_deref(), Some("2026-12-28"));
        assert!(
            Kept::read("// mode: non-strict\n// a comment\n1;\n// differs: V8\n").unwrap().differs.is_empty()
        );
        assert!(Kept::read("// mode: strict\n// differs: Node\n1;\n").is_err());
        assert!(Kept::read("// differs: V8\n1;\n").is_err());
    }
}
