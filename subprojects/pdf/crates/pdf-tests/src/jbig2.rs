//! `cargo xtask differential pdf/jbig2`: streams of JBIG2 that nobody wrote, for the filter of `Pdf` and for PDFium's decoder (spec 070 FR6, FR21).
//!
//! Both browsers have that one: Chromium in its viewer, and Firefox as a module of WebAssembly beside pdf.js, which `pdfium.js` runs in Node. A stream is
//! made by the Lean program from a number (`Pdf.Run.Streams`), with regions of every kind that `Encode` can write, and every bit of the picture has to be
//! the same. What differs is kept with its stream. What PDFium is known to do otherwise than T.88 says, which `docs/disagreements.md` has, is in none.

use std::collections::BTreeMap;
use std::io::{Cursor, Read as _};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Compared, Limits, Outcome, Program, Worker};
use serde::{Deserialize, Serialize};
use serde_json::json;

use crate::itu;

/// The most differences that are kept.
const FINDS: usize = 20;
const LIMITS: Limits = Limits { steps: 0, time: Duration::from_secs(60), memory: 4_096 };

/// Where the module is in Firefox's archive.
const MODULE: &str = "chrome/pdfjs/content/web/wasm/jbig2.wasm";

/// The cases about T.88, from the root of the checkout, where this runs.
const PROFILES: &str = "tests/profiles/t88";

/// A stream, and what the filter gives of it.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
#[serde(default)]
struct Case {
    width: usize,
    height: usize,
    kinds: Vec<String>,
    data: String,
    #[serde(flatten)]
    ours: Given,
}

/// Rows of bits, or why there are none.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default)]
struct Given {
    rows: String,
    #[serde(skip_serializing_if = "String::is_empty")]
    wrong: String,
}

struct Options {
    runner: PathBuf,
    node: PathBuf,
    firefox: PathBuf,
    found: PathBuf,
    seed: u64,
    seconds: u64,
    cases: Vec<PathBuf>,
}

fn options(arguments: impl Iterator<Item = String>) -> Result<Options> {
    let mut arguments = arguments;
    let name = arguments.next().context("which comparison?")?;
    ensure!(name == "jbig2", "no comparison `{name}`: there is `jbig2`");
    let mut paths: BTreeMap<String, PathBuf> = BTreeMap::new();
    let (mut seed, mut seconds, mut cases) = (0, 30, Vec::new());
    while let Some(argument) = arguments.next() {
        let value = arguments.next().with_context(|| format!("{argument} has no value"))?;
        let number = || value.parse().with_context(|| format!("`{value}` is no number"));
        match argument.as_str() {
            "--input" => {
                let (name, directory) = value.split_once('=').context("--input is <name>=<directory>")?;
                paths.insert(name.to_string(), directory.into());
            }
            "--runner" | "--found" => {
                paths.insert(argument, value.into());
            }
            "--seed" => seed = number()?,
            "--seconds" => seconds = number()?,
            "--case" => cases.push(value.into()),
            _ => bail!("no option {argument}"),
        }
    }
    let mut path = |name: &str| paths.remove(name).with_context(|| format!("no {name}"));
    let (runner, found) = (path("--runner")?, path("--found")?);
    Ok(Options { runner, node: path("node")?, firefox: path("firefox")?, found, seed, seconds, cases })
}

/// The only file with this end below a directory whose own directories are not known by name.
fn only(directory: &Path, end: &str) -> Result<PathBuf> {
    let entries = std::fs::read_dir(directory).with_context(|| format!("reading {}", directory.display()))?;
    let found: Vec<PathBuf> =
        entries.flatten().map(|entry| entry.path().join(end)).filter(|path| path.is_file()).collect();
    let [path] = &found[..] else { bail!("{} files {end} in {}", found.len(), directory.display()) };
    Ok(path.clone())
}

/// PDFium's decoder: Node with the module from Firefox's archive, which is written beside what is found. The archive stands behind a few bytes of its own.
fn pdfium(options: &Options) -> Result<Program> {
    let archive = options.firefox.join("firefox/firefox/omni.ja");
    let bytes = std::fs::read(&archive).with_context(|| format!("reading {}", archive.display()))?;
    let mut archive = zip::ZipArchive::new(Cursor::new(bytes)).context("Firefox's archive")?;
    let mut module = Vec::new();
    archive.by_name(MODULE).context(MODULE)?.read_to_end(&mut module)?;
    let path = options.found.with_file_name("jbig2.wasm");
    std::fs::create_dir_all(&options.found)?;
    std::fs::write(&path, module).with_context(|| format!("writing {}", path.display()))?;
    let args = vec!["-e".into(), include_str!("pdfium.js").into(), path.to_string_lossy().into_owned()];
    Ok(Program { path: only(&options.node.join("release"), "bin/node")?, args })
}

fn answer<A>(outcome: Outcome<A>) -> Result<A> {
    match outcome {
        Outcome::Answer(answer) => Ok(answer),
        Outcome::OutOfTime => bail!("no answer in time"),
        Outcome::OutOfMemory(size) => bail!("no answer: {size} MB of memory"),
        Outcome::Broken(why) => bail!("no answer: {why}"),
    }
}

/// How many bits are others, or what else differs. What stands behind the last pixel of a row is nobody's.
fn difference(case: &Case, theirs: &Given) -> Option<String> {
    if case.ours.rows.is_empty() || theirs.rows.is_empty() {
        let is_none = case.ours.rows.is_empty() && theirs.rows.is_empty();
        return (!is_none).then(|| format!("here `{}`, there `{}`", case.ours.wrong, theirs.wrong));
    }
    let digits = case.width.div_ceil(8) * 2;
    if case.ours.rows.len() != theirs.rows.len() {
        return Some(format!("{} digits here, and {} there", case.ours.rows.len(), theirs.rows.len()));
    }
    let bits = |rows: &str, y: usize, x: usize| -> bool {
        let digit = rows.as_bytes()[y * digits + x / 4];
        char::from(digit).to_digit(16).unwrap_or(0) >> (3 - x % 4) & 1 == 1
    };
    let is_other = |&(y, x): &(usize, usize)| bits(&case.ours.rows, y, x) != bits(&theirs.rows, y, x);
    let count = (0..case.height).flat_map(|y| (0..case.width).map(move |x| (y, x))).filter(is_other).count();
    (count > 0).then(|| format!("{count} of {} pixels", case.width * case.height))
}

struct Sides {
    ours: Worker,
    theirs: Worker,
}

impl Sides {
    fn theirs(&mut self, case: &Case) -> Result<Given> {
        answer(self.theirs.ask(&json!({ "width": case.width, "height": case.height, "data": case.data }))?)
    }
}

fn run(options: &Options) -> Result<bool> {
    let pdfium = pdfium(options)?;
    let ours = Program { path: options.runner.clone(), args: Vec::new() };
    let sides =
        || Sides { ours: Worker::new(ours.clone(), LIMITS), theirs: Worker::new(pdfium.clone(), LIMITS) };
    if !options.cases.is_empty() {
        let mut sides = sides();
        let mut is_good = true;
        for path in &options.cases {
            let text =
                std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
            let mut case: Case = serde_json::from_str(&text)?;
            case.ours = answer(sides.ours.ask(&json!({ "jbig2": { "data": case.data } }))?)?;
            let difference = difference(&case, &sides.theirs(&case)?);
            is_good &= difference.is_none();
            println!("{}: {}", path.display(), difference.unwrap_or_else(|| "alike".into()));
        }
        return Ok(is_good);
    }
    // What PDFium does otherwise than the text is in the cases, and it has to do that still.
    let mut is_good = true;
    let mut theirs = Worker::new(pdfium.clone(), LIMITS);
    for (name, itu::Stream { width, height, data, gives }) in itu::given(Path::new(PROFILES))? {
        let Some((_, rows)) = gives.get(itu::PDFIUM) else { continue };
        let ours = Given { rows: rows.clone(), wrong: String::new() };
        let case = Case { width, height, data, ours, ..Case::default() };
        let given = answer(theirs.ask(&json!({ "width": width, "height": height, "data": case.data }))?)?;
        if let Some(what) = difference(&case, &given) {
            println!("{PROFILES}/{name}: PDFium does something else now: {what}");
            is_good = false;
        }
    }
    println!("seed {}, {} seconds", options.seed, options.seconds);
    let end = Instant::now() + Duration::from_secs(options.seconds);
    let (next, finds) =
        (AtomicU64::new(options.seed.wrapping_mul(1_000_000) % (1 << 40)), AtomicUsize::new(0));
    // What was in the streams, and how each ended: a comparison is worth what it reaches.
    let counts: Mutex<BTreeMap<String, usize>> = Mutex::default();
    std::thread::scope(|scope| -> Result<()> {
        let work = || -> Result<()> {
            let mut sides = sides();
            while Instant::now() < end && finds.load(Ordering::Relaxed) < FINDS {
                let seed = next.fetch_add(1, Ordering::Relaxed);
                let case: Case = answer(sides.ours.ask(&json!({ "jbig2": { "seed": seed } }))?)?;
                let theirs = sides.theirs(&case)?;
                let mut kinds = case.kinds.clone();
                kinds.sort();
                kinds.dedup();
                let ended = match difference(&case, &theirs) {
                    None => "alike",
                    Some(what) => {
                        let path = options.found.join(format!("{seed}.json"));
                        std::fs::write(&path, serde_json::to_string(&case)?)?;
                        println!("{}: {what} ({})", path.display(), case.kinds.join(", "));
                        finds.fetch_add(1, Ordering::Relaxed);
                        "different"
                    }
                };
                let mut counts = counts.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
                *counts.entry(format!("{}, {ended}", kinds.join(" and "))).or_default() += 1;
            }
            Ok(())
        };
        let workers: Vec<_> = (0..processors::share()).map(|_| scope.spawn(work)).collect();
        workers.into_iter().try_for_each(|worker| {
            worker.join().map_err(|_| anyhow::anyhow!("a thread of the comparison ended"))?
        })
    })?;
    let counts = counts.into_inner().unwrap_or_else(|poisoned| poisoned.into_inner());
    counts.iter().for_each(|(what, count)| println!("{count:>9}  {what}"));
    let finds = finds.into_inner();
    Compared { cases: counts.values().sum(), differ: finds }.say()?;
    Ok(is_good && finds == 0)
}

/// 0 when all are alike, 1 when something is not, 2 when it could not run.
pub fn main(arguments: impl Iterator<Item = String>) -> ExitCode {
    match options(arguments).and_then(|options| run(&options)) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(why) => {
            eprintln!("{why:#}");
            ExitCode::from(2)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn case(rows: &str) -> Case {
        Case {
            width: 9,
            height: 2,
            ours: Given { rows: rows.into(), wrong: String::new() },
            ..Case::default()
        }
    }

    /// spec 070 FR21: every pixel counts, and nothing behind the last one of a row.
    #[test]
    fn pixels_are_compared() {
        let given = |rows: &str| Given { rows: rows.into(), wrong: String::new() };
        assert_eq!(difference(&case("ff80ff80"), &given("ff80ff80")), None);
        assert_eq!(difference(&case("ff80ff80"), &given("ffffff81")), None);
        assert_eq!(difference(&case("ff80ff80"), &given("ff80ff00")).as_deref(), Some("1 of 18 pixels"));
        assert_eq!(difference(&case("ff80ff80"), &given("7f80fe00")).as_deref(), Some("3 of 18 pixels"));
        assert!(difference(&case("ff80ff80"), &given("ff80")).is_some());
    }

    /// spec 070 FR21: where one side has a picture and the other one stops, they differ, and where both stop they don't.
    #[test]
    fn ends_are_compared() {
        let stopped = Given { rows: String::new(), wrong: "abort".into() };
        assert!(difference(&case("ff80ff80"), &stopped).is_some());
        assert!(difference(&case(""), &Given { rows: "ff80ff80".into(), wrong: String::new() }).is_some());
        assert_eq!(difference(&case(""), &stopped), None);
    }

    /// spec 070 FR21: an answer of the Lean program is a case, and one that is kept is read again.
    #[test]
    fn cases_are_kept() {
        let text = r#"{"width":9,"height":2,"kinds":["text"],"data":"00ff","rows":"ff80ff80"}"#;
        let own: Case = serde_json::from_str(text).unwrap();
        assert_eq!((own.width, own.ours.rows.as_str(), own.data.as_str()), (9, "ff80ff80", "00ff"));
        let kept: Case = serde_json::from_str(&serde_json::to_string(&own).unwrap()).unwrap();
        assert_eq!((kept.kinds, kept.ours), (own.kinds, own.ours));
    }
}
