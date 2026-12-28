//! `cargo xtask conformance test262`: run the slices, judge every run, compare with what is expected
//! and say how it went (spec 004 FR1, FR4, FR5).

use std::collections::BTreeMap;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use anyhow::{Context as _, Result, ensure};

use crate::budget::Occasion;
use crate::expectations::{Expectations, Key, is_in};
use crate::judge::{Status, Verdict, judge};
use crate::metadata::Metadata;
use crate::runner::{Limits, Outcome, Program, Request, Worker};
use crate::runs::{self, Mode, Skips};

pub struct Options {
    /// The fetched suite: `external/test262/<version>`.
    pub suite: PathBuf,
    /// `tests/expectations/test262`: the skip list and the expectations of each version set.
    pub expectations: PathBuf,
    pub set: String,
    /// The version set's edition of ECMA-262.
    pub edition: String,
    pub runner: Program,
    /// What to run, from `test/`; without any, what the expectations say runs.
    pub slices: Vec<String>,
    /// Leave out the slices that the suite does not have or the expectations do not say run, instead of
    /// refusing them: another commit may not have them yet.
    pub if_present: bool,
    pub jobs: usize,
    /// What the runs are for: how the expectations are read.
    pub occasion: Occasion,
    pub steps: u64,
    pub limits: Limits,
    /// Write the expectations from this run.
    pub update: bool,
    /// Where every run's result goes, one JSON line each, after a line that says what ran.
    pub log: PathBuf,
    /// What is being run, for the log: the commit.
    pub origin: String,
}

/// When no more runs than this were asked for, the result of each is printed.
const FEW: usize = 10;

/// How a suite went.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Summary {
    /// Runs that do not pass and are not expected not to: they fail the suite (spec 004 FR4).
    pub unexpected: usize,
    /// Lines of the expectations that are not true any more: a landing refuses them (FR5).
    pub stale: usize,
    pub counts: BTreeMap<Status, usize>,
    /// Why the runs of `unexpected` do not pass, the most frequent reason first.
    pub reasons: Vec<Reason>,
}

/// Runs that do not pass and say the same.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reason {
    pub status: Status,
    pub why: String,
    pub runs: usize,
    /// One of their tests.
    pub test: String,
}

/// A run of the plan: what to ask, and what its test says about itself.
struct Planned {
    key: Key,
    metadata: Metadata,
    request: Request,
}

pub fn run(options: &Options) -> Result<Summary> {
    run_with(options, || {
        let mut worker = Worker::new(options.runner.clone(), options.limits);
        move |request: &Request| worker.ask(request)
    })
}

/// The same, with what answers the requests given by the caller: one `ask` per thread.
fn run_with<A>(options: &Options, asker: impl Fn() -> A + Sync) -> Result<Summary>
where
    A: FnMut(&Request) -> Result<Outcome>,
{
    let is_landing = options.occasion == Occasion::Landing;
    ensure!(is_landing || !options.update, "the expectations are written with the landing's budget");
    let file = options.expectations.join(format!("{}.txt", options.set));
    let mut expected = match std::fs::read_to_string(&file) {
        Ok(text) => Expectations::read(&text).with_context(|| format!("reading {}", file.display()))?,
        Err(_) => Expectations::default(),
    };
    let mut slices: Vec<String> = match options.slices.is_empty() {
        true => expected.slices.iter().cloned().collect(),
        false => options.slices.iter().map(|s| s.trim_end_matches('/').to_string()).collect(),
    };
    if options.if_present {
        slices.retain(|slice| expected.runs(slice) && options.suite.join("test").join(slice).exists());
        if slices.is_empty() {
            println!("test262: nothing of what was asked for runs here");
            return Ok(Summary::default());
        }
    }
    ensure!(!slices.is_empty(), "{} names no slice to run", file.display());
    let (planned, skipped) = plan(options, &slices)?;
    let started = Instant::now();
    let results = execute(options.jobs, &planned, asker)?;
    log(options, &slices, &results)?;

    let verdicts: BTreeMap<Key, Verdict> =
        results.iter().map(|(key, result)| (key.clone(), result.verdict.clone())).collect();
    println!(
        "test262 with the version set `{}` ({}): {} runs in {:.1} s",
        options.set,
        options.edition,
        verdicts.len(),
        started.elapsed().as_secs_f64()
    );
    for slice in &slices {
        let of_slice = verdicts.iter().filter(|(key, _)| is_in(&key.0, slice)).map(|(_, v)| v.status);
        let left_out = skipped.iter().filter(|(test, _)| is_in(test, slice)).count();
        println!(
            "  {slice}: {}{}",
            show_counts(&count(of_slice)),
            match left_out {
                0 => String::new(),
                n => format!("; {n} tests are on the skip list"),
            }
        );
    }
    let mut not_run: BTreeMap<&str, usize> = BTreeMap::new();
    skipped.values().for_each(|why| *not_run.entry(why).or_default() += 1);
    for (why, tests) in not_run {
        println!("  on the skip list: {tests} tests: {why}");
    }

    let comparison = expected.compare(&slices, &verdicts, options.occasion);
    let summary = Summary {
        unexpected: comparison.unexpected.len(),
        stale: comparison.passing.len() + comparison.gone.len(),
        counts: count(verdicts.values().map(|v| v.status)),
        reasons: reasons(comparison.unexpected.iter().map(|key| (key, &verdicts[key]))),
    };
    let name = |key: &Key| format!("{} [{}]", key.0, key.1.name());
    if options.update {
        let lost = expected.update(&slices, &verdicts);
        std::fs::write(&file, expected.print("test262", &options.set))
            .with_context(|| format!("writing {}", file.display()))?;
        println!("wrote {}", file.display());
        list("lost their explanation, because they go wrong in another way", &lost, name);
        return Ok(Summary { unexpected: 0, stale: 0, ..summary });
    }
    let result = |key: &Key| {
        let Verdict { status, why } = &verdicts[key];
        let why = if why.is_empty() { String::new() } else { format!(": {why}") };
        format!("{} {}{why}", status.name(), name(key))
    };
    if verdicts.len() <= FEW {
        list("results", &verdicts.keys().cloned().collect::<Vec<_>>(), result);
    } else {
        for Reason { status, why, runs, .. } in reasons(&verdicts).iter().filter(|r| r.runs > 1).take(FEW) {
            println!("  {runs} {}: {why}", status.name());
        }
    }
    list("not expected", &comparison.unexpected, result);
    list(&format!("pass now, and are still in {}", file.display()), &comparison.passing, name);
    list(&format!("are in {} and do not exist", file.display()), &comparison.gone, name);
    println!("every run: {}", options.log.display());
    Ok(summary)
}

/// Read every test of the slices: the runs it asks for, or why it is not run.
fn plan(options: &Options, slices: &[String]) -> Result<(Vec<Planned>, BTreeMap<String, String>)> {
    let read =
        |path: PathBuf| std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()));
    let skips = Skips::read(
        &read(options.expectations.join("skip.toml"))?,
        &read(options.suite.join("features.txt"))?,
    )?;
    let harness = options.suite.join("harness");
    let text = |path: &Path| path.to_str().map(str::to_string).context("a path is not UTF-8");
    let mut planned = Vec::new();
    let mut skipped = BTreeMap::new();
    for slice in slices {
        for test in runs::tests(&options.suite, slice)? {
            let path = options.suite.join("test").join(&test);
            let source = std::fs::read(&path).with_context(|| format!("reading {test}"))?;
            let metadata =
                Metadata::read(&String::from_utf8_lossy(&source)).with_context(|| format!("in {test}"))?;
            if let Some(why) =
                skips.reason(&test, &metadata, &options.edition).with_context(|| format!("in {test}"))?
            {
                skipped.insert(test, why);
                continue;
            }
            let preludes: Vec<PathBuf> = runs::preludes(&metadata).iter().map(|f| harness.join(f)).collect();
            for file in &preludes {
                ensure!(file.is_file(), "{test} includes {}, which is not there", file.display());
            }
            let preludes: Vec<String> = preludes.iter().map(|p| text(p)).collect::<Result<_>>()?;
            for mode in runs::modes(&metadata) {
                let asked = if mode == Mode::Raw { Mode::NonStrict } else { mode };
                let request = Request {
                    test: text(&path)?,
                    mode: asked.name(),
                    preludes: preludes.clone(),
                    steps: options.steps,
                };
                planned.push(Planned { key: (test.clone(), mode), metadata: metadata.clone(), request });
            }
        }
    }
    // Overlapping slices name a test twice. Runs with the same harness files follow each other, so
    // that a runner prepares them once.
    planned.sort_by(|a, b| (&a.request.preludes, &a.key).cmp(&(&b.request.preludes, &b.key)));
    planned.dedup_by(|a, b| a.key == b.key);
    Ok((planned, skipped))
}

struct Finished {
    verdict: Verdict,
    /// The steps the run took, when it answered.
    steps: Option<u64>,
    seconds: f64,
}

/// Run everything, on several runners at once.
fn execute<A>(
    jobs: usize,
    planned: &[Planned],
    asker: impl Fn() -> A + Sync,
) -> Result<BTreeMap<Key, Finished>>
where
    A: FnMut(&Request) -> Result<Outcome>,
{
    let next = AtomicUsize::new(0);
    let results = Mutex::new(BTreeMap::new());
    std::thread::scope(|scope| {
        let work = || -> Result<()> {
            let mut ask = asker();
            while let Some(run) = planned.get(next.fetch_add(1, Ordering::Relaxed)) {
                let started = Instant::now();
                let outcome = ask(&run.request)?;
                let steps = if let Outcome::Answer(answer) = &outcome { Some(answer.steps) } else { None };
                let verdict = judge(&run.metadata, &outcome);
                let finished = Finished { verdict, steps, seconds: started.elapsed().as_secs_f64() };
                results.lock().expect("no thread panicked").insert(run.key.clone(), finished);
            }
            Ok(())
        };
        let threads: Vec<_> = (0..jobs.max(1)).map(|_| scope.spawn(work)).collect();
        threads.into_iter().try_for_each(|t| t.join().expect("no thread panicked"))
    })?;
    let results = results.into_inner().expect("no thread panicked");
    ensure!(results.len() == planned.len(), "{} of {} runs have a result", results.len(), planned.len());
    Ok(results)
}

fn log(options: &Options, slices: &[String], results: &BTreeMap<Key, Finished>) -> Result<()> {
    let directory = options.log.parent().context("the log has no directory")?;
    std::fs::create_dir_all(directory).with_context(|| format!("creating {}", directory.display()))?;
    let mut text = Vec::new();
    let ran = serde_json::json!({ "slices": slices, "origin": options.origin, "steps": options.steps });
    writeln!(text, "{ran}")?;
    for ((test, mode), result) in results {
        let line = serde_json::json!({
            "test": test,
            "mode": mode.name(),
            "status": result.verdict.status.name(),
            "why": result.verdict.why,
            "steps": result.steps,
            "seconds": (result.seconds * 1000.0).round() / 1000.0,
        });
        writeln!(text, "{line}")?;
    }
    std::fs::write(&options.log, text).with_context(|| format!("writing {}", options.log.display()))
}

fn count(statuses: impl Iterator<Item = Status>) -> BTreeMap<Status, usize> {
    let mut counts = BTreeMap::new();
    statuses.for_each(|status| *counts.entry(status).or_default() += 1);
    counts
}

/// Every status in its own count: a timeout is neither a pass nor a fail (spec 004 FR4).
pub fn show_counts(counts: &BTreeMap<Status, usize>) -> String {
    let total: usize = counts.values().sum();
    let shown: Vec<String> = counts.iter().map(|(status, n)| format!("{n} {}", status.name())).collect();
    match shown.is_empty() {
        true => "no runs".to_string(),
        false => format!("{total} run{}: {}", if total == 1 { "" } else { "s" }, shown.join(", ")),
    }
}

/// Why runs do not pass, with how many say the same, the most frequent first: one mistake can be behind
/// hundreds of runs.
fn reasons<'a>(runs: impl IntoIterator<Item = (&'a Key, &'a Verdict)>) -> Vec<Reason> {
    let mut found: BTreeMap<(Status, &str), Reason> = BTreeMap::new();
    for ((test, _), Verdict { status, why }) in runs.into_iter().filter(|(_, v)| v.status != Status::Pass) {
        let new = || Reason { status: *status, why: why.clone(), runs: 0, test: test.clone() };
        found.entry((*status, why)).or_insert_with(new).runs += 1;
    }
    let mut found: Vec<Reason> = found.into_values().collect();
    found.sort_by_key(|reason| std::cmp::Reverse(reason.runs));
    found
}

/// The start of a list that can be long.
fn list(title: &str, keys: &[Key], show: impl Fn(&Key) -> String) {
    const SHOWN: usize = 40;
    if !keys.is_empty() {
        println!("{} {title}:", keys.len());
        keys.iter().take(SHOWN).for_each(|key| println!("  {}", show(key)));
        if keys.len() > SHOWN {
            println!("  … and {} more", keys.len() - SHOWN);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::runner::{Answer, Completion, Thrown};
    use std::time::Duration;

    /// A suite of a few tests in a directory of its own, removed at the end.
    struct Demo {
        root: PathBuf,
        options: Options,
    }

    impl Demo {
        fn new(name: &str) -> Demo {
            let root = std::env::temp_dir().join(format!("slean-ts-suite-{name}-{}", std::process::id()));
            let write = |path: &str, text: &str| {
                let path = root.join(path);
                std::fs::create_dir_all(path.parent().unwrap()).unwrap();
                std::fs::write(path, text).unwrap();
            };
            let features = "## Proposed language features\nnext\n## Standard language features\nlet\n";
            write("suite/features.txt", features);
            write("suite/harness/assert.js", "");
            write("suite/harness/sta.js", "");
            for test in ["good", "wrong", "slow", "todo", "stuck"] {
                write(&format!("suite/test/a/{test}.js"), "/*---\nflags: [onlyStrict]\n---*/");
            }
            write("suite/test/a/next.js", "/*---\nfeatures: [next]\n---*/");
            write("suite/test/a/part_FIXTURE.js", "not a test");
            write("expectations/skip.toml", "[directories]\n[editions]\n");
            let options = Options {
                suite: root.join("suite"),
                expectations: root.join("expectations"),
                set: "latest".into(),
                edition: "es2026".into(),
                runner: Program { path: "none".into(), args: vec![] },
                slices: vec!["a".into()],
                if_present: false,
                jobs: 2,
                occasion: Occasion::Landing,
                steps: 9,
                limits: Limits { time: Duration::from_secs(1), memory: 1 },
                update: false,
                log: root.join("log/latest.jsonl"),
                origin: "a commit".into(),
            };
            Demo { root, options }
        }

        /// Run it with answers that the tests' names give.
        fn run(&self) -> Summary {
            let answer = |request: &Request| {
                assert_eq!((request.mode, request.preludes.len(), request.steps), ("strict", 2, 9));
                let ended = |completion, message: &str| {
                    let error = Some(Thrown { name: "Test262Error".into(), message: message.into() });
                    let error = error.filter(|_| completion != Completion::Normal);
                    Answer { completion, in_: None, error, printed: vec![], async_: None, steps: 3 }
                };
                Ok(match request.test.rsplit('/').next().unwrap() {
                    "good.js" => Outcome::Answer(ended(Completion::Normal, "")),
                    "wrong.js" => Outcome::Answer(ended(Completion::Throw, "1 is not 2")),
                    "slow.js" => Outcome::Answer(ended(Completion::OutOfSteps, "")),
                    "todo.js" => Outcome::Answer(ended(Completion::Unsupported, "classes")),
                    "stuck.js" => Outcome::Broken("it ended".into()),
                    other => panic!("{other} was run"),
                })
            };
            run_with(&self.options, || answer).unwrap()
        }

        fn expect(&self, text: &str) {
            std::fs::write(self.options.expectations.join("latest.txt"), text).unwrap();
        }
    }

    impl Drop for Demo {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.root);
        }
    }

    const EXPECTED: &str = "run a\nfail a/wrong.js [strict]: known\ntimeout a/slow.js [strict]: known\n\
        skip a/todo.js [strict]: known\ncrash a/stuck.js [strict]: known\n";

    /// spec 004 FR4: a timeout has its own count, and is neither a pass nor a fail.
    #[test]
    fn runner_counts_timeouts_apart() {
        let demo = Demo::new("timeouts");
        demo.expect(EXPECTED);
        let summary = demo.run();
        for status in Status::ALL {
            assert_eq!(summary.counts.get(&status), Some(&1), "{status:?}");
        }
        assert_eq!((summary.unexpected, summary.stale), (0, 0));
        assert_eq!(show_counts(&summary.counts), "5 runs: 1 pass, 1 fail, 1 crash, 1 timeout, 1 skip");
    }

    /// spec 004 FR4: the runs that say the same are counted together, each status by itself, most first.
    #[test]
    fn reasons_are_counted() {
        let mut runs = BTreeMap::new();
        for (status, why, count) in [
            (Status::Pass, "", 9),
            (Status::Skip, "unsupported: x", 3),
            (Status::Fail, "1 is not 2", 2),
            (Status::Crash, "1 is not 2", 4),
            (Status::Fail, "once", 1),
        ] {
            for i in 0..count {
                let key = (format!("{}/{why}/{i}.js", status.name()), Mode::Strict);
                runs.insert(key, Verdict { status, why: why.into() });
            }
        }
        let found: Vec<String> = reasons(&runs)
            .iter()
            .map(|r| format!("{} {}: {}, as in {}", r.runs, r.status.name(), r.why, r.test))
            .collect();
        let expected = [
            "4 crash: 1 is not 2, as in crash/1 is not 2/0.js",
            "3 skip: unsupported: x, as in skip/unsupported: x/0.js",
            "2 fail: 1 is not 2, as in fail/1 is not 2/0.js",
            "1 fail: once, as in fail/once/0.js",
        ];
        assert_eq!(found, expected);
    }

    /// spec 004 FR10: on another commit, a test that the suite does not have, or that its expectations do not
    /// run, says nothing; asked for by itself, it is an error.
    #[test]
    fn absent_slices_are_left_out_when_asked() {
        let mut demo = Demo::new("present");
        demo.expect(EXPECTED);
        demo.options.if_present = true;
        for (slice, unexpected) in [("a/wrong.js", 0), ("a/none.js", 0), ("b", 0)] {
            demo.options.slices = vec![slice.into()];
            assert_eq!(demo.run().unexpected, unexpected, "{slice}");
        }
        demo.expect(&EXPECTED.replace("fail a/wrong.js [strict]: known\n", ""));
        demo.options.slices = vec!["a/wrong.js".into(), "a/none.js".into()];
        let summary = demo.run();
        assert_eq!((summary.unexpected, summary.reasons[0].test.as_str()), (1, "a/wrong.js"));
        // The expectations do not run it, so the suite would not have seen it.
        demo.expect("run b\n");
        assert_eq!(demo.run(), Summary::default());
        demo.options.if_present = false;
        let refused = run_with(&demo.options, || |_: &Request| panic!("a run"));
        assert!(refused.unwrap_err().to_string().contains("a/none.js"));
    }

    /// spec 002 FR13: a run that was skipped is not a pass: without its line in the expectations it
    /// fails the suite, as anything does that is not a pass.
    #[test]
    fn runner_never_passes_with_skips() {
        let demo = Demo::new("skips");
        assert_eq!(demo.run().unexpected, 4);
        for line in EXPECTED.lines().skip(1) {
            demo.expect(&EXPECTED.replace(&format!("{line}\n"), ""));
            assert_eq!(demo.run().unexpected, 1, "without `{line}`");
        }
    }

    /// spec 004 FR5: `--update` writes the expectations that make the same results expected.
    #[test]
    fn updated_expectations_are_met() {
        let mut demo = Demo::new("update");
        demo.options.update = true;
        demo.run();
        demo.options.update = false;
        demo.options.slices.clear();
        assert_eq!(demo.run().unexpected, 0);
        demo.expect(&EXPECTED.replace("fail a/wrong.js", "fail a/good.js"));
        let summary = demo.run();
        assert_eq!((summary.unexpected, summary.stale), (1, 1));
    }
}
