//! `cargo xtask conformance test262`: run the slices, judge every run, compare with what is expected
//! and say how it went (spec 004 FR1, FR4, FR5).

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::time::{Duration, Instant};

use anyhow::{Context as _, Result, ensure};

use crate::budget::Occasion;
use crate::expectations::{Cause, Expectations, Key, is_in};
use crate::judge::{Status, judge};
use crate::log::{Log, Logged, Ran};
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
    /// Take the results of the last run from the log, and run nothing.
    pub last: bool,
    pub jobs: usize,
    /// What the runs are for. A landing leaves the runs that are known to be too long to the cycle.
    pub occasion: Occasion,
    /// The most steps of a run that a landing waits for.
    pub landing_steps: u64,
    /// What stops a run.
    pub limits: Limits,
    /// How the runs go on that these limits cut short. Without it, they are timeouts.
    pub long: Option<Long>,
    /// Write the expectations from this run.
    pub update: bool,
    /// Where every run's result goes.
    pub log: PathBuf,
    /// What is being run, for the log: the commit.
    pub origin: String,
}

/// The runs that need more than the others.
#[derive(Clone, Copy, Debug)]
pub struct Long {
    pub limits: Limits,
    /// How many go at once. Each may take all the memory that its limits allow.
    pub jobs: usize,
}

/// When no more runs than this were asked for, the result of each is printed.
const FEW: usize = 10;

/// How a suite went.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Summary {
    /// Runs that do not pass, or not in time, and are not expected not to: they fail the suite (spec 004 FR4).
    pub unexpected: usize,
    /// Lines of the expectations that are not true any more: a landing refuses them (FR5).
    pub stale: usize,
    pub counts: BTreeMap<Status, usize>,
    /// What the runs of `unexpected` say, the most frequent first.
    pub reasons: Vec<Reason>,
}

/// Runs that say the same.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reason {
    pub cause: Cause,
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
    run_with(options, |limits| {
        let mut worker = Worker::new(options.runner.clone(), limits);
        move |request: &Request| worker.ask(request)
    })
}

/// The same, with what answers the requests given by the caller: one `ask` per thread and limits.
fn run_with<A>(options: &Options, asker: impl Fn(Limits) -> A + Sync) -> Result<Summary>
where
    A: FnMut(&Request) -> Result<Outcome>,
{
    let is_landing = options.occasion == Occasion::Landing;
    let steps = options.long.map_or(options.limits.steps, |long| long.limits.steps);
    ensure!(!is_landing || !options.update, "the expectations are written with the cycle's budget");
    let file = options.expectations.join(format!("{}.txt", options.set));
    let mut expected = match std::fs::read_to_string(&file) {
        Ok(text) => Expectations::read(&text).with_context(|| format!("reading {}", file.display()))?,
        Err(_) => Expectations::default(),
    };
    let last = options.last.then(|| last_log(options)).transpose()?;
    let slices = match &last {
        Some(last) => last.ran.slices.clone(),
        None => slices(options, &expected)?,
    };
    if slices.is_empty() {
        println!("test262: nothing of what was asked for runs here");
        return Ok(Summary::default());
    }
    let (mut planned, skipped) = plan(options, &slices)?;
    let keys: BTreeSet<Key> = planned.iter().map(|run| run.key.clone()).collect();
    let is_slow = |run: &Planned| expected.of(&run.key).is_some_and(Cause::is_slow);
    // Of some runs the end is known already. A landing does not wait for the long ones, and an update of everything
    // does not either; the cycle has them, and leaves out those that do not end in its budget either. What is asked
    // for by name runs.
    let is_everything = options.slices.is_empty();
    planned.retain(|run| match expected.of(&run.key) {
        Some(cause) if is_landing || (is_everything && options.update) => !cause.is_slow(),
        Some(cause) if is_everything => cause.status != Status::Timeout,
        _ => true,
    });
    let (slow, others): (Vec<&Planned>, Vec<&Planned>) = planned.iter().partition(|run| is_slow(run));
    let started = Instant::now();
    let log = match last {
        Some(last) => last,
        None => {
            let ran = Ran {
                slices: slices.clone(),
                origin: options.origin.clone(),
                steps,
                left: keys.len() - planned.len(),
            };
            let log = Log { ran, runs: execute(options, &slow, &others, asker)? };
            log.write(&options.log)?;
            log
        }
    };
    let results: BTreeMap<Key, &Logged> = log.runs.iter().map(|run| (run.key(), run)).collect();
    ensure!(
        results.keys().all(|key| keys.contains(key)) && results.len() + log.ran.left == keys.len(),
        "{} has other runs than the suite: it was changed since",
        options.log.display()
    );
    let now: BTreeMap<Key, Option<Cause>> = results
        .iter()
        .map(|(key, run)| (key.clone(), Cause::of(&run.verdict(), run.steps, options.landing_steps)))
        .collect();

    println!(
        "test262 with the version set `{}` ({}): {} runs {}",
        options.set,
        options.edition,
        results.len(),
        match options.last {
            true => format!("of the last time, on {}", log.ran.origin),
            false => format!("in {:.1} s", started.elapsed().as_secs_f64()),
        }
    );
    for slice in &slices {
        let of_slice = results.iter().filter(|(key, _)| is_in(&key.0, slice)).map(|(_, run)| run.status);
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
    if log.ran.left > 0 {
        println!(
            "  not run: {} runs that are listed as {}",
            log.ran.left,
            match (is_landing, options.update) {
                (true, _) => "too long for a landing (`--budget cycle`)",
                (_, true) => "long or as timeouts, and keep their lines",
                _ => "timeouts",
            }
        );
    }

    let comparison = expected.compare(&slices, &keys, &now);
    let listed = |key: &Key| now.get(key).and_then(Option::as_ref);
    let summary = Summary {
        unexpected: comparison.unexpected.len(),
        stale: comparison.passing.len() + comparison.gone.len(),
        counts: count(results.values().map(|run| run.status)),
        reasons: reasons(comparison.unexpected.iter().filter_map(|key| Some((key, listed(key)?)))),
    };
    let name = |key: &Key| format!("{} [{}]", key.0, key.1.name());
    if options.update {
        ensure!(log.ran.steps == steps, "the last run was not with the cycle's budget");
        let every: Vec<String> = expected.slices.iter().chain(&slices).cloned().collect();
        let all = plan(options, &every)?.0.into_iter().map(|run| run.key).collect();
        let lost = expected.update(&slices, &all, &now);
        std::fs::write(&file, expected.print("test262", &options.set))
            .with_context(|| format!("writing {}", file.display()))?;
        println!("wrote {}", file.display());
        list("lost their explanation, because they go wrong in another way", lost.iter().map(name));
        return Ok(Summary { unexpected: 0, stale: 0, ..summary });
    }
    let result = |key: &Key| match listed(key) {
        Some(cause) => format!("{} {}: {}", cause.word(), name(key), cause.why),
        None => format!("pass {}", name(key)),
    };
    if results.len() <= FEW {
        list("results", results.keys().map(result));
    } else {
        let all = now.iter().filter_map(|(key, cause)| Some((key, cause.as_ref()?)));
        for Reason { cause, runs, .. } in reasons(all).iter().filter(|reason| reason.runs > 1).take(FEW) {
            println!("  {runs} {cause}");
        }
    }
    list("not expected", comparison.unexpected.iter().map(result));
    list(&format!("pass now, and are still in {}", file.display()), comparison.passing.iter().map(name));
    list(&format!("are in {} and not in the suite", file.display()), comparison.gone.into_iter());
    println!("every run: {}", options.log.display());
    Ok(summary)
}

/// The log of the last run, for the slices of that run.
fn last_log(options: &Options) -> Result<Log> {
    ensure!(options.slices.is_empty(), "the last run says itself what it was of");
    let text = std::fs::read_to_string(&options.log);
    Log::read(&text.with_context(|| format!("reading {}", options.log.display()))?)
}

/// What to run.
fn slices(options: &Options, expected: &Expectations) -> Result<Vec<String>> {
    if options.slices.is_empty() {
        let slices: Vec<String> = expected.slices.iter().cloned().collect();
        ensure!(!slices.is_empty(), "the expectations of `{}` name no slice to run", options.set);
        everything_has_a_place(options, &slices)?;
        return Ok(slices);
    }
    let mut slices: Vec<String> =
        options.slices.iter().map(|slice| slice.trim_end_matches('/').to_string()).collect();
    if options.if_present {
        slices.retain(|slice| expected.runs(slice) && options.suite.join("test").join(slice).exists());
    }
    Ok(slices)
}

/// Every test is in a slice that runs, or in a directory that the skip list names with its reason (FR1).
fn everything_has_a_place(options: &Options, slices: &[String]) -> Result<()> {
    let skips = skips(options)?;
    let tests = runs::tests(&options.suite, "")?;
    let is_run = |test: &str| slices.iter().any(|slice| is_in(test, slice));
    let mut nowhere = tests.iter().filter(|test| !is_run(test) && skips.directory(test).is_none());
    if let Some(first) = nowhere.next() {
        let more = nowhere.count();
        anyhow::bail!("{first} and {more} other tests do not run, and are not on the skip list either");
    }
    Ok(())
}

fn skips(options: &Options) -> Result<Skips> {
    Skips::read(&read(&options.expectations.join("skip.toml"))?, &read(&options.suite.join("features.txt"))?)
}

fn read(path: &Path) -> Result<String> {
    std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))
}

/// Read every test of the slices: the runs it asks for, or why it is not run.
fn plan(options: &Options, slices: &[String]) -> Result<(Vec<Planned>, BTreeMap<String, String>)> {
    let skips = skips(options)?;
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
                    steps: options.limits.steps,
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

/// How often a suite says how far it is.
const EVERY: Duration = Duration::from_secs(30);

/// What is left to run.
struct Queue<'a> {
    slow: VecDeque<&'a Planned>,
    others: std::slice::Iter<'a, &'a Planned>,
}

/// The results so far.
struct Done {
    runs: BTreeMap<Key, Logged>,
    said: Instant,
}

/// Run everything, on several runners at once: `slow` is known to need more than `others`, and starts first,
/// so that nothing waits for one that started last. What turns out to need more joins it, and starts again.
/// The results are in the order of the runs.
fn execute<A>(
    options: &Options,
    slow: &[&Planned],
    others: &[&Planned],
    asker: impl Fn(Limits) -> A + Sync,
) -> Result<Vec<Logged>>
where
    A: FnMut(&Request) -> Result<Outcome>,
{
    let started = Instant::now();
    let total = slow.len() + others.len();
    let queue = Mutex::new(Queue { slow: slow.iter().copied().collect(), others: others.iter() });
    let done = Mutex::new(Done { runs: BTreeMap::new(), said: started });
    // Without limits of their own, the runs that are known to be slow are runs like others.
    let long = options.long.unwrap_or(Long { limits: options.limits, jobs: options.jobs });
    let next = |takes_slow: bool| {
        let mut queue = queue.lock().expect("no thread panicked");
        let slow = if takes_slow { queue.slow.pop_front() } else { None };
        slow.map(|run| (run, true)).or_else(|| queue.others.next().map(|run| (*run, false)))
    };
    let work = |takes_slow: bool| -> Result<()> {
        let (mut ask, mut ask_slow) = (asker(options.limits), asker(long.limits));
        while let Some((run, is_slow)) = next(takes_slow) {
            let started_run = Instant::now();
            let outcome = match is_slow {
                true => ask_slow(&Request { steps: long.limits.steps, ..run.request.clone() })?,
                false => ask(&run.request)?,
            };
            if !is_slow && options.long.is_some() && outcome.is_cut_short() {
                queue.lock().expect("no thread panicked").slow.push_back(run);
                continue;
            }
            let verdict = judge(&run.metadata, &outcome);
            let logged = Logged {
                test: run.key.0.clone(),
                mode: run.key.1,
                status: verdict.status,
                why: verdict.why,
                steps: if let Outcome::Answer(answer) = &outcome { Some(answer.steps) } else { None },
                seconds: (started_run.elapsed().as_secs_f64() * 1000.0).round() / 1000.0,
            };
            let mut done = done.lock().expect("no thread panicked");
            done.runs.insert(run.key.clone(), logged);
            if done.said.elapsed() >= EVERY {
                done.said = Instant::now();
                println!("  {} of {total} runs after {} s", done.runs.len(), started.elapsed().as_secs());
            }
        }
        Ok(())
    };
    let (jobs, slow_jobs) = (options.jobs.max(1), long.jobs.max(1));
    let threads = |count: usize| {
        std::thread::scope(|scope| {
            let work = &work;
            let threads: Vec<_> = (0..count).map(|i| scope.spawn(move || work(i < slow_jobs))).collect();
            threads.into_iter().try_for_each(|t| t.join().expect("no thread panicked"))
        })
    };
    threads(jobs)?;
    // What turned out to be slow after the threads that take such runs had seen the queue empty.
    threads(slow_jobs.min(jobs))?;
    let runs = done.into_inner().expect("no thread panicked").runs;
    ensure!(runs.len() == total, "{} of {total} runs have a result", runs.len());
    Ok(runs.into_values().collect())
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

/// What the listed runs say, with how many say the same, the most frequent first: one mistake can be behind
/// hundreds of runs.
fn reasons<'a>(runs: impl IntoIterator<Item = (&'a Key, &'a Cause)>) -> Vec<Reason> {
    let mut found: BTreeMap<&Cause, Reason> = BTreeMap::new();
    for ((test, _), cause) in runs {
        let new = || Reason { cause: cause.clone(), runs: 0, test: test.clone() };
        found.entry(cause).or_insert_with(new).runs += 1;
    }
    let mut found: Vec<Reason> = found.into_values().collect();
    found.sort_by_key(|reason| std::cmp::Reverse(reason.runs));
    found
}

/// The start of a list that can be long.
fn list(title: &str, lines: impl ExactSizeIterator<Item = String>) {
    const SHOWN: usize = 40;
    let count = lines.len();
    if count > 0 {
        println!("{count} {title}:");
        lines.take(SHOWN).for_each(|line| println!("  {line}"));
        if count > SHOWN {
            println!("  … and {} more", count - SHOWN);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::judge::Verdict;
    use crate::runner::{Answer, Completion, Thrown};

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
            for test in ["good", "wrong", "slow", "long", "todo", "stuck"] {
                write(&format!("suite/test/a/{test}.js"), "/*---\nflags: [onlyStrict]\n---*/");
            }
            write("suite/test/a/next.js", "/*---\nfeatures: [next]\n---*/");
            write("suite/test/a/part_FIXTURE.js", "not a test");
            write("suite/test/other/x.js", "/*---\n---*/");
            write(
                "expectations/skip.toml",
                "[directories]\nother = \"of another standard\"\n[features]\n[editions]\n",
            );
            let options = Options {
                suite: root.join("suite"),
                expectations: root.join("expectations"),
                set: "latest".into(),
                edition: "es2026".into(),
                runner: Program { path: "none".into(), args: vec![] },
                slices: vec!["a".into()],
                if_present: false,
                last: false,
                jobs: 2,
                occasion: Occasion::Cycle,
                landing_steps: LANDING.steps,
                limits: LANDING,
                long: Some(Long { limits: CYCLE, jobs: 1 }),
                update: false,
                log: root.join("log/latest.jsonl"),
                origin: "a commit".into(),
            };
            Demo { root, options }
        }

        /// Run it with answers that the tests' names give, each after the steps it needs.
        fn run(&self) -> Summary {
            let answer = |limits: Limits, request: &Request| {
                assert_eq!((request.mode, request.preludes.len()), ("strict", 2));
                assert_eq!(request.steps, limits.steps);
                let ended = |completion, message: &str, steps: u64| {
                    let is_enough = steps <= request.steps;
                    let error = Thrown { name: "Test262Error".into(), message: message.into() };
                    Outcome::Answer(Answer {
                        completion: if is_enough { completion } else { Completion::OutOfSteps },
                        in_: None,
                        error: (is_enough && completion != Completion::Normal).then_some(error),
                        printed: vec![],
                        async_: None,
                        steps: steps.min(request.steps),
                    })
                };
                Ok(match request.test.rsplit('/').next().unwrap() {
                    "good.js" => ended(Completion::Normal, "", 5),
                    "long.js" => ended(Completion::Normal, "", 6),
                    "wrong.js" => ended(Completion::Throw, "1 is not 2", 3),
                    "slow.js" => ended(Completion::Normal, "", 99),
                    "todo.js" => ended(Completion::Unsupported, "classes", 3),
                    "stuck.js" => Outcome::Broken("it ended".into()),
                    other => panic!("{other} was run"),
                })
            };
            run_with(&self.options, |limits| move |request: &Request| answer(limits, request)).unwrap()
        }

        fn refused(&self) -> String {
            let ran = run_with(&self.options, |_| |request: &Request| panic!("{} was run", request.test));
            format!("{:#}", ran.unwrap_err())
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

    const EXPECTED: &str = "run a\nlong: known\n  a/long.js [strict]\nfail: known\n  a/wrong.js [strict]\n\
        crash: known\n  a/stuck.js [strict]\ntimeout: known\n  a/slow.js [strict]\n\
        skip: known\n  a/todo.js [strict]\n";

    const LANDING: Limits = Limits { steps: 5, time: Duration::from_secs(1), memory: 1 };
    const CYCLE: Limits = Limits { steps: 9, time: Duration::from_secs(9), memory: 9 };

    /// spec 004 FR10: no more long runs go at once than their memory allows, whether they are listed as long or
    /// turn out to be, and all of them end.
    #[test]
    fn long_runs_do_not_go_all_at_once() {
        let mut demo = Demo::new("memory");
        let suite = demo.options.suite.join("test/a");
        std::fs::remove_dir_all(&suite).unwrap();
        std::fs::create_dir_all(&suite).unwrap();
        for i in 0..24 {
            let name = if i < 20 { "long" } else { "short" };
            std::fs::write(suite.join(format!("{name}{i}.js")), "/*---\nflags: [module]\n---*/").unwrap();
        }
        demo.options.jobs = 8;
        demo.options.long = Some(Long { limits: CYCLE, jobs: 3 });
        for listed in [0..0, 0..20, 5..12] {
            let not_listed = 20 - listed.len();
            let lines: String = listed.map(|i| format!("  a/long{i}.js [module]\n")).collect();
            demo.expect(&format!("run a\nlong: known\n{lines}"));
            // How many long runs go, and the most that did.
            let going = Mutex::new((0, 0));
            let asker = |limits: Limits| {
                let going = &going;
                move |request: &Request| {
                    let is_long = request.test.contains("long");
                    let has_more = limits.steps == CYCLE.steps;
                    assert!(is_long || !has_more, "{} got more than it needs", request.test);
                    if has_more {
                        let mut going = going.lock().unwrap();
                        going.0 += 1;
                        going.1 = going.0.max(going.1);
                    }
                    std::thread::sleep(Duration::from_millis(2));
                    if has_more {
                        going.lock().unwrap().0 -= 1;
                    }
                    let is_enough = has_more || !is_long;
                    Ok(Outcome::Answer(Answer {
                        completion: if is_enough { Completion::Normal } else { Completion::OutOfSteps },
                        in_: None,
                        error: None,
                        printed: vec![],
                        async_: None,
                        steps: if is_long { 8 } else { 3 },
                    }))
                }
            };
            let summary = run_with(&demo.options, asker).unwrap();
            assert_eq!(show_counts(&summary.counts), "24 runs: 24 pass");
            assert_eq!((summary.unexpected, summary.stale), (not_listed, 0));
            let most = going.into_inner().unwrap().1;
            assert!((1..=3).contains(&most), "{most} long runs at once");
        }
    }

    /// spec 004 FR4: a timeout has its own count, and is neither a pass nor a fail.
    #[test]
    fn runner_counts_timeouts_apart() {
        let demo = Demo::new("timeouts");
        demo.expect(EXPECTED);
        let summary = demo.run();
        assert_eq!((summary.unexpected, summary.stale), (0, 0));
        assert_eq!(show_counts(&summary.counts), "6 runs: 2 pass, 1 fail, 1 crash, 1 timeout, 1 skip");
    }

    /// spec 004 FR10, spec 002 FR13: a landing does not wait for the runs that are listed as too long, and says how
    /// many they are; the cycle does so with those that do not end in its budget either.
    #[test]
    fn a_landing_leaves_long_runs_to_the_cycle() {
        let mut demo = Demo::new("landing");
        demo.expect(EXPECTED);
        demo.options.occasion = Occasion::Landing;
        demo.options.long = None;
        let summary = demo.run();
        assert_eq!((summary.unexpected, summary.stale), (0, 0));
        assert_eq!(show_counts(&summary.counts), "4 runs: 1 pass, 1 fail, 1 crash, 1 skip");
        let log = Log::read(&std::fs::read_to_string(&demo.options.log).unwrap()).unwrap();
        assert_eq!((log.ran.left, log.runs.len()), (2, 4));
        // The cycle has the long ones, and not the timeouts, whose end is known, unless one is asked for.
        demo.options.occasion = Occasion::Cycle;
        demo.options.long = Some(Long { limits: CYCLE, jobs: 1 });
        demo.options.slices.clear();
        let summary = demo.run();
        assert_eq!((summary.unexpected, summary.stale), (0, 0));
        assert_eq!(show_counts(&summary.counts), "5 runs: 2 pass, 1 fail, 1 crash, 1 skip");
        demo.options.slices = vec!["a/slow.js".into()];
        assert_eq!(show_counts(&demo.run().counts), "1 run: 1 timeout");
        demo.options.occasion = Occasion::Landing;
        demo.options.long = None;
        demo.options.slices = vec!["a".into()];
        // One that is not listed is a timeout there.
        demo.expect(&EXPECTED.replace("long: known\n  a/long.js [strict]\n", ""));
        assert_eq!(demo.run().reasons[0].cause.word(), "timeout");
    }

    /// spec 004 FR4: the runs that say the same are counted together, each status by itself, most first.
    #[test]
    fn reasons_are_counted() {
        let mut runs = BTreeMap::new();
        for (status, why, count) in [
            (Status::Skip, "unsupported: x", 3),
            (Status::Fail, "1 is not 2", 2),
            (Status::Crash, "1 is not 2", 4),
            (Status::Fail, "once", 1),
        ] {
            let cause = Cause::of(&Verdict { status, why: why.into() }, None, 0).unwrap();
            for i in 0..count {
                runs.insert((format!("{}/{why}/{i}.js", status.name()), Mode::Strict), cause.clone());
            }
        }
        let show = |reason: &Reason| format!("{} {}, as in {}", reason.runs, reason.cause, reason.test);
        let found: Vec<String> = reasons(&runs).iter().map(show).collect();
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
        for slice in ["a/wrong.js", "a/none.js", "b"] {
            demo.options.slices = vec![slice.into()];
            assert_eq!(demo.run().unexpected, 0, "{slice}");
        }
        demo.expect(&EXPECTED.replace("fail: known\n  a/wrong.js [strict]\n", ""));
        demo.options.slices = vec!["a/wrong.js".into(), "a/none.js".into()];
        let summary = demo.run();
        assert_eq!((summary.unexpected, summary.reasons[0].test.as_str()), (1, "a/wrong.js"));
        // The expectations do not run it, so the suite would not have seen it.
        demo.expect("run b\n");
        assert_eq!(demo.run(), Summary::default());
        demo.options.if_present = false;
        assert!(demo.refused().contains("a/none.js"));
    }

    /// spec 002 FR13: a run that was skipped is not a pass: without its line in the expectations it
    /// fails the suite, as anything does that is not a pass.
    #[test]
    fn runner_never_passes_with_skips() {
        let demo = Demo::new("skips");
        assert_eq!(demo.run().unexpected, 5);
        for line in EXPECTED.lines().filter(|line| line.starts_with("  ")) {
            demo.expect(&EXPECTED.replace(&format!("{line}\n"), ""));
            assert_eq!(demo.run().unexpected, 1, "without `{line}`");
        }
    }

    /// spec 004 FR1: when everything runs, every test is in a slice or has a reason not to be.
    #[test]
    fn every_directory_runs_or_is_on_the_skip_list() {
        let mut demo = Demo::new("everything");
        demo.options.slices.clear();
        demo.expect(EXPECTED);
        assert_eq!(demo.run().unexpected, 0);
        std::fs::create_dir_all(demo.options.suite.join("test/new/in")).unwrap();
        std::fs::write(demo.options.suite.join("test/new/in/y.js"), "/*---\n---*/").unwrap();
        assert!(demo.refused().contains("new/in/y.js and 0 other tests do not run"), "{}", demo.refused());
        demo.options.slices = vec!["a".into()];
        assert_eq!(demo.run().unexpected, 0);
    }

    /// spec 004 FR5: `--update` writes the expectations that make the same results expected, from this run or
    /// from the last one.
    #[test]
    fn updated_expectations_are_met() {
        let mut demo = Demo::new("update");
        demo.options.update = true;
        demo.run();
        demo.options.update = false;
        demo.options.slices.clear();
        let summary = demo.run();
        assert_eq!((summary.unexpected, summary.stale), (0, 0));
        let written = std::fs::read_to_string(demo.options.expectations.join("latest.txt")).unwrap();

        // An update of everything leaves out what takes long, and an update of a directory does not.
        demo.options.update = true;
        assert_eq!(show_counts(&demo.run().counts), "4 runs: 1 pass, 1 fail, 1 crash, 1 skip");
        assert_eq!(std::fs::read_to_string(demo.options.expectations.join("latest.txt")).unwrap(), written);
        demo.options.update = false;

        // A run that is left out keeps its line, so that one has to be right.
        let expected = EXPECTED.replace("a/wrong.js", "a/good.js");
        demo.expect(&expected.replace("timeout: known", "timeout: out of steps"));
        let summary = demo.run();
        assert_eq!((summary.unexpected, summary.stale), (1, 1));
        demo.options.last = true;
        let nothing = |_| |request: &Request| panic!("{} was run", request.test);
        assert_eq!(run_with(&demo.options, nothing).unwrap(), summary);
        demo.options.update = true;
        run_with(&demo.options, nothing).unwrap();
        let again = std::fs::read_to_string(demo.options.expectations.join("latest.txt")).unwrap();
        assert_eq!(again, written);

        // With other steps, the last run says something else; and a suite that has changed is another one.
        demo.options.long = Some(Long { limits: Limits { steps: 10, ..CYCLE }, jobs: 1 });
        assert!(demo.refused().contains("not with the cycle's budget"));
        demo.options.long = Some(Long { limits: CYCLE, jobs: 1 });
        std::fs::remove_file(demo.options.suite.join("test/a/good.js")).unwrap();
        assert!(demo.refused().contains("other runs than the suite"));
        demo.options.occasion = Occasion::Landing;
        assert!(demo.refused().contains("the cycle's budget"));
    }
}
