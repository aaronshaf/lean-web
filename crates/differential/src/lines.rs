//! Cases that are a line each (spec 004 FR6, spec 006 FR16): calls of Temporal, which `temporal.txt` writes, and the years of its calendars. All
//! engines say what comes of a line, and so does the semantics, with the profile of each of them in turn: no profile has a Temporal of its own.
//! Where an engine does something else, a row of `docs/disagreements.md` may say so: which lines that is about is in `rows.rs`.

use std::collections::BTreeMap;
use std::path::Path;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

use anyhow::{Context as _, Result};
use conformance::{Answer, Compared, Completion, Limits, Outcome, Program, Request, Worker};
use numbers::Random;

use crate::compare::{Engine, with_profile};
use crate::grammar::{Grammar, Writer};
use crate::rows;

const GRAMMAR: &str = include_str!("temporal.txt");
/// What the lines use.
const PRELUDE: &str = include_str!("temporal.js");

/// What the lines are about.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum About {
    /// Calls, from the grammar.
    Calls,
    /// Every year of `YEARS` in all calendars, and then others.
    Years,
}

/// The names of the two, as the command line has them.
pub const ABOUT: [(&str, About); 2] = [("temporal", About::Calls), ("calendars", About::Years)];

/// How many lines come from one seed. An engine is asked for all of them at once.
const LINES: usize = 40;

/// What stops a line of ours. Most take some ten thousand steps. The text counts the days between two dates one by one, so a line about ten
/// thousand years takes too many, and is told apart.
const LIMITS: Limits = Limits { steps: 4_000_000, time: Duration::from_secs(120), memory: 4096 };

/// The calendars but for that of ISO 8601.
pub const CALENDARS: [&str; 15] = [
    "buddhist",
    "chinese",
    "coptic",
    "dangi",
    "ethioaa",
    "ethiopic",
    "gregory",
    "hebrew",
    "indian",
    "islamic-civil",
    "islamic-tbla",
    "islamic-umalqura",
    "japanese",
    "persian",
    "roc",
];

/// The years that are looked at first, each once in every calendar, and those of which some come behind them.
const YEARS: std::ops::RangeInclusive<i64> = -2500..=3500;
const FAR: std::ops::RangeInclusive<i64> = -270_000..=270_000;

/// Writes the lines.
struct Lines {
    about: About,
    grammar: Grammar,
    /// The first of the seeds.
    first: u64,
}

impl Lines {
    /// The lines of a seed.
    fn of(&self, seed: u64) -> Vec<String> {
        let mut random = Random(seed);
        if self.about == About::Calls {
            let case = |_| Writer::thing(&self.grammar, "case", Random(random.bits())).to_string();
            return (0..LINES).map(case).collect();
        }
        let mut below = |n: usize| usize::try_from(random.below(n as u64)).unwrap_or(0);
        let before = usize::try_from(seed - self.first).unwrap_or(usize::MAX).saturating_mul(LINES);
        let all = CALENDARS.iter().flat_map(|calendar| YEARS.map(move |year| (*calendar, year)));
        let mut found: Vec<(&str, i64)> = all.skip(before).take(LINES).collect();
        while found.len() < LINES {
            let year = FAR.clone().nth(below(FAR.count())).unwrap_or(0);
            found.push((CALENDARS[below(CALENDARS.len())], year));
        }
        found.iter().map(|(calendar, year)| format!("year('{calendar}', {year})")).collect()
    }
}

/// What came of a line.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Said {
    /// What it printed.
    Line(String),
    /// Something that is not there yet.
    Unsupported(String),
    /// It took too many steps, or too long.
    TooLong,
    /// It ended in another way, which nothing should.
    Ended(String),
}

/// A runner that is asked for lines.
struct Asked<'a> {
    worker: Worker,
    /// The file for its programs, and the one with what these use.
    file: &'a Path,
    prelude: &'a str,
    /// How many lines one program has.
    at_once: usize,
}

impl Asked<'_> {
    /// What each line gives. Where a program of more than one does not get to its end, the line that it ended in is asked by itself, and
    /// those behind it after that.
    fn say(&mut self, lines: &[String]) -> Result<Vec<Said>> {
        let mut found: Vec<Said> = Vec::new();
        while found.len() < lines.len() {
            let rest = &lines[found.len()..];
            let some = &rest[..rest.len().min(self.at_once)];
            let (printed, why) = self.ask(some)?;
            found.extend(printed.into_iter().map(Said::Line));
            match why {
                Some(_) if some.len() > 1 => {
                    let (printed, why) = self.ask(&lines[found.len()..=found.len()])?;
                    found.extend(printed.into_iter().map(Said::Line).chain(why));
                }
                why => found.extend(why),
            }
        }
        Ok(found)
    }

    /// Run some lines: what those before its end print, and how it ended when that is not behind the last one.
    fn ask(&mut self, lines: &[String]) -> Result<(Vec<String>, Option<Said>)> {
        let text: String = lines.iter().map(|line| format!("say(() => {line});\n")).collect();
        std::fs::write(self.file, text).with_context(|| format!("writing {}", self.file.display()))?;
        let request = Request {
            test: self.file.to_str().context("a path is not UTF-8")?.to_string(),
            mode: "strict",
            preludes: vec![self.prelude.to_string()],
            steps: LIMITS.steps,
            can_block: None,
            parse: false,
        };
        let outcome: Outcome<Answer> = self.worker.ask(&request)?;
        Ok(match outcome {
            Outcome::Answer(answer) => {
                let is_whole = answer.printed.len() == lines.len();
                let what =
                    answer.error.map_or(String::new(), |error| format!("{}: {}", error.name, error.message));
                let why = match answer.completion {
                    Completion::Normal if is_whole => None,
                    Completion::Unsupported => Some(Said::Unsupported(what)),
                    Completion::OutOfSteps | Completion::Limit => Some(Said::TooLong),
                    completion => Some(Said::Ended(format!("{completion:?} {what}"))),
                };
                (answer.printed, why)
            }
            Outcome::OutOfTime | Outcome::OutOfMemory(_) => (Vec::new(), Some(Said::TooLong)),
            Outcome::Broken(why) => (Vec::new(), Some(Said::Ended(why))),
        })
    }
}

/// A line, what the semantics says of it, and what each engine does.
struct Case {
    line: String,
    ours: Said,
    theirs: Vec<(Engine, Said)>,
}

impl Case {
    /// The rows that say why engines do something else with it, one for each of them; nothing when none says so of one. At least one engine
    /// has to do as the semantics does: where none does, the mistake may be ours.
    fn rows(&self, about: About) -> Option<Vec<&'static str>> {
        let differs: Vec<_> = self.theirs.iter().filter(|(_, theirs)| *theirs != self.ours).collect();
        if differs.len() == self.theirs.len() {
            return None;
        }
        let row = |(engine, theirs): &&(Engine, Said)| match (&self.ours, theirs) {
            (Said::Line(ours), Said::Line(theirs)) => {
                rows::known(about, engine.profile, &self.line, ours, theirs)
            }
            _ => None,
        };
        differs.iter().map(row).collect()
    }
}

/// What came of all lines.
#[derive(Default)]
struct Tally {
    /// Those that all have answered.
    cases: usize,
    too_long: usize,
    unsupported: BTreeMap<String, usize>,
    /// How often an engine did something else as a row says, by the name of that.
    known: BTreeMap<&'static str, usize>,
    different: Vec<Case>,
}

impl Tally {
    fn add(&mut self, about: About, case: Case) {
        match &case.ours {
            Said::Unsupported(what) => return *self.unsupported.entry(what.clone()).or_default() += 1,
            Said::TooLong => return self.too_long += 1,
            Said::Line(_) | Said::Ended(_) => self.cases += 1,
        }
        if case.theirs.iter().all(|(_, theirs)| *theirs == case.ours) {
            return;
        }
        match case.rows(about) {
            Some(rows) => rows.into_iter().for_each(|row| *self.known.entry(row).or_default() += 1),
            None => self.different.push(case),
        }
    }
}

/// How many lines that differ are shown.
const SHOWN: usize = 30;

/// Ask for new lines until the time is over, all engines and the semantics; whether nothing differs that no row says. What does is in
/// `directory`, each as a program by itself.
pub fn search(
    about: About,
    (ours, engines): (&Program, &[(Engine, Program)]),
    directory: &Path,
    (first, seconds, jobs): (u64, u64, usize),
) -> Result<bool> {
    let work = directory.join("work");
    let prelude = work.join("temporal.js");
    std::fs::write(&prelude, PRELUDE).with_context(|| format!("writing {}", prelude.display()))?;
    let prelude = prelude.to_str().context("a path is not UTF-8")?;
    let lines = Lines { about, grammar: Grammar::read(GRAMMAR)?, first };
    let (next, tally, started) = (AtomicU64::new(first), Mutex::<Tally>::default(), Instant::now());
    let look = |thread: usize| -> Result<()> {
        let file = work.join(format!("{thread}.js"));
        let asked = |program: Program, at_once: usize| Asked {
            worker: Worker::new(program, LIMITS),
            file: &file,
            prelude,
            at_once,
        };
        let mut ours: Vec<Asked<'_>> =
            engines.iter().map(|(engine, _)| asked(with_profile(ours, engine.profile), 1)).collect();
        let mut all: Vec<(Engine, Asked<'_>)> =
            engines.iter().map(|(engine, program)| (*engine, asked(program.clone(), LINES))).collect();
        while started.elapsed() < Duration::from_secs(seconds) {
            let seed = next.fetch_add(1, Ordering::Relaxed);
            let lines = lines.of(seed);
            let profile = usize::try_from(seed).unwrap_or(0) % ours.len();
            let said = ours[profile].say(&lines)?;
            let mut cases: Vec<Case> = lines
                .iter()
                .zip(said)
                .map(|(line, ours)| Case { line: line.clone(), ours, theirs: Vec::new() })
                .collect();
            for (engine, asked) in &mut all {
                let said = asked.say(&lines)?;
                cases.iter_mut().zip(said).for_each(|(case, said)| case.theirs.push((*engine, said)));
            }
            let mut tally = tally.lock().expect("no thread panicked");
            cases.into_iter().for_each(|case| tally.add(about, case));
        }
        Ok(())
    };
    std::thread::scope(|scope| {
        let look = &look;
        let threads: Vec<_> = (0..jobs.max(1)).map(|thread| scope.spawn(move || look(thread))).collect();
        threads.into_iter().try_for_each(|thread| thread.join().expect("no thread panicked"))
    })?;
    let last = next.load(Ordering::Relaxed).saturating_sub(1);
    println!("seeds {first} to {last}, in {} s", started.elapsed().as_secs());
    report(tally.into_inner().expect("no thread panicked"), directory)
}

/// Say what came of it.
fn report(mut tally: Tally, directory: &Path) -> Result<bool> {
    let differ = tally.different.len();
    Compared { cases: tally.cases, differ }.say()?;
    let known: usize = tally.known.values().sum();
    let not_there: usize = tally.unsupported.values().sum();
    println!(
        "{} lines in all engines and here: {differ} differ, and {known} times one engine did what a row of the disagreements says; {not_there} \
         more need what is not there yet, and {} took too long",
        tally.cases, tally.too_long
    );
    for (row, count) in &tally.known {
        println!("  {count} as `{row}` says");
    }
    for (what, count) in &tally.unsupported {
        println!("  {count} need {what}");
    }
    tally.different.sort_by_key(|case| case.line.len());
    for (i, Case { line, ours, theirs }) in tally.different.iter().enumerate() {
        let file = directory.join(format!("{i}.js"));
        let engines = theirs.iter().filter(|(_, theirs)| theirs != ours);
        let mut said = format!("  {:<16}{ours:?}\n", "the semantics:");
        engines.for_each(|(engine, own)| said += &format!("  {:<16}{own:?}\n", format!("{}:", engine.name)));
        let text = format!("// mode: strict\n{PRELUDE}\nsay(() => {line});\n/*\n{said}*/\n");
        std::fs::write(&file, text).with_context(|| format!("writing {}", file.display()))?;
        if i < SHOWN {
            print!("\n{line}: {}\n{said}", file.display());
        }
    }
    Ok(differ == 0)
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::*;

    fn lines(about: About) -> Lines {
        Lines { about, grammar: Grammar::read(GRAMMAR).unwrap(), first: 5 }
    }

    /// spec 004 FR6: the same seed writes the same calls, another seed others, and every kind of call comes up.
    #[test]
    fn calls_depend_on_the_seed_only() {
        let calls = lines(About::Calls);
        assert_eq!(calls.of(7), calls.of(7));
        let all: BTreeSet<String> = (0..50).flat_map(|seed| calls.of(seed)).collect();
        assert!(all.len() > 1900, "{} calls of 2000 are different", all.len());
        for word in
            ["add", "subtract", "until", "since", "with", "from", "round", "total", "toString", "compare"]
        {
            assert!(all.iter().any(|call| call.contains(&format!("{word}("))), "no call of {word}");
        }
        assert!(all.iter().all(|call| !call.contains('$') && call.len() < 1000));
    }

    /// spec 004 FR6, spec 006 FR16: every year from -2500 to 3500 comes up once in each of the fifteen calendars, and then others.
    #[test]
    fn every_year_is_looked_at_once() {
        let years = lines(About::Years);
        let seeds = (CALENDARS.len() * YEARS.count()).div_ceil(LINES) as u64;
        let all: Vec<String> = (5..5 + seeds).flat_map(|seed| years.of(seed)).collect();
        let first: BTreeSet<&String> = all.iter().take(90_015).collect();
        assert_eq!(first.len(), 90_015);
        for (calendar, year) in [("buddhist", -2500), ("roc", 3500), ("hebrew", 0)] {
            assert!(first.contains(&format!("year('{calendar}', {year})")));
        }
        assert_eq!(years.of(5 + seeds).len(), LINES);
    }

    /// spec 004 FR6, FR26, spec 006 FR16: a row explains what an engine does only where another one does as the semantics.
    #[test]
    fn a_row_needs_an_engine_that_agrees() {
        let [v8, spidermonkey, javascriptcore] =
            ["v8", "spidermonkey", "javascriptcore"].map(|profile| Engine { name: profile, profile });
        let case = |theirs: [&str; 3]| Case {
            line: "year('chinese', 1954)".to_string(),
            ours: Said::Line("a".to_string()),
            theirs: [v8, spidermonkey, javascriptcore]
                .into_iter()
                .zip(theirs.map(|text| Said::Line(text.to_string())))
                .collect(),
        };
        assert_eq!(case(["a", "a", "b"]).rows(About::Years), Some(vec!["temporal-published-years"]));
        assert_eq!(case(["b", "b", "b"]).rows(About::Years), None);
        assert_eq!(case(["b", "a", "b"]).rows(About::Years), None);
    }
}
