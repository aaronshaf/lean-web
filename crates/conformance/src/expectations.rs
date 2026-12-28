//! The committed list of runs that do not pass (spec 004 FR4, FR5): one file per suite and version
//! set, `tests/expectations/<suite>/<set>.txt`.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result, bail, ensure};

use crate::budget::Occasion;
use crate::judge::{Status, Verdict};
use crate::runs::Mode;

/// A run: a test and how it executes.
pub type Key = (String, Mode);

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Expectations {
    /// The slices that are run: directories or files, from `test/`.
    pub slices: BTreeSet<String>,
    entries: BTreeMap<Key, Expected>,
}

/// A run that is expected not to pass.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Expected {
    status: Status,
    /// What the run said when the line was written, on one line.
    why: String,
    /// Where it is explained: a page of this repository, or a requirement. An explanation is about one way
    /// to go wrong, so the run has to go on saying the same.
    explained: Option<String>,
}

impl Expected {
    fn of(result: &Verdict) -> Expected {
        let why = result.why.replace('\n', " ").trim().to_string();
        Expected { status: result.status, why, explained: None }
    }

    fn is(&self, result: &Verdict) -> bool {
        self.status == result.status && (self.explained.is_none() || self.why == Expected::of(result).why)
    }
}

/// How results differ from what is expected.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Comparison {
    /// Runs that do not pass, and are not listed with the status they have, or whose line explains another
    /// way to go wrong. They fail the suite.
    pub unexpected: Vec<Key>,
    /// Listed runs that pass now: their lines have to go.
    pub passing: Vec<Key>,
    /// Lines for runs that do not exist (any more).
    pub gone: Vec<Key>,
}

/// Whether `test` is in `slice`.
pub fn is_in(test: &str, slice: &str) -> bool {
    test.strip_prefix(slice).is_some_and(|rest| rest.is_empty() || rest.starts_with('/'))
}

impl Expectations {
    pub fn read(text: &str) -> Result<Expectations> {
        let mut read = Expectations::default();
        for (i, line) in text.lines().enumerate() {
            if !line.trim().is_empty() && !line.starts_with('#') {
                read.line(line).with_context(|| format!("line {}: `{line}`", i + 1))?;
            }
        }
        Ok(read)
    }

    /// `run <slice>`, or `<status> <test> [<modes>]: <why>`, with `(<where it is explained>)` before the
    /// colon where it is.
    fn line(&mut self, line: &str) -> Result<()> {
        let (word, rest) = line.split_once(' ').context("one word")?;
        if word == "run" {
            ensure!(self.slices.insert(rest.trim().to_string()), "the slice is there twice");
            return Ok(());
        }
        let status = Status::ALL.into_iter().find(|s| s.name() == word && *s != Status::Pass);
        let status = status.with_context(|| format!("`{word}` is no status that needs a line"))?;
        let (test, rest) = rest.split_once(" [").context("no modes")?;
        let (modes, rest) = rest.split_once(']').context("no reason")?;
        let (explained, why) = match rest.strip_prefix(" (") {
            Some(rest) => {
                let (page, why) = rest.split_once("): ").context("no reason")?;
                ensure!(!page.trim().is_empty(), "nothing between the parentheses");
                (Some(page.to_string()), why)
            }
            None => (None, rest.strip_prefix(": ").context("no reason")?),
        };
        ensure!(!why.trim().is_empty(), "no reason");
        for name in modes.split(", ") {
            let mode = Mode::ALL.into_iter().find(|m| m.name() == name);
            let key = (test.to_string(), mode.with_context(|| format!("`{name}` is no mode"))?);
            let entry = Expected { status, why: why.trim().to_string(), explained: explained.clone() };
            if self.entries.insert(key, entry).is_some() {
                bail!("the run is there twice");
            }
        }
        Ok(())
    }

    /// The text of the file. Runs of one test with the same status and reason share a line.
    pub fn print(&self, suite: &str, set: &str) -> String {
        let mut text = format!(
            "# {suite} with the version set `{set}`: the slices that run, and every run that does not pass\n\
             # (spec 004 FR4, FR5). `cargo xtask conformance {suite} --update` writes this file from a run;\n\
             # a commit that adds a line says why in its message.\n#\n\
             # <status> <test> [<modes>]: <why>\n\
             # <status> <test> [<modes>] (<what explains it>): <why>\n#\n\
             # What explains a run is a page of this repository, a requirement, or `after <version>` for a test\n\
             # of what came after that version (spec 004 FR16). It is written by hand, and stays as long as the\n\
             # run says the same.\n\n"
        );
        for slice in &self.slices {
            text.push_str(&format!("run {slice}\n"));
        }
        text.push('\n');
        let mut entries = self.entries.iter().peekable();
        while let Some(((test, mode), entry)) = entries.next() {
            let mut modes = vec![mode.name()];
            while let Some(((_, other), _)) = entries.next_if(|((t, _), e)| t == test && *e == entry) {
                modes.push(other.name());
            }
            let explained = entry.explained.as_ref().map_or(String::new(), |page| format!(" ({page})"));
            let (status, modes) = (entry.status.name(), modes.join(", "));
            text.push_str(&format!("{status} {test} [{modes}]{explained}: {}\n", entry.why));
        }
        text
    }

    /// Whether every test of `slice` is run.
    pub fn runs(&self, slice: &str) -> bool {
        self.slices.iter().any(|known| is_in(slice, known))
    }

    /// How many runs are listed with a status.
    pub fn count(&self, status: Status) -> usize {
        self.entries.values().filter(|entry| entry.status == status).count()
    }

    /// Everything that explains a run, once each.
    pub fn explanations(&self) -> BTreeSet<&str> {
        self.entries.values().filter_map(|entry| entry.explained.as_deref()).collect()
    }

    /// Compare the results of running `slices` for an occasion.
    pub fn compare(
        &self,
        slices: &[String],
        results: &BTreeMap<Key, Verdict>,
        occasion: Occasion,
    ) -> Comparison {
        let mut comparison = Comparison::default();
        for (key, result) in results {
            // A `timeout` is of the landing's budget; with the cycle's, the run has to pass.
            let too_long = |e: &&Expected| occasion == Occasion::Cycle && e.status == Status::Timeout;
            let expected = self.entries.get(key).filter(|entry| !too_long(entry));
            if result.status == Status::Pass {
                comparison.passing.extend(expected.map(|_| key.clone()));
            } else if !expected.is_some_and(|e| e.is(result)) {
                comparison.unexpected.push(key.clone());
            }
        }
        let was_run = |test: &str| slices.iter().any(|slice| is_in(test, slice));
        let gone = self.entries.keys().filter(|key| was_run(&key.0) && !results.contains_key(key));
        comparison.gone = gone.cloned().collect();
        comparison
    }

    /// Make the file say what running `slices` gave. An explanation stays with a run that still goes wrong
    /// as it did; the result is the runs that lost theirs, because they go wrong in another way.
    pub fn update(&mut self, slices: &[String], results: &BTreeMap<Key, Verdict>) -> Vec<Key> {
        let was_run = |test: &str| slices.iter().any(|slice| is_in(test, slice));
        let (before, others) =
            std::mem::take(&mut self.entries).into_iter().partition(|(k, _)| was_run(&k.0));
        self.entries = others;
        let before: BTreeMap<Key, Expected> = before;
        let mut lost = Vec::new();
        for (key, result) in results.iter().filter(|(_, result)| result.status != Status::Pass) {
            let mut entry = Expected::of(result);
            if let Some(old) = before.get(key).filter(|old| old.explained.is_some()) {
                match old.is(result) {
                    true => entry.explained.clone_from(&old.explained),
                    false => lost.push(key.clone()),
                }
            }
            self.entries.insert(key.clone(), entry);
        }
        for slice in slices {
            if !self.runs(slice) {
                self.slices.retain(|known| !is_in(known, slice));
                self.slices.insert(slice.clone());
            }
        }
        lost
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const TEXT: &str = "run a/b\nrun c\n\nfail a/b/x.js [non-strict, strict]: wrong\n\
        skip a/b/y.js [strict]: unsupported: BigInt\ntimeout c/z.js [module]: out of steps\n";

    fn results(list: &[(&str, Mode, Status)]) -> BTreeMap<Key, Verdict> {
        let verdict = |status: &Status| Verdict { status: *status, why: "new".into() };
        list.iter().map(|(test, mode, status)| ((test.to_string(), *mode), verdict(status))).collect()
    }

    fn slices(names: &[&str]) -> Vec<String> {
        names.iter().map(|n| n.to_string()).collect()
    }

    /// spec 004 FR5: the file reads back as what was written, and a line without a reason, with an
    /// unknown status or for a run that is there already is refused.
    #[test]
    fn expectations_round_trip() {
        let read = Expectations::read(TEXT).unwrap();
        assert_eq!(read.entries.len(), 4);
        let printed = read.print("test262", "latest");
        assert_eq!(Expectations::read(&printed).unwrap(), read);
        assert!(printed.ends_with(TEXT), "{printed}");
        for line in
            ["fail a.js [strict]: ", "pass a.js [strict]: x", "fail a.js: x", "fail a.js [lax]: x", "run c"]
        {
            assert!(Expectations::read(&format!("{TEXT}{line}\n")).is_err(), "`{line}` was accepted");
        }
        assert!(Expectations::read(&format!("{TEXT}crash a/b/x.js [strict]: x\n")).is_err());
    }

    /// spec 004 FR4: a fail or a crash that is not listed is unexpected, and so is any other change
    /// of status except to a pass.
    #[test]
    fn runner_fails_on_unexpected_fail() {
        let expected = Expectations::read(TEXT).unwrap();
        let same = results(&[
            ("a/b/x.js", Mode::NonStrict, Status::Fail),
            ("a/b/x.js", Mode::Strict, Status::Fail),
            ("a/b/y.js", Mode::Strict, Status::Skip),
            ("a/b/y.js", Mode::NonStrict, Status::Pass),
            ("a/b/new.js", Mode::Strict, Status::Pass),
        ]);
        assert_eq!(expected.compare(&slices(&["a/b"]), &same, Occasion::Landing), Comparison::default());
        for (test, mode, status) in [
            ("a/b/new.js", Mode::Strict, Status::Fail),
            ("a/b/new.js", Mode::Strict, Status::Crash),
            ("a/b/new.js", Mode::Strict, Status::Timeout),
            ("a/b/y.js", Mode::Strict, Status::Fail),
            ("a/b/x.js", Mode::Strict, Status::Crash),
        ] {
            let mut changed = same.clone();
            changed.extend(results(&[(test, mode, status)]));
            let found = expected.compare(&slices(&["a/b"]), &changed, Occasion::Landing);
            assert_eq!(found.unexpected, [(test.to_string(), mode)], "{status:?}");
        }
    }

    /// spec 004 FR10, FR4: a run that is too long for a landing is listed as a timeout, and has to pass in
    /// the cycle: there, nothing else is expected of it, and its line is not out of date.
    #[test]
    fn a_listed_timeout_passes_in_the_cycle() {
        let expected = Expectations::read("run c\ntimeout c/z.js [module]: out of steps\n").unwrap();
        for (status, landing, cycle) in [
            (Status::Timeout, (0, 0), (1, 0)),
            (Status::Pass, (0, 1), (0, 0)),
            (Status::Fail, (1, 0), (1, 0)),
        ] {
            let now = results(&[("c/z.js", Mode::Module, status)]);
            let found = Occasion::ALL.map(|occasion| {
                let found = expected.compare(&slices(&["c"]), &now, occasion);
                (found.unexpected.len(), found.passing.len())
            });
            assert_eq!(found, [landing, cycle], "{status:?}");
        }
    }

    /// spec 004 FR5: a listed run that passes, and a line for a run that is not there, are found; lines
    /// of slices that did not run are left alone.
    #[test]
    fn stale_expectations_are_found() {
        let expected = Expectations::read(TEXT).unwrap();
        let now =
            results(&[("a/b/x.js", Mode::NonStrict, Status::Pass), ("a/b/x.js", Mode::Strict, Status::Fail)]);
        let found = expected.compare(&slices(&["a/b"]), &now, Occasion::Landing);
        assert_eq!(found.unexpected, []);
        assert_eq!(found.passing, [("a/b/x.js".to_string(), Mode::NonStrict)]);
        assert_eq!(found.gone, [("a/b/y.js".to_string(), Mode::Strict)]);
    }

    /// spec 004 FR5: an explanation is about one way to go wrong. The run is expected as long as it says the
    /// same, and an update keeps the explanation exactly as long.
    #[test]
    fn explanations_are_of_one_way_to_go_wrong() {
        let line = "fail a/x.js [strict] (docs/x.md): 1 is not 2";
        let text = format!("run a\n\n{line}\nskip a/y.js [strict]: unsupported: z\n");
        let expected = Expectations::read(&text).unwrap();
        assert_eq!(expected.explanations(), BTreeSet::from(["docs/x.md"]));
        assert!(expected.print("test262", "latest").ends_with(&text));

        let x = ("a/x.js".to_string(), Mode::Strict);
        let run = |status, why: &str| {
            let mut now = results(&[("a/y.js", Mode::Strict, Status::Skip)]);
            now.insert(x.clone(), Verdict { status, why: why.into() });
            now
        };
        for (status, why, same) in [
            (Status::Fail, "1 is not 2", true),
            (Status::Fail, "1 is not\n2 ", true),
            (Status::Fail, "1 is not 3", false),
            (Status::Crash, "1 is not 2", false),
        ] {
            let now = run(status, why);
            let unexpected = expected.compare(&slices(&["a"]), &now, Occasion::Landing).unexpected;
            let mut updated = expected.clone();
            let lost = updated.update(&slices(&["a"]), &now);
            let changed = if same { vec![] } else { vec![x.clone()] };
            assert_eq!((unexpected, lost), (changed.clone(), changed), "{why}");
            assert_eq!(updated.print("test262", "latest").contains(line), same, "{why}");
        }
        for bad in ["fail a.js [strict] (docs/x.md)", "fail a.js [strict] (): x", "fail a.js [strict] (x: y"]
        {
            assert!(Expectations::read(bad).is_err(), "`{bad}` was accepted");
        }
        // What a run says itself is no explanation, whatever it looks like.
        let said = Expectations::read("fail a/x.js [strict]: got (docs/x.md): 3\n").unwrap();
        assert!(said.explanations().is_empty());
    }

    /// spec 004 FR5: updating writes what the slices gave and keeps the other lines.
    #[test]
    fn update_rewrites_the_slices_that_ran() {
        let mut expected = Expectations::read(TEXT).unwrap();
        let now = results(&[
            ("a/b/x.js", Mode::NonStrict, Status::Crash),
            ("a/b/x.js", Mode::Strict, Status::Pass),
        ]);
        expected.update(&slices(&["a/b"]), &now);
        let text =
            "run a/b\nrun c\n\ncrash a/b/x.js [non-strict]: new\ntimeout c/z.js [module]: out of steps\n";
        assert!(expected.print("test262", "latest").ends_with(text));
        expected.update(&slices(&["a"]), &BTreeMap::new());
        assert_eq!(expected.slices, BTreeSet::from(["a".to_string(), "c".to_string()]));
    }
}
