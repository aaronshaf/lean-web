//! The scoreboard of a suite (spec 004 FR14): counts per status, what changed since the last release,
//! and the slowest runs. It reads the log of the last run; it runs nothing.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use anyhow::{Context as _, Result, ensure};
use serde::Deserialize;

use crate::expectations::{Expectations, is_in};
use crate::judge::Status;

/// How many of the slowest runs are shown.
const SLOWEST: usize = 10;

/// The first line of the log: what ran.
#[derive(Clone, Debug, Deserialize)]
struct Ran {
    slices: Vec<String>,
    origin: String,
    /// The step budget of each run.
    steps: u64,
}

/// Every other line of the log.
#[derive(Clone, Debug, Deserialize)]
struct Logged {
    test: String,
    mode: String,
    status: String,
    steps: Option<u64>,
    seconds: f64,
}

/// A table of the counts, for the slices the expectations name, and what stands out. The last run has to
/// have been of all of them: the counts of a part would pass for the counts of the suite, and what did not
/// run for progress since the release.
///
/// `released` is the last release and its expectations file, when there is one.
pub fn report(
    title: &str,
    log: &str,
    expected: &Expectations,
    released: Option<(&str, &Expectations)>,
) -> Result<String> {
    let mut lines = log.lines().enumerate();
    let (_, first) = lines.next().context("the log of the last run is empty")?;
    let ran: Ran = serde_json::from_str(first).context("reading what the last run was of")?;
    let covered = |slice: &str| ran.slices.iter().any(|of| is_in(slice, of));
    let missing: Vec<&str> = expected.slices.iter().map(String::as_str).filter(|s| !covered(s)).collect();
    ensure!(
        missing.is_empty(),
        "the last run was not of the whole suite; it left out {}",
        missing.join(", ")
    );
    let runs = lines.map(|(i, line)| serde_json::from_str(line).with_context(|| format!("line {}", i + 1)));
    let runs: Vec<Logged> = runs.collect::<Result<_>>().context("reading the log of the last run")?;
    let Ran { origin, steps, .. } = &ran;
    let mut out = format!("{title}, on {origin}, at most {steps} steps a run: {} runs\n\n", runs.len());

    let header: Vec<&str> = Status::ALL.iter().map(|s| s.name()).collect();
    writeln!(out, "| slice | runs | {} |", header.join(" | "))?;
    writeln!(out, "|---|{}", "---|".repeat(1 + Status::ALL.len()))?;
    let mut row = |name: &str, runs: &[&Logged]| {
        let counts = Status::ALL.map(|status| runs.iter().filter(|r| r.status == status.name()).count());
        writeln!(out, "| {name} | {} | {} |", runs.len(), counts.map(|n| n.to_string()).join(" | "))
    };
    for slice in &expected.slices {
        row(slice, &runs.iter().filter(|r| is_in(&r.test, slice)).collect::<Vec<_>>())?;
    }
    row("all", &runs.iter().collect::<Vec<_>>())?;

    out.push('\n');
    match released {
        None => out.push_str("No release yet to compare with.\n"),
        Some((tag, before)) => {
            // Only what the release ran can have changed since.
            let mut now: BTreeMap<&str, usize> = BTreeMap::new();
            for run in runs.iter().filter(|r| before.runs(&r.test)) {
                *now.entry(run.status.as_str()).or_default() += 1;
            }
            writeln!(out, "Since {tag}, in the slices it ran:")?;
            for status in Status::ALL.iter().filter(|s| **s != Status::Pass) {
                let (was, is) = (before.count(*status), now.get(status.name()).copied().unwrap_or(0));
                writeln!(out, "- {}: {was} → {is}", status.name())?;
            }
        }
    }

    let mut slowest: Vec<&Logged> = runs.iter().collect();
    slowest
        .sort_by(|a, b| (b.steps, b.seconds).partial_cmp(&(a.steps, a.seconds)).expect("times are numbers"));
    writeln!(out, "\nMost steps:")?;
    for run in slowest.iter().take(SLOWEST) {
        let steps = run.steps.map_or("no answer".to_string(), |n| format!("{n} steps"));
        writeln!(out, "- {} [{}]: {steps}, {:.2} s, {}", run.test, run.mode, run.seconds, run.status)?;
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    const LOG: &str = r#"{"slices":["a","b"],"origin":"commit 1","steps":40}
{"test":"a/x.js","mode":"strict","status":"pass","why":"","steps":10,"seconds":0.1}
{"test":"a/y.js","mode":"strict","status":"fail","why":"w","steps":30,"seconds":0.3}
{"test":"b/z.js","mode":"module","status":"timeout","why":"out of time","steps":null,"seconds":9.0}
"#;

    /// spec 004 FR14: the scoreboard counts every status per slice, says what changed since the last
    /// release, and names the slowest runs.
    #[test]
    fn scoreboard_counts_and_compares() {
        let expected = Expectations::read("run a\nrun b\n").unwrap();
        let first = report("demo", LOG, &expected, None).unwrap();
        for part in [
            "demo, on commit 1, at most 40 steps a run: 3 runs",
            "| slice | runs | pass | fail | crash | timeout | skip |",
            "| a | 2 | 1 | 1 | 0 | 0 | 0 |",
            "| b | 1 | 0 | 0 | 0 | 1 | 0 |",
            "| all | 3 | 1 | 1 | 0 | 1 | 0 |",
            "No release yet",
            "Most steps:\n- a/y.js [strict]: 30 steps, 0.30 s, fail\n- a/x.js",
        ] {
            assert!(first.contains(part), "no `{part}` in:\n{first}");
        }
        let before =
            Expectations::read("run a\n\nfail a/x.js [strict]: w\nfail a/y.js [strict]: w\n").unwrap();
        let second = report("demo", LOG, &expected, Some(("v1", &before))).unwrap();
        assert!(second.contains("Since v1, in the slices it ran:\n- fail: 2 → 1\n"), "{second}");
        assert!(second.contains("- timeout: 0 → 0"), "{second}");
        assert!(report("demo", "{", &expected, None).is_err());
        assert!(report("demo", "", &expected, None).is_err());
    }

    /// spec 004 FR14, spec 002 FR13: a run of a part of the suite makes no scoreboard, and what is missing
    /// is named.
    #[test]
    fn the_scoreboard_needs_the_whole_suite() {
        let expected = Expectations::read("run a/b\nrun c\n").unwrap();
        for (slices, missing) in [
            (r#"["a/b","c"]"#, None),
            (r#"["a","c"]"#, None),
            (r#"["a/b"]"#, Some("left out c")),
            (r#"["a/b/x.js","c"]"#, Some("left out a/b")),
            (r#"["a/bc","c"]"#, Some("left out a/b")),
            (r#"[]"#, Some("left out a/b, c")),
        ] {
            let made = report(
                "demo",
                &format!("{{\"slices\":{slices},\"origin\":\"x\",\"steps\":1}}\n"),
                &expected,
                None,
            );
            match missing {
                None => assert!(made.is_ok(), "{slices}"),
                Some(what) => assert!(made.unwrap_err().to_string().ends_with(what), "{slices}"),
            }
        }
    }
}
