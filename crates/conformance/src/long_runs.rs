//! The runs that need more than the release check gives every run: `tests/long-runs.toml` has each by name with what it was measured to take
//! and a limit of its own (spec 001 FR10, DEC-14).

use std::collections::BTreeMap;

use anyhow::{Context as _, Result, ensure};
use serde::Deserialize;

/// What the release check gives a run that is not listed.
pub const RELEASE_STEPS: u64 = 1_000_000_000;
/// The most that a listed run may take.
const MOST_STEPS: u64 = 15_000_000_000;
const MOST_SECONDS: u64 = 4 * 60 * 60;

/// A listed test. Both of its runs have the limit.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LongRun {
    /// What its longest run took.
    pub steps: u64,
    pub seconds: u64,
    pub measured: String,
    /// Where a run of it is stopped.
    pub limit_steps: u64,
    pub limit_seconds: u64,
    pub why: String,
}

/// The listed tests by their suite and their path in it: `test262/built-ins/A/b.js`.
pub fn read(text: &str) -> Result<BTreeMap<String, LongRun>> {
    let all: BTreeMap<String, LongRun> = toml::from_str(text)?;
    for (test, run) in &all {
        run.check().with_context(|| format!("`{test}`"))?;
    }
    Ok(all)
}

impl LongRun {
    fn check(&self) -> Result<()> {
        ensure!(!self.measured.trim().is_empty(), "does not say when it was measured");
        ensure!(!self.why.trim().is_empty(), "has no reason");
        ensure!(
            self.steps > RELEASE_STEPS,
            "takes {} steps, and every run may take {RELEASE_STEPS} in the release check",
            self.steps
        );
        let is_about = self.limit_steps >= self.steps / 10 * 14 && self.limit_steps <= self.steps / 10 * 16;
        ensure!(is_about, "a limit of {} steps is not about 1.5 times {}", self.limit_steps, self.steps);
        ensure!(self.limit_steps <= MOST_STEPS, "a limit above {MOST_STEPS} steps");
        ensure!(
            self.limit_seconds > self.seconds && self.limit_seconds <= MOST_SECONDS,
            "a limit of {} seconds, for {} and at most {MOST_SECONDS}",
            self.limit_seconds,
            self.seconds
        );
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const TEXT: &str = "[\"test262/a/b.js\"]\nsteps = 2_000_000_000\nseconds = 2_000\nmeasured = \"Dec 29 2026\"\n\
        limit_steps = 3_000_000_000\nlimit_seconds = 3_600\nwhy = \"a loop\"\n";

    /// spec 001 FR10: a run has a limit of its own only by name, with its measurement, a limit of about 1.5 times that, and a reason; and none may
    /// take more than 15 billion steps and 4 hours.
    #[test]
    fn long_runs_have_measurements() {
        assert_eq!(read(TEXT).unwrap()["test262/a/b.js"].limit_steps, 3_000_000_000);
        for (from, to, why) in [
            ("steps = 2_000_000_000", "steps = 900_000_000", "every run may take"),
            ("limit_steps = 3_000_000_000", "limit_steps = 2_000_000_000", "is not about 1.5 times"),
            ("limit_steps = 3_000_000_000", "limit_steps = 6_000_000_000", "is not about 1.5 times"),
            ("limit_seconds = 3_600", "limit_seconds = 1_999", "a limit of 1999 seconds"),
            ("limit_seconds = 3_600", "limit_seconds = 14_401", "at most 14400"),
            ("why = \"a loop\"", "why = \" \"", "has no reason"),
            ("measured = \"Dec 29 2026\"", "measured = \"\"", "when it was measured"),
            ("why = \"a loop\"", "", "missing field `why`"),
            ("why = \"a loop\"", "why = \"a loop\"\nmegabytes = 1", "unknown field"),
        ] {
            assert!(TEXT.contains(from), "{from}");
            let error = format!("{:#}", read(&TEXT.replacen(from, to, 1)).unwrap_err());
            assert!(error.contains(why), "`{to}`: {error}");
        }
        let most = TEXT.replace("2_000_000_000", "12_000_000_000").replace("3_000_000_000", "18_000_000_000");
        assert!(format!("{:#}", read(&most).unwrap_err()).contains("a limit above 15000000000"));
    }
}
