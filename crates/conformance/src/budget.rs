//! How far a run goes before it is stopped. The budgets are data, each with its reason:
//! `tests/expectations/<suite>/budgets.toml` (spec 004 FR4, FR10).

use std::time::Duration;

use anyhow::{Result, ensure};
use serde::Deserialize;

use crate::runner::Limits;

/// The most that a run may take which is not in `tests/long-runs.toml`. One that needs more has a limit of its own there, by name, and not more of everything until all of it passes (spec 001 FR10).
pub const MOST: Limits = Limits { steps: 1_000_000_000, time: Duration::from_secs(1_800), memory: 16_384 };

/// What the runs of a suite are for, which says how long they may take.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Occasion {
    /// A landing waits for them. A run that is known to need more is left to the cycle.
    Landing,
    /// Nobody waits for them, so the budget is large enough for nearly every run. The expectations are written from such runs.
    Cycle,
    /// What the cycle's budget cuts short runs again before a release, so that nobody claims a run that nobody has seen end.
    Release,
}

impl Occasion {
    pub const ALL: [Occasion; 3] = [Occasion::Landing, Occasion::Cycle, Occasion::Release];

    pub fn name(self) -> &'static str {
        match self {
            Occasion::Landing => "landing",
            Occasion::Cycle => "cycle",
            Occasion::Release => "release",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Budget {
    /// Steps of the machine, which stop a run at the same place on every computer.
    pub steps: u64,
    /// The time behind the steps, for a runner that hangs.
    pub seconds: u64,
    /// The most memory a runner takes, in MiB. A run keeps what it allocates, so more steps need more.
    pub megabytes: u64,
    pub why: String,
}

impl Budget {
    pub fn limits(&self) -> Limits {
        Limits { steps: self.steps, time: Duration::from_secs(self.seconds), memory: self.megabytes }
    }
}

/// The budgets of a suite.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Budgets {
    landing: Budget,
    cycle: Budget,
    release: Budget,
}

impl Budgets {
    pub fn read(text: &str) -> Result<Budgets> {
        let budgets: Budgets = toml::from_str(text)?;
        for occasion in Occasion::ALL {
            let has_reason = !budgets.of(occasion).why.trim().is_empty();
            ensure!(has_reason, "the budget of a {} has no reason", occasion.name());
        }
        let [landing, cycle, release] = Occasion::ALL.map(|occasion| budgets.of(occasion).limits());
        ensure!(is_within(landing, cycle), "the cycle's budget is smaller than the landing's");
        ensure!(is_within(cycle, release), "the release's budget is smaller than the cycle's");
        ensure!(is_within(release, MOST), "the release's budget is more than spec 001 FR10 lets a run take");
        Ok(budgets)
    }

    pub fn of(&self, occasion: Occasion) -> &Budget {
        match occasion {
            Occasion::Landing => &self.landing,
            Occasion::Cycle => &self.cycle,
            Occasion::Release => &self.release,
        }
    }
}

/// Whether one of the limits is greater in nothing than the other.
fn is_within(one: Limits, other: Limits) -> bool {
    one.steps <= other.steps && one.time <= other.time && one.memory <= other.memory
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR10, spec 003 FR16, spec 001 FR10: each budget has a reason, the next one is smaller in nothing (not in steps, not in seconds, not in memory), and the release's is at most what a run may
    /// take that has no limit of its own.
    #[test]
    fn budgets_have_reasons() {
        let text = "[landing]\nsteps = 1_000\nseconds = 2\nmegabytes = 5\nwhy = \"a\"\n\
            [cycle]\nsteps = 3_000\nseconds = 4\nmegabytes = 6\nwhy = \"b\"\n\
            [release]\nsteps = 9_000\nseconds = 8\nmegabytes = 7\nwhy = \"c\"\n";
        let budgets = Budgets::read(text).unwrap();
        assert_eq!(Occasion::ALL.map(|o| budgets.of(o).steps), [1000, 3000, 9000]);
        for (from, to) in [
            ("why = \"b\"", "why = \" \""),
            ("why = \"b\"", ""),
            ("3_000", "999"),
            ("seconds = 4", "seconds = 1"),
            ("megabytes = 6", "megabytes = 4"),
            ("megabytes = 6", ""),
            ("[cycle]", "[night]"),
            ("9_000", "2_999"),
            ("seconds = 8", "seconds = 3"),
            ("megabytes = 7", "megabytes = 5"),
            ("9_000", "1_000_000_001"),
            ("seconds = 8", "seconds = 1_801"),
            ("megabytes = 7", "megabytes = 16_385"),
            ("why = \"c\"", "why = \"\""),
            ("steps = 1_000", "steps = 1_000\nminutes = 1"),
        ] {
            assert!(text.contains(from));
            assert!(Budgets::read(&text.replace(from, to)).is_err(), "`{from}` → `{to}` was accepted");
        }
    }
}
