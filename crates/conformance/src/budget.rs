//! How far a run goes before it is stopped. The budgets are data, each with its reason:
//! `tests/expectations/<suite>/budgets.toml` (spec 004 FR4, FR10).

use anyhow::{Result, ensure};
use serde::Deserialize;

/// What the runs of a suite are for, which says how long they may take.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Occasion {
    /// A landing waits for them. The expectations are written for this budget.
    Landing,
    /// Nobody waits for them, so the budget is large enough for every run that has to pass. A line that says
    /// `timeout` is about the landing's budget: here, that run has to pass.
    Cycle,
}

impl Occasion {
    pub const ALL: [Occasion; 2] = [Occasion::Landing, Occasion::Cycle];

    pub fn name(self) -> &'static str {
        match self {
            Occasion::Landing => "landing",
            Occasion::Cycle => "cycle",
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

/// The budgets of a suite.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Budgets {
    landing: Budget,
    cycle: Budget,
}

impl Budgets {
    pub fn read(text: &str) -> Result<Budgets> {
        let budgets: Budgets = toml::from_str(text)?;
        for occasion in Occasion::ALL {
            let has_reason = !budgets.of(occasion).why.trim().is_empty();
            ensure!(has_reason, "the budget of a {} has no reason", occasion.name());
        }
        let Budgets { landing, cycle } = &budgets;
        let limits = |budget: &Budget| [budget.steps, budget.seconds, budget.megabytes];
        let grows = limits(landing).into_iter().zip(limits(cycle)).all(|(landing, cycle)| landing <= cycle);
        ensure!(grows, "the cycle's budget is smaller than the landing's");
        Ok(budgets)
    }

    pub fn of(&self, occasion: Occasion) -> &Budget {
        match occasion {
            Occasion::Landing => &self.landing,
            Occasion::Cycle => &self.cycle,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR10: each budget has a reason, and the cycle's is smaller in nothing: not in steps, not in
    /// seconds, not in memory.
    #[test]
    fn budgets_have_reasons() {
        let text = "[landing]\nsteps = 1_000\nseconds = 2\nmegabytes = 5\nwhy = \"a\"\n\
            [cycle]\nsteps = 3_000\nseconds = 4\nmegabytes = 6\nwhy = \"b\"\n";
        let budgets = Budgets::read(text).unwrap();
        assert_eq!(Occasion::ALL.map(|o| budgets.of(o).steps), [1000, 3000]);
        for (from, to) in [
            ("why = \"b\"", "why = \" \""),
            ("why = \"b\"", ""),
            ("3_000", "999"),
            ("seconds = 4", "seconds = 1"),
            ("megabytes = 6", "megabytes = 4"),
            ("megabytes = 6", ""),
            ("[cycle]", "[night]"),
            ("steps = 1_000", "steps = 1_000\nminutes = 1"),
        ] {
            assert!(text.contains(from));
            assert!(Budgets::read(&text.replace(from, to)).is_err(), "`{from}` → `{to}` was accepted");
        }
    }
}
