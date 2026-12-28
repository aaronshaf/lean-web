//! The log of a suite's last run: how every run ended. The scoreboard (spec 004 FR14) and the expectations
//! can be made from it without running anything again.

use std::path::Path;

use anyhow::{Context as _, Result};
use serde::{Deserialize, Serialize};

use crate::expectations::Key;
use crate::judge::{Status, Verdict};
use crate::runs::Mode;

/// The first line: what ran.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Ran {
    pub slices: Vec<String>,
    /// The commit.
    pub origin: String,
    /// The step budget of each run.
    pub steps: u64,
    /// How many runs of the slices were left out, for how they end is known and it takes long.
    pub left: usize,
}

/// Every other line: a run, and how it ended.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Logged {
    pub test: String,
    pub mode: Mode,
    pub status: Status,
    pub why: String,
    /// The steps the run took, when it answered.
    pub steps: Option<u64>,
    pub seconds: f64,
}

impl Logged {
    pub fn key(&self) -> Key {
        (self.test.clone(), self.mode)
    }

    pub fn verdict(&self) -> Verdict {
        Verdict { status: self.status, why: self.why.clone() }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Log {
    pub ran: Ran,
    pub runs: Vec<Logged>,
}

impl Log {
    pub fn read(text: &str) -> Result<Log> {
        let mut lines = text.lines().enumerate();
        let (_, first) = lines.next().context("the log of the last run is empty")?;
        let ran = serde_json::from_str(first).context("reading what the last run was of")?;
        let read = |(i, line)| serde_json::from_str(line).with_context(|| format!("line {}", i + 1));
        let runs = lines.map(read).collect::<Result<_>>().context("reading the log of the last run")?;
        Ok(Log { ran, runs })
    }

    pub fn write(&self, path: &Path) -> Result<()> {
        let directory = path.parent().context("the log has no directory")?;
        std::fs::create_dir_all(directory).with_context(|| format!("creating {}", directory.display()))?;
        let mut text = serde_json::to_string(&self.ran)?;
        for run in &self.runs {
            text.push('\n');
            text.push_str(&serde_json::to_string(run)?);
        }
        text.push('\n');
        std::fs::write(path, text).with_context(|| format!("writing {}", path.display()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 003 FR16, spec 004 FR14: what a run has left is read as it was written, a line for each run.
    #[test]
    fn the_last_run_can_be_read_again() {
        let ran = Ran { slices: vec!["a".into()], origin: "commit 1".into(), steps: 7, left: 2 };
        let run = |test: &str, mode, status, steps| Logged {
            test: test.into(),
            mode,
            status,
            why: "it \"says\"\nso".into(),
            steps,
            seconds: 0.5,
        };
        let runs = vec![
            run("a/b.js", Mode::Strict, Status::Fail, Some(3)),
            run("a/c", Mode::Only, Status::Crash, None),
        ];
        let log = Log { ran, runs };
        let path = std::env::temp_dir().join(format!("lean-web-log-{}/a.jsonl", std::process::id()));
        log.write(&path).unwrap();
        let text = std::fs::read_to_string(&path).unwrap();
        std::fs::remove_dir_all(path.parent().unwrap()).unwrap();
        assert_eq!(text.lines().count(), 3);
        assert_eq!(
            text.lines().nth(1).unwrap(),
            r#"{"test":"a/b.js","mode":"strict","status":"fail","why":"it \"says\"\nso","steps":3,"seconds":0.5}"#
        );
        assert_eq!(Log::read(&text).unwrap(), log);
        assert!(Log::read("").is_err());
    }
}
