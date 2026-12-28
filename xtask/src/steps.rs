//! Checks made of other checks: each step runs even when one before it failed, and the end says how
//! long each took, how much memory its largest process had, and what failed.

use std::time::{Duration, Instant};

use anyhow::Result;

use crate::cli::Verdict;
use crate::processes::{self, Largest};

pub struct Steps {
    started: Instant,
    done: Vec<Step>,
    left_out: Vec<String>,
}

struct Step {
    name: String,
    time: Duration,
    largest: Option<Largest>,
    ended: Ended,
}

/// How a step ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ended {
    Passed,
    /// It found something wrong.
    Failed,
    CouldNotRun,
}

impl Steps {
    pub fn start() -> Steps {
        Steps { started: Instant::now(), done: Vec::new(), left_out: Vec::new() }
    }

    /// Run one step. One that cannot run fails the whole as well.
    pub fn step(&mut self, name: &str, run: impl FnOnce() -> Result<Verdict>) -> Ended {
        println!("== {name}");
        let started = Instant::now();
        let (result, largest) = processes::watch(run);
        let ended = match result {
            Ok(Verdict::Pass) => Ended::Passed,
            Ok(Verdict::Fail) => Ended::Failed,
            Err(why) => {
                println!("{name}: could not run: {why:#}");
                Ended::CouldNotRun
            }
        };
        self.done.push(Step { name: name.to_string(), time: started.elapsed(), largest, ended });
        ended
    }

    /// Go without a step, and say why, now and at the end: it is no failure, and nobody should take it for a pass.
    pub fn go_without(&mut self, why: String) {
        println!("== {why}");
        self.left_out.push(why);
    }

    /// Say how it went. Past the limit it has failed, whatever the steps found.
    pub fn finish(self, what: &str, limit: Option<Duration>) -> Verdict {
        let total = self.started.elapsed();
        println!("== {what}");
        for step in &self.done {
            let memory = step.largest.as_ref().map_or(String::new(), Largest::to_string);
            let verdict = if step.ended == Ended::Passed { "ok    " } else { "FAILED" };
            println!("{verdict} {:>6.1} s  {:<32} {memory}", step.time.as_secs_f64(), step.name);
        }
        for why in &self.left_out {
            println!("{why}");
        }
        let in_time = limit.is_none_or(|limit| total <= limit);
        let good = self.done.iter().all(|s| s.ended == Ended::Passed);
        println!(
            "{what}: {} in {:.1} s{}",
            if good { "passed" } else { "FAILED" },
            total.as_secs_f64(),
            match limit {
                Some(limit) if !in_time => format!(", past the limit of {} s: FAILED", limit.as_secs()),
                Some(limit) => format!(" (limit {} s)", limit.as_secs()),
                None => String::new(),
            }
        );
        Verdict::pass_if(good && in_time)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 002 FR10, spec 003 FR6: a check past its time limit fails, and so does one with a step that failed or
    /// could not run; the steps after it still run.
    #[test]
    fn steps_fail_late_and_together() {
        let run = |verdicts: Vec<Result<Verdict>>, limit: Option<Duration>| {
            let mut steps = Steps::start();
            let count = verdicts.len();
            for verdict in verdicts {
                steps.step("step", || verdict);
            }
            assert_eq!(steps.done.len(), count);
            steps.finish("check", limit)
        };
        let minute = Some(Duration::from_secs(60));
        assert_eq!(run(vec![Ok(Verdict::Pass), Ok(Verdict::Pass)], minute), Verdict::Pass);
        assert_eq!(run(vec![Ok(Verdict::Fail), Ok(Verdict::Pass)], minute), Verdict::Fail);
        assert_eq!(run(vec![Err(anyhow::anyhow!("no")), Ok(Verdict::Pass)], minute), Verdict::Fail);
        assert_eq!(run(vec![Ok(Verdict::Pass)], Some(Duration::ZERO)), Verdict::Fail);
        assert_eq!(run(vec![Ok(Verdict::Pass)], None), Verdict::Pass);
    }

    /// spec 003 FR7, spec 002 FR13: what a check goes without does not fail it, and is not one of its steps.
    #[test]
    fn what_is_left_out_is_no_step() {
        let mut steps = Steps::start();
        steps.go_without("without a/b: x 1 is not fetched".to_string());
        assert_eq!((steps.done.len(), steps.left_out.len()), (0, 1));
        assert_eq!(steps.finish("check", None), Verdict::Pass);
    }
}
