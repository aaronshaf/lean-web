#![forbid(unsafe_code)]
//! The exact model's Numbers against Node's (spec 012 FR10): the same calculations go to both programs,
//! and every result must be the same bit for bit.

mod cases;
mod decimal;

pub use cases::{Random, cases, random_cases};

use std::collections::BTreeMap;
use std::io::Write as _;
use std::path::Path;
use std::process::{Command, Stdio};

use anyhow::{Context, Result, ensure};

/// What Node runs.
const SCRIPT: &str = include_str!("numbers.js");

/// How the results of one operation compare.
#[derive(Default)]
pub struct Tally {
    pub same: usize,
    /// The model does not say what an implementation answers (`Number::exponentiate`).
    pub unknown: usize,
    /// The calculation, the model's result and Node's.
    pub different: Vec<(String, String, String)>,
}

/// Runs a program on these lines and gives the lines it writes.
fn ask(command: &mut Command, lines: &[String]) -> Result<Vec<String>> {
    let name = command.get_program().to_string_lossy().into_owned();
    let mut child = command
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .with_context(|| format!("cannot run {name}"))?;
    let mut stdin = child.stdin.take().context("no input to write to")?;
    let text = lines.join("\n") + "\n";
    // The program may write before it has read everything, so the two go on at the same time.
    let writer = std::thread::spawn(move || stdin.write_all(text.as_bytes()));
    let output = child.wait_with_output()?;
    let written = writer.join().map_err(|_| anyhow::anyhow!("writing to {name} failed"))?;
    // One that ended early did not read everything either: why it ended is what matters.
    ensure!(output.status.success(), "{name} failed: {}", output.status);
    written.with_context(|| format!("writing to {name}"))?;
    let answers: Vec<String> = String::from_utf8(output.stdout)?.lines().map(str::to_string).collect();
    ensure!(
        answers.len() == lines.len(),
        "{name} gave {} answers to {} calculations",
        answers.len(),
        lines.len()
    );
    Ok(answers)
}

impl Tally {
    pub fn add(&mut self, other: Tally) {
        self.same += other.same;
        self.unknown += other.unknown;
        self.different.extend(other.different);
    }
}

/// Compares the two programs on some calculations, by operation.
pub fn compare(node: &Path, lean: &Path, lines: Vec<String>) -> Result<BTreeMap<String, Tally>> {
    // It ends at a panic, and does not go on with a default value (`conformance::Program::command`).
    let ours = ask(Command::new(lean).env("LEAN_ABORT_ON_PANIC", "1"), &lines)?;
    let theirs = ask(Command::new(node).args(["-e", SCRIPT]), &lines)?;
    let mut tallies: BTreeMap<String, Tally> = BTreeMap::new();
    for ((line, ours), theirs) in lines.into_iter().zip(ours).zip(theirs) {
        let operation = line.split(' ').next().unwrap_or("").to_string();
        let tally = tallies.entry(operation).or_default();
        if ours == theirs {
            tally.same += 1;
        } else if ours == "unknown" {
            tally.unknown += 1;
        } else {
            tally.different.push((line, ours, theirs));
        }
    }
    Ok(tallies)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 012 FR10, spec 002 FR13: a program answers every calculation, and one that does not is an error that
    /// says how it ended, also when it did not read them all.
    #[test]
    fn programs_have_to_answer_everything() {
        let lines: Vec<String> = (0..100_000).map(|i| format!("add {i} {i}")).collect();
        assert_eq!(ask(&mut Command::new("cat"), &lines).unwrap(), lines);
        let error = |command: &mut Command| format!("{:#}", ask(command, &lines).unwrap_err());
        assert_eq!(error(&mut Command::new("false")), "false failed: exit status: 1");
        assert!(error(&mut Command::new("/no/such/program")).starts_with("cannot run"));
        let few = &lines[..5];
        let head = ask(Command::new("head").args(["-n", "3"]), few).unwrap_err();
        assert_eq!(head.to_string(), "head gave 3 answers to 5 calculations");
    }
}
