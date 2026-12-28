#![forbid(unsafe_code)]
//! The exact model's Numbers against Node's (spec 012 FR10): the same calculations go to both programs,
//! and every result must be the same bit for bit.

mod cases;
mod decimal;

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
    writer.join().map_err(|_| anyhow::anyhow!("writing to {name} failed"))??;
    ensure!(output.status.success(), "{name} failed: {}", output.status);
    let answers: Vec<String> = String::from_utf8(output.stdout)?.lines().map(str::to_string).collect();
    ensure!(
        answers.len() == lines.len(),
        "{name} gave {} answers to {} calculations",
        answers.len(),
        lines.len()
    );
    Ok(answers)
}

/// Compares the two programs on the cases of a seed, by operation.
pub fn compare(node: &Path, lean: &Path, seed: u64, count: u64) -> Result<BTreeMap<String, Tally>> {
    let lines = cases::cases(seed, count);
    let ours = ask(&mut Command::new(lean), &lines)?;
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
