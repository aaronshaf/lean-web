//! The examples of the texts of cryptography, `spec-data/<text>/<version>/examples.txt` (spec 006 FR17), and OpenSSL, which is asked for their answers.

use std::path::Path;
use std::time::Duration;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::examples::{self, Asks};
use conformance::{Case, Inputs, Limits, Outcome, Program, Suite, Verdict, Worker};
use serde_json::{Value, json};

use crate::judge::{judge, no_result};

pub struct Examples;

impl Suite for Examples {
    fn name(&self) -> &str {
        "examples"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        examples::cases(&inputs.own().join("../spec-data"))
    }

    /// Where there is no result, any reason for that is right: a program says it in its own words.
    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        match case.expected.get("error") {
            Some(_) => judge(&no_result(), answer),
            None => judge(&case.expected, answer),
        }
    }
}

/// OpenSSL, as it is in the pinned Node.
pub struct OpenSsl(Worker);

impl OpenSsl {
    /// From the directory of the input `node`.
    pub fn of(node: &Path) -> Result<OpenSsl> {
        let release = node.join("release");
        let entries =
            std::fs::read_dir(&release).with_context(|| format!("reading {}", release.display()))?;
        let mut found =
            entries.map(|entry| Ok(entry?.path().join("bin/node"))).collect::<Result<Vec<_>>>()?;
        found.retain(|path| path.is_file());
        let [path] = &found[..] else { bail!("{} programs in {}", found.len(), release.display()) };
        let program =
            Program { path: path.clone(), args: vec!["-e".into(), include_str!("openssl.js").into()] };
        Ok(OpenSsl(Worker::new(program, Limits { steps: 0, time: Duration::from_secs(60), memory: 4_096 })))
    }

    fn answer(&mut self, request: &Value) -> Result<Value> {
        match self.0.ask(request)? {
            Outcome::Answer(answer) => Ok(answer),
            other => bail!("OpenSSL gives no answer to {request}: {other:?}"),
        }
    }
}

impl Asks for OpenSsl {
    fn name(&self) -> &str {
        "openssl"
    }

    fn version(&mut self) -> Result<String> {
        let answer = self.answer(&json!({ "version": true }))?;
        Ok(answer["version"].as_str().context("its version is a text")?.to_string())
    }

    fn ask(&mut self, request: &Value) -> Result<Option<Value>> {
        let answer = self.answer(request)?;
        ensure!(answer.is_object(), "OpenSSL answers {answer}");
        Ok(answer.get("unasked").is_none().then_some(answer))
    }
}
