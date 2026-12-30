//! Whether a runner speaks the protocol of spec 004 FR18: small programs with known answers, asked
//! before a suite runs. Without them, a runner that answers wrongly in the same way every time would
//! look like a suite that passes.

use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::Stdio;

use anyhow::{Context as _, Result, ensure};

use crate::runner::{Answer, Completion, Limits, Outcome, Program, Request, Thrown, Worker};

/// A program with a known answer.
struct Case {
    name: &'static str,
    mode: &'static str,
    preludes: &'static [&'static str],
    source: &'static str,
    /// `None` is the usual budget.
    steps: Option<u64>,
    completion: Completion,
    /// The prelude it ends in, by its place in the list.
    ends_in: Option<usize>,
    /// The name of the error's constructor.
    error: Option<&'static str>,
    printed: &'static [&'static str],
}

const CASE: Case = Case {
    name: "",
    mode: "non-strict",
    preludes: &[],
    source: "",
    steps: None,
    completion: Completion::Normal,
    ends_in: None,
    error: None,
    printed: &[],
};

const CASES: &[Case] = &[
    Case { name: "nothing", ..CASE },
    Case { name: "print", source: "print('a'); print(1 + 1);", printed: &["a", "2"], ..CASE },
    Case { name: "lone surrogate", source: "print('\\uD800');", printed: &["\u{FFFD}"], ..CASE },
    Case {
        name: "uncaught error",
        source: "print('a'); throw new TypeError('b');",
        completion: Completion::Throw,
        error: Some("TypeError"),
        printed: &["a"],
        ..CASE
    },
    Case {
        name: "jobs of a script that throws",
        source: "const e = new TypeError('b'); Promise.resolve().then(() => print('c')).then(() => { print('d'); throw 1; });
            Promise.resolve().then(() => { e.constructor = RangeError; }); print('a'); throw e;",
        completion: Completion::Throw,
        error: Some("TypeError"),
        printed: &["a", "c", "d"],
        ..CASE
    },
    Case {
        name: "syntax error",
        source: "print('a'); if (",
        completion: Completion::ParseError,
        error: Some("SyntaxError"),
        ..CASE
    },
    Case {
        name: "preludes in order",
        preludes: &["var a = 1;", "a = a + 1;"],
        source: "print(a);",
        printed: &["2"],
        ..CASE
    },
    Case {
        name: "nothing stays from the run before",
        preludes: &["var a = 1;", "a = a + 1;"],
        source: "print(a); a = 9;",
        printed: &["2"],
        ..CASE
    },
    Case {
        name: "syntax error in a prelude",
        preludes: &["var a = 1;", "if ("],
        source: "print(a);",
        completion: Completion::ParseError,
        ends_in: Some(1),
        error: Some("SyntaxError"),
        ..CASE
    },
    Case {
        name: "error in a prelude",
        preludes: &["throw new TypeError('b');"],
        source: "print('a');",
        completion: Completion::Throw,
        ends_in: Some(0),
        error: Some("TypeError"),
        ..CASE
    },
    Case { name: "non-strict", source: "undeclared = 1; print(undeclared);", printed: &["1"], ..CASE },
    Case {
        name: "strict",
        mode: "strict",
        source: "undeclared = 1;",
        completion: Completion::Throw,
        error: Some("ReferenceError"),
        ..CASE
    },
    Case { name: "out of steps", steps: Some(1), completion: Completion::OutOfSteps, ..CASE },
];

/// Two requests with the same files, in which something else stands the second time.
const CHANGED: [Case; 2] = [
    Case {
        name: "files that change",
        preludes: &["var a = 1;"],
        source: "print(a);",
        printed: &["1"],
        ..CASE
    },
    Case {
        name: "files that change",
        preludes: &["var a = 2;"],
        source: "print(a + 1);",
        printed: &["3"],
        ..CASE
    },
];

/// Requests that nobody can answer, each with what is wrong: `TEST` stands for a file that is there, and `NONE` for one that is
/// not. The runner ends with 2 and one line that says why, and answers nothing.
const REFUSED: &[(&str, &str)] = &[
    ("no JSON", r#"{"test": "TEST""#),
    ("no steps", r#"{"test": "TEST", "mode": "strict", "preludes": []}"#),
    ("a mode that nobody knows", r#"{"test": "TEST", "mode": "sloppy", "preludes": [], "steps": 9000000}"#),
    (
        "a key that nobody knows",
        r#"{"test": "TEST", "mode": "strict", "preludes": [], "steps": 9000000, "timeout": 1}"#,
    ),
    (
        "a key twice",
        r#"{"test": "TEST", "mode": "strict", "preludes": [], "steps": 9000000, "test": "NONE"}"#,
    ),
    ("no such test", r#"{"test": "NONE", "mode": "strict", "preludes": [], "steps": 9000000}"#),
    ("no such prelude", r#"{"test": "TEST", "mode": "strict", "preludes": ["NONE"], "steps": 9000000}"#),
];

/// Makes the runner let go of everything a few times in each run, so that it has to compute its state again (spec 011
/// FR15).
const LETS_GO: &[&str] = &["--drop-every", "500", "--drop-all"];

/// Ask every case, twice in one batch, once in the one-shot form and once with states that are computed again, then what
/// has to be refused, and say what is wrong. The files are written to `directory`.
pub fn check(batch: &Program, limits: Limits, directory: &Path) -> Result<Vec<String>> {
    std::fs::create_dir_all(directory).with_context(|| format!("creating {}", directory.display()))?;
    let mut worker = Worker::new(batch.clone(), limits);
    let mut wrong = Vec::new();
    let requests: Vec<Request> =
        CASES.iter().map(|case| write(case, limits.steps, directory)).collect::<Result<_>>()?;
    // One batch of all the cases, then all again: a case must not change the answers after it.
    let first: Vec<Outcome> = requests.iter().map(|request| worker.ask(request)).collect::<Result<_>>()?;
    for ((case, request), first) in CASES.iter().zip(&requests).zip(first) {
        let answer = match first {
            Outcome::Answer(answer) => answer,
            other => {
                wrong.push(format!("{}: {other:?}", case.name));
                continue;
            }
        };
        if let Err(why) = compare(case, request, &answer) {
            wrong.push(format!("{}: {why}", case.name));
        }
        if worker.ask(request)? != Outcome::Answer(answer.clone()) {
            wrong.push(format!("{}: another answer the second time", case.name));
        }
        match one_shot(batch, request, &[]) {
            Ok(alone) if alone == answer => {}
            Ok(alone) => wrong.push(format!("{}: {alone:?} on its own, {answer:?} in a batch", case.name)),
            Err(why) => wrong.push(format!("{}: on its own: {why:#}", case.name)),
        }
        match one_shot(batch, request, LETS_GO) {
            Ok(again) => {
                wrong.extend(differs_again(&answer, again).map(|why| format!("{}: {why}", case.name)))
            }
            Err(why) => wrong.push(format!("{}: computed again: {why:#}", case.name)),
        }
    }
    wrong.extend(change(&mut worker, limits, directory)?);
    let there = &requests[0].test;
    for (name, request) in REFUSED {
        let request = request.replace("TEST", there).replace("NONE", &format!("{there}.none"));
        if let Err(why) = refuse(batch, &request) {
            wrong.push(format!("{name}: {why:#}"));
        }
    }
    if let Some(why) = long(batch, limits)? {
        wrong.push(format!("a long request: {why}"));
    }
    Ok(wrong)
}

/// What is wrong with an answer from states that were computed again: it says so, and is otherwise the same.
fn differs_again(answer: &Answer, again: Answer) -> Option<String> {
    let times = again.recomputed;
    let again = Answer { recomputed: answer.recomputed, ..again };
    if again != *answer {
        return Some(format!("{again:?} when states are computed again, {answer:?} otherwise"));
    }
    // Every program needs more steps than that for its realm alone, unless its budget ends first.
    let is_long = answer.completion != Completion::OutOfSteps;
    (is_long && times == 0)
        .then(|| "a runner that lets go of everything does not compute it again".to_string())
}

/// What is wrong when a runner is asked a request of a megabyte: 100,000 keys that nobody knows. One that goes through all of the text
/// that is left for each string in it does not refuse it in time.
fn long(batch: &Program, limits: Limits) -> Result<Option<String>> {
    let request: serde_json::Map<String, serde_json::Value> =
        (0..100_000).map(|n| (n.to_string(), "".into())).collect();
    Ok(match Worker::new(batch.clone(), limits).ask::<Answer>(&request)? {
        Outcome::Broken(why) if why.starts_with("the runner ended (exit status: 2)") => None,
        other => Some(format!("{other:?}")),
    })
}

/// What is wrong with the answers of a runner when a file says something else the next time.
fn change(worker: &mut Worker, limits: Limits, directory: &Path) -> Result<Vec<String>> {
    let mut wrong = Vec::new();
    for case in &CHANGED {
        let request = write(case, limits.steps, directory)?;
        let said = match worker.ask(&request)? {
            Outcome::Answer(answer) => compare(case, &request, &answer),
            other => Err(format!("{other:?}")),
        };
        if let Err(why) = said {
            wrong.push(format!("{}: {why}", case.name));
        }
    }
    Ok(wrong)
}

/// Whether the runner refuses a request.
fn refuse(batch: &Program, request: &str) -> Result<()> {
    let mut command = batch.command();
    command.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped());
    let mut runner = command.spawn().with_context(|| format!("running {}", batch.path.display()))?;
    // It may be gone before it has read everything.
    let _ = writeln!(runner.stdin.take().context("it has no input")?, "{request}");
    let out = runner.wait_with_output()?;
    let said = String::from_utf8_lossy(&out.stderr);
    ensure!(out.status.code() == Some(2), "it ends with {}, not with 2", out.status);
    ensure!(out.stdout.is_empty(), "it answers `{}`", String::from_utf8_lossy(&out.stdout).trim_end());
    ensure!(said.trim_end().lines().count() == 1, "it does not say why in one line: `{}`", said.trim_end());
    Ok(())
}

/// Write the files of a case, and the request for it.
fn write(case: &Case, steps: u64, directory: &Path) -> Result<Request> {
    let stem = case.name.replace(' ', "-");
    let file = |name: String, text: &str| -> Result<String> {
        let path: PathBuf = directory.join(name);
        std::fs::write(&path, text).with_context(|| format!("writing {}", path.display()))?;
        path.to_str().map(str::to_string).context("a path is not UTF-8")
    };
    let preludes = case.preludes.iter().enumerate().map(|(i, text)| file(format!("{stem}.{i}.js"), text));
    Ok(Request {
        preludes: preludes.collect::<Result<_>>()?,
        test: file(format!("{stem}.js"), case.source)?,
        mode: case.mode,
        steps: case.steps.unwrap_or(steps),
        can_block: None,
        parse: false,
    })
}

fn compare(case: &Case, request: &Request, answer: &Answer) -> Result<(), String> {
    let differs = |what: &str, got: String, expected: String| match got == expected {
        true => Ok(()),
        false => Err(format!("{what} is {got}, not {expected}")),
    };
    if answer.completion != case.completion {
        // What stopped it is in the error.
        let why = answer.error.as_ref().map_or(String::new(), |e| format!(" ({}: {})", e.name, e.message));
        return Err(format!("the completion is {:?}{why}, not {:?}", answer.completion, case.completion));
    }
    let file = case.ends_in.map(|i| request.preludes[i].clone());
    differs("`in`", format!("{:?}", answer.in_), format!("{file:?}"))?;
    if let Some(name) = case.error {
        let got = answer.error.as_ref().map(|Thrown { name, .. }| name.as_str());
        differs("the error", format!("{got:?}"), format!("{:?}", Some(name)))?;
    }
    differs("what was printed", format!("{:?}", answer.printed), format!("{:?}", case.printed))?;
    if answer.steps > request.steps {
        return Err(format!("it took {} steps of {}", answer.steps, request.steps));
    }
    differs("how often a state was computed again", answer.recomputed.to_string(), "0".to_string())?;
    Ok(())
}

/// The one-shot form: the same request on the command line, after `options`.
fn one_shot(batch: &Program, request: &Request, options: &[&str]) -> Result<Answer> {
    let args = batch.args.iter().filter(|arg| *arg != "--batch").cloned().collect();
    let mut command = Program { path: batch.path.clone(), args }.command();
    command.args(options);
    match request.mode {
        "strict" => drop(command.arg("--strict")),
        "module" => drop(command.arg("--module")),
        _ => {}
    }
    for prelude in &request.preludes {
        command.args(["--prelude", prelude]);
    }
    let out = command.args(["--steps", &request.steps.to_string()]).arg(&request.test).output();
    let out = out.with_context(|| format!("running {}", batch.path.display()))?;
    let text = String::from_utf8(out.stdout).context("its answer is not UTF-8")?;
    serde_json::from_str(text.trim_end())
        .with_context(|| format!("`{}` is no answer ({})", text.trim_end(), out.status))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Duration;

    /// spec 004 FR18: a runner that gives one answer to everything is refused on every case it gets
    /// wrong, in a batch and on its own, and accepted on the one it gets right.
    #[test]
    fn runner_protocol_cases() {
        // In a batch it answers each line; on its own, what follows the script on the command line. It says that it computed
        // something again when it was told to let go of everything.
        let answer = |recomputed: u32| {
            format!(
                r#"{{"completion":"normal","in":null,"error":null,"printed":[],"async":null,"steps":1,"recomputed":{recomputed}}}"#
            )
        };
        let (answer, again) = (answer(0), answer(1));
        let script = format!(
            "if [ $# = 0 ]; then while read -r line; do echo '{answer}'; done; else
            case \"$*\" in *--drop-all*) echo '{again}';; *) echo '{answer}';; esac; fi"
        );
        let runner = Program { path: "sh".into(), args: vec!["-c".into(), script, "runner".into()] };
        let limits = Limits { steps: 100, time: Duration::from_secs(5), memory: 4096 };
        let directory = std::env::temp_dir().join(format!("lean-web-protocol-{}", std::process::id()));
        let wrong = check(&runner, limits, &directory).unwrap();
        std::fs::remove_dir_all(&directory).unwrap();
        let is_wrong = |case: &Case| wrong.iter().any(|w| w.starts_with(&format!("{}: ", case.name)));
        let right: Vec<&str> = CASES.iter().filter(|c| !is_wrong(c)).map(|c| c.name).collect();
        assert_eq!(right, ["nothing"], "{wrong:#?}");
        // It refuses nothing.
        let mut refused = REFUSED.iter().map(|(name, _)| *name).chain(["a long request"]);
        assert!(refused.all(|name| wrong.iter().any(|w| w.starts_with(&format!("{name}: ")))));
    }

    /// spec 004 FR18, spec 011 FR15: a runner whose answer depends on what is in memory is found, and so is one that never
    /// computes anything again: then this check would see nothing.
    #[test]
    fn answers_from_states_that_are_computed_again_are_the_same() {
        let answer = |completion, printed: &str, recomputed| Answer {
            completion,
            in_: None,
            error: None,
            printed: vec![printed.into()],
            async_: None,
            steps: 9,
            recomputed,
        };
        let is_wrong = |again| differs_again(&answer(Completion::Normal, "a", 0), again);
        assert_eq!(is_wrong(answer(Completion::Normal, "a", 3)), None);
        assert!(
            is_wrong(answer(Completion::Normal, "b", 3)).is_some_and(|why| why.contains("computed again"))
        );
        assert!(is_wrong(answer(Completion::Normal, "a", 0)).is_some_and(|why| why.contains("does not")));
        let short = answer(Completion::OutOfSteps, "a", 0);
        assert_eq!(differs_again(&short, short.clone()), None);
    }

    /// spec 004 FR18: a runner that keeps what stood in a file the first time is found.
    #[test]
    fn a_runner_reads_changed_files_again() {
        let answer = |n: u32| {
            format!(
                r#"echo '{{"completion":"normal","in":null,"error":null,"printed":["{n}"],"async":null,"steps":1,"recomputed":0}}'"#
            )
        };
        let limits = Limits { steps: 100, time: Duration::from_secs(5), memory: 4096 };
        let directory = std::env::temp_dir().join(format!("lean-web-changed-{}", std::process::id()));
        std::fs::create_dir_all(&directory).unwrap();
        let wrong = |first: u32, second: u32| {
            let script = format!("read -r line; {}; read -r line; {}", answer(first), answer(second));
            let runner = Program { path: "sh".into(), args: vec!["-c".into(), script] };
            change(&mut Worker::new(runner, limits), limits, &directory).unwrap()
        };
        assert_eq!(wrong(1, 3), Vec::<String>::new());
        // From the old prelude, and from both old files.
        assert_eq!(wrong(1, 2).len(), 1);
        assert_eq!(wrong(1, 1).len(), 1);
        std::fs::remove_dir_all(&directory).unwrap();
    }

    /// spec 004 FR18: a runner that takes too long to read a long request is found, and so is one that answers it.
    #[test]
    fn a_long_request_is_read_in_time() {
        let limits = Limits { steps: 1, time: Duration::from_secs(2), memory: 4096 };
        let wrong = |script: &str| {
            let runner = Program { path: "sh".into(), args: vec!["-c".into(), script.into()] };
            long(&runner, limits).unwrap()
        };
        assert_eq!(wrong("read -r line; echo why >&2; exit 2"), None);
        assert_eq!(wrong("read -r line; exec sleep 9"), Some("OutOfTime".to_string()));
        assert!(wrong("read -r line; echo '{}'").is_some_and(|why| why.contains("is no answer")));
        // It has read all of it: the end of the last value is there.
        assert_eq!(wrong(r#"read -r line; case "$line" in *'"99999":""}') exit 2;; esac"#), None);
    }

    /// spec 004 FR18: a runner refuses what nobody can answer: it ends with 2, says why in one line and answers nothing. One
    /// that does anything else is found.
    #[test]
    fn what_nobody_can_answer_is_refused() {
        let runner = |script: &str| Program { path: "sh".into(), args: vec!["-c".into(), script.into()] };
        assert!(refuse(&runner("echo why >&2; exit 2"), "{}").is_ok());
        for script in [
            "exit 2",
            "echo why >&2",
            "echo why >&2; exit 1",
            "echo why >&2; echo '{}'; exit 2",
            "echo why >&2; echo how >&2; exit 2",
        ] {
            assert!(refuse(&runner(script), "{}").is_err(), "{script}");
        }
    }

    /// spec 004 FR18, spec 002 FR13: a program that ends otherwise than it should is reported with what
    /// stopped it.
    #[test]
    fn protocol_problems_say_what_stopped_the_runner() {
        let answer = Answer {
            completion: Completion::Unsupported,
            in_: None,
            error: Some(Thrown { name: "stuck".into(), message: "ToString, step 3: x".into() }),
            printed: vec![],
            async_: None,
            steps: 1,
            recomputed: 0,
        };
        let request = Request {
            test: "a.js".into(),
            mode: "strict",
            preludes: vec![],
            steps: 9,
            can_block: None,
            parse: false,
        };
        assert_eq!(
            compare(&CASE, &request, &answer).unwrap_err(),
            "the completion is Unsupported (stuck: ToString, step 3: x), not Normal"
        );
    }
}
