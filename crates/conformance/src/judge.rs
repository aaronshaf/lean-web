//! From how a run ended to its status (spec 004 FR1, FR4, FR17), as test262's INTERPRETING.md
//! defines passing.

use serde::{Deserialize, Serialize};

use crate::metadata::{Flag, Metadata, Phase};
use crate::runner::{Answer, AsyncEnd, Completion, Outcome, Thrown, excerpt};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Status {
    Pass,
    /// A wrong answer.
    Fail,
    /// The runner or the semantics stopped abnormally.
    Crash,
    /// Out of steps or out of time: neither right nor wrong.
    Timeout,
    /// Not run, or the semantics does not implement something it needs.
    Skip,
}

impl Status {
    pub const ALL: [Status; 5] = [Status::Pass, Status::Fail, Status::Crash, Status::Timeout, Status::Skip];

    pub fn name(self) -> &'static str {
        match self {
            Status::Pass => "pass",
            Status::Fail => "fail",
            Status::Crash => "crash",
            Status::Timeout => "timeout",
            Status::Skip => "skip",
        }
    }
}

/// The status of a run, and why it is not a pass.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Verdict {
    pub status: Status,
    pub why: String,
}

fn verdict(status: Status, why: impl Into<String>) -> Verdict {
    Verdict { status, why: why.into() }
}

pub fn judge(metadata: &Metadata, outcome: &Outcome) -> Verdict {
    match outcome {
        Outcome::Answer(answer) => judge_answer(metadata, answer),
        other => without_answer(other),
    }
}

/// What is said of a run that was stopped because it took more memory than its budget has.
pub const OUT_OF_MEMORY: &str = "out of memory";

/// What it means that there is no answer. One that is there is for the suite to judge.
pub fn without_answer<A>(outcome: &Outcome<A>) -> Verdict {
    match outcome {
        Outcome::Answer(_) => verdict(Status::Crash, "nobody judged the answer"),
        Outcome::OutOfTime => verdict(Status::Timeout, "out of time"),
        Outcome::OutOfMemory(_) => verdict(Status::Crash, OUT_OF_MEMORY),
        Outcome::Broken(why) => verdict(Status::Crash, why.as_str()),
    }
}

fn judge_answer(metadata: &Metadata, answer: &Answer) -> Verdict {
    let error = answer.error.as_ref().map(show).unwrap_or_default();
    // Where it ended, when that is not the test itself.
    let place = match &answer.in_ {
        Some(file) => format!("in {}: ", file.rsplit('/').next().unwrap_or(file)),
        None => String::new(),
    };
    // The answer is right, but the runner had let go of something that the run could still reach (spec 011 FR15).
    if answer.recomputed > 0 {
        return verdict(
            Status::Crash,
            format!("{place}{} times a state was computed again", answer.recomputed),
        );
    }
    match answer.completion {
        Completion::Unsupported => {
            let what = answer.error.as_ref().map_or(String::new(), |e| match e.name.as_str() {
                "unsupported" => e.message.clone(),
                name => format!("{name}: {}", e.message),
            });
            // A step that has no meaning is not something missing: the transcription and the machine disagree
            // about a type or a name, and one of the two is wrong.
            if answer.error.as_ref().is_some_and(|e| e.name == "stuck") {
                return verdict(Status::Crash, format!("{place}{}", excerpt(&what)));
            }
            return verdict(Status::Skip, format!("unsupported: {place}{}", excerpt(&what)));
        }
        Completion::OutOfSteps => return verdict(Status::Timeout, format!("{place}out of steps")),
        // Something was too large for the machine, as a run can be too long: it gave no answer, and nothing broke.
        Completion::Limit => return verdict(Status::Timeout, format!("{place}{error}")),
        Completion::AssertFailed => {
            return verdict(Status::Crash, format!("{place}assertion failed: {error}"));
        }
        _ => {}
    }
    let phase = match answer.completion {
        Completion::ParseError | Completion::EarlyError => Some(Phase::Parse),
        Completion::ResolutionError => Some(Phase::Resolution),
        Completion::Throw => Some(Phase::Runtime),
        _ => None,
    };
    if answer.in_.is_some() {
        // A harness file always works; when it does not, the test has not run.
        let how = phase.map_or("ended there".to_string(), |phase| format!("{error} ({phase})"));
        return verdict(Status::Crash, format!("{place}{how}"));
    }
    if phase.is_some() && answer.error.is_none() {
        return verdict(Status::Crash, "the runner reports an error and does not say which");
    }
    let name = answer.error.as_ref().map(|e| e.name.as_str());
    match (&metadata.negative, phase) {
        (Some(expected), Some(phase)) if phase == expected.phase && name == Some(expected.type_.as_str()) => {
            verdict(Status::Pass, "")
        }
        (Some(expected), got) => {
            let got = got.map_or("no error".to_string(), |phase| format!("{error} ({phase})"));
            verdict(Status::Fail, format!("expected {} ({}), got {got}", expected.type_, expected.phase))
        }
        (None, Some(phase)) => verdict(Status::Fail, format!("{error} ({phase})")),
        (None, None) if metadata.has(Flag::Async) => match answer.async_ {
            Some(AsyncEnd::Done) => verdict(Status::Pass, ""),
            Some(AsyncEnd::Failed) => {
                let said = answer.printed.iter().find_map(|l| l.strip_prefix("Test262:AsyncTestFailure:"));
                verdict(Status::Fail, excerpt(said.unwrap_or("the test reported a failure").trim()))
            }
            None => verdict(Status::Fail, "the test never said it was done"),
        },
        (None, None) => verdict(Status::Pass, ""),
    }
}

fn show(error: &Thrown) -> String {
    let message = excerpt(&error.message.replace('\n', " "));
    // A test can throw what is no error, and that has no name.
    match (error.name.is_empty(), message.is_empty()) {
        (false, false) => format!("{}: {message}", error.name),
        (false, true) => error.name.clone(),
        (true, false) => message,
        (true, true) => "a value without a name".to_string(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn metadata(yaml: &str) -> Metadata {
        Metadata::read(&format!("/*---\n{yaml}\n---*/")).unwrap()
    }

    fn answer(completion: Completion, name: &str) -> Answer {
        let error = (!name.is_empty()).then(|| Thrown { name: name.into(), message: "m".into() });
        Answer { completion, in_: None, error, printed: vec![], async_: None, steps: 1, recomputed: 0 }
    }

    fn status(yaml: &str, answer: Answer) -> Status {
        judge(&metadata(yaml), &Outcome::Answer(answer)).status
    }

    const POSITIVE: &str = "description: x";
    const NEGATIVE: &str = "negative:\n  phase: parse\n  type: SyntaxError";

    /// spec 004 FR1: a test passes when it ends normally, and a negative test when it ends with the
    /// error it names in the phase it names.
    #[test]
    fn errors_are_matched_on_phase_and_type() {
        use Completion::{EarlyError, Normal, ParseError, ResolutionError, Throw};
        assert_eq!(status(POSITIVE, answer(Normal, "")), Status::Pass);
        for completion in [Throw, ParseError, EarlyError, ResolutionError] {
            assert_eq!(status(POSITIVE, answer(completion, "SyntaxError")), Status::Fail);
        }
        assert_eq!(status(NEGATIVE, answer(ParseError, "SyntaxError")), Status::Pass);
        assert_eq!(status(NEGATIVE, answer(EarlyError, "SyntaxError")), Status::Pass);
        for wrong in [
            answer(Normal, ""),
            answer(ParseError, "ReferenceError"),
            answer(Throw, "SyntaxError"),
            answer(ResolutionError, "SyntaxError"),
        ] {
            assert_eq!(status(NEGATIVE, wrong), Status::Fail);
        }
        let resolution = "flags: [module]\nnegative:\n  phase: resolution\n  type: SyntaxError";
        assert_eq!(status(resolution, answer(ResolutionError, "SyntaxError")), Status::Pass);
        let runtime = "negative:\n  phase: runtime\n  type: Test262Error";
        assert_eq!(status(runtime, answer(Throw, "Test262Error")), Status::Pass);
    }

    /// spec 004 FR1: an asynchronous test passes only when it says that it is done.
    #[test]
    fn async_tests_must_say_they_are_done() {
        let ended = |async_| Answer { async_, ..answer(Completion::Normal, "") };
        assert_eq!(status("flags: [async]", ended(Some(AsyncEnd::Done))), Status::Pass);
        assert_eq!(status("flags: [async]", ended(Some(AsyncEnd::Failed))), Status::Fail);
        assert_eq!(status("flags: [async]", ended(None)), Status::Fail);
    }

    /// spec 004 FR1: what a test threw is shown by its name and its message, or by the one it has.
    #[test]
    fn thrown_values_are_shown() {
        for (name, message, shown) in [
            ("TypeError", "x is\nno function", "TypeError: x is no function"),
            ("RangeError", "", "RangeError"),
            ("", "Test262: not evaluated", "Test262: not evaluated"),
            ("", "", "a value without a name"),
        ] {
            assert_eq!(show(&Thrown { name: name.into(), message: message.into() }), shown);
        }
    }

    /// spec 004 FR17: a run that needs something not implemented is a skip, also when the test
    /// expects a syntax error, and also in a harness file.
    #[test]
    fn unsupported_is_skip_not_pass() {
        for yaml in [POSITIVE, NEGATIVE] {
            for (name, why) in [("unsupported", "m"), ("SyntaxError", "SyntaxError: m")] {
                let said = judge(&metadata(yaml), &Outcome::Answer(answer(Completion::Unsupported, name)));
                assert_eq!(said, verdict(Status::Skip, format!("unsupported: {why}")));
            }
        }
        let harness = Answer { in_: Some("h/assert.js".into()), ..answer(Completion::Unsupported, "x") };
        assert_eq!(status(NEGATIVE, harness), Status::Skip);
    }

    /// spec 004 FR17, FR4: a step without a meaning is a mistake in the semantics. It stops a landing like a wrong
    /// answer, and does not hide among what is not there yet.
    #[test]
    fn a_stuck_run_is_a_crash() {
        for yaml in [POSITIVE, NEGATIVE] {
            let stuck = answer(Completion::Unsupported, "stuck");
            let said = judge(&metadata(yaml), &Outcome::Answer(stuck.clone()));
            assert_eq!(said, verdict(Status::Crash, "stuck: m"));
            let harness = Answer { in_: Some("h/assert.js".into()), ..stuck };
            let said = judge(&metadata(yaml), &Outcome::Answer(harness));
            assert_eq!(said, verdict(Status::Crash, "in assert.js: stuck: m"));
        }
    }

    /// spec 004 FR18, spec 011 FR15: a runner that needed something again that it had let go of is reported, whatever
    /// it answers.
    #[test]
    fn a_state_that_is_computed_again_is_a_crash() {
        for (yaml, answer) in
            [(POSITIVE, answer(Completion::Normal, "")), (NEGATIVE, answer(Completion::OutOfSteps, "x"))]
        {
            let said = judge(&metadata(yaml), &Outcome::Answer(Answer { recomputed: 2, ..answer }));
            assert_eq!(said, verdict(Status::Crash, "2 times a state was computed again"));
        }
    }

    /// spec 004 FR18: an error in a harness file is a crash, never the error a negative test expects.
    #[test]
    fn harness_errors_are_crashes() {
        let harness =
            Answer { in_: Some("h/assert.js".into()), ..answer(Completion::ParseError, "SyntaxError") };
        let said = judge(&metadata(NEGATIVE), &Outcome::Answer(harness));
        assert_eq!(said, verdict(Status::Crash, "in assert.js: SyntaxError: m (parse)"));
    }

    /// spec 004 FR4: running out of steps or time, or into a limit of the machine, is a timeout, neither a pass
    /// nor a fail; stopping on a failed assertion or without an answer is a crash.
    #[test]
    fn abnormal_ends_are_not_answers() {
        for yaml in [POSITIVE, NEGATIVE] {
            let said = |outcome: Outcome| judge(&metadata(yaml), &outcome).status;
            assert_eq!(said(Outcome::OutOfTime), Status::Timeout);
            assert_eq!(said(Outcome::Answer(answer(Completion::OutOfSteps, ""))), Status::Timeout);
            assert_eq!(said(Outcome::Answer(answer(Completion::Limit, "x"))), Status::Timeout);
            assert_eq!(said(Outcome::Answer(answer(Completion::AssertFailed, "x"))), Status::Crash);
            assert_eq!(said(Outcome::Answer(answer(Completion::ParseError, ""))), Status::Crash);
            assert_eq!(said(Outcome::OutOfMemory(9)), Status::Crash);
            assert_eq!(said(Outcome::Broken("x".into())), Status::Crash);
        }
    }
}
