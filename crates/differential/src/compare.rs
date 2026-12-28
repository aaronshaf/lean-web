//! One program on both sides, and what their answers say about each other (spec 004 FR6, FR7).

use std::path::PathBuf;

use anyhow::{Context as _, Result};
use conformance::{Answer, Completion, Limits, Outcome, Program, Request, Worker};

/// What came of a program.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Found {
    /// Both did the same.
    Same,
    /// Both say that it is no program.
    Refused,
    /// The semantics does not have something it needs. Up to there, both did the same.
    Unsupported(String),
    /// One of them did not end in time.
    TooLong,
    Different(Difference),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Difference {
    /// The engine that does something else than the semantics with its profile.
    pub engine: String,
    /// What differs: while a program is made smaller, this stays.
    pub what: &'static str,
    /// The first line of the output that differs, counted from one, if that is what differs.
    pub line: Option<usize>,
    pub ours: String,
    pub theirs: String,
    /// What the other engines do there, each by its name.
    pub others: Vec<(String, String)>,
}

impl Difference {
    /// Who is alone with what it does.
    pub fn verdict(&self) -> String {
        let all = |said: &String| self.others.iter().all(|(_, other)| other == said);
        match self.others.is_empty() {
            true => "no other engine was asked".to_string(),
            false if all(&self.theirs) => "all engines agree against the semantics".to_string(),
            false if all(&self.ours) => format!("{} is alone", self.engine),
            false => "the engines do not agree".to_string(),
        }
    }
}

/// An engine, and the profile that has to do as it does (spec 002 FR1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Engine {
    pub name: &'static str,
    pub profile: &'static str,
}

/// The semantics' runner with a profile (FR7).
pub fn with_profile(runner: &Program, profile: &str) -> Program {
    let mut runner = runner.clone();
    runner.args.extend(["--profile", profile, "--batch"].map(str::to_string));
    runner
}

/// The runners of spec 004 FR18 for one engine: one around it, and the semantics' with its profile.
struct Side {
    engine: Engine,
    theirs: Worker,
    ours: Worker,
}

/// The engines. The first is the one that new programs are compared with; the others are asked where that one
/// differs.
pub struct Sides {
    engines: Vec<Side>,
    steps: u64,
    prelude: String,
    /// Where the program is written for them.
    file: PathBuf,
}

impl Sides {
    pub fn new(
        ours: &Program,
        engines: &[(Engine, Program)],
        limits: Limits,
        prelude: String,
        file: PathBuf,
    ) -> Sides {
        let engines = engines.iter().map(|(engine, program)| {
            let worker = |program| Worker::new(program, limits);
            Side {
                engine: *engine,
                theirs: worker(program.clone()),
                ours: worker(with_profile(ours, engine.profile)),
            }
        });
        Sides { engines: engines.collect(), steps: limits.steps, prelude, file }
    }

    fn request(&self, program: &str, is_strict: bool) -> Result<Request> {
        std::fs::write(&self.file, program).with_context(|| format!("writing {}", self.file.display()))?;
        Ok(Request {
            test: self.file.to_str().context("a path is not UTF-8")?.to_string(),
            mode: if is_strict { "strict" } else { "non-strict" },
            preludes: vec![self.prelude.clone()],
            steps: self.steps,
            can_block: None,
        })
    }

    /// Compare the semantics with the first engine.
    pub fn compare(&mut self, program: &str, is_strict: bool) -> Result<Found> {
        let request = self.request(program, is_strict)?;
        // The engine is faster, and says first whether it is a program at all.
        let side = &mut self.engines[0];
        let theirs = match side.theirs.ask::<Answer>(&request)? {
            Outcome::Answer(answer) if answer.completion != Completion::OutOfSteps => answer,
            Outcome::Broken(why) => anyhow::bail!("the engine's runner ended: {why}"),
            _ => return Ok(Found::TooLong),
        };
        Ok(judge(side.engine.name, &side.ours.ask(&request)?, &theirs))
    }

    /// Ask the other engines what they do where a program differs.
    pub fn ask_others(&mut self, program: &str, is_strict: bool, difference: &mut Difference) -> Result<()> {
        let request = self.request(program, is_strict)?;
        for side in self.engines.iter_mut().skip(1) {
            let said = match side.theirs.ask(&request)? {
                Outcome::Answer(answer) => at(&answer, difference.line),
                other => format!("{other:?}"),
            };
            difference.others.push((side.engine.name.to_string(), said));
        }
        Ok(())
    }
}

/// The errors of the standard. The name of any other thing that is thrown is the program's own affair.
const ERRORS: [&str; 8] = [
    "Error",
    "TypeError",
    "RangeError",
    "ReferenceError",
    "SyntaxError",
    "EvalError",
    "URIError",
    "AggregateError",
];

/// What an answer has in a line of its output, or how it ended when it has no such line.
fn at(answer: &Answer, line: Option<usize>) -> String {
    let printed = line.and_then(|line| answer.printed.get(line - 1));
    printed.map_or_else(|| ended(answer), |text| format!("prints {text}"))
}

/// How an answer ended, as far as the two can agree on it: not with which message (FR7).
pub fn ended(answer: &Answer) -> String {
    match (answer.completion, &answer.error) {
        (Completion::Throw, Some(error)) if ERRORS.contains(&error.name.as_str()) => {
            format!("throws {}", error.name)
        }
        (Completion::Throw, _) => "throws something else".to_string(),
        (completion, _) => format!("{completion:?}").to_lowercase(),
    }
}

pub fn judge(engine: &str, ours: &Outcome, theirs: &Answer) -> Found {
    let different_at = |what, line, ours: String, theirs: String| {
        Found::Different(Difference {
            engine: engine.to_string(),
            what,
            line,
            ours,
            theirs,
            others: Vec::new(),
        })
    };
    let different = |what, ours: String, theirs: String| different_at(what, None, ours, theirs);
    let ours = match ours {
        Outcome::Answer(answer) => answer,
        Outcome::OutOfTime | Outcome::OutOfMemory(_) => return Found::TooLong,
        Outcome::Broken(why) => return different("the runner breaks", why.clone(), ended(theirs)),
    };
    let why = ours.error.as_ref().map_or(String::new(), |error| format!("{}: {}", error.name, error.message));
    let is_refused =
        |answer: &Answer| matches!(answer.completion, Completion::ParseError | Completion::EarlyError);
    match (is_refused(ours), is_refused(theirs)) {
        (true, true) => return Found::Refused,
        (true, false) => return different("only the semantics refuses it", why, ended(theirs)),
        (false, true) if ours.completion != Completion::Unsupported => {
            let said = theirs.error.as_ref().map_or(String::new(), |error| error.message.clone());
            return different("only the engine refuses it", ended(ours), said);
        }
        _ => {}
    }
    let is_stuck = ours.error.as_ref().is_some_and(|error| error.name == "stuck");
    // One that did not get to its end has said the beginning of what it had to say.
    let is_cut_short =
        matches!(ours.completion, Completion::Unsupported | Completion::OutOfSteps | Completion::Limit);
    match ours.completion {
        Completion::AssertFailed => {
            return different("an assertion of the standard fails", why, ended(theirs));
        }
        Completion::Unsupported if is_stuck => {
            return different("the semantics is stuck", why, ended(theirs));
        }
        _ => {}
    }
    let lines = ours.printed.len().max(if is_cut_short { 0 } else { theirs.printed.len() });
    for i in 0..lines {
        if ours.printed.get(i) != theirs.printed.get(i) {
            let line = Some(i + 1);
            return different_at("they print other things", line, at(ours, line), at(theirs, line));
        }
    }
    match ours.completion {
        Completion::Unsupported => {
            Found::Unsupported(ours.error.as_ref().map_or(why, |error| error.message.clone()))
        }
        Completion::Limit => Found::Unsupported(why),
        Completion::OutOfSteps => Found::TooLong,
        _ if ended(ours) != ended(theirs) => different("they end in other ways", ended(ours), ended(theirs)),
        _ => Found::Same,
    }
}

#[cfg(test)]
mod tests {
    use conformance::Thrown;

    use super::*;

    fn answer(completion: Completion, error: Option<(&str, &str)>, printed: &[&str]) -> Answer {
        let error = error.map(|(name, message)| Thrown { name: name.into(), message: message.into() });
        let printed = printed.iter().map(|line| line.to_string()).collect();
        Answer { completion, in_: None, error, printed, async_: None, steps: 1 }
    }

    /// spec 004 FR7: an engine is compared with its own profile.
    #[test]
    fn differential_uses_profile() {
        let runner = Program { path: "lean-web-run".into(), args: vec!["--host".into(), "test262".into()] };
        let ours = with_profile(&runner, "spidermonkey");
        assert_eq!(ours.args, ["--host", "test262", "--profile", "spidermonkey", "--batch"]);
    }

    /// spec 004 FR6: a difference says who is alone with it.
    #[test]
    fn engines_are_told_apart() {
        let verdict = |others: &[&str]| {
            let others = others.iter().map(|said| ("an engine".to_string(), said.to_string())).collect();
            let (ours, theirs) = ("1".to_string(), "2".to_string());
            Difference { engine: "V8".into(), what: "", line: None, ours, theirs, others }.verdict()
        };
        assert_eq!(verdict(&["2", "2"]), "all engines agree against the semantics");
        assert_eq!(verdict(&["1", "1"]), "V8 is alone");
        assert_eq!(verdict(&["1", "2"]), "the engines do not agree");
        assert_eq!(verdict(&["3", "3"]), "the engines do not agree");
        assert_eq!(verdict(&[]), "no other engine was asked");
    }

    /// spec 004 FR6, FR7: the same lines and the same end are the same; another message is no difference, and
    /// another line, end or kind of error is one.
    #[test]
    fn answers_are_compared() {
        use Completion::*;
        let theirs = answer(Throw, Some(("TypeError", "x is not a function")), &["1", "2"]);
        let what = |ours: Answer, theirs: &Answer| match judge("V8", &Outcome::Answer(ours), theirs) {
            Found::Different(difference) => difference.what,
            Found::Same => "same",
            Found::Refused => "refused",
            Found::Unsupported(_) => "unsupported",
            Found::TooLong => "too long",
        };
        for (ours, found) in [
            (answer(Throw, Some(("TypeError", "")), &["1", "2"]), "same"),
            (answer(Throw, Some(("RangeError", "")), &["1", "2"]), "they end in other ways"),
            (answer(Throw, Some(("Mine", "")), &["1", "2"]), "they end in other ways"),
            (answer(Normal, None, &["1", "2"]), "they end in other ways"),
            (answer(Throw, Some(("TypeError", "")), &["1"]), "they print other things"),
            (answer(Throw, Some(("TypeError", "")), &["1", "3"]), "they print other things"),
            (answer(Throw, Some(("TypeError", "")), &["1", "2", "3"]), "they print other things"),
            (answer(EarlyError, Some(("SyntaxError", "")), &[]), "only the semantics refuses it"),
            (answer(AssertFailed, Some(("Assert", "")), &["1", "2"]), "an assertion of the standard fails"),
            (answer(Unsupported, Some(("stuck", "")), &["1"]), "the semantics is stuck"),
            // What it said before it stopped is compared.
            (answer(Unsupported, Some(("unsupported", "%Date%")), &["1"]), "unsupported"),
            (answer(Unsupported, Some(("unsupported", "%Date%")), &["2"]), "they print other things"),
            (
                answer(Unsupported, Some(("unsupported", "%Date%")), &["1", "2", "3"]),
                "they print other things",
            ),
            (answer(OutOfSteps, None, &["1"]), "too long"),
            (answer(OutOfSteps, None, &["3"]), "they print other things"),
        ] {
            assert_eq!(what(ours.clone(), &theirs), found, "{ours:?}");
        }
        let refused = answer(ParseError, Some(("SyntaxError", "")), &[]);
        assert_eq!(what(answer(EarlyError, None, &[]), &refused), "refused");
        assert_eq!(what(answer(Normal, None, &[]), &refused), "only the engine refuses it");
        // An error of the program's own has no name that both have to give.
        let own = answer(Throw, Some(("", "out of ticks")), &[]);
        assert_eq!(what(answer(Throw, Some(("A", "")), &[]), &own), "same");
        assert_eq!(judge("V8", &Outcome::OutOfTime, &own), Found::TooLong);
    }
}
