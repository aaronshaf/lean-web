//! What each profile prints for the programs of `tests/profiles/`, held against the semantics with that profile and
//! against its engine (spec 002 FR1, spec 012 FR8).
//!
//! A program is a script, which can use what `prelude.js` has. The comments at its top can say:
//! * `// mode: strict`
//! * `// not yet: <profile>, …`: with these profiles the semantics does something else yet
//! * `// open since: <date>`: since when nobody has said who is right
//!
//! The comment at its end says what each profile prints, `all:` for what they all do:
//! ```js
//! /* v8, spidermonkey:
//! 1,
//! javascriptcore, test262:
//! throws RangeError
//! */
//! ```

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Answer, Completion, Limits, Outcome, Program, Request, Worker};

use crate::compare::{Engine, ended};

/// The profiles, in the order in which a program names them. The one of test262 has no engine: it does what test262
/// asserts, and otherwise what the standard says.
const PROFILES: [&str; 4] = ["v8", "spidermonkey", "javascriptcore", "test262"];

/// The label for what every profile prints.
const ALL: &str = "all";

/// What a run says: the lines it prints, and how it ends if that is not the normal way.
type Lines = Vec<String>;

#[derive(Debug, PartialEq, Eq)]
struct Case {
    is_strict: bool,
    not_yet: Vec<String>,
    open_since: Option<String>,
    /// The comments at the top that say none of this, and the program.
    program: String,
    /// What each profile prints, if the program says it.
    prints: BTreeMap<String, Lines>,
}

const STRICT: &str = "// mode: strict";
const NOT_YET: &str = "// not yet: ";
const OPEN_SINCE: &str = "// open since: ";

impl Case {
    fn read(text: &str) -> Result<Case> {
        let (body, block) = match text.trim_end().strip_suffix("\n*/").and_then(|t| t.rsplit_once("\n/* ")) {
            Some((body, block)) => (body, Some(block)),
            None => (text.trim_end(), None),
        };
        let mut case = Case {
            is_strict: false,
            not_yet: Vec::new(),
            open_since: None,
            program: String::new(),
            prints: BTreeMap::new(),
        };
        let mut is_top = true;
        for line in body.lines() {
            is_top &= line.starts_with("//");
            match line {
                STRICT if is_top => case.is_strict = true,
                _ if is_top && line.starts_with(NOT_YET) => {
                    case.not_yet = line[NOT_YET.len()..].split(", ").map(str::to_string).collect();
                }
                _ if is_top && line.starts_with(OPEN_SINCE) => {
                    case.open_since = Some(line[OPEN_SINCE.len()..].to_string());
                }
                _ => case.program += &format!("{line}\n"),
            }
        }
        for name in &case.not_yet {
            ensure!(PROFILES.contains(&name.as_str()), "no profile `{name}`");
        }
        let mut labels: Vec<&str> = Vec::new();
        for line in block.unwrap_or_default().lines() {
            if let Some(names) = label(line) {
                labels = names;
                for name in &labels {
                    let is_new = case.prints.insert(name.to_string(), Vec::new()).is_none();
                    ensure!(is_new, "it says twice what `{name}` prints");
                }
                continue;
            }
            ensure!(!labels.is_empty(), "nobody is said to print `{line}`");
            for name in &labels {
                case.prints.get_mut(*name).context("a label has its lines")?.push(line.to_string());
            }
        }
        Ok(case)
    }

    fn write(&self) -> String {
        let mut text = String::new();
        if self.is_strict {
            text += &format!("{STRICT}\n");
        }
        if !self.not_yet.is_empty() {
            text += &format!("{NOT_YET}{}\n", self.not_yet.join(", "));
        }
        if let Some(date) = &self.open_since {
            text += &format!("{OPEN_SINCE}{date}\n");
        }
        text += &self.program;
        // Who prints the same is said together.
        let mut groups: Vec<(Vec<&str>, &Lines)> = Vec::new();
        for name in PROFILES {
            let Some(lines) = self.prints.get(name) else { continue };
            match groups.iter_mut().find(|(_, said)| *said == lines) {
                Some((names, _)) => names.push(name),
                None => groups.push((vec![name], lines)),
            }
        }
        text += "/* ";
        for (names, lines) in &groups {
            let names = if names.len() == PROFILES.len() { ALL.to_string() } else { names.join(", ") };
            text += &format!("{names}:\n");
            lines.iter().for_each(|line| text += &format!("{line}\n"));
        }
        text + "*/\n"
    }
}

/// The profiles that a line names, if it is a label.
fn label(line: &str) -> Option<Vec<&str>> {
    let names: Vec<&str> = line.strip_suffix(':')?.split(", ").collect();
    match names[..] {
        [ALL] => Some(PROFILES.to_vec()),
        _ => names.iter().all(|name| PROFILES.contains(name)).then_some(names),
    }
}

fn lines(outcome: Outcome) -> Lines {
    let Outcome::Answer(answer) = outcome else {
        return vec![format!("gives no answer: {outcome:?}")];
    };
    let end = match (answer.completion, &answer.error) {
        (Completion::Normal, _) => None,
        (Completion::Throw, _) => Some(ended(&answer)),
        (Completion::ParseError | Completion::EarlyError, _) => Some("is no program".to_string()),
        (completion, error) => {
            let why = error.as_ref().map_or(String::new(), |error| format!(": {}", error.message));
            Some(format!("stops: {}{why}", format!("{completion:?}").to_lowercase()))
        }
    };
    let Answer { mut printed, .. } = answer;
    printed.extend(end);
    printed
}

/// What the semantics says with a profile, and its engine if that is there.
struct Said {
    ours: Lines,
    theirs: Option<Lines>,
}

/// What an engine did. Without an answer there is nothing to hold it to, and nothing that an update could write.
fn answered(outcome: Outcome, path: &Path) -> Result<Outcome> {
    match &outcome {
        Outcome::Answer(_) => Ok(outcome),
        other => bail!("the engine gives no answer to {}: {other:?}", path.display()),
    }
}

/// Run the programs with one profile, one after the other.
fn say(
    profile: &str,
    ours: &Program,
    engine: Option<&Program>,
    limits: Limits,
    prelude: &str,
    cases: &[(PathBuf, Case)],
) -> Result<Vec<Said>> {
    let mut ours = Worker::new(crate::compare::with_profile(ours, profile), limits);
    let mut engine = engine.map(|program| Worker::new(program.clone(), limits));
    let said = cases.iter().map(|(path, case)| {
        let request = Request {
            test: path.to_str().context("a path is not UTF-8")?.to_string(),
            mode: if case.is_strict { "strict" } else { "non-strict" },
            preludes: vec![prelude.to_string()],
            steps: limits.steps,
            can_block: None,
        };
        let theirs = match &mut engine {
            Some(engine) => Some(lines(answered(engine.ask(&request)?, path)?)),
            None => None,
        };
        Ok(Said { ours: lines(ours.ask(&request)?), theirs })
    });
    said.collect()
}

/// Hold the programs to what they say, or with `update` make them say it: what the engines print, and for the
/// profile of test262 what the semantics prints. Whether all is as they say.
pub fn check(
    paths: &[PathBuf],
    ours: &Program,
    engines: &[(Engine, Program)],
    limits: Limits,
    prelude: &str,
    update: bool,
) -> Result<bool> {
    ensure!(!paths.is_empty(), "there are no programs");
    let read = |path: &PathBuf| -> Result<(PathBuf, Case)> {
        let text = std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
        Ok((path.clone(), Case::read(&text).with_context(|| format!("reading {}", path.display()))?))
    };
    let mut cases: Vec<(PathBuf, Case)> = paths.iter().map(read).collect::<Result<_>>()?;
    let said: Vec<Vec<Said>> = std::thread::scope(|scope| {
        let threads: Vec<_> = PROFILES
            .iter()
            .map(|profile| {
                let engine = engines.iter().find(|(engine, _)| engine.profile == *profile).map(|(_, p)| p);
                let cases = &cases;
                scope.spawn(move || say(profile, ours, engine, limits, prelude, cases))
            })
            .collect();
        threads.into_iter().map(|thread| thread.join().expect("no thread panicked")).collect::<Result<_>>()
    })?;
    let mut wrong = 0;
    for (i, (path, case)) in cases.iter_mut().enumerate() {
        let said = PROFILES.iter().zip(&said).map(|(profile, said)| (*profile, &said[i]));
        if update {
            update_case(case, said);
            std::fs::write(path.as_path(), case.write())
                .with_context(|| format!("writing {}", path.display()))?;
            continue;
        }
        for (profile, said) in said {
            for complaint in complaints(case, profile, said) {
                wrong += 1;
                println!("{}: {complaint}", path.display());
            }
        }
    }
    summary(&cases);
    Ok(wrong == 0)
}

/// Make a program say what the engines print. What is there for a profile without an engine stays: somebody has
/// written or read it. When nothing is there, it is what the semantics prints, for somebody to read.
fn update_case<'a>(case: &mut Case, said: impl Iterator<Item = (&'static str, &'a Said)>) {
    case.not_yet.clear();
    for (profile, Said { ours, theirs }) in said {
        let prints = theirs.as_ref().or(case.prints.get(profile)).unwrap_or(ours).clone();
        if prints != *ours {
            case.not_yet.push(profile.to_string());
        }
        case.prints.insert(profile.to_string(), prints);
    }
}

/// What is not as a program says, for one profile.
fn complaints(case: &Case, profile: &str, Said { ours, theirs }: &Said) -> Vec<String> {
    let Some(prints) = case.prints.get(profile) else {
        return vec![format!(
            "it does not say what `{profile}` prints; `cargo xtask profiles --update` does"
        )];
    };
    let show = |lines: &Lines| if lines.is_empty() { "nothing".to_string() } else { lines.join(" ⏎ ") };
    let mut found = Vec::new();
    match (case.not_yet.iter().any(|name| name == profile), ours == prints) {
        (false, false) => found.push(format!(
            "with the profile `{profile}` it should print\n  {}\nand the semantics prints\n  {}",
            show(prints),
            show(ours)
        )),
        (true, true) => found.push(format!(
            "the profile `{profile}` does what its engine does now: `// not yet` has one too many"
        )),
        _ => {}
    }
    if let Some(theirs) = theirs.as_ref().filter(|theirs| *theirs != prints) {
        found.push(format!(
            "the engine of `{profile}` should print\n  {}\nand prints\n  {}",
            show(prints),
            show(theirs)
        ));
    }
    found
}

fn summary(cases: &[(PathBuf, Case)]) {
    let open: Vec<&String> = cases.iter().filter_map(|(_, case)| case.open_since.as_ref()).collect();
    let not_yet =
        cases.iter().filter(|(_, case)| !case.not_yet.is_empty() && case.open_since.is_none()).count();
    let since = open.iter().min().map_or(String::new(), |date| format!(", the oldest since {date}"));
    println!(
        "{} programs with what each profile prints: {not_yet} for what a profile does not do yet, {} open{since}",
        cases.len(),
        open.len()
    );
}

/// The programs of a directory that a profile does not get right yet and that somebody has explained.
#[cfg(test)]
fn not_yet(directory: &Path) -> Result<Vec<String>> {
    let mut names = Vec::new();
    for path in crate::programs(directory)? {
        let case = Case::read(&std::fs::read_to_string(&path)?)?;
        if !case.not_yet.is_empty() && case.open_since.is_none() {
            names.push(
                path.file_stem().and_then(|name| name.to_str()).context("a file has a name")?.to_string(),
            );
        }
    }
    Ok(names)
}

#[cfg(test)]
mod tests {
    use super::*;

    const TEXT: &str = "// mode: strict\n// not yet: v8\n// open since: 2026-12-28\n// Why.\nprint(1);\n\
                        /* v8, spidermonkey:\n1\n2:\njavascriptcore, test262:\nthrows RangeError\n*/\n";

    /// spec 012 FR8: a program says what each profile prints, and is written as it was read.
    #[test]
    fn profile_programs_round_trip() {
        let case = Case::read(TEXT).unwrap();
        assert!(case.is_strict);
        assert_eq!(
            (case.not_yet.as_slice(), case.open_since.as_deref()),
            (&["v8".to_string()][..], Some("2026-12-28"))
        );
        assert_eq!(case.program, "// Why.\nprint(1);\n");
        assert_eq!(case.prints["spidermonkey"], ["1", "2:"]);
        assert_eq!(case.prints["test262"], ["throws RangeError"]);
        assert_eq!(case.write(), TEXT);
        let all = "print(1);\n/* all:\n1\n*/\n";
        assert_eq!(Case::read(all).unwrap().prints.len(), PROFILES.len());
        assert_eq!(Case::read(all).unwrap().write(), all);
        assert!(Case::read("print(1);\n").unwrap().prints.is_empty());
        for wrong in ["// not yet: v9\n1;\n", "1;\n/* 2\n*/\n", "1;\n/* v8:\n1\nv8:\n2\n*/\n"] {
            assert!(Case::read(wrong).is_err(), "{wrong}");
        }
    }

    /// spec 004 FR7: an engine that gives no answer is an error, and not what it prints.
    #[test]
    fn an_engine_has_to_answer() {
        let refused = answered(Outcome::Broken("it could not open the file".into()), Path::new("a.js"));
        assert!(refused.unwrap_err().to_string().contains("a.js"));
        assert!(answered(Outcome::OutOfTime, Path::new("a.js")).is_err());
    }

    /// spec 002 FR1, spec 012 FR8: a profile and its engine are held to what a program says of them, and what a
    /// profile does not do yet has to differ.
    #[test]
    fn profiles_and_engines_are_held_to_the_lines() {
        let mut case = Case::read(TEXT).unwrap();
        let lines = |text: &str| -> Lines { text.lines().map(str::to_string).collect() };
        let mut found = |profile: &str, not_yet: &[&str], ours: &str, theirs: Option<&str>| {
            case.not_yet = not_yet.iter().map(|name| name.to_string()).collect();
            complaints(&case, profile, &Said { ours: lines(ours), theirs: theirs.map(lines) }).len()
        };
        assert_eq!(found("v8", &[], "1\n2:", Some("1\n2:")), 0);
        assert_eq!(found("v8", &[], "1", Some("1\n2:")), 1);
        assert_eq!(found("v8", &["v8"], "1", Some("1\n2:")), 0);
        assert_eq!(found("v8", &["v8"], "1\n2:", Some("1\n2:")), 1);
        assert_eq!(found("v8", &["v8"], "1", Some("1")), 1);
        assert_eq!(found("v8", &[], "1", Some("1")), 2);
        assert_eq!(found("test262", &[], "throws RangeError", None), 0);
        // An update takes over what the engines print, and leaves the lines of test262's profile alone.
        let said = |ours: &str, theirs: Option<&str>| Said { ours: lines(ours), theirs: theirs.map(lines) };
        let now = [said("1", Some("3")), said("1", None), said("4", Some("4")), said("5", None)];
        update_case(&mut case, PROFILES.into_iter().zip(&now));
        assert_eq!(case.prints["v8"], ["3"]);
        assert_eq!(case.prints["spidermonkey"], ["1", "2:"]);
        assert_eq!(case.prints["javascriptcore"], ["4"]);
        assert_eq!(case.prints["test262"], ["throws RangeError"]);
        assert_eq!(case.not_yet, ["v8", "spidermonkey", "test262"]);
        case.prints.remove("v8");
        assert_eq!(complaints(&case, "v8", &Said { ours: Vec::new(), theirs: None }).len(), 1);
    }

    /// spec 002 FR1: the page of what the profiles do not do yet has a line for every such program, and for no
    /// other.
    #[test]
    fn the_page_has_every_known_difference() {
        let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let page = std::fs::read_to_string(repo.join("docs/engine-disagreements.md")).unwrap();
        let mut lines: Vec<&str> =
            page.lines().filter_map(|line| line.strip_prefix("| `")?.split('`').next()).collect();
        lines.sort_unstable();
        assert_eq!(lines, not_yet(&repo.join("tests/profiles")).unwrap());
    }
}
