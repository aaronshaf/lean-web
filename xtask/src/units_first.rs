//! Whether what a lane hands over writes units of its text (spec 006 FR14, DEC-11): `cargo xtask units-first`, a step of every landing. A lane is at the
//! first step of its order that has a unit which nobody has written, by the order and the counts of the commit that the hand-off starts from. What it
//! hands over writes some of these, or each of its commits has a line that says what else it is, and that is held to the counts too.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::Result;

use crate::cli::{Args, Verdict};
use crate::commits::{self, Commit};
use crate::coverage::{self, Listed, Listing, State, Texts, UNSEEN, grouped};
use crate::lanes::{self, Lane, Lanes, Step};
use crate::repo::{self, Repo};
use crate::tree::{self, Finding};

/// What a unit of a text waits for that no crate reads begins with this.
const READER: &str = "a reader of ";

/// `cargo xtask units-first`.
pub fn units_first(repo: &Repo, args: &Args) -> Result<Verdict> {
    let base = args.value("base").map_or_else(|| repo.merge_base(), |rev| Ok(rev.to_string()))?;
    let commits = commits::since(repo, &base)?;
    let Some(lanes) = order_at(repo, &base)? else {
        println!("without an order of texts: {base} has no {}", lanes::FILE);
        return Ok(Verdict::Pass);
    };
    let (handed, mut findings) = by_lanes(&commits, &lanes);
    let of_texts: Vec<_> = handed.iter().filter(|(name, _)| lanes.is_writing(name)).collect();
    for (name, own) in handed.iter().filter(|(name, _)| !lanes.is_writing(name)) {
        println!("{name}: {} commits, of a lane that writes no text", own.len());
    }
    if of_texts.is_empty() {
        return Ok(tree::report("units first", &mut findings));
    }
    let Some(before) = coverage::listed_at(repo, &base)? else {
        println!("without the counts of {base}: its own program does not say yet how far each unit is");
        return Ok(tree::report("units first", &mut findings));
    };
    let texts = Texts::of(repo)?;
    let mut subsystems: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    texts.names().for_each(|(text, subsystem)| subsystems.entry(text).or_default().push(subsystem));
    // The texts that decide: those of the step that each lane is at, and those that somebody says to have read for others.
    let steps = of_texts
        .iter()
        .map(|(name, _)| Ok(lanes.lane(name)?.steps.iter().find(|step| is_open(step, &before))));
    let steps: Vec<&Step> = steps.collect::<Result<Vec<_>>>()?.into_iter().flatten().collect();
    let read = |way: Way| if let Way::SecondReading(text) = way { Some(text) } else { None };
    let read: BTreeSet<String> =
        commits.iter().flat_map(|commit| Way::of(&commit.message).0).filter_map(read).collect();
    let is_asked = |text: &str, subsystem: &str| {
        read.contains(text) || steps.iter().any(|step| step.is_for(text, subsystem))
    };
    let now = coverage::listed_here(repo, &texts, &is_asked)?;
    if let Some(names) = of_one_text(&of_texts, &lanes, &before) {
        println!("{names} write the same: what one of them wrote counts for each");
    }
    for (name, own) in of_texts {
        let judged =
            Judge { name, lane: lanes.lane(name)?, before: &before, now: &now, subsystems: &subsystems }
                .judge(own, &|text, what| unlocked_before(repo, &base, name, text, what))?;
        judged.says.iter().for_each(|line| println!("{line}"));
        findings.extend(judged.findings);
    }
    Ok(tree::report("units first", &mut findings))
}

/// Whether a step has a unit that nobody has written.
fn is_open(step: &Step, all: &Listing) -> bool {
    step.units(&all.units).iter().any(|unit| matches!(unit.state, State::ToWrite(_)))
}

/// The lanes of a landing that are at the same step. The counts do not say whose a unit is.
fn of_one_text(handed: &[(&String, &Vec<&Commit>)], lanes: &Lanes, before: &Listing) -> Option<String> {
    let mut at: BTreeMap<String, Vec<&str>> = BTreeMap::new();
    for (name, _) in handed {
        let step =
            lanes.lane(name).ok().and_then(|lane| lane.steps.iter().find(|step| is_open(step, before)));
        at.entry(step.map(Step::to_string).unwrap_or_default()).or_default().push(name);
    }
    let same = at.into_iter().find(|(step, names)| !step.is_empty() && names.len() > 1);
    same.map(|(_, names)| names.join(" and "))
}

/// The order at the commit that a hand-off starts from, so that nobody passes by another order of their own. A lane that is new has its texts here only.
/// None from before there was one.
fn order_at(repo: &Repo, base: &str) -> Result<Option<Lanes>> {
    let place = format!("{base}:{}", lanes::FILE);
    let exists = repo::output(repo.command("git").args(["ls-tree", "--name-only", base, lanes::FILE]))?;
    if exists.trim().is_empty() {
        return Ok(None);
    }
    let mut lanes = Lanes::read(&repo::output(repo.command("git").args(["show", &place]))?)?;
    lanes.add_new(Lanes::of(repo)?);
    Ok(Some(lanes))
}

/// Whether a landing has to know the counts: when a lane that writes texts hands something over.
pub fn needs_counts(repo: &Repo, base: &str) -> Result<bool> {
    let Some(lanes) = order_at(repo, base)? else { return Ok(false) };
    let commits = commits::since(repo, base)?;
    let (handed, _) = by_lanes(&commits, &lanes);
    Ok(handed.keys().any(|name| lanes.is_writing(name)))
}

/// What each commit has to say, by itself: `cargo xtask pre-push` asks for it too.
pub fn check_named(repo: &Repo, base: &str, commits: &[Commit]) -> Result<Vec<Finding>> {
    Ok(order_at(repo, base)?.map(|lanes| by_lanes(commits, &lanes).1).unwrap_or_default())
}

/// The commits of each lane, the oldest first, and what is wrong with how they name it.
fn by_lanes<'a>(commits: &'a [Commit], lanes: &Lanes) -> (BTreeMap<String, Vec<&'a Commit>>, Vec<Finding>) {
    let mut handed: BTreeMap<String, Vec<&Commit>> = BTreeMap::new();
    let mut findings = Vec::new();
    for commit in commits {
        let mut find =
            |what: String| findings.push(Finding::new(&format!("commit {}", commit.hash), 0, what));
        let named = commits::labelled(&commit.message, "Lane:");
        let [name] = &named[..] else {
            find(format!("says {} times whose it is: `Lane: <name>`, once (spec 006 FR14)", named.len()));
            continue;
        };
        if lanes.lane(name).is_err() {
            find(format!("is of the lane `{name}`, which {} does not have (spec 006 FR14)", lanes::FILE));
            continue;
        }
        if commit.changed.iter().any(|path| path == lanes::FILE) && lanes.is_writing(name) {
            find(format!(
                "changes {}, which only the tooling lane and the coordinator do (spec 006 FR14)",
                lanes::FILE
            ));
        }
        handed.entry(name.clone()).or_default().push(commit);
    }
    (handed, findings)
}

/// What a commit says that it does besides writing units.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Way {
    /// It repairs a wrong answer: `<what was asked> gave <what came>; <text, section> says <what>`.
    Repair,
    /// It brings what units of a text wait for: `<text>: <what>`.
    Unlocks(String, String),
    /// It says of units of a text that somebody else wrote that they are right, or what is not.
    SecondReading(String),
    /// It counts a text in another way, `<text>: <change>: <why>`: `coverage --check` holds the change to the counts. Units that are cut in another way have other
    /// names, and nobody can say of them what was written.
    Recounted(String),
}

impl Way {
    /// The ways that a commit names, and the lines that do not have the form.
    fn of(message: &str) -> (Vec<Way>, Vec<String>) {
        let (mut ways, mut wrong) = (Vec::new(), Vec::new());
        for line in commits::labelled(message, "Repair:") {
            match is_repair(&line) {
                true => ways.push(Way::Repair),
                false => wrong.push(format!(
                    "`Repair: {line}` is not `Repair: <what was asked> gave <what came>; <text>, <section> says <what>`"
                )),
            }
        }
        for line in commits::labelled(message, "Unlocks:") {
            match line
                .split_once(": ")
                .filter(|(text, what)| !text.trim().is_empty() && !what.trim().is_empty())
            {
                Some((text, what)) => ways.push(Way::Unlocks(text.trim().into(), what.trim().into())),
                None => wrong
                    .push(format!("`Unlocks: {line}` is not `Unlocks: <text>: <what its units wait for>`")),
            }
        }
        // `coverage --check` says what is wrong with such a line.
        let recounted = commits::labelled(message, "Recounted:");
        ways.extend(
            recounted.iter().filter_map(|line| Some(Way::Recounted(line.split_once(": ")?.0.trim().into()))),
        );
        for line in commits::labelled(message, "Second-reading:") {
            match line.split_whitespace().collect::<Vec<_>>()[..] {
                [text] => ways.push(Way::SecondReading(text.into())),
                _ => wrong.push(format!("`Second-reading: {line}` is not `Second-reading: <text>`")),
            }
        }
        (ways, wrong)
    }
}

/// Whether a line has all three: what was asked, what came, and what the text says at a place in it.
fn is_repair(line: &str) -> bool {
    let parts = || {
        let (asked, rest) = line.split_once(" gave ")?;
        let (came, rest) = rest.split_once("; ")?;
        let (place, says) = rest.split_once(" says ")?;
        let (text, section) = place.split_once(", ")?;
        Some([asked, came, text, section, says])
    };
    parts().is_some_and(|parts| {
        parts.iter().all(|part| !part.trim().is_empty() && !part.trim().starts_with('<'))
    })
}

/// How a step has moved: its units at the commit that a hand-off starts from, against those that are here, by their names. One that a new reader cuts in
/// another way is neither.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Moved {
    /// Units that were to be written and are written now, and those of them that are left out.
    written: usize,
    left_out: usize,
    /// Units that still wait, for less than before.
    waits_less: usize,
    /// Paragraphs that nobody had looked at, and that somebody has now.
    seen: usize,
    /// Texts whose units all waited for somebody to read their kind of text, and that are read now.
    has_reader: usize,
    /// How many are to be written now.
    left: usize,
}

type Units<'a> = BTreeMap<(&'a str, &'a str), &'a State>;

impl Moved {
    fn of(before: &Units<'_>, now: &Units<'_>) -> Moved {
        let mut moved = Moved::default();
        for (name, old) in before {
            let (State::ToWrite(old), Some(new)) = (old, now.get(name)) else { continue };
            match new {
                State::Done | State::ReadOnce => moved.written += 1,
                State::LeftOut(_) => {
                    moved.written += 1;
                    moved.left_out += 1;
                }
                State::ToWrite(new) => {
                    if old.contains(UNSEEN) && !new.contains(UNSEEN) {
                        moved.seen += 1;
                    } else if new.len() < old.len() && new.is_subset(old) {
                        moved.waits_less += 1;
                    }
                }
            }
        }
        let waits_for_reader = |state: &State| matches!(state, State::ToWrite(waits) if waits.iter().any(|what| what.starts_with(READER)));
        let texts = |units: &Units<'_>, waits: bool| -> BTreeSet<String> {
            let own = units.iter().filter(|(_, state)| waits_for_reader(state) == waits);
            own.map(|((text, _), _)| text.to_string()).collect()
        };
        let (unread, read) = (texts(before, true), texts(before, false));
        let (still, now_read) = (texts(now, true), texts(now, false));
        let is_new =
            |text: &&String| !read.contains(*text) && !still.contains(*text) && now_read.contains(*text);
        moved.has_reader = unread.iter().filter(is_new).count();
        moved.left = now.values().filter(|state| matches!(state, State::ToWrite(_))).count();
        moved
    }

    /// How many commits this carries. A unit that was written carries one, and so does each of the others; what a new reader brings, whose units have other names,
    /// carries all that came with it.
    fn carries(&self) -> usize {
        if self.has_reader > 0 { usize::MAX } else { self.written + self.waits_less + self.seen }
    }

    fn show(&self) -> String {
        let written = self.written - self.left_out;
        let all = [written, self.left_out, self.waits_less, self.seen, self.has_reader, self.left];
        let [written, left_out, waits_less, seen, has_reader, left] = all.map(grouped);
        format!(
            "{written} units written; {left_out} left out; {waits_less} wait for less; {seen} paragraphs looked at; {has_reader} texts have \
             a reader now; {left} units are left"
        )
    }
}

/// One lane's part of a landing.
struct Judge<'a> {
    name: &'a str,
    lane: &'a Lane,
    before: &'a Listing,
    now: &'a Listing,
    /// Every text with the subsystems that it has units of.
    subsystems: &'a BTreeMap<&'a str, Vec<&'a str>>,
}

#[derive(Debug, Default, PartialEq, Eq)]
struct Judged {
    says: Vec<String>,
    findings: Vec<Finding>,
}

/// Which units of a text the newest earlier commit of the same lane unlocked by the same words, and that nobody has written since: none when there is no
/// such commit.
type Earlier<'a> = dyn Fn(&str, &str) -> Result<Option<Unlocked>> + 'a;

/// An earlier commit that brought what units wait for, with these units.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Unlocked {
    commit: String,
    units: BTreeSet<String>,
}

impl Judge<'_> {
    fn judge(&self, commits: &[&Commit], earlier: &Earlier<'_>) -> Result<Judged> {
        let Judge { name, lane, before, now, .. } = *self;
        let mut judged = Judged::default();
        let ways: Vec<Vec<Way>> = commits
            .iter()
            .map(|commit| {
                let (ways, wrong) = Way::of(&commit.message);
                judged
                    .findings
                    .extend(wrong.into_iter().map(|what| found(commit, format!("{what} (spec 006 FR14)"))));
                ways
            })
            .collect();
        let is_gone = |step: &Step| {
            let gone = before.gone.union(&now.gone);
            let is_it = |text: &&String| {
                let own = self.subsystems.get(text.as_str()).into_iter().flatten();
                own.into_iter().any(|subsystem| step.is_for(text, subsystem))
            };
            gone.filter(is_it).cloned().collect::<Vec<_>>()
        };
        let is_open = |step: &&Step| !is_gone(step).is_empty() || is_open(step, before);
        let Some(step) = lane.steps.iter().find(is_open) else {
            judged.says.push(format!(
                "{name} had written every unit of its texts: what it hands over measures them"
            ));
            return Ok(judged);
        };
        let gone = is_gone(step);
        if !gone.is_empty() {
            let gone = gone.join(", ");
            judged
                .says
                .push(format!("without a judgment on {name}, which writes {step}: {gone} is not here"));
            return Ok(judged);
        }
        let (old, new) = (step.units(&before.units), step.units(&now.units));
        let moved = Moved::of(&by_name(&old), &by_name(&new));
        judged.says.push(format!("{name}: {step}: {}", moved.show()));
        // A line is for its own commit: one repair would carry fifty commits of something else.
        let mut unlocked = BTreeSet::new();
        let mut late = Vec::new();
        let mut without: Vec<&Commit> = Vec::new();
        for (commit, ways) in commits.iter().zip(&ways).rev() {
            for way in ways {
                if let Some(what) =
                    self.is_not_so(way, &old, (moved.carries() == 0).then_some(earlier), &mut unlocked)?
                {
                    late.push(found(commit, format!("{what} (spec 006 FR14)")));
                }
            }
            if ways.is_empty() {
                without.push(commit);
            }
        }
        // One unit does not carry a hundred commits of something else.
        if without.len() > moved.carries() {
            let left = grouped(old.iter().filter(|unit| matches!(unit.state, State::ToWrite(_))).count());
            let count = match moved.carries() {
                0 => "writes no unit".to_string(),
                carries => format!(
                    "is one of {} that say nothing else, and together they write {} units",
                    without.len(),
                    grouped(carries)
                ),
            };
            for commit in without {
                late.push(found(
                    commit,
                    format!(
                        "{count}: {name} writes {step}, of which {left} are to be written. `cargo xtask next {name}` shows them. Tests, comparisons \
                         and speed come when none is left. What else can land has a line that says so: `Unlocks: <text>: <what its units wait for>`, \
                         `Repair: <what was asked> gave <what came>; <text>, <section> says <what>`, or `Second-reading: <text>` (spec 006 FR14)"
                    ),
                ));
            }
        }
        judged.findings.extend(late.into_iter().rev());
        Ok(judged)
    }

    /// What a commit says and what the counts do not have. An earlier unlocking of the same is only looked for where the line has to carry the hand-off.
    fn is_not_so(
        &self,
        way: &Way,
        step: &[&Listed],
        earlier: Option<&Earlier<'_>>,
        unlocked: &mut BTreeSet<(String, String)>,
    ) -> Result<Option<String>> {
        Ok(match way {
            Way::Repair => None,
            Way::Recounted(text) => {
                let is_there = step.iter().any(|unit| unit.text == *text);
                (!is_there).then(|| {
                    format!(
                        "counts {text} in another way, which is not of the step that {} writes",
                        self.name
                    )
                })
            }
            Way::Unlocks(text, what) => {
                let waits =
                    |unit: &&&Listed| matches!(&unit.state, State::ToWrite(waits) if waits.contains(what));
                let own: Vec<&&Listed> =
                    step.iter().filter(|unit| unit.text == *text).filter(waits).collect();
                if own.is_empty() {
                    return Ok(Some(format!(
                        "says that it unlocks `{what}` of {text}, and nothing of the step that {} writes waits for that there",
                        self.name
                    )));
                }
                let Some(earlier) = earlier else { return Ok(None) };
                if !unlocked.insert((text.clone(), what.clone())) {
                    return Ok(Some(format!(
                        "unlocks `{what}` of {text}, as another commit of this hand-off does: one line is enough"
                    )));
                }
                let Some(Unlocked { commit, units }) = earlier(text, what)? else { return Ok(None) };
                let is_written = |unit: &&Listed| {
                    unit.text == *text
                        && units.contains(&unit.unit)
                        && !matches!(unit.state, State::ToWrite(_))
                };
                (!step.iter().any(is_written)).then(|| {
                    format!(
                        "unlocks `{what}` of {text} again: {commit} did, and none of the {} units that waited for it has been written since",
                        grouped(units.len())
                    )
                })
            }
            Way::SecondReading(text) => {
                let of = |all: &Listing| -> BTreeSet<String> {
                    let own =
                        all.units.iter().filter(|unit| unit.text == *text && unit.state == State::ReadOnce);
                    own.map(|unit| unit.unit.clone()).collect()
                };
                let (old, new) = (of(self.before), of(self.now));
                (old.difference(&new).next().is_none()).then(|| {
                    format!(
                        "says that it reads units of {text} a second time, and all {} that wait for that still do",
                        grouped(old.len())
                    )
                })
            }
        })
    }
}

fn found(commit: &Commit, what: String) -> Finding {
    Finding::new(&format!("commit {}", commit.hash), 0, what)
}

fn by_name<'a>(units: &[&'a Listed]) -> Units<'a> {
    units.iter().map(|unit| ((unit.text.as_str(), unit.unit.as_str()), &unit.state)).collect()
}

/// The newest commit before a base in which this lane unlocked the same, with the units that waited for it there. It is counted by its own program.
fn unlocked_before(repo: &Repo, base: &str, lane: &str, text: &str, what: &str) -> Result<Option<Unlocked>> {
    let log = ["log", "--fixed-strings", "--grep=Unlocks:", "--format=%h%x00%B%x01", base];
    let log = repo::output(repo.command("git").args(log))?;
    let is_it = |message: &str| {
        commits::labelled(message, "Lane:").iter().any(|own| own == lane)
            && Way::of(message).0.contains(&Way::Unlocks(text.into(), what.into()))
    };
    let entries = log.split('\u{1}').filter_map(|entry| entry.trim_start().split_once('\0'));
    let Some((commit, _)) = entries.into_iter().find(|(_, message)| is_it(message)) else { return Ok(None) };
    let Some(listed) = coverage::listed_at(repo, commit)? else { return Ok(None) };
    let waits = |unit: &Listed| {
        unit.text == text && matches!(&unit.state, State::ToWrite(waits) if waits.contains(what))
    };
    let units = listed.units.into_iter().filter(waits).map(|unit| unit.unit).collect();
    Ok(Some(Unlocked { commit: commit.to_string(), units }))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn commit(hash: &str, message: &str, changed: &[&str]) -> Commit {
        Commit {
            hash: hash.into(),
            message: message.into(),
            parents: 1,
            changed: changed.iter().map(ToString::to_string).collect(),
            added: Vec::new(),
            expected: 0,
            time: 0,
        }
    }

    /// `av1:1 a table, a formula`, `av1:2 done`, `av1:3 read once`, `av1:4 left out`.
    fn listing(units: &[&str]) -> Listing {
        let unit = |line: &&str| {
            let (place, state) = line.split_once(' ').unwrap();
            let (text, unit) = place.split_once(':').unwrap();
            let state = match state {
                "done" => State::Done,
                "read once" => State::ReadOnce,
                "left out" => State::LeftOut("spec 068 DEC-3".into()),
                waits => State::ToWrite(waits.split(", ").map(str::to_string).collect()),
            };
            Listed { text: text.into(), unit: unit.into(), subsystem: "Codecs".into(), state }
        };
        Listing { units: units.iter().map(unit).collect(), gone: BTreeSet::new() }
    }

    const ORDER: &str = "[media]\nsteps = [\"av1\", [\"vp8\", \"opus\"]]\n[gpu]\nsteps = [\"wgsl\"]\n[tooling]\nfree = \"tools\"";
    const BEFORE: [&str; 6] = [
        "av1:1 a table, a formula",
        "av1:2 done",
        "av1:3 a formula",
        "av1:4 somebody to look at it",
        "av1:5 a second reader, a table",
        "vp8:1 a table",
    ];

    /// What is wrong with a hand-off of `media`, and what is said of it, with these units before it and after it.
    fn judged(
        before: &Listing,
        now: &Listing,
        messages: &[&str],
        earlier: Option<Unlocked>,
    ) -> (Vec<String>, Vec<String>) {
        let lanes = Lanes::read(ORDER).unwrap();
        let subsystems = BTreeMap::from(["av1", "vp8", "opus"].map(|text| (text, vec!["Codecs"])));
        let commits: Vec<Commit> =
            messages.iter().enumerate().map(|(i, message)| commit(&i.to_string(), message, &[])).collect();
        let judge =
            Judge { name: "media", lane: lanes.lane("media").unwrap(), before, now, subsystems: &subsystems };
        let judged = judge.judge(&commits.iter().collect::<Vec<_>>(), &|_, _| Ok(earlier.clone())).unwrap();
        (
            judged.findings.into_iter().map(|own| format!("{}: {}", own.path, own.message)).collect(),
            judged.says,
        )
    }

    fn refused(now: &[&str], messages: &[&str]) -> Vec<String> {
        judged(&listing(&BEFORE), &listing(now), messages, None).0
    }

    /// `BEFORE` with this in the place of a unit.
    fn with(line: &str) -> Vec<&str> {
        let place = line.split_once(' ').unwrap().0;
        BEFORE.iter().map(|own| if own.starts_with(&format!("{place} ")) { line } else { *own }).collect()
    }

    /// spec 006 FR14: while a text has a unit that nobody has written, a hand-off of its lane writes some: one that is done now, waits for a second reader only or is
    /// left out with its reason; or one that waits for less; or a paragraph that somebody has looked at. Another text does not count.
    #[test]
    fn units_first_refuses_what_writes_none() {
        let found = refused(&BEFORE, &["Run 3,400 streams"]);
        assert_eq!(found.len(), 1);
        assert!(found[0].starts_with("commit 0: writes no unit: media writes av1, of which 4 are to be written. `cargo xtask next media`"), "{found:?}");
        // Each commit has to say what it is, and one unit carries one commit.
        assert_eq!(refused(&BEFORE, &["Run more", "And more"]).len(), 2);
        let found = refused(&with("av1:3 done"), &["Write", "Run more", "And more"]);
        assert!(
            found.len() == 3
                && found[0].contains("is one of 3 that say nothing else, and together they write 1 units"),
            "{found:?}"
        );
        for writes in [
            "av1:3 done",
            "av1:3 read once",
            "av1:5 read once",
            "av1:3 left out",
            "av1:1 a table",
            "av1:4 a formula",
        ] {
            assert_eq!(refused(&with(writes), &["Write"]), [""; 0], "{writes}");
        }
        for writes_none in [
            "vp8:1 done",
            "av1:3 a table",
            "av1:1 a table, a formula, a figure",
            "av1:2 a table",
            "av1:6 done",
        ] {
            assert_eq!(refused(&with(writes_none), &["Write"]).len(), 1, "{writes_none}");
        }
        // A unit that its reader does not find any more is none that was written. Whoever counts a text of the step in another way says so, and that line is held
        // to the counts by `coverage --check`.
        assert_eq!(refused(&BEFORE[1..], &["Read it in another way"]).len(), 1);
        assert_eq!(
            refused(&BEFORE[1..], &["Read it so\n\nRecounted: av1: units 5 -> 4 (1 gone): a table"]),
            [""; 0]
        );
        assert_eq!(
            refused(&BEFORE[1..], &["Read it so\n\nRecounted: vp8: units 5 -> 4 (1 gone): a table"]).len(),
            1
        );
        let (_, says) = judged(&listing(&BEFORE), &listing(&with("av1:3 left out")), &["Leave it out"], None);
        assert_eq!(
            says,
            [
                "media: av1: 0 units written; 1 left out; 0 wait for less; 0 paragraphs looked at; 0 texts have a reader now; 3 units are left"
            ]
        );
    }

    /// spec 006 FR14: a text that no crate read, and whose units one reads now, has moved, whatever these are called.
    #[test]
    fn a_new_reader_counts() {
        let before = listing(&[
            "av1:one.md a reader of texts in Markdown",
            "av1:two.md a reader of texts in Markdown",
        ]);
        let now = listing(&["av1:1 a formula", "av1:2 a table", "av1:3 a table"]);
        assert_eq!(judged(&before, &now, &["Read AV1", "And cut its tables"], None).0, [""; 0]);
        // One that has only become shorter is not read by anybody.
        let shorter = listing(&["av1:one.md a reader of texts in Markdown"]);
        assert_eq!(judged(&before, &shorter, &["Take a new version"], None).0.len(), 1);
        // Nor is one that is gone.
        assert_eq!(judged(&before, &listing(&["vp8:1 done"]), &["Take it out"], None).0.len(), 1);
    }

    /// spec 006 FR14: a lane whose text is written to its end measures it, and hands over what it likes; so does nobody who has another text open, and nothing is
    /// said of a text that is not here.
    #[test]
    fn a_written_text_is_measured() {
        let done = listing(&["av1:1 done", "av1:2 read once", "av1:3 left out", "vp8:1 done"]);
        let (found, says) = judged(&done, &done, &["Run every stream"], None);
        assert_eq!((found.len(), says[0].starts_with("media had written every unit")), (0, true));
        let next = listing(&["av1:1 done", "opus:1 a table"]);
        assert!(
            judged(&next, &next, &["Run every stream"], None).0[0]
                .contains("media writes vp8, opus, of which 1 are")
        );
        let gone = Listing { gone: BTreeSet::from(["av1".to_string()]), ..listing(&BEFORE) };
        let (found, says) = judged(&gone, &gone, &["Run"], None);
        assert_eq!(
            (found.len(), &says[..]),
            (0, &["without a judgment on media, which writes av1: av1 is not here".to_string()][..])
        );
    }

    /// spec 006 FR14: a commit that writes no unit says what it is, and each of these lines is held to the counts: a repair has the wrong answer in it; what unlocks
    /// units names what some of the step wait for, and only does so again when one of them was written since; a second reading has read some.
    #[test]
    fn other_ways_are_held_to_the_counts() {
        let of = |lines: &str| refused(&BEFORE, &[&format!("Do it\n\n{lines}\n")]);
        assert_eq!(of("Repair: av1/5.2 with 0 gave 3; AV1, 5.2 says 4"), [""; 0]);
        for wrong in [
            "it was slow",
            "a gave b",
            "a gave b; AV1 says c",
            "<what> gave <b>; <AV1>, 5 says <c>",
            "a gave ; AV1, 5 says c",
        ] {
            let found = of(&format!("Repair: {wrong}"));
            assert!(found.len() == 2 && found[0].contains("is not `Repair:"), "{wrong}: {found:?}");
        }
        assert_eq!(of("Unlocks: av1: a formula"), [""; 0]);
        assert!(
            of("Unlocks: av1: a figure")[0]
                .contains("nothing of the step that media writes waits for that there")
        );
        assert_eq!(of("Unlocks: vp8: a table").len(), 1);
        assert_eq!(of("Unlocks: a formula").len(), 2);
        // A line is for its own commit, wherever that stands.
        for (first, second) in [
            ("Begin a reader", "Read it\n\nUnlocks: av1: a formula"),
            ("Read it\n\nUnlocks: av1: a formula", "Run streams"),
        ] {
            assert_eq!(refused(&BEFORE, &[first, second]).len(), 1);
        }
        assert!(
            refused(&BEFORE, &["A\n\nUnlocks: av1: a formula", "B\n\nUnlocks: av1: a formula"])[0]
                .contains("one line is enough")
        );
        // The same again: only when a unit that waited for it then is written now.
        let again = |units: &[&str]| {
            let earlier =
                Unlocked { commit: "1234".into(), units: units.iter().map(ToString::to_string).collect() };
            judged(&listing(&BEFORE), &listing(&BEFORE), &["C\n\nUnlocks: av1: a formula"], Some(earlier)).0
        };
        assert!(
            again(&["1", "3"])[0]
                .contains("unlocks `a formula` of av1 again: 1234 did, and none of the 2 units")
        );
        assert_eq!(again(&["1", "2"]), [""; 0]);
        // Who writes units does not have to unlock anything.
        let writes = with("av1:1 a table");
        let earlier = Unlocked { commit: "1234".into(), units: ["1".to_string()].into() };
        assert_eq!(
            judged(&listing(&BEFORE), &listing(&writes), &["C\n\nUnlocks: av1: a formula"], Some(earlier)).0,
            [""; 0]
        );
        let (old, new) = (
            listing(&[&BEFORE[..], &["wgsl:1 read once", "wgsl:2 read once"]].concat()),
            listing(&[&BEFORE[..], &["wgsl:1 done", "wgsl:2 read once"]].concat()),
        );
        let reads = ["Read gpu's units\n\nSecond-reading: wgsl"];
        assert_eq!(judged(&old, &new, &reads, None).0, [""; 0]);
        // One that was found wrong has been read as well.
        let wrong = listing(&[&BEFORE[..], &["wgsl:1 a table", "wgsl:2 read once"]].concat());
        assert_eq!(judged(&old, &wrong, &reads, None).0, [""; 0]);
        assert!(judged(&old, &old, &reads, None).0[0].contains("all 2 that wait for that still do"));
    }

    /// spec 006 FR14: every commit names its lane, once, and one that the order has; a lane that writes texts does not change the order.
    #[test]
    fn every_commit_names_its_lane() {
        let lanes = Lanes::read(ORDER).unwrap();
        let commits = [
            commit("1", "A\n\nLane: media", &[]),
            commit("2", "B", &[]),
            commit("3", "C\n\nLane: gpu\nLane: media", &[]),
            commit("4", "D\n\nLane: nobody", &[]),
            commit("5", "E\n\nLane: gpu", &[lanes::FILE]),
            commit("6", "F\n\nLane: tooling", &[lanes::FILE]),
        ];
        let (handed, findings) = by_lanes(&commits, &lanes);
        assert_eq!(handed.keys().collect::<Vec<_>>(), ["gpu", "media", "tooling"]);
        let wrong: Vec<&str> = findings.iter().map(|own| own.path.as_str()).collect();
        assert_eq!(wrong, ["commit 2", "commit 3", "commit 4", "commit 5"]);
    }
}
