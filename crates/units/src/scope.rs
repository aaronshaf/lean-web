//! Which sections of texts do not count (spec 004 FR25): a text that is pinned for one of its annexes has a thousand sentences that nobody will ever write, and who looks at
//! how much is left has to know it. `spec-data/scope.txt` of a part of the project has a line for some sections of a text, or for all but some:
//!
//! ```text
//! sp800-185 without 5, 6, 7.3: spec 063 DEC-3: TupleHash and ParallelHash
//! rfc3174 only -: in fips180-4: it defines SHA-1
//! sm2 without Part 3, Part 5/B: refused by node 26.15.1: SM2's key exchange
//! wtls only A/124-310: nothing that a browser or Node does reaches it: its curves are Node's
//! rfc8449 without 1, 3, 7: it only introduces, compares or registers
//! ```
//!
//! In a web standard a section is called by the id of its heading, `css-borders without border-limit: …`: a definition there has a name of its own, and its reader says
//! which headings it is under. A section stands for all below it, `A/124-310` for some sentences of one, `Part 5/B` for what the text calls `Part 5, B`, and `-` for none. An erratum goes with the
//! sections that it is about. Why it is so is one of the reasons of `Why`, and what stands behind that is for people.
//!
//! `A/prose-3..9` are some paragraphs of a kind in a section of a web standard, whose units are called so.
//!
//! A sentence that binds can stand in such a section, `A client MUST …` in an introduction. How many of these a line leaves out is counted, and `coverage --left-out` shows
//! them: a second agent reads them, as it does a mark.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use anyhow::{Context as _, Result, bail, ensure};

use crate::tree::entries;

/// The name of the file in `spec-data/`.
pub const FILE: &str = "scope.txt";

/// Why some sections of a text do not count.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Why {
    /// A decision of a spec says so: `063`, `DEC-3`.
    Decision(String, String),
    /// These texts say the same, by the names of their inputs, and count themselves.
    Others(Vec<String>),
    /// This program refuses it, in this version: another one has to be asked again.
    Refused(String, String),
    /// It is one of `REASONS`.
    ByItself(&'static str),
}

/// What needs nothing more to be said.
pub const REASONS: [&str; 4] = [
    "nothing that a browser or Node does reaches it",
    "it only introduces, compares or registers",
    "only a server or an intermediary does it",
    "people do it",
];

/// Some sections: each with all below it, or some sentences of one.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Sections(Vec<(String, Option<(usize, usize)>)>);

impl Sections {
    fn read(text: &str) -> Result<Sections> {
        if text == "-" {
            return Ok(Sections(Vec::new()));
        }
        let one = |name: &str| -> Result<(String, Option<(usize, usize)>)> {
            let is_a_name = !name.is_empty() && name != "-" && !name.ends_with(',');
            ensure!(is_a_name, "a section without a name in `{text}`");
            let range = name.rsplit_once('/').and_then(|(section, range)| {
                // `A/prose-3..9`: the units of a kind, `A/prose-3` to `A/prose-9`.
                let (section, (first, last)) = match range.rsplit_once('-') {
                    Some((kind, range)) if range.contains("..") => {
                        (format!("{section}/{kind}-"), range.split_once("..")?)
                    }
                    _ => (section.to_string(), range.split_once('-')?),
                };
                Some((section, (first.parse::<usize>().ok()?, last.parse::<usize>().ok()?)))
            });
            // A comma in a name is one between two names here.
            let whole = |name: &str| name.replace('/', ", ");
            Ok(match range {
                Some((section, (first, last))) => {
                    ensure!(0 < first && first <= last, "`{name}` has no sentences");
                    let is_of_a_kind = section.ends_with('-');
                    (if is_of_a_kind { section } else { whole(&section) }, Some((first, last)))
                }
                None => (whole(name), None),
            })
        };
        Ok(Sections(text.split(", ").map(|name| one(name.trim())).collect::<Result<_>>()?))
    }

    /// Which of these a unit is in, by its name.
    fn of<'a>(&'a self, unit: &'a str) -> impl Iterator<Item = usize> + 'a {
        let is_in = move |(section, range): &(String, Option<(usize, usize)>)| match range {
            None => is_below(unit, section),
            Some((first, last)) => unit
                .strip_prefix(section.as_str())
                .and_then(|rest| match section.ends_with('-') {
                    true => rest.parse::<usize>().ok(),
                    false => rest.strip_prefix('/')?.parse::<usize>().ok(),
                })
                .is_some_and(|part| (*first..=*last).contains(&part)),
        };
        self.0.iter().enumerate().filter(move |(_, own)| is_in(own)).map(|(i, _)| i)
    }

    /// Whether one of these is a whole section with this name.
    fn has(&self, heading: &str) -> bool {
        self.0.iter().any(|(section, range)| range.is_none() && section == heading)
    }

    fn show(&self, i: usize) -> String {
        let (section, range) = &self.0[i];
        match range {
            Some((first, last)) if section.ends_with('-') => format!("{section}{first}..{last}"),
            Some((first, last)) => format!("{}/{first}-{last}", section.replace(", ", "/")),
            None => section.replace(", ", "/"),
        }
    }
}

/// Whether a unit is a section, a part of it or below it: `5.1.3/2` and `5.1` are in `5`, and `Part 3, 4.1` is in `Part 3`.
fn is_below(unit: &str, section: &str) -> bool {
    let rest = unit.strip_prefix(section);
    rest.is_some_and(|rest| {
        rest.is_empty() || rest.starts_with(['.', '/']) || rest.starts_with(" (") || rest.starts_with(", ")
    })
}

/// A line of the file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Line {
    pub text: String,
    /// Whether these sections are all that counts.
    is_only: bool,
    sections: Sections,
    pub why: Why,
    /// The reason as it is written.
    pub reason: String,
    /// The number of the line in its file.
    pub at: usize,
}

impl Line {
    fn read(line: &str, at: usize) -> Result<Line> {
        let form = "`<text> without <section>, …: <reason>` or `<text> only <section>, …: <reason>`";
        let (head, reason) = line.split_once(": ").with_context(|| format!("no reason: {form}"))?;
        let (text, rest) = head.split_once(' ').with_context(|| form.to_string())?;
        let (word, sections) = rest.trim().split_once(' ').with_context(|| form.to_string())?;
        ensure!(["only", "without"].contains(&word), "`{word}` is neither `only` nor `without`: {form}");
        let sections = Sections::read(sections.trim())?;
        ensure!(word == "only" || !sections.0.is_empty(), "`without -` leaves out nothing");
        let why = why(reason)?;
        Ok(Line { text: text.into(), is_only: word == "only", sections, why, reason: reason.into(), at })
    }

    /// Whether it leaves a unit out, by its name and by the sections that it is about where it has none itself, as an erratum.
    /// `under` are the headings that it is under, for a unit whose name says nothing of them.
    fn leaves_out(&self, unit: &str, under: &[String], about: &[String]) -> bool {
        let is_named = |name: &str| self.sections.of(name).next().is_some();
        if under.iter().any(|heading| self.sections.has(heading)) {
            return !self.is_only;
        }
        match is_a_correction(unit) && !is_named(unit) {
            // Nobody knows what one is about that names no section.
            true => !about.is_empty() && about.iter().all(|name| is_named(name) != self.is_only),
            false => is_named(unit) != self.is_only,
        }
    }
}

/// Whether a unit is an erratum of a text or a correction to it, and so in no section.
pub fn is_a_correction(unit: &str) -> bool {
    unit.starts_with("erratum ") || unit.starts_with("correction ")
}

/// Whether these words are a reason of a line.
pub fn is_a_reason(reason: &str) -> bool {
    why(reason).is_ok()
}

/// The same without a decision, which can leave a section out by its spec alone.
pub fn is_a_reason_of_a_line(reason: &str) -> bool {
    matches!(why(reason), Ok(Why::Others(_) | Why::Refused(..) | Why::ByItself(_)))
}

/// What a reason says.
fn why(reason: &str) -> Result<Why> {
    let (first, rest) = reason.split_once(": ").unwrap_or((reason, ""));
    if let Some(own) = REASONS.iter().find(|own| **own == first) {
        return Ok(Why::ByItself(own));
    }
    ensure!(!rest.is_empty(), "`{reason}` does not say what it is");
    let own = match first.split(' ').collect::<Vec<_>>()[..] {
        ["spec", number, decision] if decision.starts_with("DEC-") => {
            Some(Why::Decision(number.into(), decision.into()))
        }
        ["refused", "by", program, version] => Some(Why::Refused(program.into(), version.into())),
        ["in", ..] => {
            let texts: Vec<String> = first["in ".len()..].split(", ").map(str::to_string).collect();
            texts.iter().all(|text| !text.is_empty() && !text.contains(' ')).then_some(Why::Others(texts))
        }
        _ => None,
    };
    own.with_context(|| {
        format!(
            "`{first}` is no reason: it is a decision, `spec 063 DEC-3: …`, other texts, `in rfc5280: …`, a program, `refused by node 26.15.1: …`, or one of: {}",
            REASONS.join("; ")
        )
    })
}

/// What all files of the project leave out, by the texts.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Scope(BTreeMap<String, Vec<Line>>);

impl Scope {
    /// Add the lines of a file; and say what is wrong with some, each with its number.
    pub fn add(&mut self, file: &str) -> Vec<(usize, String)> {
        let mut wrong = Vec::new();
        for (i, line) in file.lines().enumerate() {
            if line.trim().is_empty() || line.starts_with('#') {
                continue;
            }
            match Line::read(line, i + 1) {
                Ok(line) => self.0.entry(line.text.clone()).or_default().push(line),
                Err(why) => wrong.push((i + 1, format!("{why:#}"))),
            }
        }
        wrong
    }

    /// The lines of a text.
    pub fn of_text(&self, text: &str) -> &[Line] {
        asked::note(&format!("scope {text}"));
        self.0.get(text).map_or(&[], Vec::as_slice)
    }

    pub fn lines(&self) -> impl Iterator<Item = &Line> {
        self.0.values().flatten()
    }

    /// The first line that leaves a unit of a text out, `under` and `about` as `Line::leaves_out` has them.
    pub fn of(&self, text: &str, unit: &str, under: &[String], about: &[String]) -> Option<&Line> {
        self.of_text(text).iter().find(|line| line.leaves_out(unit, under, about))
    }

    /// Whether nothing of a text counts, `only -`.
    pub fn is_whole(&self, text: &str) -> bool {
        let is_all = |line: &Line| line.is_only && line.sections.0.is_empty();
        self.of_text(text).iter().any(is_all)
    }

    /// The sections that lines name and that a text does not have, each with the number of its line. `units` are the names of all units of the text and of the
    /// headings that these are under.
    pub fn gone<'a>(&self, text: &str, units: impl Iterator<Item = &'a str>) -> Vec<(usize, String)> {
        let lines = self.of_text(text);
        let mut left: Vec<BTreeSet<usize>> =
            lines.iter().map(|line| (0..line.sections.0.len()).collect()).collect();
        for unit in units {
            for (line, left) in lines.iter().zip(&mut left) {
                left.retain(|i| !line.sections.of(unit).any(|named| named == *i));
            }
        }
        let show = |(line, left): (&Line, BTreeSet<usize>)| {
            left.into_iter().map(|i| (line.at, line.sections.show(i))).collect::<Vec<_>>()
        };
        lines.iter().zip(left).flat_map(show).collect()
    }
}

/// The lines of every part of the project below a directory.
pub fn of_a_tree(root: &Path) -> Result<Scope> {
    let mut all = Scope::default();
    let mut projects = vec![root.to_path_buf()];
    if asked::known::is_dir(root.join("subprojects")) {
        projects.extend(entries(&root.join("subprojects"))?);
    }
    for path in
        projects.iter().map(|own| own.join("spec-data").join(FILE)).filter(|path| asked::known::is_file(path))
    {
        let text = crate::tree::text(&path)?;
        if let Some((line, why)) = all.add(&text).first() {
            bail!("{}:{line}: {why}", path.display());
        }
    }
    Ok(all)
}

#[cfg(test)]
mod tests {
    use super::*;

    const FILE: &str = "\
# The boxes.

box without 5, 7.3, B/2-3, Part 3, Part 5/B: spec 063 DEC-3: round ones
lid only 2, A: in box, key: they say what a lid is
key only -: refused by node 26.15.1: it knows no keys
tray only 9.1: nothing that a browser or Node does reaches it
tray without 9.1.4: it only introduces, compares or registers
";

    fn scope() -> Scope {
        let mut scope = Scope::default();
        assert_eq!(scope.add(FILE), []);
        scope
    }

    /// spec 004 FR25: a line leaves out some sections of a text, or all but some, each with everything below it, and an erratum goes with what it is about.
    #[test]
    fn sections_can_be_left_out() {
        let scope = scope();
        let is_out = |text: &str, unit: &str| scope.of(text, unit, &[], &[]).is_some();
        for unit in
            ["5", "5/1", "5.1/2", "5.1.7", "7.3/4", "B/2", "B/3", "Part 3, 1/2", "Part 5, B.1/2", "5 (2)/1"]
        {
            assert!(is_out("box", unit), "{unit}");
        }
        for unit in ["50", "50/1", "7", "7/3", "7.30/1", "B/1", "B/4", "B.2/2", "Part 30, 1/1", "Part 5, 1/5"]
        {
            assert!(!is_out("box", unit), "{unit}");
        }
        for (unit, is) in [("1/1", true), ("2/1", false), ("2.4/1", false), ("A.1", false), ("20", true)] {
            assert_eq!(is_out("lid", unit), is, "{unit}");
        }
        assert!(is_out("key", "1/1") && !is_out("door", "1/1"));
        assert!(scope.is_whole("key") && !scope.is_whole("lid"));
        let about = |text: &str, about: &[&str]| {
            let about: Vec<String> = about.iter().map(ToString::to_string).collect();
            scope.of(text, "erratum 7", &[], &about).is_some()
        };
        assert_eq!(
            [about("box", &["5.1"]), about("box", &["5.1", "4"]), about("box", &[]), about("lid", &["2.4"])],
            [true, false, false, false]
        );
        assert!(about("lid", &["3"]) && about("key", &["3"]));
        // A text can have several lines, and the first one that leaves a unit out says why.
        let why = |unit: &str| scope.of("tray", unit, &[], &[]).map(|line| line.at);
        assert_eq!([why("9.1/1"), why("9.1.4/2"), why("8")], [None, Some(7), Some(6)]);
        assert_eq!(scope.of("lid", "1", &[], &[]).unwrap().reason, "in box, key: they say what a lid is");
    }

    /// spec 004 FR25: a definition of a web standard is called by its own id, and is left out with the heading that it is under.
    #[test]
    fn headings_can_be_left_out() {
        let mut scope = Scope::default();
        let lines = "hats without brims, feathers/2-3: people do it\nshoes only laces: people do it\n";
        assert_eq!(scope.add(lines), []);
        let is_out = |text: &str, unit: &str, under: &[&str]| {
            let under: Vec<String> = under.iter().map(ToString::to_string).collect();
            scope.of(text, unit, &under, &[]).is_some()
        };
        assert!(is_out("hats", "valdef-brim-wide", &["parts", "brims", "wide-brims"]));
        assert!(
            !is_out("hats", "valdef-brim-wide", &["parts", "crowns"]) && !is_out("hats", "brimstone", &[])
        );
        // Some sentences of a section are not the whole of it.
        assert!(!is_out("hats", "valdef-feather-red", &["feathers"]));
        assert!(
            is_out("shoes", "valdef-heel-high", &["heels"])
                && !is_out("shoes", "valdef-lace-long", &["laces"])
        );
        assert_eq!(scope.gone("hats", ["brims", "feathers/2"].into_iter()), []);
        // Of a text of which only some sections count, what stands under such a heading counts, whichever headings are around that one and in it.
        assert!(!is_out("shoes", "valdef-lace-long", &["parts", "laces", "long-laces"]));
        assert!(is_out("shoes", "valdef-sole", &["parts"]) && is_out("shoes", "valdef-sole", &[]));
    }

    /// spec 004 FR25: some paragraphs of a kind can be left out, or be all that counts, by their numbers.
    #[test]
    fn paragraphs_can_be_left_out() {
        let mut scope = Scope::default();
        let lines = "coats without cuffs/prose-3..5: people do it\nsocks only toes/prose-2..2, heels/requirement-1..9: people do it\n";
        assert_eq!(scope.add(lines), []);
        let is_out = |text: &str, unit: &str| scope.of(text, unit, &["cuffs".to_string()], &[]).is_some();
        assert_eq!(
            ["cuffs/prose-2", "cuffs/prose-3", "cuffs/prose-5", "cuffs/prose-6", "cuffs/requirement-3"]
                .map(|unit| is_out("coats", unit)),
            [false, true, true, false, false]
        );
        assert_eq!(
            ["toes/prose-2", "toes/prose-3", "heels/requirement-8"].map(|unit| is_out("socks", unit)),
            [false, true, false]
        );
        assert_eq!(
            scope.gone("socks", ["toes/prose-2"].into_iter()),
            [(2, "heels/requirement-1..9".to_string())]
        );
        assert_eq!(Scope::default().add("coats without cuffs/prose-5..3: people do it").len(), 1);
    }

    /// spec 004 FR25: what a line names has to be there, and why nothing of it counts is one of the reasons that there are.
    #[test]
    fn a_line_says_which_sections_and_why() {
        let scope = scope();
        let units = ["5.1/1", "7.3/2", "B/1", "B/3", "Part 5, 1/1"];
        let gone = [(3, "Part 3".to_string()), (3, "Part 5/B".to_string())];
        assert_eq!(scope.gone("box", units.into_iter()), gone);
        assert_eq!(scope.gone("key", ["1"].into_iter()), []);
        let whys: Vec<&Why> = scope.lines().map(|line| &line.why).collect();
        let texts = ["box", "key"].map(str::to_string).to_vec();
        let refused = Why::Refused("node".into(), "26.15.1".into());
        let expected = [
            &Why::Decision("063".into(), "DEC-3".into()),
            &refused,
            &Why::Others(texts),
            &Why::ByItself(REASONS[0]),
            &Why::ByItself(REASONS[1]),
        ];
        assert_eq!(whys, expected);
        for wrong in [
            "box without 5",
            "box but 5: in lid: x",
            "box without -: in lid: x",
            "box without 5, : in lid: x",
            "box without B/3-2: in lid: x",
            "box without 5: it is long",
            "box without 5: in lid",
            "box without 5: in the lid: x",
            "box without 5: spec 063: x",
            "box without 5: refused by node: x",
        ] {
            assert_eq!(Scope::default().add(wrong).len(), 1, "{wrong}");
        }
    }
}
