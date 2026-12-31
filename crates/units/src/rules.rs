//! Rules by their numbers, for a text whose words may not be in the repository (spec 003 FR14, spec 004 FR25). A sentence that says what must,
//! should or may be is a rule of its unit, and a comment names it by its place among these, `X.690, 8.1.3.5, rule 3`, where it would be quoted
//! from another text.
//!
//! What such a place means has to stay what it was when somebody wrote the comment, and so has all else that a cited unit says. So
//! `spec-data/<text>/<version>/rules.txt` has for each unit and for each rule of it how many words it has and a number of them, and none of the
//! words. The reader of the text makes it, and says so when the text has something else than the file (`program`).

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result, bail, ensure};

use crate::marks::number_of;
use crate::sentences::{Binding, Passage};
use crate::tree::{Role, Told, Tree, entries};

/// The name of the file in `spec-data/<text>/<version>/`.
pub const FILE: &str = "rules.txt";

/// What is known of some words without them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Known {
    words: usize,
    number: u64,
}

impl Known {
    fn of(text: &str) -> Known {
        Known { words: text.split_whitespace().count(), number: number_of(text) }
    }
}

/// What is known of a unit.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Of {
    unit: String,
    all: Known,
    rules: Vec<Known>,
}

/// What is known of a text, by its units in their order.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Rules {
    units: Vec<Of>,
}

/// What is another one in the text than in the file, with the unit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Other {
    pub unit: String,
    /// The number of a rule; none where something else of the unit is another one.
    pub rule: Option<usize>,
    pub what: &'static str,
}

/// What stands in the place of the number of a rule for all that a unit says.
const ALL: &str = "all";

impl Rules {
    fn parse(file: &str) -> Result<Rules> {
        let mut rules = Rules::default();
        for line in file.lines().filter(|line| !line.starts_with('#') && !line.is_empty()) {
            let cells: Vec<&str> = line.split('\t').collect();
            let [unit, place, words, number] = cells[..] else { bail!("`{line}` has not four cells") };
            let known = Known { words: words.parse()?, number: u64::from_str_radix(number, 16)? };
            if place == ALL {
                ensure!(rules.units.iter().all(|own| own.unit != unit), "`{unit}` is there twice");
                rules.units.push(Of { unit: unit.to_string(), all: known, rules: vec![] });
                continue;
            }
            let own = rules.units.last_mut().filter(|own| own.unit == unit);
            let own = own.with_context(|| format!("`{line}` is not below `{unit}`"))?;
            let next = own.rules.len() + 1;
            ensure!(place.parse() == Ok(next), "`{line}`: rule {next} should be here");
            own.rules.push(known);
        }
        Ok(rules)
    }

    /// What is known of these units.
    pub fn of<'a>(units: impl IntoIterator<Item = (&'a str, &'a Passage)>) -> Rules {
        let of = |(unit, passage): (&str, &Passage)| Of {
            unit: unit.to_string(),
            all: Known::of(passage.text()),
            rules: passage.rules().iter().map(|rule| Known::of(&rule.text())).collect(),
        };
        Rules { units: units.into_iter().map(of).collect() }
    }

    /// The file, for a text by its name and version.
    pub fn write(&self, text: &str, version: &str) -> String {
        let mut out = format!(
            "# What {text}, version {version}, says, by its units: for all of a unit, and for each of its sentences that say what must, should or may be\n\
             # by its place among these, how many words it has and a number of them (spec 003 FR14, spec 004 FR25).\n\
             # `cargo xtask coverage --rules {text}` writes this file.\n",
        );
        for Of { unit, all, rules } in &self.units {
            let places =
                [ALL.to_string()].into_iter().chain((1..=rules.len()).map(|place| place.to_string()));
            for (place, Known { words, number }) in places.zip([all].into_iter().chain(rules)) {
                let _ = writeln!(out, "{unit}\t{place}\t{words}\t{number:016x}");
            }
        }
        out
    }

    /// What is another one in the text than here.
    pub fn against(&self, text: &Rules) -> Vec<Other> {
        fn of<'a>(rules: &'a Rules, unit: &str) -> Option<&'a Of> {
            rules.units.iter().find(|own| own.unit == unit)
        }
        let gone = self.units.iter().filter(|own| of(text, &own.unit).is_none());
        let mut found: Vec<Other> =
            gone.map(|own| Other { unit: own.unit.clone(), rule: None, what: "is gone" }).collect();
        for there in &text.units {
            let mut add = |rule, what| found.push(Other { unit: there.unit.clone(), rule, what });
            let Some(own) = of(self, &there.unit) else {
                add(None, "is new");
                continue;
            };
            let mut is_same = true;
            for i in 0..own.rules.len().max(there.rules.len()) {
                let what = match (own.rules.get(i), there.rules.get(i)) {
                    (Some(own), Some(there)) if own == there => continue,
                    (Some(_), Some(_)) => "is another sentence",
                    (None, _) => "is new",
                    (_, None) => "is gone",
                };
                is_same = false;
                add(Some(i + 1), what);
            }
            if is_same && own.all != there.all {
                add(None, "says something else besides its rules");
            }
        }
        found
    }
}

/// The directories `spec-data/<text>/<version>` of a part of the project, each with both names.
pub fn versions_of(project: &Path) -> Result<Vec<(String, String, PathBuf)>> {
    let mut found = Vec::new();
    let data = project.join("spec-data");
    let below = |directory: &Path| if directory.is_dir() { entries(directory) } else { Ok(vec![]) };
    let name = |path: &Path| path.file_name().unwrap_or_default().to_string_lossy().into_owned();
    for text in below(&data)? {
        found.extend(below(&text)?.into_iter().map(|version| (name(&text), name(&version), version)));
    }
    Ok(found)
}

/// The files of rules of a part of the project, each with its text and version.
pub fn of_a_project(project: &Path) -> Result<Vec<(String, String, Rules)>> {
    let mut found = Vec::new();
    for (text, version, directory) in versions_of(project)? {
        let path = directory.join(FILE);
        if path.is_file() {
            let own =
                std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
            let rules = Rules::parse(&own).with_context(|| format!("in {}", path.display()))?;
            found.push((text, version, rules));
        }
    }
    Ok(found)
}

/// How far the sentences of a section are accounted for that bind.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Bound {
    /// What those wait for that nobody quotes or names.
    pub waits: BTreeSet<&'static str>,
    /// Where something cites the section, or where its rules are named when they are all that it says: then its other constructs are done.
    pub by: BTreeSet<String>,
}

/// How far the repository accounts for the sentences of a section, which is of a text by the name of its input and by the one that comments
/// cite. `is_data` is for examples and test vectors, which a test accounts for. `has_constructs`: there is more in it than sentences.
pub fn bound(
    passage: &Passage,
    tree: &Tree,
    of: (&str, &str),
    section: &str,
    is_data: bool,
    has_constructs: bool,
) -> Bound {
    let (text, cited) = of;
    let by = |told: Option<&Told>| -> BTreeSet<String> {
        let own = told.iter().flat_map(|told| &told.by);
        let own = own.filter(|(role, _)| is_data || **role == Role::Library);
        own.flat_map(|(_, places)| places).cloned().collect()
    };
    if tree.files_of_rules(text).is_none() {
        let open = passage.not_quoted(tree.quotations(cited));
        let waits = open.into_iter().map(|(binding, _)| binding.waits()).collect();
        return Bound { waits, by: by(tree.told(cited, section)) };
    }
    let rules = passage.rules();
    let open = rules.iter().enumerate().filter(|(i, _)| !is_named(tree, cited, section, i + 1));
    let waits: BTreeSet<&str> =
        open.flat_map(|(_, rule)| rule.bindings.iter().copied().map(Binding::waits)).collect();
    // Who names a rule says nothing of what else is there.
    let is_all = waits.is_empty() && !rules.is_empty() && !passage.says_more() && !has_constructs;
    let named = (1..=rules.len()).filter(|_| is_all).flat_map(|rule| named_at(tree, cited, section, rule));
    let mut by = by(tree.told_of_all(cited, section));
    by.extend(named.map(str::to_string));
    Bound { waits, by }
}

/// Where a library or the page of open points names a rule.
pub(crate) fn named_at<'a>(tree: &'a Tree, of: &str, section: &str, rule: usize) -> BTreeSet<&'a str> {
    let told = tree.told_of_rule(of, section, rule).and_then(|told| told.by.get(&Role::Library));
    told.into_iter().flatten().map(String::as_str).collect()
}

/// Whether a library or the page of open points names a rule.
fn is_named(tree: &Tree, of: &str, section: &str, rule: usize) -> bool {
    !named_at(tree, of, section, rule).is_empty()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sentences::{Form, Rule};

    fn passage(paragraphs: &[&str]) -> Passage {
        let mut passage = Passage::default();
        paragraphs.iter().for_each(|paragraph| passage.push(paragraph, Form::Prose));
        passage
    }

    /// spec 004 FR25: a rule is a sentence that binds, with the items that it announces; and an item stands with what announces it.
    #[test]
    fn rules_stand_with_their_lists() {
        let texts = |paragraphs: &[&str]| {
            let own = passage(paragraphs);
            (own.rules().iter().map(Rule::text).collect::<Vec<_>>(), own.says_more())
        };
        // A list whose items are no rules, one whose items are, and a note.
        let own =
            ["4.1 A box is red. Its lid shall be:", "a) blue; or", "b) green.", "NOTE – Others are rare."];
        assert_eq!(texts(&own), (vec!["Its lid shall be:\na) blue; or\nb) green.".to_string()], true));
        let own = [
            "If the box is open, then:",
            "a) its key shall be new;",
            "b) it is red: so.",
            "c) it should be short.",
        ];
        let expected = [
            "If the box is open, then:\na) its key shall be new;",
            "If the box is open, then:\nc) it should be short.",
        ];
        assert_eq!(texts(&own), (expected.map(str::to_string).to_vec(), true));
        // A list in a list, and the outer one that goes on behind it.
        let own = [
            "The key shall be:",
            "a) new, with a ring, which is:",
            "i) round;",
            "ii) thin;",
            "b) short, and it shall not be red;",
            "c) light.",
            "It is so.",
        ];
        let expected = [
            "The key shall be:\na) new, with a ring, which is:\ni) round;\nii) thin;\nc) light.",
            "The key shall be:\nb) short, and it shall not be red;",
        ];
        assert_eq!(texts(&own), (expected.map(str::to_string).to_vec(), true));
        // One that only announces rules is none itself, and an item stands with all that announces it.
        let own = [
            "The key shall be so:",
            "1) it shall be new;",
            "2) with a ring, which is:",
            "– round, as it should be.",
        ];
        let expected = [
            "The key shall be so:\n2) with a ring, which is:",
            "The key shall be so:\n1) it shall be new;",
            "The key shall be so:\n2) with a ring, which is:\n– round, as it should be.",
        ];
        assert_eq!(texts(&own), (expected.map(str::to_string).to_vec(), false));
        // A note is something else that the section says; and `Rec.` ends no sentence.
        let own = "See Rec. X, where it should be so.";
        assert_eq!(texts(&[own]), (vec![own.to_string()], false));
        assert_eq!(texts(&[own, "NOTE – It is rare."]), (vec![own.to_string()], true));
        // `i)` behind `h)` is a letter.
        let own = ["It is one of these:", "h) red;", "i) blue, and it shall be new."];
        assert_eq!(texts(&own).0, ["It is one of these:\ni) blue, and it shall be new."]);
    }

    /// spec 004 FR25: which list a paragraph is in is said by where the page has it, and not only by its mark.
    #[test]
    fn lists_stand_where_the_page_has_them() {
        let texts = |paragraphs: &[(f64, &str)]| {
            let mut own = Passage::default();
            for (left, paragraph) in paragraphs {
                let form = if paragraph.contains("::=") { Form::Notation } else { Form::Prose };
                own.push_at(paragraph, form, *left);
            }
            (own.rules().iter().map(Rule::text).collect::<Vec<_>>(), own.says_more())
        };
        let (names, formats) = ("The keys are of many kinds:", "A key may have two sizes:");
        // A list in an item that goes on, and the outer one behind it.
        let own = [
            (57.0, names),
            (96.0, "– a blue key shall be new;"),
            (116.0, formats),
            (116.0, "a) It is short."),
            (116.0, "b) It is long, and shall have a dot."),
            (130.0, "NOTE 1 – It is rare."),
            (96.0, "– a green key shall be old;"),
            (57.0, "All of it shall be so."),
        ];
        let expected = [
            format!("{names}\n– a blue key shall be new;"),
            format!("{names}\n{formats}\nb) It is long, and shall have a dot."),
            format!("{names}\n– a green key shall be old;"),
            "All of it shall be so.".to_string(),
        ];
        assert_eq!(texts(&own), (expected.to_vec(), true));
        // A paragraph between two items belongs to the first one, and one at the margin ends the list: what follows it is a list that
        // nobody announces.
        let own = [
            (57.0, "The key shall be:"),
            (96.0, "a) new."),
            (116.0, "It is new once."),
            (96.0, "b) red."),
            (57.0, "So it is."),
            (96.0, "c) blue, and it shall be long."),
        ];
        let expected =
            ["The key shall be:\na) new.\nIt is new once.\nb) red.", "c) blue, and it shall be long."];
        assert_eq!(texts(&own), (expected.map(str::to_string).to_vec(), true));
        // `10)` begins a little further left than `9)`; and what says a rule in an item is not said for the ones behind it.
        let own = [
            (57.0, "The key shall be:"),
            (96.0, "9) new, and it shall be short;"),
            (92.0, "10) red."),
            (96.0, "11) of steel. It shall not be sold."),
            (116.0, "It has no price."),
        ];
        let expected = [
            "The key shall be:\n10) red.\n11) of steel.",
            "The key shall be:\n9) new, and it shall be short;",
            "The key shall be:\nIt shall not be sold.",
        ];
        assert_eq!(texts(&own), (expected.map(str::to_string).to_vec(), true));
        // A sentence can announce a list in its middle, and a definition between the two changes nothing.
        let own = [
            (57.0, "The sign shall be written by either"),
            (57.0, "Sign ::= INTEGER"),
            (96.0, "a) its number; or"),
            (96.0, "b) its name."),
        ];
        let expected = ["The sign shall be written by either\na) its number; or\nb) its name."];
        assert_eq!(texts(&own), (expected.map(str::to_string).to_vec(), true));
    }

    /// spec 003 FR14, spec 004 FR25: the file has no word of the text, is read as it is written, and says what the text has not any more.
    #[test]
    fn rules_are_held_to_the_text() {
        let own = passage(&["The lid shall be blue. The key must be new. It is so."]);
        let rules = Rules::of([("4.1", &own), ("10", &passage(&["A box is red."]))]);
        let file = rules.write("box", "2");
        assert_eq!(Rules::parse(&file).unwrap(), rules);
        let lines: Vec<&str> = file.lines().filter(|line| !line.starts_with('#')).collect();
        let places: Vec<&str> =
            lines.iter().filter_map(|line| line.rsplit_once('\t')).map(|(own, _)| own).collect();
        assert_eq!(places, ["4.1\tall\t13", "4.1\t1\t5", "4.1\t2\t5", "10\tall\t4"]);
        assert!(["lid", "blue", "red"].iter().all(|word| !file.contains(word)));
        let against = |units: &[(&str, &[&str])]| {
            let units: Vec<(&str, Passage)> =
                units.iter().map(|(unit, says)| (*unit, passage(says))).collect();
            let other = Rules::of(units.iter().map(|(unit, passage)| (*unit, passage)));
            let shown = rules.against(&other).into_iter().map(|Other { unit, rule, what }| {
                format!("{unit}{} {what}", rule.map_or(String::new(), |rule| format!(", rule {rule}")))
            });
            shown.collect::<Vec<_>>()
        };
        let says = "The lid shall be blue. The key must be new.";
        let (red, blue) = ("A box is red.", "A box is blue.");
        assert_eq!(
            against(&[("4.1", &[says, "It is so."]), ("10", &[red])]),
            ["4.1 says something else besides its rules"]
        );
        assert_eq!(
            against(&[("4.1", &["The lid shall be red."]), ("10", &[red])]),
            ["4.1, rule 1 is another sentence", "4.1, rule 2 is gone"]
        );
        assert_eq!(
            against(&[("5", &[says]), ("10", &[blue])]),
            ["4.1 is gone", "5 is new", "10 says something else besides its rules"]
        );
        for wrong in [
            "4.1\tall\t5\t00\n4.1\t2\t5\t00",
            "4.1\t1\t5\t00",
            "4.1\tall\t5",
            "4.1\tall\tfive\t00",
            "4\tall\t5\t0\n4\tall\t5\t0",
        ] {
            assert!(Rules::parse(wrong).is_err(), "{wrong}");
        }
    }

    /// spec 004 FR25: a rule is done when a library names it by its place, or the page of open points does, and a test does not do it.
    #[test]
    fn rules_are_done_by_their_numbers() {
        let own = passage(&["The lid shall be blue. The key should be new."]);
        let mut tree = Tree::default();
        let comment = "/-- The lid is a blue one, as for all of them (X.690, 4.1, rule 1). -/\ndef a := 1\n";
        tree.add("subprojects/crypto/lean/Crypto/A.lean", comment);
        let test = "/-- X.690, 4.1, rule 2: the key of this example is new. -/\ndef b := 1\n";
        tree.add("subprojects/crypto/lean/Crypto/Test/A.lean", test);
        let of = |passage: &Passage, tree: &Tree, is_data: bool, has_constructs: bool| {
            let Bound { waits, by } = bound(passage, tree, ("x690", "x690"), "4.1", is_data, has_constructs);
            (waits.into_iter().collect::<Vec<_>>(), !by.is_empty())
        };
        let (must, should) = ("a sentence that says what must be", "a sentence that says what should be");
        // Without a file of rules they are to be quoted, and naming one of them cites the section.
        assert_eq!(of(&own, &tree, false, false), (vec![must, should], true));
        tree.add_rules("x690", "1", Rules::default());
        assert_eq!(of(&own, &tree, false, false), (vec![should], false));
        // A section that the page of open points only mentions is not cited, and a rule that it names is accounted for.
        tree.read_open_points("- Which color: X.690, 4.1 has none.");
        assert_eq!(of(&own, &tree, false, false), (vec![should], false));
        tree.read_open_points("- Which key: X.690, 4.1, rule 2 leaves it to who sells the box.");
        assert_eq!(of(&own, &tree, false, false), (vec![], true));
        // What else the section says or has is not done with its rules, but by who cites it.
        let more = passage(&["The lid shall be blue. The key should be new. A box is red."]);
        assert_eq!(of(&more, &tree, false, false), (vec![], false));
        assert_eq!(of(&own, &tree, false, true), (vec![], false));
        tree.add(
            "subprojects/crypto/lean/Crypto/Test/B.lean",
            "/-- A red box (X.690, 4.1). -/\ndef c := 1\n",
        );
        assert_eq!([of(&more, &tree, false, false).1, of(&more, &tree, true, false).1], [false, true]);
        tree.add("subprojects/crypto/lean/Crypto/B.lean", "/-- A red box (X.690, 4.1). -/\ndef d := 1\n");
        assert!(of(&more, &tree, false, true).1);
    }
}
