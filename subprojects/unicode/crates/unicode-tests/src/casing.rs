//! `unicode/casing`: the case of characters and of texts, held to `UnicodeData.txt`, `SpecialCasing.txt` and `CaseFolding.txt` (spec 061
//! FR8, FR17). Unicode publishes no file of texts and their cases, so these come from the conditions of `SpecialCasing.txt`: a character of
//! each kind that a context looks at stands before and after a character with a condition, and which mapping holds is worked out here by the
//! table of contexts of the standard (chapter 3, table 3-17), apart from how the library does it.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Case, Inputs, Suite, Verdict, excerpt};
use serde_json::{Value, json};

use crate::files::{Files, Points, number, points, range};
use crate::xml::hex;

pub struct Casing;

/// The languages that a text can be in here: none, those of the file, and one that it does not have.
const LANGUAGES: [Option<&str>; 5] = [None, Some("lt"), Some("tr"), Some("az"), Some("de")];

/// A line of `SpecialCasing.txt`.
struct Special {
    point: u32,
    lower: Points,
    title: Points,
    upper: Points,
    language: Option<String>,
    context: Option<String>,
}

/// What the files of a version say about case.
struct Data {
    /// The simple mappings: upper, lower and title.
    simple: [BTreeMap<u32, u32>; 3],
    special: Vec<Special>,
    /// The foldings by their status: `C`, `F`, `S` and `T`.
    foldings: BTreeMap<(String, u32), Points>,
    cased: BTreeSet<u32>,
    ignorable: BTreeSet<u32>,
    soft_dotted: BTreeSet<u32>,
    classes: BTreeMap<u32, u32>,
}

/// The code points with a property in a file whose lines are `0041..005A ; Cased`.
fn having(files: &Files, name: &str, property: &str) -> Result<BTreeSet<u32>> {
    let mut found = BTreeSet::new();
    for fields in files.lines(name)?.iter().filter(|fields| fields.get(1).is_some_and(|own| own == property))
    {
        let (first, last) = range(&fields[0])?;
        found.extend(first..=last);
    }
    ensure!(!found.is_empty(), "{name} has nothing that is {property}");
    Ok(found)
}

impl Data {
    fn read(files: &Files) -> Result<Data> {
        let mut data = Data {
            simple: Default::default(),
            special: Vec::new(),
            foldings: BTreeMap::new(),
            cased: having(files, "DerivedCoreProperties.txt", "Cased")?,
            ignorable: having(files, "DerivedCoreProperties.txt", "Case_Ignorable")?,
            soft_dotted: having(files, "PropList.txt", "Soft_Dotted")?,
            classes: BTreeMap::new(),
        };
        for fields in files.lines("UnicodeData.txt")? {
            ensure!(fields.len() == 15, "a line of UnicodeData.txt has {} fields", fields.len());
            let c = number(&fields[0])?;
            let class = fields[3].parse().with_context(|| format!("`{}` is no class", fields[3]))?;
            data.classes.insert(c, class);
            // A title case that is not there is the upper case.
            let title = if fields[14].is_empty() { &fields[12] } else { &fields[14] };
            for (simple, field) in data.simple.iter_mut().zip([&fields[12], &fields[13], title]) {
                if !field.is_empty() {
                    simple.insert(c, number(field)?);
                }
            }
        }
        for fields in files.lines("SpecialCasing.txt")? {
            // Behind the last semicolon is nothing.
            let conditions = if fields.len() == 6 { fields[4].as_str() } else { "" };
            ensure!((5..=6).contains(&fields.len()), "{fields:?} is no line of SpecialCasing.txt");
            let (mut language, mut context) = (None, None);
            for condition in conditions.split_whitespace() {
                let place = if condition.len() == 2 { &mut language } else { &mut context };
                ensure!(place.replace(condition.to_string()).is_none(), "`{conditions}` has two of a kind");
            }
            data.special.push(Special {
                point: number(&fields[0])?,
                lower: points(&fields[1])?,
                title: points(&fields[2])?,
                upper: points(&fields[3])?,
                language,
                context,
            });
        }
        for fields in files.lines("CaseFolding.txt")? {
            let key = (fields[1].clone(), number(&fields[0])?);
            ensure!(
                data.foldings.insert(key, points(&fields[2])?).is_none(),
                "{} is folded twice",
                fields[0]
            );
        }
        Ok(data)
    }

    fn class(&self, c: u32) -> u32 {
        self.classes.get(&c).copied().unwrap_or_default()
    }

    /// Whether the character at a place of a text is in a context, by the expressions of table 3-17.
    fn is_in(&self, context: &str, text: &[u32], at: usize) -> Result<bool> {
        if let Some(opposite) = context.strip_prefix("Not_") {
            return Ok(!self.is_in(opposite, text, at)?);
        }
        let (before, after) = (&text[..at], &text[at + 1..]);
        // The first character that an expression does not pass over, from the place on, backwards or forwards.
        let backwards = |passes: &dyn Fn(u32) -> bool| before.iter().rev().copied().find(|&c| !passes(c));
        let forwards = |passes: &dyn Fn(u32) -> bool| after.iter().copied().find(|&c| !passes(c));
        let ignorable = |c: u32| self.ignorable.contains(&c);
        let between = |c: u32| ![0, 230].contains(&self.class(c));
        Ok(match context {
            "Final_Sigma" => {
                let cased = |c: Option<u32>| c.is_some_and(|c| self.cased.contains(&c));
                cased(backwards(&ignorable)) && !cased(forwards(&ignorable))
            }
            "After_Soft_Dotted" => backwards(&between).is_some_and(|c| self.soft_dotted.contains(&c)),
            "More_Above" => forwards(&between).is_some_and(|c| self.class(c) == 230),
            "Before_Dot" => forwards(&between) == Some(0x307),
            "After_I" => backwards(&between) == Some(0x49),
            _ => bail!("no context {context}"),
        })
    }

    /// The full mapping of the character at a place of a text; `to` is 0 for upper case, 1 for lower and 2 for title.
    fn mapped(&self, to: usize, language: Option<&str>, text: &[u32], at: usize) -> Result<Points> {
        let c = text[at];
        let mut found = vec![self.simple[to].get(&c).copied().unwrap_or(c)];
        // Those with conditions take the place of the one without.
        for conditional in [false, true] {
            for own in self.special.iter().filter(|own| own.point == c) {
                let has_conditions = own.language.is_some() || own.context.is_some();
                let is_of_language = own.language.is_none() || own.language.as_deref() == language;
                if has_conditions != conditional || !is_of_language {
                    continue;
                }
                if own.context.as_ref().map_or(Ok(true), |context| self.is_in(context, text, at))? {
                    found = [&own.upper, &own.lower, &own.title][to].clone();
                }
            }
        }
        Ok(found)
    }

    fn converted(&self, to: usize, language: Option<&str>, text: &[u32]) -> Result<Points> {
        let all =
            (0..text.len()).map(|at| self.mapped(to, language, text, at)).collect::<Result<Vec<_>>>()?;
        Ok(all.concat())
    }

    /// The folding with the first of some statuses that a character has.
    fn folded(&self, statuses: &[&str], c: u32) -> Points {
        let own = statuses.iter().find_map(|status| self.foldings.get(&(status.to_string(), c)));
        own.cloned().unwrap_or_else(|| vec![c])
    }

    /// The cases of a character alone, as the program writes them.
    fn alone(&self, language: Option<&str>, c: u32) -> Result<String> {
        let mut found = Vec::new();
        for to in [0, 1] {
            found.push(self.mapped(to, language, &[c], 0)?);
        }
        // Without case it is no beginning of a word, and stays.
        found.push(if self.cased.contains(&c) { self.mapped(2, language, &[c], 0)? } else { vec![c] });
        found.push(self.folded(&["C", "F"], c));
        found.push(self.folded(&["T", "C", "F"], c));
        found.extend(self.simple.iter().map(|simple| vec![simple.get(&c).copied().unwrap_or(c)]));
        found.push(self.folded(&["C", "S"], c));
        if found.iter().all(|own| own == &[c]) {
            return Ok("#".to_string());
        }
        let texts = found.iter().map(|text| text.iter().map(|&c| hex(c)).collect::<Vec<_>>().join(" "));
        Ok(texts.collect::<Vec<_>>().join(";"))
    }

    /// A character of each kind that some context tells from others: the first one of the version.
    fn kinds(&self) -> Points {
        let mut found: BTreeMap<_, u32> = BTreeMap::new();
        for &c in self.classes.keys() {
            let class = self.class(c);
            let kind = (
                self.cased.contains(&c),
                self.ignorable.contains(&c),
                self.soft_dotted.contains(&c),
                if [0, 230].contains(&class) { class } else { 1 },
                [0x49, 0x307].contains(&c).then_some(c),
            );
            found.entry(kind).or_insert(c);
        }
        found.into_values().collect()
    }
}

/// Every text of at most `length` of some characters.
fn texts(of: &[u32], length: usize) -> Vec<Points> {
    let mut found = vec![Points::new()];
    let mut last = found.clone();
    for _ in 0..length {
        last = last.iter().flat_map(|text| of.iter().map(|&c| [&text[..], &[c]].concat())).collect();
        found.extend(last.iter().cloned());
    }
    found
}

impl Suite for Casing {
    fn name(&self) -> &str {
        "casing"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let mut cases = Vec::new();
        for (version, directory) in inputs.versions("unicode")? {
            let data = Data::read(&Files { directory })?;
            for language in LANGUAGES {
                let mut runs: Vec<(u32, String)> = Vec::new();
                for c in 0..0x11_0000 {
                    let own = data.alone(language, c)?;
                    if runs.last().is_none_or(|(_, last)| *last != own) {
                        runs.push((c, own));
                    }
                }
                cases.push(Case {
                    id: format!("alone/{version}/{}", language.unwrap_or("none")),
                    request: json!({ "version": version, "ask": "cases", "language": language }),
                    expected: json!(runs),
                });
            }
            let kinds = data.kinds();
            ensure!(kinds.len() > 5, "{version} has only {} kinds of characters", kinds.len());
            let conditional: BTreeSet<u32> = data
                .special
                .iter()
                .filter(|own| own.language.is_some() || own.context.is_some())
                .map(|own| own.point)
                .collect();
            for c in conditional {
                // Two characters on one side and one on the other.
                let around = |before: usize, after: usize| {
                    let after = texts(&kinds, after);
                    texts(&kinds, before)
                        .into_iter()
                        .flat_map(|before| {
                            after.iter().map(|after| [&before[..], &[c], after].concat()).collect::<Vec<_>>()
                        })
                        .collect::<Vec<_>>()
                };
                // A context passes over any number of characters, so each is also there twice, between the one with a condition and another one,
                // with one or none on the other side.
                let doubled = |other: &[u32]| {
                    let pairs = kinds.iter().flat_map(|&far| kinds.iter().map(move |&twice| (far, twice)));
                    pairs
                        .flat_map(|(far, twice)| {
                            [
                                [&[far, twice, twice, c], other].concat(),
                                [other, &[c, twice, twice, far]].concat(),
                            ]
                        })
                        .collect::<Vec<_>>()
                };
                let all: Vec<Points> = around(2, 1)
                    .into_iter()
                    .chain(around(1, 2))
                    .chain(texts(&kinds, 1).iter().flat_map(|other| doubled(other)))
                    .collect::<BTreeSet<_>>()
                    .into_iter()
                    .collect();
                for language in LANGUAGES {
                    for (to, name) in [(0, "upper"), (1, "lower")] {
                        let expected = all
                            .iter()
                            .map(|text| data.converted(to, language, text))
                            .collect::<Result<Vec<_>>>()?;
                        cases.push(Case {
                            id: format!(
                                "contexts/{version}/{}/{}/{name}",
                                hex(c),
                                language.unwrap_or("none")
                            ),
                            request: json!({
                                "version": version, "ask": "convert", "to": name, "language": language, "texts": all,
                            }),
                            expected: json!(expected),
                        });
                    }
                }
            }
        }
        Ok(cases)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        let (field, what) =
            if case.id.starts_with("alone/") { ("runs", "a character") } else { ("texts", "a text") };
        let own = answer[field].as_array().map_or(&[][..], Vec::as_slice);
        let expected = case.expected.as_array().map_or(&[][..], Vec::as_slice);
        match own.iter().zip(expected).find(|(own, expected)| own != expected) {
            Some((own, expected)) => Verdict::fail(format!(
                "{what} has another case: {} and not {}",
                excerpt(&own.to_string()),
                excerpt(&expected.to_string())
            )),
            None if own.len() == expected.len() => Verdict::pass(),
            None => Verdict::fail(format!("{what} has no answer, or one too many")),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Some characters with what the files say of them.
    fn data() -> Data {
        let special =
            |point, lower: &[u32], upper: &[u32], language: Option<&str>, context: Option<&str>| Special {
                point,
                lower: lower.to_vec(),
                title: upper.to_vec(),
                upper: upper.to_vec(),
                language: language.map(String::from),
                context: context.map(String::from),
            };
        Data {
            simple: [
                [(0x61, 0x41), (0x3C3, 0x3A3)].into(),
                [(0x41, 0x61), (0x49, 0x69), (0x3A3, 0x3C3)].into(),
                [(0x61, 0x41)].into(),
            ],
            special: vec![
                special(0xDF, &[0xDF], &[0x53, 0x53], None, None),
                special(0x3A3, &[0x3C2], &[0x3A3], None, Some("Final_Sigma")),
                special(0x49, &[0x131], &[0x49], Some("tr"), Some("Not_Before_Dot")),
                special(0x307, &[], &[0x307], Some("tr"), Some("After_I")),
                special(0x49, &[0x69, 0x307], &[0x49], Some("lt"), Some("More_Above")),
                special(0x307, &[0x307], &[], Some("lt"), Some("After_Soft_Dotted")),
            ],
            foldings: [
                (("C".to_string(), 0x41), vec![0x61]),
                (("C".to_string(), 0x49), vec![0x69]),
                (("T".to_string(), 0x49), vec![0x131]),
                (("F".to_string(), 0xDF), vec![0x73, 0x73]),
                (("S".to_string(), 0xDF), vec![0xDE]),
            ]
            .into(),
            cased: [0x41, 0x49, 0x61, 0x69, 0xDF, 0x345, 0x3A3].into(),
            ignorable: [0x2E, 0x301, 0x307, 0x323, 0x345].into(),
            soft_dotted: [0x69].into(),
            classes: [(0x20, 0), (0x41, 0), (0x301, 230), (0x307, 230), (0x323, 220), (0x345, 240)].into(),
        }
    }

    /// spec 061 FR8, FR17: each context of table 3-17 is found where it is, and not where something is between that it does not pass
    /// over.
    #[test]
    fn contexts_are_those_of_the_table() {
        let data = data();
        let is = |context: &str, text: &[u32], at: usize| data.is_in(context, text, at).unwrap();
        assert!(is("Final_Sigma", &[0x41, 0x2E, 0x3A3], 2));
        assert!(!is("Final_Sigma", &[0x41, 0x3A3, 0x2E, 0x41], 1));
        assert!(!is("Final_Sigma", &[0x3A3], 0));
        // Cased and case-ignorable: passed over, and then there is nothing.
        assert!(!is("Final_Sigma", &[0x345, 0x3A3], 1));
        assert!(is("Final_Sigma", &[0x41, 0x345, 0x3A3, 0x345], 2));
        assert!(is("After_Soft_Dotted", &[0x69, 0x323, 0x307], 2));
        assert!(!is("After_Soft_Dotted", &[0x69, 0x301, 0x307], 2));
        assert!(is("More_Above", &[0x49, 0x323, 0x301], 0));
        assert!(!is("More_Above", &[0x49, 0x20, 0x301], 0));
        assert!(
            is("Before_Dot", &[0x49, 0x323, 0x307], 0) && !is("Not_Before_Dot", &[0x49, 0x323, 0x307], 0)
        );
        assert!(!is("Before_Dot", &[0x49, 0x301, 0x307], 0));
        assert!(is("After_I", &[0x49, 0x307], 1) && !is("After_I", &[0x69, 0x307], 1));
        assert!(data.is_in("Before_Lunch", &[0x49], 0).is_err());
    }

    /// spec 061 FR8, FR17: a line with a condition takes the place of the others where all of its conditions hold.
    #[test]
    fn conditions_choose_the_mapping() {
        let data = data();
        let to = |to, language, text: &[u32]| data.converted(to, language, text).unwrap();
        assert_eq!(to(1, None, &[0x41, 0x3A3]), [0x61, 0x3C2]);
        assert_eq!(to(1, None, &[0x3A3, 0x41]), [0x3C3, 0x61]);
        assert_eq!(to(1, Some("tr"), &[0x49, 0x307, 0x49]), [0x69, 0x131]);
        assert_eq!(to(1, None, &[0x49, 0x307]), [0x69, 0x307]);
        assert_eq!(to(1, Some("lt"), &[0x49, 0x301]), [0x69, 0x307, 0x301]);
        assert_eq!(to(0, Some("lt"), &[0x69, 0x307]), [0x69]);
        assert_eq!(to(0, None, &[0xDF, 0x61]), [0x53, 0x53, 0x41]);
        assert_eq!(data.alone(None, 0x20).unwrap(), "#");
        assert_eq!(data.alone(None, 0x49).unwrap(), "0049;0069;0049;0069;0131;0049;0069;0049;0069");
        assert_eq!(
            data.alone(None, 0xDF).unwrap(),
            "0053 0053;00DF;0053 0053;0073 0073;0073 0073;00DF;00DF;00DF;00DE"
        );
    }

    /// spec 061 FR17: every kind of character that a context looks at is there once, and an answer with one text that is different, or
    /// one too few or too many, is wrong.
    #[test]
    fn answers_are_judged_text_by_text() {
        let kinds = data().kinds();
        assert_eq!(kinds, [0x20, 0x323, 0x301, 0x307, 0x41, 0x345]);
        assert_eq!(
            texts(&[1, 2], 2),
            [vec![], vec![1], vec![2], vec![1, 1], vec![1, 2], vec![2, 1], vec![2, 2]]
        );
        let case = |id: &str| Case { id: id.into(), request: json!(null), expected: json!([[1], [2, 3]]) };
        for (id, field) in [("alone/1.0/none", "runs"), ("contexts/1.0/0049/tr/lower", "texts")] {
            assert_eq!(Casing.judge(&case(id), &json!({ field: [[1], [2, 3]] })), Verdict::pass());
            for wrong in [json!([[1], [2]]), json!([[1]]), json!([[1], [2, 3], [4]]), json!(null)] {
                assert_ne!(Casing.judge(&case(id), &json!({ field: wrong })), Verdict::pass(), "{wrong}");
            }
        }
    }
}
