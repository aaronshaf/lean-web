//! Corrections of a standard: steps that can not be run as they are written (spec 010 FR7).
//!
//! The transcription always says what the standard says, so the round trip stays byte for byte. Where
//! the text contradicts itself, the generated Lean needs an answer all the same. `corrections.txt`
//! lists every step that is generated differently, with the step as it is written and the page of
//! `docs/spec-issues/` that explains it:
//!
//! ```text
//! correction async-block-start-awaits
//!   in sec-asyncblockstart AsyncBlockStart
//!   step 7
//!     assert result is a normal(~unused~)
//!   becomes
//!     assert result is ~empty~ or result is a normal(~unused~)
//! ```
//!
//! `…` after a line that has steps under it says that those stay as they are: `for each x in xs …`.
//!
//! A correction can also add items to a clause, with `adds` and the items under it, where the text
//! has no rule for something that it says there is one for.

use anyhow::{Context, Result, bail, ensure};

#[cfg(test)]
use crate::edition::Edition;
use crate::edition::Transcribed;
use crate::file::{self, Item};
use crate::grammar;
use crate::parse;
use crate::term::Line;

/// Something that is generated differently from how the standard writes it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Correction {
    /// The name of its page, `docs/spec-issues/<name>.md`.
    pub name: String,
    clause: String,
    change: Change,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Change {
    Step(Box<Step>),
    /// Items that the clause does not have.
    Adds(Vec<Item>),
}

/// Another step in the place of one.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Step {
    /// The name of the algorithm, or the first production of the rule.
    item: String,
    /// The place of the step: `[3, 1]` is step 3.a.
    path: Vec<usize>,
    written: Line,
    becomes: Line,
    /// Whether only the line is another one, and the steps under it stay.
    keeps: bool,
}

/// Read the corrections of an edition.
pub fn parse(text: &str) -> Result<Vec<Correction>> {
    let mut out = Vec::new();
    let lines: Vec<&str> = text.lines().filter(|line| !line.starts_with('#')).collect();
    let starts = (0..lines.len()).filter(|&i| lines[i].starts_with("correction "));
    let starts: Vec<usize> = starts.chain([lines.len()]).collect();
    ensure!(
        lines[..starts[0]].iter().all(|line| line.trim().is_empty()),
        "something before the first correction"
    );
    for block in starts.windows(2).map(|w| &lines[w[0]..w[1]]) {
        out.push(one(block).with_context(|| format!("in `{}`", block[0]))?);
    }
    Ok(out)
}

fn one(lines: &[&str]) -> Result<Correction> {
    let name = lines[0]["correction ".len()..].to_string();
    let field = |i: usize, start: &str| {
        let line = lines.get(i).and_then(|line| line.strip_prefix(start));
        line.with_context(|| format!("line {} does not start with `{start}`", i + 1))
    };
    let place = field(1, "  in ")?;
    if field(2, "  adds").is_ok() {
        let lines: Vec<&str> = lines[3..].iter().map(|line| line.get(2..).unwrap_or("")).collect();
        let text = format!("clause {place}\n{}\n", lines.join("\n"));
        let clauses = file::parse(&text)?;
        let items = clauses.into_iter().next().context("no items")?.items;
        ensure!(!items.is_empty(), "nothing is added");
        return Ok(Correction { name, clause: place.to_string(), change: Change::Adds(items) });
    }
    let (clause, item) = place.split_once(' ').context("a clause without an item")?;
    let path = field(2, "  step ")?.split('.').map(str::parse).collect::<Result<_, _>>()?;
    let becomes = lines.iter().position(|line| *line == "  becomes").context("no `becomes`")?;
    let step = |lines: &[&str]| -> Result<(Line, bool)> {
        let lines: Vec<&str> = lines.iter().copied().filter(|line| !line.trim().is_empty()).collect();
        if let [line] = lines.as_slice()
            && let Some(head) = line.trim().strip_suffix(" …")
        {
            let (step, opens) = parse::line(head)?;
            ensure!(opens, "`…` after a step that has none under it");
            return Ok((Line::of(step), true));
        }
        match file::steps(&lines, 1, 4)?.as_slice() {
            [step] => Ok((step.clone(), false)),
            other => bail!("one step expected, there are {}", other.len()),
        }
    };
    let (written, keeps) = step(&lines[3..becomes])?;
    let (becomes, kept) = step(&lines[becomes + 1..])?;
    ensure!(keeps == kept, "`…` in one of the two steps only");
    let change = Change::Step(Box::new(Step { item: item.to_string(), path, written, becomes, keeps }));
    Ok(Correction { name, clause: clause.to_string(), change })
}

/// The transcription with the corrected steps in it.
pub fn apply(mut parts: Vec<Transcribed>, corrections: &[Correction]) -> Result<Vec<Transcribed>> {
    for correction in corrections {
        correction.apply(&mut parts).with_context(|| format!("the correction {}", correction.name))?;
    }
    Ok(parts)
}

impl Correction {
    fn apply(&self, parts: &mut [Transcribed]) -> Result<()> {
        let clause = parts.iter_mut().flat_map(|part| &mut part.clauses).find(|c| c.id == self.clause);
        let clause = clause.with_context(|| format!("no clause {}", self.clause))?;
        let Step { item, path, written, becomes, keeps } = match &self.change {
            Change::Step(step) => step.as_ref(),
            Change::Adds(items) => {
                clause.items.extend(items.iter().cloned());
                return Ok(());
            }
        };
        let mut found = clause.items.iter_mut().filter_map(|known| match known {
            Item::Algorithm(header, steps) if header.name == *item => Some(steps),
            Item::Rule(productions, steps)
                if productions.iter().flat_map(grammar::show_lines).next().as_ref() == Some(item) =>
            {
                Some(steps)
            }
            _ => None,
        });
        let mut steps = found.next().with_context(|| format!("no item `{item}`"))?;
        ensure!(found.next().is_none(), "several items `{item}`");
        let (last, above) = path.split_last().context("no step")?;
        for at in above {
            steps = &mut steps.get_mut(at - 1).with_context(|| format!("no step {path:?}"))?.body;
        }
        let step = steps.get_mut(last - 1).with_context(|| format!("no step {path:?}"))?;
        let same = step.step == written.step && (*keeps || step.body == written.body);
        ensure!(same, "the standard has something else at step {path:?}: {:?}", step.step);
        step.step = becomes.step.clone();
        if !keeps {
            step.body = becomes.body.clone();
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::print;

    /// spec 010 FR7, spec 003 FR15: every correction in the repository is about the step it quotes, and has a page that
    /// explains it.
    #[test]
    fn corrections_have_a_page_and_fit() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let mut all = 0;
        let editions = std::fs::read_dir(root.join("spec-data/ecma262")).expect("there are editions");
        for data in editions.map(|entry| entry.expect("the entry reads").path()) {
            let name = data.file_name().expect("an edition has a name").to_string_lossy().into_owned();
            let edition = Edition { data, ..Edition::new(&name, std::path::Path::new("")) };
            let corrections = edition.corrections().expect("the corrections read");
            for correction in &corrections {
                let page = root.join(format!("docs/spec-issues/{}.md", correction.name));
                assert!(page.is_file(), "no page {}", page.display());
            }
            all += corrections.len();
            apply(edition.read().expect("the transcription reads"), &corrections).expect("they fit");
        }
        assert!(all > 0, "no correction was looked at");
    }

    /// The operation F with these steps, and with step 1 corrected: its steps then.
    fn corrected(steps: &str, written: &str, becomes: &str) -> Result<String> {
        let text = format!("correction x\n  in sec-a F\n  step 1\n{written}  becomes\n{becomes}");
        let corrections = parse(&text)?;
        let part = Transcribed {
            id: "sec-a".into(),
            top: "sec-a".into(),
            clauses: file::parse(&format!("clause sec-a\n\n  operation F(x: String): String\n{steps}"))?,
            layout: String::new(),
            words: crate::layout::Words::default(),
        };
        let parts = apply(vec![part], &corrections)?;
        let shown = file::show(&parts[0].clauses);
        Ok(shown.split_once(": String\n").context("the operation is there")?.1.to_string())
    }

    /// spec 010 FR7: a correction of a step that the standard does not have is refused, also when only the steps
    /// under it are others.
    #[test]
    fn a_correction_of_another_step_is_refused() {
        let error = corrected("    return x\n", "    return y\n", "    return z\n");
        let error = format!("{:#}", error.expect_err("the step is another one"));
        assert!(error.contains("something else at step [1]"), "{error}");
        let block = "    if x is \"\" then\n      set x = \"a\"\n      return x\n";
        let other = block.replace("return x", "return \"b\"");
        let error = corrected(block, &other, "    return x\n");
        let error = format!("{:#}", error.expect_err("the steps under it are others"));
        assert!(error.contains("something else at step [1]"), "{error}");
    }

    /// spec 010 FR7: `…` changes a line and leaves the steps under it; without it, they are a part of the step.
    #[test]
    fn the_steps_under_a_line_stay_or_go() {
        let block = "    if x is \"\" then\n      set x = \"a\"\n      return x\n";
        let kept = corrected(block, "    if x is \"\" then …\n", "    if x is not \"\" then …\n");
        assert_eq!(kept.expect("the line is changed"), block.replace("is", "is not"));
        let gone = corrected(block, block, "    return x\n");
        assert_eq!(gone.expect("the step is changed"), "    return x\n");
        assert!(corrected(block, "    if x is \"\" then …\n", "    return x\n").is_err());
        assert!(corrected("    return x\n", "    return x …\n", "    return \"\" …\n").is_err());
    }

    /// spec 010 FR7 (§15.2.6): the steps that take the place of a function's evaluation (Annex B.3.2) give what that
    /// evaluation gives, `empty`, so that no value of the standard's own reaches a program.
    #[test]
    fn replaced_evaluations_have_no_value() {
        fn replacements<'a>(lines: &'a [Line], out: &mut Vec<&'a [Line]>) {
            for line in lines {
                if print::step(&line.step).starts_with("#replaceEvaluation(") {
                    out.push(&line.body);
                }
                replacements(&line.body, out);
            }
        }
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../spec-data/ecma262");
        for data in std::fs::read_dir(root).expect("there are editions") {
            let data = data.expect("the entry reads").path();
            let name = data.file_name().expect("an edition has a name").to_string_lossy().into_owned();
            let edition = Edition { data, ..Edition::new(&name, std::path::Path::new("")) };
            let corrections = edition.corrections().expect("the corrections read");
            let parts =
                apply(edition.read().expect("the transcription reads"), &corrections).expect("they fit");
            let mut found = Vec::new();
            for item in parts.iter().flat_map(|part| &part.clauses).flat_map(|clause| &clause.items) {
                if let Item::Algorithm(_, steps) = item {
                    replacements(steps, &mut found);
                }
            }
            assert_eq!(found.len(), 3, "one for functions, one for scripts, one for `eval`");
            for steps in found {
                let last = steps.last().expect("it has steps");
                assert_eq!(print::step(&last.step), "return ~empty~");
            }
        }
    }
}
