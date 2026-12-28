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
//! A correction can also add items to a clause, with `adds` and the items under it, where the text
//! has no rule for something that it says there is one for.

use anyhow::{Context, Result, bail, ensure};

#[cfg(test)]
use crate::edition::Edition;
use crate::edition::Transcribed;
use crate::file::{self, Item};
use crate::grammar;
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
    /// Another step in the place of one.
    Step {
        /// The name of the algorithm, or the first production of the rule.
        item: String,
        /// The place of the step: `[3, 1]` is step 3.a.
        path: Vec<usize>,
        written: Line,
        becomes: Line,
    },
    /// Items that the clause does not have.
    Adds(Vec<Item>),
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
    let step = |lines: &[&str]| -> Result<Line> {
        match file::steps(lines, 1, 4)?.as_slice() {
            [step] => Ok(step.clone()),
            other => bail!("one step expected, there are {}", other.len()),
        }
    };
    let change = Change::Step {
        item: item.to_string(),
        path,
        written: step(&lines[3..becomes])?,
        becomes: step(&lines[becomes + 1..])?,
    };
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
        let (item, path, written, becomes) = match &self.change {
            Change::Step { item, path, written, becomes } => (item, path, written, becomes),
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
        let same = step.step == written.step && (written.body.is_empty() || step.body == written.body);
        ensure!(same, "the standard has something else at step {path:?}: {:?}", step.step);
        step.step = becomes.step.clone();
        if !becomes.body.is_empty() {
            step.body = becomes.body.clone();
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 010 FR7: every correction in the repository is about the step it quotes, and has a page that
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

    /// spec 010 FR7: a correction of a step that the standard does not have is refused.
    #[test]
    fn a_correction_of_another_step_is_refused() {
        let text = "\
correction x
  in sec-a F
  step 1
    return y
  becomes
    return z
";
        let corrections = parse(text).expect("it reads");
        let clauses = file::parse("clause sec-a\n\n  operation F(x: String): String\n    return x\n");
        let part = Transcribed {
            id: "sec-a".into(),
            top: "sec-a".into(),
            clauses: clauses.expect("the clause reads"),
            layout: String::new(),
            words: crate::layout::Words::default(),
        };
        let error = apply(vec![part], &corrections).expect_err("the step is another one");
        assert!(format!("{error:#}").contains("something else at step [1]"), "{error:#}");
    }
}
