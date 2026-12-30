//! The texts of ECMA-262 that this crate reads, each with what it has here: an edition, and the texts that came after it.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context, Result, ensure};
use notation::library::in_parallel;
use notation::marks::marks;

use crate::check;
use crate::clauses::{lines_of, with_marks};
use crate::draft;
use crate::edition::{self, Edition, Transcribed};
use crate::phrase::Phrasebook;
use crate::spec::Spec;

/// A text of ECMA-262 with what it has: an edition, or a later text.
pub struct Read {
    pub edition: Edition,
    pub book: Phrasebook,
    pub transcribed: Vec<Transcribed>,
    /// The intrinsic objects that the texts of the web name.
    pub named: BTreeSet<String>,
}

impl Read {
    pub fn new(edition: &Edition) -> Result<Read> {
        let book = edition.phrasebook()?;
        let transcribed = match edition.is_committed() {
            true => edition.read()?,
            false => drafted(edition, &book)?,
        };
        Ok(Read { edition: edition.clone(), book, transcribed, named: BTreeSet::new() })
    }

    /// Say how much there is of it.
    pub fn show(&self) -> Result<()> {
        let items: usize = self.transcribed.iter().flat_map(|t| &t.clauses).map(|c| c.items.len()).sum();
        println!("{}: {} parts, {items} items", self.edition.name, self.transcribed.len());
        println!("{} corrections (docs/spec-issues/)", self.edition.corrections()?.len());
        Ok(())
    }

    /// Whether the parts print the text, and `missing.txt` lists what is not transcribed.
    pub fn check(&self, spec: &Spec) -> Result<bool> {
        let names = self.edition.names(spec, &self.book)?;
        self.edition.check_old_steps(&self.transcribed)?;
        let wrong = check::check(&self.book, &names, spec, &self.transcribed);
        for message in &wrong {
            println!("{message}");
        }
        let equal = self.transcribed.len() - wrong.len();
        println!("round trip: {equal} of {} parts equal the standard", self.transcribed.len());
        let missing = check::missing(spec, &self.transcribed);
        let is_listed = !self.edition.is_committed() || missing == self.edition.missing()?;
        if !is_listed {
            println!("missing.txt does not list what is missing: `notation draft --write` writes it");
        }
        Ok(wrong.is_empty() && is_listed)
    }
}

/// The parts of a later text whose notation is not committed: they are read from the text again each time, and every line has to be read.
/// `marks.txt` has the marks of its sentences, since it has no layouts that could have them.
fn drafted(edition: &Edition, book: &Phrasebook) -> Result<Vec<Transcribed>> {
    let spec = edition.text()?;
    let names = edition.names(&spec, book)?;
    let mut wanted = marks_of(&edition.marks()?)?;
    let texts = lines_of(&spec);
    let mut out = Vec::new();
    let mut problems = Vec::new();
    let parts: Vec<edition::Part> =
        edition::parts(&spec).into_iter().filter(|part| !edition.leaves_out(&part.top)).collect();
    let drafts = in_parallel(&parts, |part| draft::draft(book, &names, part.text(&spec)));
    for (part, draft) in parts.into_iter().zip(drafts) {
        problems
            .extend(draft.problems.iter().map(|problem| format!("{}: {}", problem.place, problem.message)));
        let (id, top, layout) = (part.id, part.top, draft.layout.join("\n") + "\n");
        let layout = with_marks(&texts, &layout, &mut wanted)?;
        out.push(Transcribed { id, top, clauses: draft.clauses, layout, words: draft.words });
    }
    ensure!(problems.is_empty(), "{} lines are not read:\n{}", problems.len(), problems.join("\n"));
    let gone: Vec<String> = wanted.into_keys().collect();
    ensure!(gone.is_empty(), "marks.txt of {} has no such units: {}", edition.name, gone.join(", "));
    Ok(out)
}

/// Lines `<unit> <mark>`.
pub fn marks_of(lines: &str) -> Result<BTreeMap<String, String>> {
    let mut out = BTreeMap::new();
    for line in lines.lines().map(str::trim).filter(|line| !line.is_empty() && !line.starts_with('#')) {
        let (unit, mark) =
            line.split_once(' ').with_context(|| format!("not a unit with its mark: {line}"))?;
        marks(mark).with_context(|| format!("the mark of {unit}"))?;
        ensure!(out.insert(unit.to_string(), mark.to_string()).is_none(), "{unit} has two marks");
    }
    Ok(out)
}
