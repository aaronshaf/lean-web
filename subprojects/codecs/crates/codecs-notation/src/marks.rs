//! What makes a sentence true that is no step: `marks.txt` says it by its place, and three forms are held to the program without a line there (spec 068
//! FR6, spec 004 FR25).
//!
//! - **An element.** A paragraph that begins with names in bold, or in a text without bold ones with names of the program, says what these are for. It is done when the program has each of them and some function,
//!   check or part of the model uses it, or when a decoder gives it to whoever asks (`marks.txt`, `gives`).
//! - **A function beside it.** A paragraph that names a function or a table that its own section defines says what that does.
//! - **A head.** A paragraph that ends with a colon before a piece of notation or a table that is read.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result, bail, ensure};

use crate::markdown::{Kind, Section};
use crate::readings::numbers;
use crate::signs::Sign;
use crate::text::Text;
use crate::tree::{Expr, Item, Stmt};
use crate::words::Paragraph;
use units::marks::Declarations;

/// Why something is not to be done.
const REASONS: &[&str] =
    &["it says what others may consider", "it is about the encoder", "it says how fast a decoder is"];

/// Words of a paragraph that says more than what something is for.
const ASKS: &[&str] = &[
    "must",
    "shall",
    "requirement",
    "required",
    "inferred",
    "persists",
    "signaled",
    "ignored",
    "prohibited",
    "maintains",
];

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Mark {
    /// It asks for nothing and defines nothing.
    Reader,
    /// What stands under it is done.
    Head,
    /// These functions, tables and constants of the program do it.
    Uses(Vec<String>),
    /// These definitions of our Lean do it.
    Lean(Vec<String>),
    Out(&'static str),
}

/// The marks by their places, `6.8.2/33` and `6.8.2/note-1`.
#[derive(Debug, Default)]
pub struct Marks {
    all: BTreeMap<String, Mark>,
    /// The elements that nothing in the program uses, with what gives them to whoever asks.
    gives: BTreeMap<String, String>,
}

impl Marks {
    pub fn parse(source: &str) -> Result<Marks> {
        let mut own = Marks::default();
        for (at, line) in
            source.lines().enumerate().filter(|(_, line)| !line.is_empty() && !line.starts_with('#'))
        {
            let what = || format!("marks.txt, line {}: `{line}`", at + 1);
            let words: Vec<&str> = line.split_whitespace().collect();
            if let ["gives", by, ref names @ ..] = words[..] {
                own.gives.extend(names.iter().map(|name| (name.to_string(), by.to_string())));
                continue;
            }
            let [section, places, mark, ref names @ ..] = words[..] else { bail!("{}: no mark", what()) };
            let given = || names.iter().map(|name| name.to_string()).collect::<Vec<_>>();
            let mark = match mark {
                "reader" if names.is_empty() => Mark::Reader,
                "head" if names.is_empty() => Mark::Head,
                "uses" if !names.is_empty() => Mark::Uses(given()),
                "lean" if !names.is_empty() => Mark::Lean(given()),
                "out" => {
                    let reason = REASONS.iter().find(|own| **own == names.join(" "));
                    Mark::Out(reason.with_context(|| format!("{}: no reason", what()))?)
                }
                _ => bail!("{}: no mark", what()),
            };
            for section in sections(section).with_context(what)? {
                for place in units(places).with_context(what)? {
                    let old = own.all.insert(format!("{section}/{place}"), mark.clone());
                    ensure!(old.is_none(), "{}: {section}/{place} has two marks", what());
                }
            }
        }
        Ok(own)
    }

    pub fn of(&self, unit: &str) -> Option<&Mark> {
        self.all.get(unit)
    }

    pub fn all(&self) -> impl Iterator<Item = (&String, &Mark)> {
        self.all.iter()
    }

    pub fn given(&self) -> &BTreeMap<String, String> {
        &self.gives
    }
}

/// `1-3,7,note-1-4,table-2`: the names of units, without their section.
pub fn units(own: &str) -> Result<Vec<String>> {
    let mut all = Vec::new();
    for part in own.split(',') {
        let kind = ["note-", "table-", "picture-", "steps-"]
            .into_iter()
            .find(|kind| part.starts_with(kind))
            .unwrap_or("");
        all.extend(numbers(&part[kind.len()..])?.into_iter().map(|at| format!("{kind}{at}")));
    }
    Ok(all)
}

/// `7.11.3.2-4`: three sections of one.
fn sections(own: &str) -> Result<Vec<String>> {
    let Some((first, last)) = own.split_once('-') else { return Ok(vec![own.to_string()]) };
    let (above, from) = first.rsplit_once('.').context("no sections")?;
    Ok((from.parse::<usize>()?..=last.parse()?).map(|at| format!("{above}.{at}")).collect())
}

/// What the program has and uses, by which marks and forms are held to it.
pub struct Known {
    /// Every variable, element, function, table and constant.
    names: BTreeSet<String>,
    /// The names that something looks at, each with the functions that do.
    pub uses: BTreeMap<String, BTreeSet<String>>,
    /// What each section defines in its notation.
    defines: BTreeMap<String, BTreeSet<String>>,
    has_bold_elements: bool,
}

impl Known {
    pub fn of(text: &Text) -> Result<Known> {
        let has_bold_elements = text.spec.has_bold_elements;
        let mut own = Known {
            names: BTreeSet::new(),
            uses: BTreeMap::new(),
            defines: BTreeMap::new(),
            has_bold_elements,
        };
        for piece in &text.pieces {
            for item in &piece.items {
                if let Some(name) = item.name() {
                    own.defines.entry(piece.section.clone()).or_default().insert(name.to_string());
                    own.names.insert(name.to_string());
                }
                // The functions and the formulas of the model are not in the program.
                match item {
                    Item::Function(function) => {
                        function.body.iter().for_each(|step| own.look(&function.name, step))
                    }
                    Item::Step(step) => own.look(&piece.section, step),
                    _ => {}
                }
            }
        }
        for routine in text.checked()?.0 {
            own.names.insert(routine.function.name.clone());
            own.defines.entry(routine.section.clone()).or_default().insert(routine.function.name.clone());
            routine.function.body.iter().for_each(|step| own.look(&routine.function.name, step));
        }
        own.names.extend(text.constants.iter().map(|one| one.name.clone()));
        own.names.extend(text.processes.tables.iter().map(|one| one.name.clone()));
        own.names.extend(text.processes.calls.keys().cloned());
        own.names.extend(["Abs", "Min", "Max", "get_position"].map(str::to_string));
        Ok(own)
    }

    /// The names of a statement, and which of them it only writes.
    fn look(&mut self, function: &str, step: &Stmt) {
        let mut seen = Vec::new();
        let mut written = Vec::new();
        step.walk(&mut |one| {
            let to = match one {
                Stmt::Read(to, _) | Stmt::Set(to, ..) => Some(to),
                _ => None,
            };
            written.extend(to.and_then(Expr::base).map(str::to_string));
            for own in one.expressions() {
                own.walk(&mut |one| {
                    if let Expr::Name(name) | Expr::Call(name, _) = one {
                        seen.push(name.clone());
                    }
                });
            }
        });
        self.names.extend(seen.iter().cloned());
        let mut count: BTreeMap<String, i32> = BTreeMap::new();
        seen.into_iter().for_each(|name| *count.entry(name).or_default() += 1);
        written.into_iter().for_each(|name| *count.entry(name).or_default() -= 1);
        for (name, _) in count.into_iter().filter(|(_, count)| *count > 0) {
            self.uses.entry(name).or_default().insert(function.to_string());
        }
    }

    pub fn has(&self, name: &str) -> bool {
        self.names.contains(name)
    }

    /// What a mark names and what is not there.
    pub fn missing(&self, mark: &Mark, lean: &Declarations) -> Vec<String> {
        match mark {
            Mark::Uses(names) => names.iter().filter(|name| !self.has(name)).cloned().collect(),
            Mark::Lean(names) => names.iter().filter(|name| lean.said(name).is_none()).cloned().collect(),
            _ => vec![],
        }
    }

    /// The names with which a paragraph begins, in a text without bold ones: `a`, `a[ i ] and b`, `a, b, c`. Each is one that the program has.
    fn at_first(&self, signs: &[Sign]) -> Vec<String> {
        let mut all = Vec::new();
        let mut at = 0;
        while let Some(own) = signs.get(at) {
            match &*own.text {
                "," | "and" if !all.is_empty() => at += 1,
                "[" if !all.is_empty() => match signs[at..].iter().position(|own| own.text == "]") {
                    Some(end) => at += end + 1,
                    None => break,
                },
                name if self.has(name) => {
                    all.push(name.to_string());
                    at += 1;
                }
                _ => break,
            }
        }
        all
    }

    /// Whether one of the forms holds for a paragraph: which, or why the first that it has does not.
    pub fn form(
        &self,
        section: &Section,
        at: usize,
        marks: &Marks,
        lean: &Declarations,
    ) -> Result<Option<Result<&'static str, String>>> {
        let block = &section.blocks[at];
        let paragraph = Paragraph::cut(&block.source, block.line)?;
        let signs = paragraph.signs();
        // What asks for something, or says what something is that the stream does not have, needs a check or a mark.
        if signs.iter().any(|sign| ASKS.contains(&&*sign.text)) {
            return Ok(None);
        }
        let bold = if self.has_bold_elements { in_bold(signs) } else { self.at_first(signs) };
        if !bold.is_empty() {
            let open: Vec<&String> = bold
                .iter()
                .filter(|name| !(self.has(name) && self.uses.contains_key(*name)))
                .filter(|name| marks.gives.get(*name).is_none_or(|by| lean.said(by).is_none()))
                .collect();
            return Ok(Some(if open.is_empty() {
                Ok("element")
            } else {
                Err(format!("nothing uses {open:?}"))
            }));
        }
        let own = self.defines.get(&section.number);
        if own.is_some_and(|own| signs.iter().any(|sign| own.contains(&sign.text))) {
            return Ok(Some(Ok("function")));
        }
        let next = section.blocks[at + 1..].iter().find(|block| block.kind != Kind::Space);
        let is_head = signs.last().is_some_and(|sign| sign.text == ":");
        let is_read = |kind: Kind| matches!(kind, Kind::Syntax | Kind::Code | Kind::Table);
        Ok((is_head && next.is_some_and(|block| is_read(block.kind))).then_some(Ok("head")))
    }
}

/// The names in bold with which a paragraph begins: `**a**`, `**a[ i ]**, **b** and **c**`, `Variable **A**`.
pub fn in_bold(signs: &[Sign]) -> Vec<String> {
    let mut all = Vec::new();
    let mut at = 0;
    while let Some(own) = signs.get(at) {
        match &*own.text {
            "Variable" | "Variables" | "The" | "variable" if all.is_empty() => at += 1,
            "," | "and" if !all.is_empty() => at += 1,
            "**" => {
                let Some(name) = signs.get(at + 1) else { break };
                let end = signs[at + 1..].iter().position(|own| own.text == "**");
                let Some(end) = end else { break };
                all.push(name.text.clone());
                at += end + 2;
            }
            _ => break,
        }
    }
    all
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::signs::Form;
    use crate::signs::Piece;

    /// spec 068 FR21, spec 004 FR25: a mark has the units that it names, each once, and a word that is no mark or a reason that nobody knows is refused.
    #[test]
    fn marks_name_the_units_they_hold() {
        let own = Marks::parse("1 1-2,note-1 reader\n2.1-2 4 uses f g\n3 table-2 lean A.b\ngives A.b x y\n")
            .unwrap();
        let units: Vec<&str> = own.all().map(|(unit, _)| &**unit).collect();
        assert_eq!(units, ["1/1", "1/2", "1/note-1", "2.1/4", "2.2/4", "3/table-2"]);
        assert_eq!(own.of("2.2/4"), Some(&Mark::Uses(vec!["f".into(), "g".into()])));
        assert_eq!(own.given().get("y").map(String::as_str), Some("A.b"));
        for wrong in
            ["1 1 reader\n1 1 head\n", "1 1 uses\n", "1 1 out no reason\n", "1 1 done\n", "1 1 reader x\n"]
        {
            assert!(Marks::parse(wrong).is_err(), "{wrong}");
        }
    }

    /// spec 068 FR21: the names in bold at the beginning of a paragraph are the elements that it is about, and later ones are not.
    #[test]
    fn paragraphs_begin_with_their_elements() {
        let of = |own: &str| in_bold(&Piece::cut(own, Form::Words, 1).unwrap().signs);
        assert_eq!(of("**a** x"), ["a"]);
        assert_eq!(of("**a[ i ]**, **b** and **c** x **d**"), ["a", "b", "c"]);
        assert_eq!(of("Variable **a** x"), ["a"]);
        assert!(of("x **a**").is_empty());
    }

    /// spec 068 FR7: in a text without bold names a paragraph is about those that it begins with, and only where the program has them.
    #[test]
    fn elements_are_the_first_names() {
        let names = ["a", "b", "c"].map(str::to_string).into_iter().collect();
        let known =
            Known { names, uses: BTreeMap::new(), defines: BTreeMap::new(), has_bold_elements: false };
        let of = |own: &str| known.at_first(&Piece::cut(own, Form::Words, 1).unwrap().signs);
        assert_eq!(of("a says x"), ["a"]);
        assert_eq!(of("a[ i ], b and c say a"), ["a", "b", "c"]);
        assert!(of("The a").is_empty() && of("x and a").is_empty());
    }
}
