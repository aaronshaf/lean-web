//! The flow charts of T.81 as functions of Lean, over one memory: the registers of `Images.Gen.Jpeg.Registers`, which have the names of the text.
//!
//! A chart runs from box to box (`Images.Jpeg.chart`). A name in it is a register, a list, another chart, or something that
//! `Images.Jpeg.Machine` has. The text's names with a parameter, `Decode(S)`, are about the register S: whoever calls `Decode(S0)` sets S to
//! S0 first.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result, bail, ensure};

use super::boxes::{Sign, Step, Term};
use super::flow::{Block, End, Flow};
use crate::lean::Module;

/// What the list says of names (`words.txt`).
#[derive(Default)]
pub struct Said {
    /// What stands before the names of charts in Lean, by their figures, where another chart has the same name.
    pub names: BTreeMap<String, String>,
    /// How many bits a register has, by its name and the figures that this is about.
    pub bits: Vec<(String, u32, Vec<String>)>,
    /// What `Images.Jpeg.Machine` keeps itself, by the figures that this is about: `B`, which is a byte of the data there.
    pub places: Vec<(String, Vec<String>)>,
    /// The procedures and numbers of `Images.Jpeg.Machine`.
    pub given: BTreeSet<String>,
    /// How many places each list has.
    pub sizes: BTreeMap<String, u32>,
    /// The numbers of what tables say in words, by the names that `super::tables` has for these places.
    pub remarks: BTreeMap<String, u32>,
}

impl Said {
    pub fn read(list: &str) -> Result<Said> {
        let mut said = Said::default();
        for line in list.lines().filter(|line| !line.starts_with('#') && !line.trim().is_empty()) {
            let words: Vec<&str> = line.split_whitespace().collect();
            let own = |all: &[&str]| all.iter().map(|one| one.to_string()).collect::<Vec<_>>();
            match &words[..] {
                ["space", figure, name] => {
                    let before = said.names.insert(figure.to_string(), name.to_string());
                    ensure!(before.is_none(), "figure {figure} is in two spaces");
                }
                ["bits", name, count, figures @ ..] => {
                    said.bits.push((name.to_string(), count.parse()?, own(figures)))
                }
                ["place", name, figures @ ..] => said.places.push((name.to_string(), own(figures))),
                ["given", names @ ..] => said.given.extend(own(names)),
                ["size", name, size] => drop(said.sizes.insert(name.to_string(), size.parse()?)),
                ["remark", place, number] => {
                    said.remarks.insert(place.to_string(), u32::from_str_radix(number, 16)?);
                }
                _ => bail!("nobody knows what `{line}` says"),
            }
        }
        Ok(said)
    }
}

/// Whether a figure is among some, of which `D.2*` stands for all that begin so.
fn is_among(figure: &str, figures: &[String]) -> bool {
    figures.iter().any(|own| match own.split_once('-') {
        Some((first, last)) => is_between(figure, first, last),
        None => own == figure,
    })
}

/// `D.16-22`: the figures of an annex from one to another one.
fn is_between(figure: &str, first: &str, last: &str) -> bool {
    let number = |figure: &str| {
        figure.split_once('.').and_then(|(annex, n)| Some((annex.to_string(), n.parse::<usize>().ok()?)))
    };
    let (Some((annex, n)), Some((own, first))) = (number(figure), number(first)) else { return false };
    annex == own && last.parse().is_ok_and(|last: usize| (first..=last).contains(&n))
}

/// The name of a chart or of a register in Lean.
fn lean(name: &str) -> String {
    let name = name.replace("()", "").replace([',', '-'], "_");
    let name = name.replace(['’', '\''], "");
    // Words of Lean's own.
    if ["at", "from", "in", "end", "open"].contains(&name.as_str()) { format!("«{name}»") } else { name }
}

/// A module with charts.
struct Part {
    name: &'static str,
    about: &'static str,
    /// What it uses.
    import: &'static str,
    /// The names that it uses without what stands in front of them.
    open: &'static str,
    /// The figures, or none for all that no other part has.
    figures: &'static [&'static str],
}

const PARTS: [Part; 3] = [
    Part {
        name: "Jpeg.Charts",
        about: "The flow charts of T.81 for its coders and for making tables",
        import: "Images.Jpeg.Machine",
        open: "Images.Jpeg",
        figures: &[],
    },
    Part {
        name: "Jpeg.DecoderControl",
        about: "The flow charts of T.81 that control a decoder (annexes E and J)",
        import: "Images.Jpeg.Decoder",
        open: "Images.Jpeg Images.Jpeg.Decoder",
        figures: &["E.6-10", "J.3"],
    },
    Part {
        name: "Jpeg.EncoderControl",
        about: "The flow charts of T.81 that control an encoder (annexes E and J)",
        import: "Images.Jpeg.Encoder",
        open: "Images.Jpeg Images.Jpeg.Encoder",
        figures: &["E.1-5", "J.1"],
    },
];

pub struct Program<'a> {
    flows: &'a [Flow],
    said: &'a Said,
    /// The charts, by the names that others call them by, each with their numbers among all.
    charts: BTreeMap<String, Vec<usize>>,
    /// The registers, and the lists.
    pub registers: BTreeSet<String>,
    pub lists: BTreeSet<String>,
}

/// The name in front of the parentheses, and the parameters.
fn parts(title: &Term) -> Result<(String, Vec<String>)> {
    match title {
        Term::Name(name) => Ok((name.clone(), vec![])),
        Term::Of(name, terms) => {
            let own = |term: &Term| match term {
                Term::Name(name) => Ok(name.clone()),
                other => bail!("`{other}` is no parameter"),
            };
            Ok((name.clone(), terms.iter().map(own).collect::<Result<_>>()?))
        }
        other => bail!("`{other}` is no name of a chart"),
    }
}

/// How a name is used.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Use {
    Read,
    Set,
    Done,
}

/// Every name in a term with the number of its terms.
fn names(term: &Term, all: &mut Vec<(String, usize)>) {
    match term {
        Term::Name(name) => all.push((name.clone(), 0)),
        Term::Of(name, terms) => {
            terms.iter().for_each(|term| names(term, all));
            all.push((name.clone(), terms.len()));
        }
        Term::Two(a, _, b) | Term::Shift(_, a, b) | Term::Power(a, b) | Term::Range(a, b) => {
            names(a, all);
            names(b, all);
        }
        Term::Minus(a) | Term::Inside(a) | Term::Size(a) | Term::LowestBit(a) => names(a, all),
        Term::Number(_) | Term::Hex(_) => {}
    }
}

impl Block {
    fn names(&self) -> Vec<(String, usize, Use)> {
        let mut found = Vec::new();
        let mut put = |term: &Term, last: Use| {
            let mut all = Vec::new();
            names(term, &mut all);
            let count = all.len();
            let of = |(i, (name, terms)): (usize, (String, usize))| {
                (name, terms, if i + 1 == count { last } else { Use::Read })
            };
            found.extend(all.into_iter().enumerate().map(of));
        };
        let mut step = |step: &Step| match step {
            Step::Set(name, term) => {
                put(term, Use::Read);
                put(name, Use::Set);
            }
            Step::Do(term) => put(term, Use::Done),
        };
        match self {
            Block::Steps(steps, ..) => steps.iter().for_each(&mut step),
            Block::Question(term, ..) | Block::End(Some(End::Return(term))) => put(term, Use::Read),
            Block::End(Some(End::Other(own))) => step(own),
            Block::End(None) => {}
        }
        found
    }
}

impl<'a> Program<'a> {
    pub fn of(flows: &'a [Flow], said: &'a Said) -> Result<Program<'a>> {
        let mut program = Program {
            flows,
            said,
            charts: BTreeMap::new(),
            registers: BTreeSet::new(),
            lists: BTreeSet::new(),
        };
        for (i, flow) in flows.iter().enumerate() {
            let (name, parameters) = parts(&flow.title)?;
            program.charts.entry(name).or_default().push(i);
            program.registers.extend(parameters);
        }
        for (name, own) in &program.charts {
            let is_told = own.len() == 1 || own.iter().all(|i| said.names.contains_key(&flows[*i].figure));
            ensure!(is_told, "{} charts have the name `{name}`", own.len());
        }
        let mut unknown = BTreeSet::new();
        for flow in flows {
            for (name, terms, how) in flow.blocks.values().flat_map(Block::names) {
                if program.is_place(&flow.figure, &name)
                    || program.charts.contains_key(&name)
                    || said.given.contains(&name)
                {
                    continue;
                }
                match terms {
                    0 => program.registers.insert(name),
                    1 if how != Use::Done => program.lists.insert(name),
                    _ => unknown.insert(format!("`{name}` in figure {}", flow.figure)),
                };
            }
        }
        // Two names of the text can be one in Lean.
        let own = (0..flows.len()).map(|i| program.name(i)).collect::<Result<Vec<_>>>()?;
        let twice = own.iter().enumerate().find(|(i, name)| own[..*i].contains(name));
        ensure!(twice.is_none(), "two charts would be `{}`", twice.map_or("", |(_, name)| name));
        // What is read has to be set somewhere, or somebody has to say that it is.
        ensure!(
            unknown.is_empty(),
            "nobody knows what these are: {}",
            unknown.into_iter().collect::<Vec<_>>().join(", ")
        );
        let both: Vec<&String> = program.registers.intersection(&program.lists).collect();
        ensure!(both.is_empty(), "these are numbers and lists: {both:?}");
        Ok(program)
    }

    /// The registers and lists that no chart sets: somebody gives them to the charts.
    pub fn given(&self) -> BTreeSet<&String> {
        let parameters: BTreeSet<String> =
            self.flows.iter().filter_map(|flow| parts(&flow.title).ok()).flat_map(|(_, own)| own).collect();
        let set: BTreeSet<String> = self
            .flows
            .iter()
            .flat_map(|flow| flow.blocks.values().flat_map(Block::names))
            .filter(|(.., how)| *how == Use::Set)
            .map(|(name, ..)| name)
            .chain(parameters)
            .collect();
        self.registers.iter().chain(&self.lists).filter(|name| !set.contains(*name)).collect()
    }

    fn is_place(&self, figure: &str, name: &str) -> bool {
        self.said.places.iter().any(|(own, figures)| own == name && is_among(figure, figures))
    }

    /// The chart that a name means in another one: where two have it, that of the same annex and way of coding, by the name in the list.
    fn chart(&self, from: &Flow, name: &str) -> Result<Option<usize>> {
        let Some(own) = self.charts.get(name) else { return Ok(None) };
        if let [one] = own[..] {
            return Ok(Some(one));
        }
        let space = |figure: &str| self.said.names.get(figure);
        let mut same = own.iter().filter(|i| space(&self.flows[**i].figure) == space(&from.figure));
        let one = same.next().with_context(|| {
            format!("figure {} calls `{name}`, and two charts have this name", from.figure)
        })?;
        ensure!(
            same.next().is_none(),
            "figure {} calls `{name}`, and two charts have this name",
            from.figure
        );
        Ok(Some(*one))
    }

    /// The name of a chart in Lean: that of the text, behind the way of coding where two charts have it.
    fn name(&self, i: usize) -> Result<String> {
        let flow = &self.flows[i];
        let own = lean(&parts(&flow.title)?.0);
        match self.said.names.get(&flow.figure) {
            Some(space) => Ok(format!("{space}.{own}")),
            None => Ok(own),
        }
    }

    /// The charts in an order in which each comes behind those that it calls.
    fn order(&self) -> Result<Vec<usize>> {
        let mut calls: Vec<BTreeSet<usize>> = Vec::new();
        for flow in self.flows {
            let mut own = BTreeSet::new();
            for (name, ..) in flow.blocks.values().flat_map(Block::names) {
                own.extend(self.chart(flow, &name)?);
            }
            calls.push(own);
        }
        let mut found: Vec<usize> = Vec::new();
        while found.len() < self.flows.len() {
            let is_next =
                |i: &usize| !found.contains(i) && calls[*i].iter().all(|other| found.contains(other));
            let next = (0..self.flows.len()).find(is_next).context("charts call each other in a circle")?;
            found.push(next);
        }
        Ok(found)
    }

    /// The module with the registers.
    pub fn registers(&self) -> Result<Module> {
        let about = "The variables of the flow charts in T.81, by their names there (§3.2). A list has a number for each index, or none where nobody has set one, and as many places as it can need.";
        let mut out = Module::new("Jpeg.Registers", "ITU-T T.81", about, &[]);
        let given = self.given();
        let mut body = "/-- The variables of the charts. -/\nstructure Registers where\n".to_string();
        for name in &self.registers {
            let how = match name.as_str() {
                // The charts define it so, and the list of symbols says something else (spec 066 DEC-8).
                "BPST" => {
                    "No chart sets it. The first byte of the coded data, as §D.1.7 and figure D.12 have it, though §3.2 has the byte before that."
                }
                _ if given.contains(name) => "No chart sets it.",
                _ => "",
            };
            if !how.is_empty() {
                body += &format!("  /-- {how} -/\n");
            }
            body += &format!("  {} : Int := 0\n", lean(name));
        }
        for name in &self.lists {
            if given.contains(name) {
                body += "  /-- No chart sets it. -/\n";
            }
            let value = match self.said.sizes.get(name) {
                Some(0) => "#[]".to_string(),
                Some(size) => format!(".replicate {size} none"),
                None => bail!("nobody says how many places the list {name} has"),
            };
            body += &format!("  {} : Array (Option Int) := {value}\n", lean(name));
        }
        out.put(&(body + "deriving Repr, Inhabited"));
        Ok(out)
    }

    /// The modules with the charts: those of the coders, and those that control a decoder and an encoder, which use what is written by hand for these.
    pub fn charts(&self) -> Result<Vec<Module>> {
        let mut all = Vec::new();
        let order = self.order()?;
        for part in &PARTS {
            let about = format!(
                "{}, each box by its number, which counts from the top of a figure to its bottom. A box gives the number of the next one.",
                part.about
            );
            let mut out = Module::new(part.name, "ITU-T T.81", &about, &[part.import]);
            out.put(&format!("open {}", part.open));
            let is_here = |figure: &str| {
                let is_of = |part: &Part| part.figures.iter().any(|own| is_among(figure, &[own.to_string()]));
                if part.figures.is_empty() { !PARTS.iter().any(is_of) } else { is_of(part) }
            };
            for i in order.iter().filter(|i| is_here(&self.flows[**i].figure)) {
                let flow = &self.flows[*i];
                out.put(&self.lean(*i).with_context(|| format!("figure {}", flow.figure))?);
            }
            all.push(out);
        }
        Ok(all)
    }

    fn lean(&self, i: usize) -> Result<String> {
        let flow = &self.flows[i];
        let (_, parameters) = parts(&flow.title)?;
        let is_number = flow.blocks.values().any(|block| matches!(block, Block::End(Some(End::Return(_)))));
        let own: String = parameters.iter().map(|name| format!(" ({} : Int)", lean(name))).collect();
        let given: Vec<String> = parameters.iter().map(|name| lean(name)).collect();
        let first = if given.is_empty() {
            String::new()
        } else {
            format!(" do\n  registers fun r => {{ r with {} }}\n ", given.join(", "))
        };
        let mut text = format!(
            "/-- Figure {}. -/\ndef {}{own} : M {} :={first} chart {} fun",
            flow.figure,
            self.name(i)?,
            if is_number { "Int" } else { "Unit" },
            flow.first
        );
        for (number, block) in &flow.blocks {
            let mut lines = Lines { program: self, flow, lines: Vec::new(), count: 0 };
            lines.block(block).with_context(|| format!("box {number}"))?;
            match &lines.lines[..] {
                [one] => {
                    text += &format!("\n  | {number} => {}{one}", if one.contains('←') { "do " } else { "" })
                }
                all => {
                    text += &format!("\n  | {number} => do");
                    all.iter().for_each(|line| text += &format!("\n    {line}"));
                }
            }
        }
        text += "\n  | _ => nowhere";
        Ok(text)
    }
}

/// The lines of a box.
struct Lines<'a> {
    program: &'a Program<'a>,
    flow: &'a Flow,
    lines: Vec<String>,
    /// How many numbers have been asked for before a formula.
    count: usize,
}

impl Lines<'_> {
    fn block(&mut self, block: &Block) -> Result<()> {
        match block {
            Block::Steps(steps, _, next) => {
                steps.iter().try_for_each(|step| self.step(step))?;
                self.lines.push(format!("goto {next}"));
            }
            Block::Question(term, no, yes) => {
                let term = self.term(term)?;
                self.lines.push(format!("goto (if {term} then {yes} else {no})"));
            }
            Block::End(None) => self.lines.push("done ()".to_string()),
            Block::End(Some(End::Return(term))) => {
                let term = self.term(term)?;
                self.lines.push(format!("done {}", inside(&term)));
            }
            Block::End(Some(End::Other(step))) => {
                self.step(step)?;
                self.lines.push("nowhere".to_string());
            }
        }
        // A formula reads the registers as they are when it is its turn.
        for line in &mut self.lines {
            if line.contains("r.") && !line.contains("fun r") {
                *line = line
                    .replace("goto (if ", "goto (← ask fun r => if ")
                    .replace("done (", "done (← ask fun r => ");
                if let Some(value) = line.strip_prefix("done r.") {
                    *line = format!("done (← ask fun r => r.{value})");
                }
            }
        }
        Ok(())
    }

    fn step(&mut self, step: &Step) -> Result<()> {
        match step {
            Step::Set(name, term) => {
                let value = self.term(term)?;
                match name {
                    Term::Name(name) if self.program.is_place(&self.flow.figure, name) => {
                        let value = self.asked(&value);
                        self.lines.push(format!("{}.put {value}", lean(name)));
                    }
                    Term::Name(name) => {
                        let value = self.cut(name, &value);
                        self.lines.push(format!("registers fun r => {{ r with {} := {value} }}", lean(name)));
                    }
                    Term::Of(name, terms) => {
                        let [index] = &terms[..] else { bail!("`{name}` has {} indexes", terms.len()) };
                        if let Term::Range(first, last) = index {
                            let (first, last) = (self.term(first)?, self.term(last)?);
                            self.lines.push(format!(
                                "registers fun r => {{ r with {0} := r.{0}.fill {first} {last} {1} }}",
                                lean(name),
                                inside(&value)
                            ));
                            return Ok(());
                        }
                        let index = self.term(index)?;
                        if self.program.is_place(&self.flow.figure, name) {
                            let (index, value) = (self.asked(&index), self.asked(&value));
                            self.lines.push(format!("{}.put {index} {value}", lean(name)));
                        } else {
                            let index = self.asked(&index);
                            self.lines.push(format!(
                                "keep \"{0}\" (·.{0}) {index} fun r put => {{ r with {0} := put r.{0} {1} }}",
                                lean(name),
                                inside(&value)
                            ));
                        }
                    }
                    other => bail!("`{other}` is no place for a number"),
                }
            }
            Step::Do(term) => {
                let (name, terms) = match term {
                    Term::Name(name) => (name, &[][..]),
                    Term::Of(name, terms) => (name, &terms[..]),
                    other => bail!("`{other}` does nothing"),
                };
                let call =
                    self.call(name, terms)?.with_context(|| format!("nobody knows how to do `{term}`"))?;
                self.lines.push(call);
            }
        }
        Ok(())
    }

    /// A number that is as large as the register that it is for.
    fn cut(&self, name: &str, value: &str) -> String {
        let bits = self
            .program
            .said
            .bits
            .iter()
            .find(|(own, _, figures)| own == name && is_among(&self.flow.figure, figures));
        match bits {
            Some((_, count, _)) => format!("{} % 2 ^ {count}", inside(value)),
            None => value.to_string(),
        }
    }

    /// A formula as an argument: what it reads of the registers is asked for.
    fn asked(&self, term: &str) -> String {
        if term.contains("r.") { format!("(← ask fun r => {term})") } else { inside(term) }
    }

    /// The call of a chart, or of something that the machine has.
    fn call(&mut self, name: &str, terms: &[Term]) -> Result<Option<String>> {
        let own = match self.program.chart(self.flow, name)? {
            Some(i) => {
                let (_, parameters) = parts(&self.program.flows[i].title)?;
                ensure!(
                    parameters.len() == terms.len(),
                    "`{name}` has {} parameters, and not {}",
                    parameters.len(),
                    terms.len()
                );
                self.program.name(i)?
            }
            None if self.program.said.given.contains(name) => lean(name),
            None => return Ok(None),
        };
        let terms: Vec<String> =
            terms.iter().map(|term| self.term(term).map(|term| self.asked(&term))).collect::<Result<_>>()?;
        Ok(Some([vec![own], terms].concat().join(" ")))
    }

    /// Asks for a number first, and gives the name that it has then.
    fn first(&mut self, call: String) -> String {
        self.count += 1;
        let name = format!("x{}", self.count);
        self.lines.push(format!("let {name} ← {call}"));
        name
    }

    /// A formula, which reads the registers `r` and the numbers that were asked for before it.
    fn term(&mut self, term: &Term) -> Result<String> {
        Ok(match term {
            Term::Name(name) if self.program.is_place(&self.flow.figure, name) => {
                self.first(format!("{}.now", lean(name)))
            }
            Term::Name(name) => match self.call(name, &[])? {
                Some(call) => self.first(call),
                None => format!("r.{}", lean(name)),
            },
            Term::Number(number) => number.to_string(),
            Term::Hex(digits) => format!("0x{digits}"),
            Term::Of(name, terms) => match self.call(name, terms)? {
                Some(call) => self.first(call),
                None => {
                    let [index] = &terms[..] else { bail!("`{name}` has {} indexes", terms.len()) };
                    let index = self.term(index)?;
                    let index = self.asked(&index);
                    if self.program.is_place(&self.flow.figure, name) {
                        self.first(format!("{}.now {index}", lean(name)))
                    } else {
                        self.first(format!("look \"{0}\" (·.{0}) {index}", lean(name)))
                    }
                }
            },
            Term::Range(..) => bail!("`{term}` stands for several numbers"),
            Term::Two(a, sign, b) => {
                let (a, b) = (self.term(a)?, self.term(b)?);
                match sign {
                    Sign::Less => format!("{a} < {b}"),
                    Sign::Greater => format!("{a} > {b}"),
                    Sign::AtLeast => format!("{a} ≥ {b}"),
                    Sign::Equal => format!("{a} = {b}"),
                    Sign::Or => format!("either {} {}", inside(&a), inside(&b)),
                    Sign::And => format!("both {} {}", inside(&a), inside(&b)),
                    Sign::Plus => format!("{a} + {b}"),
                    Sign::Minus => format!("{a} - {b}"),
                    Sign::Times => format!("{a} * {b}"),
                    Sign::Modulo => format!("{a} % {b}"),
                }
            }
            Term::Shift(is_left, what, far) => {
                let (what, far) = (self.term(what)?, self.term(far)?);
                format!("({} {} {})", if *is_left { "SLL" } else { "SRL" }, inside(&what), inside(&far))
            }
            Term::Minus(term) => format!("(-{})", inside(&self.term(term)?)),
            Term::Inside(term) => format!("({})", self.term(term)?),
            Term::Size(term) => {
                format!("|{}|", self.term(term)?).replacen('|', "(size (", 1).replacen('|', "))", 1)
            }
            Term::Power(base, exponent) => {
                format!("(power {} {})", inside(&self.term(base)?), inside(&self.term(exponent)?))
            }
            Term::LowestBit(term) => format!("({} % 2)", inside(&self.term(term)?)),
        })
    }
}

/// A term as an argument.
fn inside(term: &str) -> String {
    let is_whole = term.starts_with('(') && term.ends_with(')') && {
        let mut depth = 0;
        term.char_indices().all(|(i, c)| {
            depth += i32::from(c == '(') - i32::from(c == ')');
            depth > 0 || i + 1 == term.len()
        })
    };
    if is_whole || !term.contains(' ') && !term.starts_with('-') {
        term.to_string()
    } else {
        format!("({term})")
    }
}

#[cfg(test)]
mod tests {
    use super::super::flow::Words;
    use super::*;

    fn flows(charts: &[(&str, &[&str])]) -> Vec<Flow> {
        let words = Words::read("").unwrap();
        let read = |(figure, lines): &(&str, &[&str])| {
            let lines: Vec<String> = lines.iter().map(|line| line.to_string()).collect();
            Flow::read(figure, &lines, &words).unwrap()
        };
        charts.iter().map(read).collect()
    }

    /// The charts as Lean, without their heads, or why there are none.
    fn lean_of(charts: &[(&str, &[&str])], said: &str) -> Result<String> {
        let (flows, said) = (flows(charts), Said::read(said).unwrap());
        let module = Program::of(&flows, &said)?.charts()?.remove(0);
        Ok(module
            .file()
            .1
            .split_once("open Images.Jpeg\n\n")
            .unwrap()
            .1
            .replace("\nend Images.Gen.Jpeg\n", ""))
    }

    /// spec 066 FR3, FR18: a box is a line of Lean for each of its steps. A list is asked for its number before the formula that needs it, a chart is a call, and
    /// what has so many bits is cut.
    #[test]
    fn boxes_are_lines_of_lean() {
        let sum: &[&str] = &[
            "0 end: Sum_to(N) → 1",
            "1 step: A = L(N) + 1 / L(K,...,N) = 0 → 2",
            "2 question: A > |K| → No 1, Yes 3",
            "3 call: L(K + 1) = Next_two → 4",
            "4 end: Done →",
        ];
        let two: &[&str] = &["0 end: Next_two → 1", "1 end: Return 2^{N} →"];
        let sum: Vec<String> = sum.iter().map(|line| line.replace(" → No", " / ? → No")).collect();
        let sum: Vec<&str> = sum.iter().map(String::as_str).collect();
        let expected = "/-- Figure A.2. -/\ndef Next_two : M Int := chart 1 fun\n  | 1 => do done (← ask fun r => power 2 r.N)\n  | _ => nowhere\n\n\
             /-- Figure A.1. -/\ndef Sum_to (N : Int) : M Unit := do\n  registers fun r => { r with N }\n  chart 1 fun\n  | 1 => do\n    \
             let x1 ← look \"L\" (·.L) (← ask fun r => r.N)\n    registers fun r => { r with A := (x1 + 1) % 2 ^ 8 }\n    \
             registers fun r => { r with L := r.L.fill r.K r.N 0 }\n    goto 2\n  | 2 => do goto (← ask fun r => if r.A > (size (r.K)) then 3 else 1)\n  \
             | 3 => do\n    let x1 ← Next_two\n    keep \"L\" (·.L) (← ask fun r => r.K + 1) fun r put => { r with L := put r.L x1 }\n    goto 4\n  | 4 => done ()\n  \
             | _ => nowhere\n";
        assert_eq!(lean_of(&[("A.1", &sum), ("A.2", two)], "bits A 8 A.1-3").unwrap(), expected);
    }

    /// spec 066 FR18: a name that nobody has set or given, and one that stands for two charts, are refused.
    #[test]
    fn names_have_one_meaning() {
        let one: &[&str] = &["0 end: First_one → 1", "1 step: A = 1 → 2", "2 end: Done →"];
        let calls: &[&str] = &["0 end: Next_two → 1", "1 call: First_one → 2", "2 end: Done →"];
        let told =
            |charts: &[(&str, &[&str])], said: &str| format!("{:#}", lean_of(charts, said).unwrap_err());
        assert_eq!(told(&[("A.1", one), ("B.1", one)], ""), "2 charts have the name `First_one`");
        let spaces = "space A.1 A\nspace B.1 B\nspace B.2 B";
        let all: &[(&str, &[&str])] = &[("A.1", one), ("B.1", one), ("B.2", calls)];
        assert!(
            lean_of(all, spaces)
                .unwrap()
                .contains("def B.Next_two : M Unit := chart 1 fun\n  | 1 => do\n    B.First_one\n")
        );
        assert_eq!(
            told(all, "space A.1 A\nspace B.1 B"),
            "figure B.2 calls `First_one`, and two charts have this name"
        );
        assert_eq!(
            told(&[("A.1", one), ("A.2", one)], "space A.1 A\nspace A.2 A"),
            "two charts would be `A.First_one`"
        );
        let does: &[&str] = &["0 end: First_one → 1", "1 call: Do_it(A) → 2", "2 end: Done →"];
        assert_eq!(told(&[("A.1", does)], ""), "nobody knows what these are: `Do_it` in figure A.1");
        assert!(
            lean_of(&[("A.1", does)], "given Do_it").unwrap().contains("    Do_it (← ask fun r => r.A)\n")
        );
        let circle: &[&str] = &["0 end: First_one → 1", "1 call: Next_two → 2", "2 end: Done →"];
        assert_eq!(told(&[("A.1", circle), ("A.2", calls)], ""), "charts call each other in a circle");
    }
}
