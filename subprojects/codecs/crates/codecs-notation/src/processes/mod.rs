//! The processes that a text describes in words, as functions of its own notation. The words are read by `words`, and what they mean is here: a
//! sentence is a statement, a list under it is what it speaks of, and a piece of pseudo-code stands where its sentence says.

pub mod functions;
pub mod meaning;
mod signatures;
mod steps;
mod symbols;
mod tree;
pub mod trees;

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result, ensure};

use crate::columns;
use crate::markdown::{Kind, Section};
use crate::processes::signatures::{Signature, about, is_process, name_of, named, names_one};
use crate::processes::steps::{Steps, does, first_told, is_open, name_outputs};
use crate::processes::tree::{Node, nodes};
use crate::read::Read;
use crate::readings::{Reading, Readings};
use crate::scopes::{self, Routine};
use crate::spec::{Spec, Symbols};
use crate::tree::{Expr, Function, Item, Stmt};
use crate::words::phrases::Phrases;
use crate::words::{self, Paragraph};

/// A table that words define by those that are there: `T[ x ]` as four times `S[ x ]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Made {
    pub section: String,
    pub name: String,
    pub index: String,
    pub value: Expr,
}

/// The first place of some steps that was not read, if there is one.
pub fn first_open(steps: &[Stmt]) -> Option<Stmt> {
    let mut found = None;
    steps.iter().for_each(|step| {
        step.walk(&mut |one| {
            if found.is_none() && is_open(one) {
                found = Some(one.clone());
            }
        });
    });
    found
}

/// What is made of the words of a text.
#[derive(Debug, Default)]
pub struct Processes {
    pub routines: Vec<Routine>,
    pub tables: Vec<Made>,
    /// The calls that start a process.
    pub calls: BTreeMap<String, String>,
    /// What was done with each paragraph, by its section and number.
    pub states: BTreeMap<(String, usize), State>,
    /// The pieces of pseudo-code that stand between the words of a process, and the tables that say what a variable is.
    pub pieces: BTreeSet<(String, usize)>,
    pub choices: BTreeSet<(String, usize)>,
    /// The paragraphs that end with a head under which nothing stands, or something that was not read.
    pub hollow: BTreeSet<(String, usize)>,
    /// What is done behind the syntax tables, by the sections that say what their elements mean.
    pub behind: BTreeMap<String, Vec<Stmt>>,
    /// What to look at: inputs that are taken by their names.
    pub notes: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum State {
    /// A sentence that was read, or an input, an output, a call.
    Read,
    /// It says nothing about what is done.
    Remark,
    /// By hand (`readings`).
    ByHand,
    /// What streams have to keep to, and nothing looks after yet.
    Requires,
    Open(String),
    /// `marks.txt` or `checks.txt` says what makes it true.
    Elsewhere,
}

/// Names that a text speaks of together, `each CDF array`, and whether each is an array.
pub type Sets = BTreeMap<String, Vec<(String, bool)>>;

/// What is made of one text, and of the section whose words are read.
struct Reader<'a> {
    spec: &'a Spec,
    readings: &'a Readings,
    phrases: &'a Phrases,
    signatures: BTreeMap<String, Signature>,
    section: String,
    /// The variables that are of the process alone.
    own: BTreeSet<String>,
    /// What is written back where the process ends: for what is a reference to something else.
    back: Vec<Stmt>,
    states: BTreeMap<(String, usize), State>,
    pieces: BTreeSet<(String, usize)>,
    choices: BTreeSet<(String, usize)>,
    hollow: BTreeSet<(String, usize)>,
    notes: Vec<String>,
    sets: Sets,
    /// The arrays of which it is asked whether something has been written there for this frame.
    of_frame: BTreeSet<String>,
}

pub fn processes(
    spec: &Spec,
    sections: &[Section],
    pieces: &[Read],
    readings: &Readings,
) -> Result<Processes> {
    let is_read = |own: &&Section| {
        own.number.split('.').next().is_some_and(|own| spec.chapters.contains(&own))
            && !own.is_informative(sections)
    };
    let phrases = readings.phrases(sections)?;
    let mut trees: Vec<(&Section, Vec<Node>)> = Vec::new();
    for section in sections.iter().filter(is_read) {
        trees.push((section, nodes(section, pieces, readings, &phrases)?));
    }
    let mut reader = Reader {
        spec,
        readings,
        phrases: &phrases,
        signatures: BTreeMap::new(),
        section: String::new(),
        own: BTreeSet::new(),
        back: vec![],
        states: BTreeMap::new(),
        pieces: BTreeSet::new(),
        choices: BTreeSet::new(),
        hollow: BTreeSet::new(),
        notes: vec![],
        sets: Sets::new(),
        of_frame: BTreeSet::new(),
    };
    for (section, nodes) in &trees {
        if !matches!(&spec.symbols, Symbols::Trees(own) if own.has(&section.number))
            && (is_process(sections, section) || readings.is_process(&section.number))
            && !readings.is_no_process(&section.number)
            && !nodes.is_empty()
        {
            let own = reader.signature(section, nodes);
            reader.signatures.insert(section.number.clone(), own);
        }
    }
    let mut routines = Vec::new();
    let calls = reader.functions(&trees, pieces, &mut routines)?;
    for (section, nodes) in &trees {
        reader.section.clone_from(&section.number);
        if reader.signatures.contains_key(&section.number) {
            routines.push(reader.process(section, nodes, pieces)?);
        }
        if matches!(spec.symbols, Symbols::Section(own) if section.number == own) {
            routines.extend(reader.symbols(nodes)?);
        }
    }
    let mut behind = BTreeMap::new();
    let meant = sections.iter().filter_map(|own| (spec.semantics)(&own.number));
    let meant: BTreeSet<String> = meant.chain(readings.all_behind().cloned()).collect();
    for (section, nodes) in trees.iter().filter(|(own, _)| meant.contains(&own.number)) {
        reader.section.clone_from(&section.number);
        behind.insert(section.number.clone(), reader.behind(nodes)?);
    }
    if let Symbols::Trees(own) = &spec.symbols {
        let nodes = trees.iter().map(|(section, nodes)| (&*section.number, &**nodes)).collect();
        routines.extend(reader.trees(own, sections, &nodes)?);
    }
    // Where it is asked whether a value was given in this frame, the values are forgotten where a frame ends: in the process that a call to this
    // function starts.
    if let Some(last) = calls.get(spec.frame_ends)
        && let Some(own) = routines.iter_mut().find(|own| own.function.name == *last)
    {
        own.function.body.extend(reader.of_frame.iter().map(|name| Stmt::Forget(Expr::Name(name.clone()))));
    }
    // What is defined by hand, or says nothing, can stand where no process is.
    for place @ (section, number) in readings.places() {
        let own = sections.iter().find(|own| own.number == *section);
        let all = [Kind::Prose, Kind::Code, Kind::Syntax, Kind::Table];
        let kinds = if spec.counts_together { &all[..] } else { &all[..1] };
        let is_there = own.is_some_and(|own| own.numbered(kinds).any(|(at, _)| at == *number));
        ensure!(is_there, "`readings.txt` has {section} {number}, and no paragraph has this number");
        let state = match readings.of(section, *number) {
            Some(Reading::Defines(..)) => State::ByHand,
            Some(Reading::Remark) => State::Remark,
            Some(Reading::Elsewhere) => State::Elsewhere,
            _ => continue,
        };
        reader.states.entry(place.clone()).or_insert(state);
    }
    let known: BTreeMap<String, Vec<String>> =
        routines.iter().map(|own| (own.function.name.clone(), own.outputs.clone())).collect();
    let outputs = |name: &str| known.get(name).cloned().unwrap_or_default();
    routines.iter_mut().flat_map(|own| &mut own.function.body).for_each(|own| name_outputs(own, &outputs));
    let tables = reader.tables(sections)?;
    let Reader { states, pieces, choices, hollow, notes, .. } = reader;
    Ok(Processes { routines, tables, calls, states, pieces, choices, hollow, behind, notes })
}

/// The arrays of probabilities, which the functions give their first values that begin with `init_`, and the syntax elements of film grain.
fn sets(spec: &Spec, routines: &[Routine], pieces: &[Read]) -> Sets {
    let mut cdfs: Vec<(String, bool)> = Vec::new();
    let is_first =
        |own: &&Routine| own.function.name.starts_with("init_") && own.function.name.ends_with("_cdfs");
    for step in routines.iter().filter(is_first).flat_map(|own| &own.function.body) {
        step.walk(&mut |step| {
            if let Stmt::Set(to, _, _) = step
                && let Some(name) = to.base().filter(|name| name.ends_with("Cdf"))
            {
                cdfs.push((name.to_string(), true));
            }
        });
    }
    let mut grain: Vec<(String, bool)> = Vec::new();
    for item in pieces.iter().flat_map(|piece| &piece.items) {
        let Item::Function(own) = item else { continue };
        for step in own.body.iter().filter(|_| own.name == "film_grain_params") {
            step.walk(&mut |step| {
                if let Stmt::Read(element, _) = step
                    && let Some(name) = element.base()
                {
                    grain.push((name.to_string(), matches!(element, Expr::At(..))));
                }
            });
        }
    }
    let unique = |mut all: Vec<(String, bool)>| {
        let mut seen = BTreeSet::new();
        all.retain(|(name, _)| seen.insert(name.clone()));
        all
    };
    let mut all = BTreeMap::from([("$cdf".to_string(), unique(cdfs)), ("$grain".to_string(), unique(grain))]);
    let items = |is_it: &dyn Fn(&Read) -> bool| {
        let own = pieces.iter().filter(|own| is_it(own));
        own.flat_map(|own| own.items.clone()).collect::<Vec<_>>()
    };
    if let Some(section) = spec.first_values {
        let own = items(&|own| own.section == section);
        let own =
            own.iter().filter_map(|item| Some((item.name()?.strip_prefix("default_")?.to_string(), true)));
        all.insert("$probs".into(), own.collect());
    }
    if let Some((section, piece)) = spec.arrays {
        let own = items(&|own| own.section == section && own.piece == piece);
        let own = own.iter().filter_map(|item| match item {
            Item::Value(own) => Some((own.base()?.to_string(), true)),
            _ => None,
        });
        all.insert("$counts".into(), own.collect());
    }
    all
}

impl<'a> Reader<'a> {
    /// What is said by hand about a paragraph.
    fn by_hand(&self, node: &Node) -> Option<&'a Reading> {
        let has_own = node.is_words() || self.spec.counts_together;
        if has_own { self.readings.of(&self.section, node.number) } else { None }
    }
}

impl Reader<'_> {
    fn state(&mut self, number: usize, state: State) {
        let own = self.states.entry((self.section.clone(), number)).or_insert(State::Read);
        if !matches!(own, State::Open(_)) {
            *own = state;
        }
    }

    fn signature(&mut self, section: &Section, nodes: &[Node]) -> Signature {
        let (mut inputs, mut outputs) = (Vec::new(), Vec::new());
        self.section.clone_from(&section.number);
        for node in nodes {
            for (is_input, to) in [(true, &mut inputs), (false, &mut outputs)] {
                let Some(rest) = about(node.signs(), is_input, self.phrases) else { continue };
                if rest.last().is_none_or(|sign| sign.text == ":") {
                    for child in &node.children {
                        if names_one(child.signs(), is_input) {
                            to.extend(named(child.signs()));
                        }
                        self.state(child.number, State::Read);
                    }
                }
                if names_one(rest, is_input) {
                    to.extend(named(rest));
                }
                self.state(node.number, State::Read);
            }
        }
        // What begins with a capital letter is there for all, and no input.
        inputs.retain(|own: &String| own.starts_with(|c: char| c.is_ascii_lowercase()));
        let mut seen = BTreeSet::new();
        outputs.retain(|own| seen.insert(own.clone()));
        Signature { name: name_of(&section.number), inputs, outputs }
    }

    /// The functions that words define, and those that are defined by hand. Gives the calls that start processes.
    fn functions(
        &mut self,
        trees: &[(&Section, Vec<Node>)],
        pieces: &[Read],
        routines: &mut Vec<Routine>,
    ) -> Result<BTreeMap<String, String>> {
        let mut defined: BTreeSet<String> = BTreeSet::new();
        // How a symbol is read, and a number of such, is said in words alone.
        let mut called: BTreeSet<String> = ["read_symbol", "read_literal"].map(str::to_string).into();
        for item in pieces.iter().flat_map(|piece| &piece.items) {
            if let Item::Function(own) = item {
                defined.insert(own.name.clone());
            }
            functions::calls_of(item, &mut called);
        }
        let missing =
            called.difference(&defined).filter(|name| !scopes::is_built_in(name)).cloned().collect();
        let calls = self.starts(trees, &missing)?;
        for (section, nodes) in trees {
            self.section.clone_from(&section.number);
            for own in self.definitions(section, nodes, &defined)? {
                defined.insert(own.function.name.clone());
                routines.push(own);
            }
        }
        for own in self.readings.calls() {
            let section = trees.iter().map(|(section, _)| *section).find(|one| one.number == own.section);
            let section = section.with_context(|| format!("no section {}", own.section))?;
            let table = section.with(&[Kind::Table], own.table).context("no such table")?;
            let function = columns::calls(table, own.value, own.call, &own.name)?;
            let kind = scopes::Kind::Code;
            let section = own.section.clone();
            routines.push(Routine {
                section,
                function,
                first: 0,
                outputs: vec![],
                own: BTreeSet::new(),
                kind,
            });
        }
        self.sets = sets(self.spec, routines, pieces);
        for (section, function) in self.readings.defined(&self.sets)? {
            ensure!(defined.insert(function.name.clone()), "{section}: {} is defined twice", function.name);
            let kind = scopes::Kind::Code;
            routines.push(Routine {
                section,
                function,
                first: 0,
                outputs: vec![],
                own: BTreeSet::new(),
                kind,
            });
        }
        Ok(calls)
    }

    /// What the semantics of a syntax table do: they give variables their values. A sentence that is not read says what something means; it is open, and nothing waits
    /// for it.
    fn behind(&mut self, nodes: &[Node]) -> Result<Vec<Stmt>> {
        self.own.clear();
        self.back.clear();
        let mut steps = Steps::default();
        self.list(nodes, &mut steps)?;
        Ok(steps.all.into_iter().filter(|own| !is_open(own)).collect())
    }

    fn process(&mut self, section: &Section, nodes: &[Node], pieces: &[Read]) -> Result<Routine> {
        let own = self.signatures[&section.number].clone();
        self.own = self.readings.own(&section.number);
        self.back.clear();
        let mut steps = Steps::default();
        self.list(nodes, &mut steps)?;
        let mut body = steps.all;
        first_told(&mut body);
        let functions = pieces.iter().filter(|one| one.section == section.number).flat_map(|one| &one.items);
        let functions: Vec<&Function> = functions
            .filter_map(|item| match item {
                Item::Function(function) => Some(function),
                _ => None,
            })
            .collect();
        // A process that is given as one function is that function.
        if let ([function, ..], true) = (&functions[..], body.is_empty())
            && function.parameters == own.inputs
        {
            let inputs = function.parameters.iter().cloned().map(Expr::Name).collect();
            body.push(Stmt::Return(Some(Expr::Call(function.name.clone(), inputs))));
        }
        let mut written = BTreeSet::new();
        let mut gives = false;
        for step in &body {
            step.walk(&mut |one| match one {
                Stmt::Set(to, ..) => written.extend(to.base().map(str::to_string)),
                Stmt::Invoke(_, _, outputs) => {
                    written.extend(outputs.iter().filter_map(|own| own.to.base()).map(str::to_string));
                }
                Stmt::Return(Some(_)) => gives = true,
                _ => {}
            });
        }
        let mut outputs: Vec<String> =
            own.outputs.into_iter().filter(|name| written.contains(name)).collect();
        body.extend(std::mem::take(&mut self.back).into_iter().filter(does));
        if gives {
            // What it gives back in one place it gives back in all.
            if let [one] = &outputs[..] {
                body.push(Stmt::Return(Some(Expr::Name(one.clone()))));
            }
            outputs.clear();
        }
        Ok(Routine {
            section: section.number.clone(),
            first: 0,
            function: Function { name: own.name, parameters: own.inputs, body },
            outputs,
            own: self.own.clone(),
            kind: scopes::Kind::Process,
        })
    }

    fn tables(&mut self, sections: &[Section]) -> Result<Vec<Made>> {
        let mut all = Vec::new();
        for section in sections.iter().filter(|own| own.number.starts_with(self.spec.tables)) {
            self.section.clone_from(&section.number);
            for (number, block) in section.numbered(&[Kind::Prose]) {
                let paragraph = Paragraph::cut(&block.source, block.line)?;
                if let Some((name, index, value)) = words::made(paragraph.signs()) {
                    self.state(number, State::Read);
                    all.push(Made { section: section.number.clone(), name, index, value });
                }
            }
        }
        Ok(all)
    }
}

#[cfg(test)]
mod tests;
