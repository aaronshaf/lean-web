//! The modules of AV1's specification: what its sections define in its notation, each section of the second level in a module of its own.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use anyhow::{Context as _, Result, ensure};

use crate::constants::{self, Constant};
use crate::lean;
use crate::markdown::{self, Section};
use crate::processes::{self, Made, Processes, State};
use crate::read::{self, Open, Read};
use crate::readings::Readings;
use crate::scopes::{self, Routine, Scopes};
use crate::sizes;
use crate::tree::{Expr, Item, Stmt};

/// How the modules are called, and how the text is in citations.
const NAME: &str = "Av1";

pub struct Text {
    pub sections: Vec<Section>,
    pub pieces: Vec<Read>,
    pub open: Vec<Open>,
    pub constants: Vec<Constant>,
    /// What its words say.
    pub processes: Processes,
    pub readings: Readings,
}

/// Read the text in this directory.
pub fn read(directory: &Path) -> Result<Text> {
    let sections = markdown::sections(directory)?;
    markdown::check(&sections, directory)?;
    let (pieces, open) = read::pieces(&sections)?;
    let constants = constants::constants(&sections)?;
    let readings = Readings::load()?;
    let processes = processes::processes(&sections, &pieces, &readings)?;
    Ok(Text { sections, pieces, open, constants, processes, readings })
}

/// Names in capitals that no table of the text has, by their sections: VBI is an array, one is a slip for another name, and the others are answers
/// of the model of decoders that have no numbers.
const WITHOUT_NUMBER: &[(&str, &str)] = &[
    ("E.4.6", "INTRA_ONLY"),
    ("E.5.1", "VBI"),
    ("E.5.2", "DECODE_BUFFER_AVAILABLE_LATE"),
    ("E.5.2", "DECODE_EXISTING_FRAME_BUF_EMPTY"),
    ("E.5.2", "DECODE_FRAME_BUF_UNAVAILABLE"),
    ("E.5.2", "DISPLAY_FRAME_LATE"),
    ("E.5.2", "VBI"),
];

impl Text {
    /// Refuse a name in capitals that is used and that no table gives a number: `constants` would have passed over it.
    pub fn check_names(&self) -> Result<()> {
        let known: BTreeSet<&str> = self.constants.iter().map(|own| &*own.name).collect();
        let is_capital =
            |name: &str| constants::is_constant(name) && !name.contains(|c: char| c.is_ascii_lowercase());
        let mut missing: BTreeSet<(&str, String)> = BTreeSet::new();
        for piece in &self.pieces {
            let mut look = |own: &Expr| {
                own.walk(&mut |one| {
                    if let Expr::Name(name) = one
                        && is_capital(name)
                        && !known.contains(&**name)
                    {
                        missing.insert((&piece.section, name.clone()));
                    }
                });
            };
            for item in &piece.items {
                match item {
                    Item::Function(function) => {
                        let mut step = |step: &Stmt| step.expressions().into_iter().for_each(&mut look);
                        function.body.iter().for_each(|own| own.walk(&mut step));
                    }
                    Item::Table(_, sizes, values) => sizes.iter().chain([values]).for_each(&mut look),
                    Item::Step(own) => {
                        own.walk(&mut |step| step.expressions().into_iter().for_each(&mut look))
                    }
                    Item::Value(own) => look(own),
                }
            }
        }
        let meant = WITHOUT_NUMBER.iter().map(|&(section, name)| (section, name.to_string())).collect();
        ensure!(missing == meant, "the names without a number are {missing:?}");
        Ok(())
    }

    /// Refuse a table that has another number of values than its sizes say, but for one whose sizes are variables.
    pub fn check_sizes(&self) -> Result<usize> {
        let constants = self.constants.iter().map(|own| (&*own.name, &own.value)).collect();
        let mut count = 0;
        for piece in &self.pieces {
            for item in &piece.items {
                if let Item::Table(name, sizes, own) = item {
                    sizes::check(name, sizes, own, &constants).with_context(|| piece.place.clone())?;
                    count += 1;
                }
            }
        }
        Ok(count)
    }

    /// Its functions, to run: but for those that say how a decoder is judged (Annex E), and the one that says how two tables belong together.
    pub fn routines(&self) -> Result<Vec<Routine>> {
        let mut all = Vec::new();
        for piece in self.pieces.iter().filter(|own| !own.section.starts_with("E.") && own.section != "9.2") {
            for item in &piece.items {
                if let Item::Function(function) = item {
                    let mut function = function.clone();
                    let first = self.readings.first(&function.name)?;
                    let count = first.len();
                    function.body.splice(0..0, first);
                    all.push(Routine {
                        section: piece.section.clone(),
                        first: count,
                        function,
                        outputs: vec![],
                        own: BTreeSet::new(),
                        kind: scopes::Kind::Code,
                    });
                }
            }
        }
        all.extend(self.processes.routines.iter().cloned());
        Ok(all)
    }

    /// The size and the values of the tables that words define by others: each has the size of the first one that its formula looks into.
    fn made(&self) -> Result<Vec<(&Made, Expr, Expr)>> {
        let constants = self.constants.iter().map(|own| (&*own.name, &own.value)).collect();
        let items = || self.pieces.iter().flat_map(|piece| &piece.items);
        let mut all = Vec::new();
        for own in &self.processes.tables {
            let mut size = None;
            own.value.walk(&mut |one| {
                if let Expr::At(table, _) = one {
                    let sizes = items().find_map(|item| match item {
                        Item::Table(name, sizes, _) if Some(&**name) == table.base() => sizes.first(),
                        _ => None,
                    });
                    size = size.or(sizes);
                }
            });
            let size = size.with_context(|| format!("{} has no size", own.name))?;
            let count = sizes::value(size, &constants)?;
            let values = (0..count).map(|at| put(&own.value, &own.index, &Expr::Number(at.to_string())));
            all.push((own, size.clone(), Expr::List(values.collect(), false)));
        }
        Ok(all)
    }

    /// What is not read, and what does not fit: paragraphs of processes, and names.
    pub fn open(&self) -> Result<Vec<String>> {
        let mut all = Vec::new();
        for ((section, number), state) in &self.processes.states {
            if let State::Open(why) = state {
                all.push(format!("{section} {number}: {why}"));
            }
        }
        for place in self.readings.places().filter(|place| !self.processes.states.contains_key(place)) {
            all.push(format!("{} {}: `readings.txt` has it, and nothing is read there", place.0, place.1));
        }
        let scopes = self.scopes(&self.routines()?)?;
        all.extend(scopes.problems);
        // What nobody writes a decoder has to have from the start.
        let is_given = |name: &String| self.readings.given().iter().any(|(own, _)| own == name);
        let unwritten = scopes.unwritten.iter().filter(|(name, _)| !is_given(name));
        all.extend(unwritten.map(|(name, by)| format!("{by} reads {name}, which nobody writes")));
        Ok(all)
    }

    pub fn scopes(&self, routines: &[Routine]) -> Result<Scopes> {
        let items = self.pieces.iter().flat_map(|piece| &piece.items);
        let tables = items.filter_map(|item| match item {
            Item::Table(name, sizes, _) if is_table(name) => Some((&**name, sizes.len())),
            _ => None,
        });
        let made = self.processes.tables.iter().map(|own| (&*own.name, 1));
        let names = scopes::Names {
            tables: tables.chain(made).collect(),
            constants: self.constants.iter().map(|own| &*own.name).collect(),
            calls: self.processes.calls.iter().map(|(own, process)| (&**own, &**process)).collect(),
        };
        scopes::scopes(routines, &names)
    }
}

/// An expression with another in the place of a name.
fn put(own: &Expr, name: &str, by: &Expr) -> Expr {
    let of = |one: &Expr| Box::new(put(one, name, by));
    match own {
        Expr::Name(own) if own == name => by.clone(),
        Expr::At(a, b) => Expr::At(of(a), of(b)),
        Expr::Paren(a) => Expr::Paren(of(a)),
        Expr::Before(mark, a) => Expr::Before(mark.clone(), of(a)),
        Expr::Between(mark, a, b) => Expr::Between(mark.clone(), of(a), of(b)),
        other => other.clone(),
    }
}

/// A name that begins with a small letter is an array of a process, whose values are not the same each time.
pub fn is_table(name: &str) -> bool {
    name.starts_with(|c: char| c.is_ascii_uppercase())
}

/// `5.9.2` is in `S5_9`.
fn module_of(section: &str) -> String {
    format!("S{}", section.split('.').take(2).collect::<Vec<_>>().join("_"))
}

/// The modules by their paths below `Codecs/Gen/`.
pub fn modules(text: &Text) -> Result<Vec<(String, String)>> {
    let mut modules: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let (mut functions, mut tables, mut seen) = (Vec::new(), Vec::new(), BTreeSet::new());
    for piece in &text.pieces {
        let own = modules.entry(module_of(&piece.section)).or_default();
        for item in &piece.items {
            let (name, term) = match item {
                Item::Function(function) => {
                    functions.push(function.name.clone());
                    (&function.name, lean::function(function, &piece.section))
                }
                Item::Table(name, ..) if !is_table(name) => continue,
                Item::Table(name, sizes, values) => {
                    tables.push(name.clone());
                    (name, lean::table(name, &piece.section, sizes, values))
                }
                // They belong to what the words around them say.
                Item::Step(_) | Item::Value(_) => continue,
            };
            ensure!(seen.insert(name.clone()), "{}: {name} is defined twice", piece.place);
            own.push(format!(
                "/-- {NAME} {}. -/\n{}",
                piece.section,
                term.with_context(|| piece.place.clone())?
            ));
        }
    }
    let mut words = Vec::new();
    for own in &text.processes.routines {
        let name = &own.function.name;
        ensure!(seen.insert(name.clone()), "{}: {name} is defined twice", own.section);
        words.push(lean::identifier(name));
        modules.entry(module_of(&own.section)).or_default().push(format!(
            "/-- {NAME} {}, from its words. -/\n{}",
            own.section,
            lean::function(&own.function, &own.section).with_context(|| own.section.clone())?
        ));
    }
    for (Made { name, section, .. }, size, values) in text.made()? {
        ensure!(seen.insert(name.clone()), "{section}: {name} is defined twice");
        tables.push(name.clone());
        modules.entry(module_of(section)).or_default().push(format!(
            "/-- {NAME} {section}, by a formula of its words. -/\n{}",
            lean::table(name, section, &[size], &values)?
        ));
    }
    modules.retain(|_, own| !own.is_empty());
    let mut all: Vec<(String, String)> = modules
        .iter()
        .map(|(name, own)| {
            (
                format!("{NAME}/{name}.lean"),
                module(
                    &["Codecs.Notation.Tree"],
                    &format!("section {}", name[1..].replace('_', ".")),
                    &own.join("\n"),
                ),
            )
        })
        .collect();
    let imports: Vec<String> = modules.keys().map(|name| format!("Codecs.Gen.{NAME}.{name}")).collect();
    let imports: Vec<&str> = imports.iter().map(String::as_str).collect();
    let constants: Vec<String> = text
        .constants
        .iter()
        .map(|own| lean::constant(&own.name, &own.section, &own.value))
        .collect::<Result<_>>()?;
    let list = |name: &str, what: &str, kind: &str, all: &[String]| {
        format!("/-- {what} -/\ndef {name} : List {kind} := [\n  {}]\n", all.join(",\n  "))
    };
    let own = [
        list("functions", "Every syntax table and function in pseudo-code.", "Function", &functions),
        list("processes", "What the words describe: processes, and functions.", "Function", &words),
        list("tables", "Every table of numbers.", "Table", &tables),
        list("constants", "Every name for a number.", "Constant", &constants),
    ];
    all.push((format!("{NAME}/Index.lean"), module(&imports, "all that it defines", &own.join("\n"))));
    let routines = text.routines()?;
    let scopes = text.scopes(&routines)?;
    let own: Vec<String> = routines
        .iter()
        .zip(&scopes.all)
        .map(|(own, scope)| lean::routine(&lean::identifier(&own.function.name), own, scope))
        .collect::<Result<_>>()?;
    let given = text.readings.given().iter().map(|(name, value)| format!("({}, {value})", lean::text(name)));
    let given: Vec<String> = given.collect();
    let calls: Vec<String> = text
        .processes
        .calls
        .iter()
        .map(|(own, process)| format!("({}, {})", lean::text(own), lean::text(process)))
        .collect();
    let program = format!(
        "{}\n{}\n/-- What stays for all that follows. -/\ndef shared : List Variable :=\n  {}\n\n\
        /-- All of it, to run. -/\ndef program : Program := {{ routines, shared, tables, constants, calls, given := [{}] }}\n",
        list("routines", "Every function with what its names are.", "Routine", &own),
        list("calls", "The calls that start a process.", "(String × String)", &calls),
        lean::variables(&scopes.shared),
        given.join(", ")
    );
    let imports = [&*format!("Codecs.Gen.{NAME}.Index"), "Codecs.Notation.Program"];
    all.push((format!("{NAME}/Program.lean"), module(&imports, "as a program", &program)));
    Ok(all)
}

fn module(imports: &[&str], about: &str, own: &str) -> String {
    let imports: Vec<String> = imports.iter().map(|name| format!("import {name}")).collect();
    format!(
        "-- Written by `codecs-notation gen` from the pinned text of AV1's specification, and not by hand.\n{}\n\n/-! # AV1, {about} -/\n\n\
        namespace Codecs.{NAME}\n\nopen Codecs.Notation\n\n{own}\nend Codecs.{NAME}\n",
        imports.join("\n")
    )
}
