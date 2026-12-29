//! The modules of AV1's specification: what its sections define in its notation, each section of the second level in a module of its own.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use anyhow::{Context as _, Result, ensure};

use crate::constants::{self, Constant};
use crate::lean;
use crate::markdown::{self, Section};
use crate::read::{self, Open, Read};
use crate::sizes;
use crate::tree::{Expr, Item, Stmt};

/// How the modules are called, and how the text is in citations.
const NAME: &str = "Av1";

pub struct Text {
    pub sections: Vec<Section>,
    pub pieces: Vec<Read>,
    pub open: Vec<Open>,
    pub constants: Vec<Constant>,
}

/// Read the text in this directory.
pub fn read(directory: &Path) -> Result<Text> {
    let sections = markdown::sections(directory)?;
    markdown::check(&sections, directory)?;
    let (pieces, open) = read::pieces(&sections)?;
    let constants = constants::constants(&sections)?;
    Ok(Text { sections, pieces, open, constants })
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
        list("tables", "Every table of numbers.", "Table", &tables),
        list("constants", "Every name for a number.", "Constant", &constants),
    ];
    all.push((format!("{NAME}/Index.lean"), module(&imports, "all that it defines", &own.join("\n"))));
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
