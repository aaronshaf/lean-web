//! A text in this notation, all of it, and its modules: what its sections define, each section of the second level in a module of its own.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result, ensure};

use crate::checks::Checks;
use crate::constants::{self, Constant};
use crate::lean;
use crate::markdown::{self, Section};
use crate::marks::Marks;
use crate::processes::{self, Made, Processes, State};
use crate::read::{self, Open, Read};
use crate::readings::Readings;
use crate::scopes::{self, Routine, Scopes};
use crate::sizes;
use crate::spec::Spec;
use crate::tree::{Expr, Item, Stmt};

pub struct Text {
    pub spec: &'static Spec,
    pub sections: Vec<Section>,
    pub pieces: Vec<Read>,
    pub open: Vec<Open>,
    pub constants: Vec<Constant>,
    /// What its words say.
    pub processes: Processes,
    pub readings: Readings,
    /// What it asks of streams.
    pub checks: Checks,
    pub marks: Marks,
}

/// Read a text from its sections.
pub fn read(spec: &'static Spec, sections: Vec<Section>) -> Result<Text> {
    let (mut pieces, open) = read::pieces(spec, &sections)?;
    // They give the text back, and only then a descriptor gets the name of what it does.
    pieces.iter().try_for_each(Read::check)?;
    pieces
        .iter_mut()
        .flat_map(|own| &mut own.items)
        .for_each(|own| processes::trees::described(own, spec.descriptors));
    let mut constants = constants::constants(&sections)?;
    let readings = Readings::parse(spec.readings)?;
    for (is, other) in readings.names() {
        let own = constants.iter().find(|one| one.name == *is);
        let own = own.with_context(|| format!("no table has {is}"))?.clone();
        constants.push(Constant { name: other.clone(), ..own });
    }
    let processes = processes::processes(spec, &sections, &pieces, &readings)?;
    let mut checks = Checks::parse(spec.checks)?;
    checks.take(&pieces)?;
    let marks = Marks::parse(spec.marks)?;
    for place in checks.places().iter().chain(marks.all().map(|(place, _)| place)) {
        ensure!(
            markdown::has(&sections, place),
            "`checks.txt` or `marks.txt` has {place}, and the text has not"
        );
    }
    Ok(Text { spec, sections, pieces, open, constants, processes, readings, checks, marks })
}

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
        let meant =
            self.spec.without_number.iter().map(|&(section, name)| (section, name.to_string())).collect();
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
                    sizes::check(name, sizes, own, &constants, self.readings.is_short(name))
                        .with_context(|| piece.place.clone())?;
                    count += 1;
                }
            }
        }
        Ok(count)
    }

    /// Its functions, to run: but for those that no decoder runs.
    pub fn routines(&self) -> Result<Vec<Routine>> {
        let mut all = Vec::new();
        for piece in self.pieces.iter().filter(|own| !Spec::is_among(self.spec.not_run, &own.section)) {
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

    /// The same with what the text asks of a stream in its places, and the names of the functions that are others then.
    pub fn checked(&self) -> Result<(Vec<Routine>, BTreeSet<String>)> {
        let mut all = self.routines()?;
        for (section, function) in self.checks.functions() {
            all.push(Routine {
                section: section.to_string(),
                first: 0,
                function: function.clone(),
                outputs: vec![],
                own: BTreeSet::new(),
                kind: scopes::Kind::Code,
            });
        }
        let mut changed = self.checks.put(&mut all)?;
        changed.extend(self.checks.functions().map(|(_, own)| own.name.clone()));
        Ok((all, changed))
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
            let place = format!("{section}/{number}");
            match state {
                State::Open(why) => all.push(format!("{section} {number}: {why}")),
                State::Elsewhere
                    if self.marks.of(&place).is_none() && !self.checks.places().contains(&place) =>
                {
                    all.push(format!("{section} {number}: nothing says what makes it true"));
                }
                _ => {}
            }
        }
        for place in self.readings.places().filter(|place| !self.processes.states.contains_key(place)) {
            all.push(format!("{} {}: `readings.txt` has it, and nothing is read there", place.0, place.1));
        }
        all.extend(self.asked_in_remarks()?);
        // The same for the program with its checks, which has more.
        let routines = self.checked()?.0;
        all.extend(self.uncalled(&routines));
        let scopes = self.scopes(&routines)?;
        all.extend(scopes.problems);
        // What nobody writes a decoder has to have from the start.
        let given = || self.readings.given().iter().chain(self.checks.given());
        let is_given = |name: &String| given().any(|(own, _)| own == name);
        let unwritten = scopes.unwritten.iter().filter(|(name, _)| !is_given(name));
        all.extend(unwritten.map(|(name, by)| format!("{by} reads {name}, which nobody writes")));
        Ok(all)
    }

    /// Sentences that ask something of streams or decoders and are called remarks, when no check and no mark says what holds them.
    fn asked_in_remarks(&self) -> Result<Vec<String>> {
        let checks = self.checks.places();
        let mut all = Vec::new();
        for (section, number) in self.readings.places() {
            let place = format!("{section}/{number}");
            if checks.contains(&place) || self.marks.of(&place).is_some() {
                continue;
            }
            let paragraph = crate::words::phrases::paragraph(&self.sections, section, *number)?;
            if asks(&self.readings.called_remarks(section, *number, paragraph.signs())) {
                all.push(format!("{section} {number}: it asks something, and is called a remark"));
            }
        }
        Ok(all)
    }

    /// The functions that are called and that nobody has: a run ends where it comes to one.
    fn uncalled(&self, routines: &[Routine]) -> Vec<String> {
        let defined: BTreeSet<&str> = routines.iter().map(|own| &*own.function.name).collect();
        let mut all = Vec::new();
        for own in routines {
            let mut called = BTreeSet::new();
            processes::functions::calls_of(&Item::Function(own.function.clone()), &mut called);
            let is_known = |name: &String| {
                // How a symbol is read is a function of its element.
                name == "S"
                    || defined.contains(&**name)
                    || self.processes.calls.contains_key(name)
                    || scopes::is_built_in(name)
            };
            let place = format!("{} {}", own.section, own.function.name);
            let missing = called.iter().filter(|name| !is_known(name));
            all.extend(missing.map(|name| format!("{place} calls {name}, which nobody defines")));
        }
        all
    }

    pub fn scopes(&self, routines: &[Routine]) -> Result<Scopes> {
        let items = self.pieces.iter().flat_map(|piece| &piece.items);
        let tables = items.filter_map(|item| match item {
            Item::Table(name, sizes, _) if self.spec.is_table(name) => Some((&**name, sizes.len())),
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

/// Whether some words ask something, as these texts say it.
fn asks(signs: &[&str]) -> bool {
    signs.contains(&"shall") || signs.windows(2).any(|both| both == ["requirement", "of"])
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

/// The rows of some tables, and the formulas between the words.
fn facts(text: &Text) -> Result<String> {
    let mut rows = Vec::new();
    let items = text.pieces.iter().flat_map(|piece| &piece.items).filter_map(Item::name);
    let defined: BTreeSet<&str> = items.chain(text.constants.iter().map(|own| &*own.name)).collect();
    for unit in text.spec.printed {
        let (section, at) = unit.split_once("/table-").context("a table")?;
        let own = text.sections.iter().find(|own| own.number == section).context("no such section")?;
        let mut tables = own.blocks.iter().filter(|block| block.kind == markdown::Kind::Table);
        let table = tables.nth(at.parse::<usize>()? - 1).with_context(|| format!("no {unit}"))?;
        let list = |all: Vec<String>| format!("[{}]", all.join(", "));
        let all = constants::cells(table, &|name| defined.contains(name));
        ensure!(!all.is_empty(), "{unit} has nothing for a program");
        let of = all.iter().map(|row| list(row.iter().map(lean::cell).collect()));
        rows.push(format!("({}, [\n    {}])", lean::text(unit), of.collect::<Vec<_>>().join(",\n    ")));
    }
    let mut formulas = Vec::new();
    for piece in &text.pieces {
        if !Spec::is_among(text.spec.formulas, &piece.section) {
            continue;
        }
        let steps = piece.items.iter().filter_map(|item| match item {
            Item::Step(step) => Some(step.clone()),
            // What has to hold, or a value: it is what the formula gives.
            Item::Value(own) => Some(Stmt::Return(Some(own.clone()))),
            _ => None,
        });
        let steps: Vec<Stmt> = steps.collect();
        if !steps.is_empty() {
            let unit = lean::text(&format!("{}/steps-{}", piece.section, piece.piece));
            formulas.push(format!("({unit}, {})", lean::statements(&steps, 2)?));
        }
    }
    let list = |name: &str, what: &str, kind: &str, all: &[String]| {
        format!("/-- {what} -/\ndef {name} : List (String × List {kind}) := [\n  {}]\n", all.join(",\n  "))
    };
    let functions = text.pieces.iter().filter(|piece| piece.section.starts_with("E."));
    let functions = functions.flat_map(|piece| {
        piece.items.iter().filter_map(|item| match item {
            Item::Function(own) => Some(lean::identifier(&own.name)),
            _ => None,
        })
    });
    Ok(format!(
        "{}\n{}\n/-- The functions of the model of a decoder. -/\ndef modelFunctions : List Function := [{}]\n",
        list(
            "printed",
            "What some printed tables say to a program, a list for each row, by their units.",
            "(List Cell)",
            &rows
        ),
        list("formulas", "Formulas about time, by their units.", "Stmt", &formulas),
        functions.collect::<Vec<_>>().join(", ")
    ))
}

/// `5.9.2` is in `S5_9`.
fn module_of(section: &str) -> String {
    format!("S{}", section.split('.').take(2).collect::<Vec<_>>().join("_"))
}

/// The modules by their paths below `Codecs/Gen/`.
pub fn modules(text: &Text) -> Result<Vec<(String, String)>> {
    let cited = text.spec.name;
    let module = |imports: &[&str], about: &str, own: &str| module(text.spec, imports, about, own);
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
                Item::Table(name, ..) if !text.spec.is_table(name) => continue,
                Item::Table(name, sizes, values) => {
                    tables.push(name.clone());
                    (name, lean::table(name, &piece.section, sizes, values))
                }
                // They belong to what the words around them say.
                Item::Step(_) | Item::Value(_) => continue,
            };
            ensure!(seen.insert(name.clone()), "{}: {name} is defined twice", piece.place);
            own.push(format!(
                "/-- {cited} {}. -/\n{}",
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
            "/-- {cited} {}, from its words. -/\n{}",
            own.section,
            lean::function(&own.function, &own.section).with_context(|| own.section.clone())?
        ));
    }
    for (Made { name, section, .. }, size, values) in text.made()? {
        ensure!(seen.insert(name.clone()), "{section}: {name} is defined twice");
        tables.push(name.clone());
        modules.entry(module_of(section)).or_default().push(format!(
            "/-- {cited} {section}, by a formula of its words. -/\n{}",
            lean::table(name, section, &[size], &values)?
        ));
    }
    modules.retain(|_, own| !own.is_empty());
    let mut all: Vec<(String, String)> = modules
        .iter()
        .map(|(name, own)| {
            (
                format!("{cited}/{name}.lean"),
                module(
                    &["Codecs.Notation.Tree"],
                    &format!("section {}", name[1..].replace('_', ".")),
                    &own.join("\n"),
                ),
            )
        })
        .collect();
    let imports: Vec<String> = modules.keys().map(|name| format!("Codecs.Gen.{cited}.{name}")).collect();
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
    all.push((format!("{cited}/Index.lean"), module(&imports, "all that it defines", &own.join("\n"))));
    let program = |routines: &[Routine], changed: &BTreeSet<String>| -> Result<(Vec<String>, String)> {
        let scopes = text.scopes(routines)?;
        // A function that has checks is another one, with the same name.
        let name = |own: &Routine| {
            let is_other = changed.contains(&own.function.name);
            format!("{}{}", if is_other { "Checked." } else { "" }, lean::identifier(&own.function.name))
        };
        let own = routines.iter().zip(&scopes.all);
        let own = own.map(|(own, scope)| lean::routine(&name(own), own, scope)).collect::<Result<_>>()?;
        Ok((own, lean::variables(&scopes.shared)))
    };
    let given = |all: &mut dyn Iterator<Item = &(String, i64)>| {
        let own = all.map(|(name, value)| format!("({}, {value})", lean::text(name)));
        own.collect::<Vec<_>>().join(", ")
    };
    let (own, shared) = program(&text.routines()?, &BTreeSet::new())?;
    let calls: Vec<String> = text
        .processes
        .calls
        .iter()
        .map(|(own, process)| format!("({}, {})", lean::text(own), lean::text(process)))
        .collect();
    let program_text = format!(
        "{}\n{}\n/-- What stays for all that follows. -/\ndef shared : List Variable :=\n  {}\n\n\
        /-- All of it, to run. -/\ndef program : Program := {{ routines, shared, tables, constants, calls, given := [{}] }}\n",
        list("routines", "Every function with what its names are.", "Routine", &own),
        list("calls", "The calls that start a process.", "(String × String)", &calls),
        shared,
        given(&mut text.readings.given().iter())
    );
    let imports = [&*format!("Codecs.Gen.{cited}.Index"), "Codecs.Notation.Program"];
    all.push((format!("{cited}/Program.lean"), module(&imports, "as a program", &program_text)));
    // The modules with the functions that no decoder runs, which are named there.
    let is_of_a_model = |own: &&String| own.starts_with("SE_") && *own != "SE_2" && *own != "SE_6";
    let mut models: Vec<String> =
        modules.keys().filter(is_of_a_model).map(|own| format!("Codecs.Gen.{cited}.{own}")).collect();
    models.push("Codecs.Notation.Cell".into());
    all.push((
        format!("{cited}/Facts.lean"),
        module(
            &models.iter().map(String::as_str).collect::<Vec<_>>(),
            "what printed tables say, and formulas about time",
            &facts(text)?,
        ),
    ));
    // What the text asks of streams is apart, for a decoder does not run it.
    let (routines, changed) = text.checked()?;
    let mut own = String::new();
    for one in routines.iter().filter(|own| changed.contains(&own.function.name)) {
        let term = lean::function(&one.function, &one.section).with_context(|| one.section.clone())?;
        own.push_str(&format!(
            "/-- {cited} {}, with what it asks of streams. -/\n{}\n",
            one.section,
            term.replacen("def ", "def Checked.", 1)
        ));
    }
    let (list_of, shared) = program(&routines, &changed)?;
    let own = format!(
        "{own}{}\n/-- The program, with what its text asks of a stream. -/\ndef checked : Program := {{ program with\n  routines := checkedRoutines\n  \
        shared := {shared}\n  given := [{}] }}\n",
        list("checkedRoutines", "Every function, those with checks among them.", "Routine", &list_of),
        given(&mut text.readings.given().iter().chain(text.checks.given()))
    );
    let import = format!("Codecs.Gen.{cited}.Program");
    all.push((format!("{cited}/Checked.lean"), module(&[&import], "with what it asks of streams", &own)));
    Ok(all)
}

fn module(spec: &Spec, imports: &[&str], about: &str, own: &str) -> String {
    let name = spec.name;
    let called = name.to_uppercase();
    let imports: Vec<String> = imports.iter().map(|name| format!("import {name}")).collect();
    format!(
        "-- Written by `codecs-notation gen` from the pinned text of {called}'s specification, and not by hand.\n{}\n\n/-! # {called}, {about} -/\n\n\
        namespace Codecs.{name}\n\nopen Codecs.Notation\n\n{own}\nend Codecs.{name}\n",
        imports.join("\n")
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::markdown::section;
    use crate::spec::AV1;

    const OWN: Spec = Spec {
        corrections: "",
        readings: "remarks 7.1 2\nremark 7.1 3 8-14\nelsewhere 7.1 4-5\n",
        checks: "",
        marks: "7.1 5 reader\n",
        left_out: &[],
        without_number: &[],
        printed: &[],
        not_run: &[],
        formulas: &[],
        ..AV1
    };

    /// spec 068 FR7, FR21: a function that is called and that nobody defines, a sentence that asks something and is called a remark, and one that is said to be held
    /// elsewhere and is not, are open places.
    #[test]
    fn what_only_the_whole_text_shows_is_open() {
        let source = "The function shear( 1 ) is invoked.\n\nThe flock shall have wool.\n\n\
            Sheep is set equal to 1. It is a requirement of sheep.\n\nNobody says what holds this.\n\nThis is for who reads it.\n";
        let own = read(&OWN, vec![section("7.1", "Mill process", source)]).unwrap();
        assert_eq!(
            own.open().unwrap(),
            [
                "7.1 4: nothing says what makes it true",
                "7.1 2: it asks something, and is called a remark",
                "7.1 3: it asks something, and is called a remark",
                "7.1 process_7_1 calls shear, which nobody defines",
            ]
        );
    }
}
