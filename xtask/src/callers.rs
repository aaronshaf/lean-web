//! `cargo xtask callers`: which units of the texts have Lean that nothing asks for (spec 006 FR17). A definition that no program reaches does nothing, whoever has read it: nobody
//! sees that it is wrong. `lean/Callers.lean`, beside this crate's `src/`, follows what each `main` uses in the modules that are built here; this file says what a unit has in Lean,
//! by its mark or by the comments that cite its place, and joins the two.
//!
//! Three things ask: the programs of `lakefile.toml`; whoever runs a text, who calls its generated algorithms by their names; and the host of a page, whose operations these
//! call. A test asks for nothing, and neither does a theorem: one that a mark names counts when what it is about is asked for. What a theorem ties to Lean that is
//! asked for is proved to say what that does, and counts too.
//!
//! A library whose callers come with a later text says so in `spec-data/callers.txt` of its part of the project, a line for a definition or for all below a name:
//! `Web.Idl.toJs.*: a caller: html#…`. Such a line is wrong as soon as something asks for all that it names, or when that unit is written and does not.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context as _, Result, bail, ensure};
use processors::in_parallel;
use serde::{Deserialize, Serialize};
use units::marks::{Mark, marks};

use crate::cli::{Args, Verdict};
use crate::coverage::{self, Listed, State, Texts, grouped};
use crate::modules::Module;
use crate::repo::{self, Repo};
use crate::stock::Stock;
use crate::tree::{self, Finding, Tree};
use crate::{answers, axioms, counts, deps, fetch, lake, layout, modules, processes};

/// The Lean program.
const PROGRAM: &str = "Callers";

/// What calls Lean by its name and not from other Lean: who runs a text starts any of its algorithms, and these call the operations of the host of a page. By the modules below
/// these names, each group in a process of its own.
const BY_NAME: [&[&str]; 3] = [&["Ecma.Gen"], &["Intl.Gen"], &["Web.Gen", "Web.Ops"]];

/// Where the answers of Lean are kept, by the built modules that they are about; and what each commit has, by its tree.
const KEPT: &str = "target/coverage/callers/answers";
const COUNTED: &str = "target/coverage/callers/commits";

/// The list of what is called later, in `spec-data/` of a part of the project.
const LATER: &str = "callers.txt";

/// The marks of AV1's text, which have a form of their own.
const OF_AV1: &str = "subprojects/codecs/crates/codecs-notation/src/marks.txt";

/// The marks of PDF's text.
const OF_PDF: &str = "subprojects/pdf/crates/pdf-tables/src/marks.txt";

/// What asks for a declaration.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Asks {
    /// A program, or an algorithm of a text.
    Asked,
    /// Nothing runs it, and a theorem says that what is asked for does what it says.
    Proved,
    /// Nobody can run it, for it is a relation, and no theorem says that what runs keeps to it.
    Unproved,
    Nothing,
}

/// A declaration that is written in a source file.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Declared {
    pub name: String,
    /// Its lines, with the comment in front of it.
    pub first: usize,
    pub last: usize,
    pub asks: Asks,
}

/// The declarations of each module, in the order of their lines, one that is inside of another behind it.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(transparent)]
pub struct Judged(BTreeMap<String, Vec<Declared>>);

impl Judged {
    /// What the modules that are built here say, slean's, which run; or what was kept of that for the same modules.
    fn of(repo: &Repo) -> Result<Judged> {
        let build = |repo: &Repo| lake::build_libraries(repo, &[]);
        let modules = modules::after(repo, build)?;
        let built = repo.path(lake::BUILD).join(lake::MODULES);
        let stock = Stock::find(repo)?;
        let source = repo.path(format!("xtask/lean/{PROGRAM}.lean"));
        let source =
            std::fs::read_to_string(&source).with_context(|| format!("reading {}", source.display()))?;
        let mut parts = vec![(PROGRAM.to_string(), source)];
        let hash = |module: &Module| -> Result<(String, String)> {
            let path = built.join(module.name.replace('.', "/")).with_extension("olean");
            let bytes = std::fs::read(&path).with_context(|| format!("reading {}", path.display()))?;
            Ok((module.name.clone(), fetch::sha256(&bytes)))
        };
        parts.extend(in_parallel(&modules, hash).into_iter().collect::<Result<Vec<_>>>()?);
        let number = answers::number_of_parts(&parts);
        let ask = || judge(repo, &stock, &built, &modules);
        answers::kept(&repo.path(KEPT), Some(&number), counts::is_own(), ask)
    }

    fn read(lines: &str) -> Result<Judged> {
        let mut found: BTreeMap<String, Vec<Declared>> = BTreeMap::new();
        for line in lines.lines() {
            let fields: Vec<&str> = line.split('\t').collect();
            let ["declared", module, first, last, name, asks] = fields[..] else {
                bail!("{PROGRAM} printed `{line}`");
            };
            let asks = match asks {
                "asked" => Asks::Asked,
                "proved" => Asks::Proved,
                "unproved" => Asks::Unproved,
                "nothing" => Asks::Nothing,
                _ => bail!("{PROGRAM} says `{asks}` of {name}"),
            };
            let own = Declared { name: name.to_string(), first: first.parse()?, last: last.parse()?, asks };
            found.entry(module.to_string()).or_default().push(own);
        }
        for own in found.values_mut() {
            own.sort_by_key(|own| (own.first, std::cmp::Reverse(own.last), own.name.clone()));
        }
        Ok(Judged(found))
    }

    /// Every declaration by its name. Of two private ones with the same name, what is asked for says it.
    fn by_name(&self) -> BTreeMap<&str, Asks> {
        let mut found: BTreeMap<&str, Asks> = BTreeMap::new();
        for own in self.0.values().flatten() {
            let asks = found.entry(&own.name).or_insert(own.asks);
            *asks = own.asks.min(*asks);
        }
        found
    }

    /// What asks for the Lean that a comment is about: the declaration that it stands in front of or in, the innermost one, such as a constructor. One at the head of a module or
    /// between two declarations is about all that follows it as far as nobody can tell here, and something asks for that when it asks for any of the module.
    fn at(&self, module: &str, line: usize) -> Option<Asks> {
        let own = self.0.get(module)?;
        let inside = own.iter().filter(|own| own.first <= line && line <= own.last);
        let inside = inside.max_by_key(|own| (own.first, std::cmp::Reverse(own.last)));
        inside.map(|own| own.asks).or_else(|| own.iter().map(|own| own.asks).min())
    }
}

/// Ask Lean: first what each program and each text comes to, and then what that makes of every declaration.
fn judge(repo: &Repo, stock: &Stock, built: &Path, modules: &[Module]) -> Result<Judged> {
    let program = stock.compiled(repo, PROGRAM)?;
    let start = |arguments: &[&str], input: &str| -> Result<String> {
        let mut command: Command = stock.command(repo, &program, built);
        processes::answer(command.args(arguments), input)
            .with_context(|| format!("{PROGRAM} {}", arguments.join(" ")))
    };
    let is_below = |module: &Module, prefix: &str| {
        module.name.strip_prefix(prefix).is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
    };
    let is_run = |module: &&Module| deps::is_of_a_program(&module.name) && axioms::is_program(module);
    // Each start with the modules that it imports: a program by itself, for two of them would both declare `main`.
    let mut starts: Vec<(Vec<&str>, String)> =
        modules.iter().filter(is_run).map(|module| (vec!["reach"], format!("{}\n", module.name))).collect();
    for prefixes in BY_NAME {
        let own = modules.iter().filter(|module| prefixes.iter().any(|prefix| is_below(module, prefix)));
        let own = own.filter(|module| !deps::is_test(&module.name));
        let own: String = own.map(|module| format!("{}\n", module.name)).collect();
        if !own.is_empty() {
            starts.push(([&["reach"], prefixes].concat(), own));
        }
    }
    let mut names: BTreeSet<String> = BTreeSet::new();
    for said in in_parallel(&starts, |(arguments, input)| start(arguments, input)) {
        names.extend(said?.lines().filter_map(|line| line.strip_prefix("reached\t")).map(str::to_string));
    }
    let names = names.into_iter().collect::<Vec<_>>().join("\n");
    let of_group = |group: &Vec<&Module>| {
        let group: String = group.iter().map(|module| format!("{}\n", module.name)).collect();
        start(&["judge"], &format!("{group}\n{names}\n"))
    };
    let groups = axioms::groups(modules);
    Judged::read(&in_parallel(&groups, of_group).into_iter().collect::<Result<Vec<_>>>()?.concat())
}

/// The Lean that each unit of the texts has, by the text and the unit: the names in its mark, and the comments that cite its place, `<path>:<line>`.
#[derive(Debug, Default)]
struct Has(BTreeMap<(String, String), Lean>);

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Lean {
    names: BTreeSet<String>,
    comments: BTreeSet<String>,
}

impl Has {
    /// By the files of marks of a checkout, for these units, and by the comments of its Lean.
    fn of(repo: &Repo, tree: &Tree, units: &[Listed]) -> Result<Has> {
        let mut found = Has::default();
        for (path, text) in &tree.files {
            let inside: Vec<&str> = layout::part(path).1.split('/').collect();
            let lines = text.lines().filter(|line| !line.is_empty() && !line.starts_with(['#', ' ']));
            match inside[..] {
                _ if path == OF_AV1 => {
                    for line in lines {
                        found.add_line_of_av1(line).with_context(|| format!("{path}: `{line}`"))?;
                    }
                }
                _ if path == OF_PDF => lines.for_each(|line| found.add_mark("iso32000-2", line)),
                ["spec-data", of, _, "marks.txt"] => lines.for_each(|line| found.add_mark(of, line)),
                _ => {}
            }
        }
        let said = units::Tree::read(&repo.root)?;
        for unit in units.iter().filter(|unit| is_written(unit)) {
            let comments = said.places_of(&unit.text, section_of(&unit.unit));
            if !comments.is_empty() {
                let own = found.0.entry((unit.text.clone(), in_one_word(&unit.unit))).or_default();
                // Whoever marks a unit says what does it, and a comment that cites the same place may be about something else there.
                if own.names.is_empty() {
                    own.comments.extend(comments.into_iter().map(str::to_string));
                }
            }
        }
        Ok(found)
    }

    fn add(&mut self, text: &str, unit: &str, names: impl IntoIterator<Item = String>) {
        let mut names = names.into_iter().peekable();
        if names.peek().is_some() {
            self.0.entry((text.to_string(), unit.to_string())).or_default().names.extend(names);
        }
    }

    /// A line of a file of marks: the unit, for some texts a number for its words, and the mark.
    fn add_mark(&mut self, text: &str, line: &str) {
        let Some((unit, mark)) = line.split_once(' ') else { return };
        let is_number = |word: &str| word.len() == 8 && word.bytes().all(|byte| byte.is_ascii_hexdigit());
        let mark = mark.split_once(' ').filter(|(first, _)| is_number(first)).map_or(mark, |(_, rest)| rest);
        let names = marks(mark).unwrap_or_default().into_iter().filter_map(|mark| match mark {
            Mark::Lean(names) => Some(names),
            _ => None,
        });
        self.add(text, unit, names.flatten());
    }

    /// A line of the marks of AV1: `7.11.3.2-4 1-3,note-1 lean <names>` is for units 1, 2, 3 and `note-1` of three sections.
    fn add_line_of_av1(&mut self, line: &str) -> Result<()> {
        let words: Vec<&str> = line.split_whitespace().collect();
        let [sections, places, "lean", ref names @ ..] = words[..] else { return Ok(()) };
        let several = |own: &str| -> Result<Vec<String>> {
            // What stands in front of the number that counts: `7.11.3.` and `note-`.
            let start = own.trim_end_matches(|c: char| c.is_ascii_digit() || c == '-');
            let digits = &own[start.len()..];
            let (start, digits) = match digits.strip_prefix('-') {
                Some(rest) => (format!("{start}-"), rest),
                None => (start.to_string(), digits),
            };
            let (first, last) = digits.split_once('-').unwrap_or((digits, digits));
            Ok((first.parse::<usize>()?..=last.parse()?).map(|at| format!("{start}{at}")).collect())
        };
        // An appendix is a letter, and has no number.
        let sections = if sections.contains('.') { several(sections)? } else { vec![sections.to_string()] };
        for place in places.split(',') {
            for place in several(place)? {
                for section in &sections {
                    let unit = format!("{section}/{place}");
                    self.add("av1-spec", &unit, names.iter().map(|name| name.to_string()));
                }
            }
        }
        Ok(())
    }
}

/// The section that a unit is a sentence of: `6.3/2` of `6.3`.
fn section_of(unit: &str) -> &str {
    unit.split_once('/').map_or(unit, |(section, _)| section)
}

/// The name of a unit in a file of marks, where it is one word.
fn in_one_word(unit: &str) -> String {
    unit.replace(' ', "_")
}

fn is_written(unit: &Listed) -> bool {
    matches!(unit.state, State::Done | State::ReadOnce)
}

/// What is called later, by the names, each with the text and the unit that has to, `html#…`, and with the file and the number of the line.
#[derive(Debug, Default)]
struct Later(Vec<(String, String, String, usize)>);

impl Later {
    /// The lists of the project, and what is no line of one.
    fn of(tree: &Tree) -> (Later, Vec<Finding>) {
        let (mut found, mut wrong) = (Later::default(), Vec::new());
        for (path, text) in
            tree.files.iter().filter(|(path, _)| layout::part(path).1 == format!("spec-data/{LATER}"))
        {
            for (i, line) in
                text.lines().enumerate().filter(|(_, line)| !line.is_empty() && !line.starts_with('#'))
            {
                match line.split_once(": a caller: ").filter(|(_, unit)| unit.contains('#')) {
                    Some((name, unit)) => found.0.push((name.into(), unit.into(), path.clone(), i + 1)),
                    None => wrong.push(Finding::new(path, i + 1, "a line is `<definition>: a caller: <text>#<unit>`, and `<name>.*` stands for all below it")),
                }
            }
        }
        (found, wrong)
    }

    /// Who calls a definition later, by the first line that names it.
    fn caller(&self, name: &str) -> Option<&str> {
        self.0.iter().find(|(own, ..)| is_named(own, name)).map(|(_, unit, ..)| unit.as_str())
    }

    /// The lines that say nothing that is so.
    fn wrong(&self, judged: &Judged, units: &[Listed]) -> Vec<Finding> {
        let names = judged.by_name();
        let of = |(name, unit, path, line): &(String, String, String, usize)| {
            let mut own = names.iter().filter(|(own, _)| is_named(name, own)).peekable();
            let (text, id) = unit.split_once('#')?;
            let caller = units.iter().find(|unit| unit.text == text && unit.unit == id);
            let why = if own.peek().is_none() {
                format!("no `{name}` is written here")
            } else if own.all(|(_, asks)| *asks <= Asks::Proved) {
                format!("something asks for `{name}` now: the line goes")
            } else if caller.is_none() {
                format!("{text} has no unit `{id}`")
            } else if caller.is_some_and(is_written) {
                format!("{unit} is written and does not ask for `{name}`")
            } else {
                return None;
            };
            Some(Finding::new(path, *line, why))
        };
        self.0.iter().filter_map(of).collect()
    }
}

/// Whether a line of the list is about a definition: `Web.Idl.*` about all below `Web.Idl`.
fn is_named(own: &str, name: &str) -> bool {
    match own.strip_suffix(".*") {
        Some(above) => name.strip_prefix(above).is_some_and(|rest| rest.starts_with('.')),
        None => own == name,
    }
}

/// What the Lean of a unit lacks.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Lacks {
    /// Nothing asks for it.
    Caller,
    /// It is a relation, which nobody can run, and no theorem says that what runs keeps to it.
    Theorem,
    /// What asks for it is a unit of another text that is still to be written, `html#…`.
    Later(String),
}

/// A unit that somebody has written, whose Lean nothing asks for.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Unasked {
    pub text: String,
    pub unit: String,
    pub subsystem: String,
    pub lacks: Lacks,
    /// The names of its mark that nothing asks for, or the comments.
    pub what: Vec<String>,
}

/// What came of the units that are written.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Found {
    /// The commit.
    pub commit: String,
    pub unasked: Vec<Unasked>,
    /// How many are written of each subsystem, and of these, how many have no Lean that anybody could ask about: generated steps, data and tables.
    written: BTreeMap<String, [usize; 2]>,
    /// The names in marks of libraries that are not built here.
    unknown: BTreeSet<String>,
}

fn found(units: &[Listed], has: &Has, judged: &Judged, later: &Later) -> Found {
    let names = judged.by_name();
    let mut found = Found::default();
    for unit in units.iter().filter(|unit| is_written(unit)) {
        let of = found.written.entry(unit.subsystem.clone()).or_default();
        of[0] += 1;
        let Some(lean) = has.0.get(&(unit.text.clone(), in_one_word(&unit.unit))) else {
            of[1] += 1;
            continue;
        };
        let (known, unknown): (Vec<&String>, Vec<&String>) =
            lean.names.iter().partition(|name| names.contains_key(name.as_str()));
        found.unknown.extend(unknown.into_iter().cloned());
        let mut open: Vec<(Asks, String)> =
            known.iter().map(|name| (names[name.as_str()], name.to_string())).collect();
        open.retain(|(asks, _)| *asks > Asks::Proved);
        // Of several comments that cite a place, one whose Lean is asked for is enough: the others say more about it.
        let of_comment = |at: &String| {
            let (path, line) = at.rsplit_once(':')?;
            judged.at(&Module::new(path, "").name, line.parse().ok()?)
        };
        let comments: Vec<Asks> = lean.comments.iter().filter_map(of_comment).collect();
        if let Some(least) = comments.iter().min().filter(|least| **least > Asks::Proved) {
            open.extend(lean.comments.iter().map(|at| (*least, at.clone())));
        }
        let Some((most, _)) = open.iter().max() else { continue };
        let callers = open.iter().map(|(_, name)| later.caller(name)).collect::<Option<BTreeSet<&str>>>();
        let lacks = match callers {
            Some(callers) => Lacks::Later(callers.into_iter().collect::<Vec<_>>().join(", ")),
            None if *most == Asks::Unproved => Lacks::Theorem,
            None => Lacks::Caller,
        };
        let Listed { text, unit, subsystem, .. } = unit.clone();
        found.unasked.push(Unasked {
            text,
            unit,
            subsystem,
            lacks,
            what: open.into_iter().map(|(_, name)| name).collect(),
        });
    }
    found
}

/// `cargo xtask callers [<text>…]`: how many units of each subsystem have Lean that nothing asks for; of texts that are named, each such unit with it. It keeps what a whole commit has.
pub fn callers(repo: &Repo, args: &Args) -> Result<Verdict> {
    let named = &args.positional;
    let texts = Texts::of(repo)?;
    if let Some(name) = named.iter().find(|name| !texts.names().any(|(text, _)| text == *name)) {
        bail!("no text is called `{name}`");
    }
    let tree = Tree::load(repo)?;
    let (later, mut wrong) = Later::of(&tree);
    // The units that lines of the lists name are asked for too, so that they can be held to them.
    let of_callers: BTreeSet<&str> =
        later.0.iter().filter_map(|(_, unit, ..)| Some(unit.split_once('#')?.0)).collect();
    let is_named = |text: &str| named.is_empty() || named.iter().any(|name| name == text);
    let mut units =
        coverage::listed_here(repo, &texts, &|text, _| is_named(text) || of_callers.contains(text))?.units;
    let judged = Judged::of(repo)?;
    wrong.extend(later.wrong(&judged, &units));
    units.retain(|unit| is_named(&unit.text));
    let has = Has::of(repo, &tree, &units)?;
    let commit = repo::output(repo.command("git").args(["rev-parse", "HEAD"]))?.trim().to_string();
    let found = Found { commit, ..found(&units, &has, &judged, &later) };
    ensure!(!found.written.is_empty(), "nothing of it is written");
    let verdict = tree::report("callers", &mut wrong);
    print!("{}", show(&found, !named.is_empty()));
    if named.is_empty() && verdict == Verdict::Pass && repo.is_clean()? {
        answers::keep(&repo.path(COUNTED), &repo.tree_of("HEAD")?, &serde_json::to_string(&found)?)?;
    }
    Ok(verdict)
}

/// Where what a commit has is kept, by its tree.
pub fn place(repo: &Repo, tree: &str) -> PathBuf {
    repo.path(COUNTED).join(tree)
}

/// What the newest commit has of which somebody has counted it, here or on a machine that lands: which Lean is asked for is known only when all of it is built.
pub fn last(repo: &Repo) -> Result<Option<Found>> {
    let trees = repo::output(repo.command("git").args(["log", "-200", "--format=%T", "HEAD"]))?;
    let shared = counts::with_callers(repo)?;
    for tree in trees.lines() {
        let text = match std::fs::read_to_string(place(repo, tree)) {
            Ok(text) => text,
            Err(_) => match shared.get(tree) {
                Some(blob) => repo::output(repo.command("git").args(["cat-file", "blob", blob]))?,
                None => continue,
            },
        };
        return Ok(Some(
            serde_json::from_str(&text).with_context(|| format!("reading the callers of {tree}"))?,
        ));
    }
    Ok(None)
}

/// What `next` says of the units of a lane: how many of them are written, and nothing asks for their Lean.
pub fn of_units(repo: &Repo, units: &[&Listed]) -> Result<String> {
    let Some(last) = last(repo)? else { return Ok(String::new()) };
    let own: BTreeSet<(&str, &str)> =
        units.iter().map(|unit| (unit.text.as_str(), unit.unit.as_str())).collect();
    let mut open = last.unasked;
    open.retain(|unit| own.contains(&(unit.text.as_str(), unit.unit.as_str())));
    Ok(in_words(&open, &last.commit))
}

fn in_words(open: &[Unasked], commit: &str) -> String {
    let texts = |lacks: &dyn Fn(&Lacks) -> bool| {
        let own: Vec<&Unasked> = open.iter().filter(|unit| lacks(&unit.lacks)).collect();
        let texts: BTreeSet<&str> = own.iter().map(|unit| unit.text.as_str()).collect();
        (own.len(), texts.into_iter().collect::<Vec<_>>().join(" "))
    };
    let mut out = String::new();
    let at = &commit[..commit.len().min(9)];
    for (lacks, what) in [
        (Lacks::Caller, "nothing asks for their Lean"),
        (Lacks::Theorem, "no theorem says that what runs does what their Lean says"),
    ] {
        let (count, texts) = texts(&|own| *own == lacks);
        if count > 0 {
            out += &format!(
                "{} are written, and {what} (spec 006 FR17, at {at}): `cargo xtask callers {texts}` names them.\n",
                grouped(count)
            );
        }
    }
    out
}

/// What `coverage` shows of these subsystems, or of all.
pub fn of_subsystems(repo: &Repo, named: &[String]) -> Result<String> {
    let Some(mut last) = last(repo)? else { return Ok(String::new()) };
    let is_named = |subsystem: &String| named.is_empty() || named.contains(subsystem);
    last.written.retain(|subsystem, _| is_named(subsystem));
    last.unasked.retain(|unit| is_named(&unit.subsystem));
    if last.unasked.is_empty() {
        return Ok(String::new());
    }
    let at = &last.commit[..last.commit.len().min(9)];
    Ok(format!(
        "\nWhat is written and runs nowhere (spec 006 FR17), at {at}; `cargo xtask callers <text>` names each of them:\n\n{}",
        show(&last, false)
    ))
}

fn show(found: &Found, is_each: bool) -> String {
    let mut out = String::new();
    if is_each {
        for Unasked { text, unit, lacks, what, .. } in &found.unasked {
            let lacks = match lacks {
                Lacks::Caller => "a caller".to_string(),
                Lacks::Theorem => "a theorem".to_string(),
                Lacks::Later(caller) => format!("a caller: {caller}"),
            };
            out += &format!("{text}:{unit}\t{lacks}\t{}\n", what.join(", "));
        }
        out += "\n";
    }
    out += "| Subsystem | Written | Nothing asks for its Lean | No theorem ties it to what runs | Called by a later text | Generated, or data |\n|---|---|---|---|---|---|\n";
    let mut open: BTreeMap<&str, [usize; 3]> = BTreeMap::new();
    for unit in &found.unasked {
        let kind = match unit.lacks {
            Lacks::Caller => 0,
            Lacks::Theorem => 1,
            Lacks::Later(_) => 2,
        };
        open.entry(&unit.subsystem).or_default()[kind] += 1;
    }
    let row = |name: &str, [written, without]: [usize; 2], [caller, theorem, later]: [usize; 3]| {
        let cells = [written, caller, theorem, later, without].map(grouped).join(" | ");
        format!("| {name} | {cells} |\n")
    };
    for (subsystem, numbers) in &found.written {
        out += &row(subsystem, *numbers, open.get(subsystem.as_str()).copied().unwrap_or_default());
    }
    let sum = found.written.values().fold([0; 2], |sum, own| [sum[0] + own[0], sum[1] + own[1]]);
    let of_all = open.values().fold([0; 3], |sum, own| [sum[0] + own[0], sum[1] + own[1], sum[2] + own[2]]);
    out += &row("**All**", sum, of_all);
    if !found.unknown.is_empty() {
        let shown: Vec<&str> = found.unknown.iter().take(3).map(String::as_str).collect();
        let count = grouped(found.unknown.len());
        out += &format!(
            "\n{count} names in marks are of libraries that are not built here, such as {}\n",
            shown.join(", ")
        );
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::repo;

    fn unit(place: &str, state: State) -> Listed {
        let (text, unit) = place.split_once(':').unwrap();
        Listed { text: text.into(), unit: unit.into(), subsystem: "Shapes".into(), state }
    }

    /// spec 006 FR17: a unit whose mark names Lean that nothing asks for is open, and so is one that only a comment accounts for, where that stands at such Lean. What has no
    /// Lean of its own, and what nobody has written, is none of them. What a later text calls is told apart, and so is a relation that no theorem ties to what runs.
    #[test]
    fn lean_that_nothing_asks_for_is_open() {
        let judged = Judged::read(
            "declared\tA.One\t3\t5\tA.used\tasked\n\
             declared\tA.One\t7\t9\tA.dead\tnothing\n\
             declared\tA.One\t8\t8\tA.dead.inner\tasked\n\
             declared\tA.One\t11\t12\tA.said\tproved\n\
             declared\tA.One\t14\t15\tA.Rule\tunproved\n\
             declared\tA.Two\t2\t4\tA.alone\tnothing\n\
             declared\tA.Two\t6\t7\tA.word\tnothing\n\
             declared\tA.Three\t6\t7\tA.word\tasked",
        )
        .unwrap();
        let mut has = Has::default();
        for (text, line) in [
            ("one", "1 A.used"),
            ("one", "2 A.used, A.dead; choice"),
            ("one", "3 6133b6cd A.dead"),
            ("one", "4 A.said"),
            ("one", "5 A.word"),
            ("one", "6 reader"),
            ("one", "7 Gone.name"),
            ("one", "10 A.used, A.Rule"),
            ("one", "11 A.Rule, A.dead"),
            ("one", "12 A.alone"),
            ("one", "13 A.alone, A.dead"),
            ("one", "a_table A.dead"),
        ] {
            has.add_mark(text, line);
        }
        let mut comments = |unit: &str, places: &[&str]| {
            let own = has.0.entry(("two".into(), unit.into())).or_default();
            own.comments = places.iter().map(|place| place.to_string()).collect();
        };
        comments("1", &["lean/A/One.lean:3"]);
        comments("2", &["lean/A/One.lean:7"]);
        comments("3", &["lean/A/One.lean:8"]);
        comments("4", &["lean/A/One.lean:7", "lean/A/One.lean:11"]);
        // At the head of a module it is about all that is there.
        comments("5", &["lean/A/One.lean:1"]);
        comments("6", &["lean/A/Two.lean:1"]);
        comments("7", &["lean/A/Gen/Made.lean:1"]);
        let of_one = ["1", "2", "3", "4", "5", "6", "7", "a table", "8", "10", "11", "12", "13"];
        let of_two = ["1", "2", "3", "4", "5", "6", "7"];
        let written = of_one
            .iter()
            .map(|own| format!("one:{own}"))
            .chain(of_two.iter().map(|own| format!("two:{own}")));
        let mut units: Vec<Listed> = written.map(|place| unit(&place, State::ReadOnce)).collect();
        units.push(unit("one:9", State::ToWrite(["a table".to_string()].into())));
        let tree = Tree {
            files: BTreeMap::from([
                (
                    "spec-data/callers.txt".to_string(),
                    "# Later.\n\nA.alone: a caller: one#9\nA.gone.*: a caller: one#9\n".to_string(),
                ),
                (
                    "subprojects/a/spec-data/callers.txt".to_string(),
                    "A.used: a caller: one#9\nA.dead: a caller: one#1\nA.alone: one#9\n".to_string(),
                ),
            ]),
            ..Tree::default()
        };
        let (later, wrong) = Later::of(&tree);
        let wrong: Vec<String> =
            wrong.into_iter().chain(later.wrong(&judged, &units)).map(|own| own.to_string()).collect();
        let expected = [
            "subprojects/a/spec-data/callers.txt:3: a line is ",
            "spec-data/callers.txt:4: no `A.gone.*` is written here",
            "subprojects/a/spec-data/callers.txt:1: something asks for `A.used` now",
            "subprojects/a/spec-data/callers.txt:2: one#1 is written and does not ask for `A.dead`",
        ];
        assert_eq!(wrong.len(), expected.len(), "{wrong:#?}");
        assert!(
            expected.iter().zip(&wrong).all(|(expected, wrong)| wrong.starts_with(expected)),
            "{wrong:#?}"
        );
        let later = Later(vec![later.0[0].clone()]);
        let found = found(&units, &has, &judged, &later);
        let open = found
            .unasked
            .iter()
            .map(|own| (format!("{}:{}", own.text, own.unit), own.lacks.clone(), own.what.join(" ")));
        let expected = [
            ("one:2", Lacks::Caller, "A.dead"),
            ("one:3", Lacks::Caller, "A.dead"),
            ("one:a table", Lacks::Caller, "A.dead"),
            ("one:10", Lacks::Theorem, "A.Rule"),
            ("one:11", Lacks::Caller, "A.Rule A.dead"),
            ("one:12", Lacks::Later("one#9".into()), "A.alone"),
            ("one:13", Lacks::Caller, "A.alone A.dead"),
            ("two:2", Lacks::Caller, "lean/A/One.lean:7"),
            ("two:6", Lacks::Caller, "lean/A/Two.lean:1"),
        ];
        let expected = expected.map(|(unit, lacks, what)| (unit.to_string(), lacks, what.to_string()));
        assert_eq!(open.collect::<Vec<_>>(), expected);
        assert_eq!(found.written["Shapes"], [20, 2]);
        assert_eq!(found.unknown, ["Gone.name".to_string()].into());
        let shown = show(&found, true);
        assert!(shown.starts_with("one:2\ta caller\tA.dead\n"), "{shown}");
        assert!(shown.contains("one:12\ta caller: one#9\tA.alone\n"), "{shown}");
        assert!(shown.contains("| **All** | 20 | 7 | 1 | 1 | 2 |"), "{shown}");
        let said = in_words(&found.unasked, "0123456789abcdef");
        assert!(said.starts_with("7 are written, and nothing asks for their Lean (spec 006 FR17, at 012345678): `cargo xtask callers one two`"), "{said}");
        assert!(said.lines().count() == 2 && in_words(&[], "0123456789").is_empty(), "{said}");
        assert!(Judged::read("declared\tA\t1\t2\tA.b\tperhaps").is_err());
        let kept: Found = serde_json::from_str(&serde_json::to_string(&found).unwrap()).unwrap();
        assert_eq!(kept, found);
    }

    /// spec 006 FR17: the marks of AV1's text name several units in a line.
    #[test]
    fn a_line_can_mark_several_units() {
        let mut has = Has::default();
        for line in [
            "7.11.3-4 1-2,note-3 lean A.one A.two",
            "B 1 lean A.three",
            "2 1 reader",
            "gives A.one some_element",
        ] {
            has.add_line_of_av1(line).unwrap();
        }
        let units: Vec<&str> = has.0.keys().map(|(_, unit)| unit.as_str()).collect();
        assert_eq!(
            units,
            ["7.11.3/1", "7.11.3/2", "7.11.3/note-3", "7.11.4/1", "7.11.4/2", "7.11.4/note-3", "B/1"]
        );
        assert_eq!(has.0[&("av1-spec".to_string(), "7.11.4/2".to_string())].names.len(), 2);
        // Every line that is in the repository.
        let tree = Tree::load(&Repo::find().unwrap()).unwrap();
        let lines = tree.files[OF_AV1].lines().filter(|line| !line.is_empty() && !line.starts_with('#'));
        let mut all = Has::default();
        lines.for_each(|line| all.add_line_of_av1(line).unwrap());
        assert!(all.0.len() > 200 && tree.files.contains_key(OF_PDF), "{}", all.0.len());
    }

    /// spec 006 FR17: what a `main` uses is asked for, all the way down and also through what is compiled for a recursive definition; a test's use, a theorem and a definition that only its own
    /// kind calls ask for nothing. What a theorem says of Lean that is asked for says what that does.
    #[test]
    fn a_program_asks_for_what_it_uses() {
        let repo = Repo::find().unwrap();
        let stock = Stock::find(&repo).unwrap();
        let place = std::env::temp_dir().join(format!("lean-web-asked-{}", std::process::id()));
        let modules = [
            (
                "Net.Http",
                "namespace Net\ndef step (n : Nat) : Nat := n + 1\n\
                 def loop : Nat → Nat\n  | 0 => 0\n  | n + 1 => step (loop n)\n\
                 def dead : Nat → Nat\n  | 0 => 0\n  | n + 1 => dead n\ndef besideDead := dead 3\n\
                 structure Shape where\n  size : Nat\n  color : Nat\ndef area (s : Shape) : Nat := s.size\n\
                 def Holds (n m : Nat) : Prop := m = n\ndef Never (n m : Nat) : Prop := m = n + n\n\
                 def slow (n : Nat) : Nat := n\ndef unsaid (n : Nat) : Nat := n\n\
                 theorem loop_holds : Holds 0 (loop 0) := rfl\ntheorem never_holds : Never 0 (dead 0) := rfl\n\
                 theorem loop_is_slow : ∀ n, loop n = slow n\n  | 0 => rfl\n  | n + 1 => by simp [loop, step, slow, loop_is_slow n]\n\
                 end Net\n",
            ),
            ("Net.Examples", "namespace Net\ndef shown : Nat := 5\ndef unseen : Nat := 6\nend Net\n"),
            (
                "Net.HttpTest",
                "import Net.Http\nimport Net.Examples\nnamespace Net\ntheorem unsaid_is_loop : loop 0 = unsaid 0 := rfl\ndef ofTest := dead 1\n\
                 theorem tried : shown = 5 := rfl\nend Net\n",
            ),
            (
                "Net.Run.Main",
                "import Net.Http\ndef main : IO Unit := IO.println (Net.loop 2 + Net.area ⟨1, 2⟩)\n",
            ),
        ];
        let mut built = Vec::new();
        for (name, text) in modules {
            let source = place.join(name.replace('.', "/")).with_extension("lean");
            std::fs::create_dir_all(source.parent().unwrap()).unwrap();
            std::fs::write(&source, text).unwrap();
            let mut lean = stock.command(&repo, &stock.program("lean"), &place);
            lean.arg("--root").arg(&place).arg(&source).arg("-o").arg(source.with_extension("olean"));
            lean.arg("-i").arg(source.with_extension("ilean"));
            repo::output(&mut lean).unwrap();
            built.push(Module::new(&format!("subprojects/net/lean/{}.lean", name.replace('.', "/")), text));
        }
        let judged = judge(&repo, &stock, &place, &built).unwrap();
        std::fs::remove_dir_all(&place).unwrap();
        let names = judged.by_name();
        for (name, asks) in [
            ("main", Asks::Asked),
            ("Net.loop", Asks::Asked),
            ("Net.step", Asks::Asked),
            ("Net.Shape", Asks::Asked),
            ("Net.Shape.color", Asks::Asked),
            ("Net.area", Asks::Asked),
            ("Net.loop_holds", Asks::Asked),
            ("Net.Holds", Asks::Proved),
            ("Net.slow", Asks::Proved),
            ("Net.dead", Asks::Nothing),
            ("Net.besideDead", Asks::Nothing),
            ("Net.Never", Asks::Unproved),
            ("Net.never_holds", Asks::Nothing),
            ("Net.unsaid", Asks::Nothing),
            ("Net.ofTest", Asks::Nothing),
            // What a text gives as an example is there for the tests.
            ("Net.shown", Asks::Asked),
            ("Net.unseen", Asks::Nothing),
        ] {
            assert_eq!(names.get(name), Some(&asks), "{name}");
        }
        // With its lines, by which a comment is known to be about it.
        assert_eq!(judged.at("Net.Http", 4), Some(Asks::Asked));
        assert_eq!(judged.at("Net.Http", 8), Some(Asks::Nothing));
    }
}
