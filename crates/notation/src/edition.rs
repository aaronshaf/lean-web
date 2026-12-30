//! The files of one edition: where its text, its transcription and its generated Lean are.
//!
//! A part of the standard is a clause of the second level (`sec-if-statement`) with everything under
//! it, or a clause of the first level without its subclauses. Each part has a notation file, and
//! beside it, under `layout/`, its layout and its words.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, bail, ensure};
use versions::Versions;

use crate::corrections::{self, Correction};
use crate::file::{self, Clause};
use crate::later::Instead;
use crate::layout::{Filler, Words};
use crate::names::Names;
use crate::phrase::Phrasebook;
use crate::places;
use crate::spec::{At, Changes, Spec};

/// An edition of ECMA-262, or a text that adds to one and changes it. Its name, such as `es2026`, says where everything about it is.
#[derive(Clone, Debug)]
pub struct Edition {
    pub name: String,
    /// `ECMA-262, ES2026`
    pub title: String,
    /// The directory with its text.
    pub source: PathBuf,
    /// The file there: `spec.html`.
    pub file: String,
    /// The transcription: `spec-data/ecma262/es2026`.
    pub data: PathBuf,
    /// The generated modules: `lean/Ecma/Gen/Es2026`. Those of a later text are among the edition's.
    pub lean: PathBuf,
    /// Their namespace: `Ecma.Gen.Es2026`.
    pub namespace: String,
    /// For a text that adds to an edition and changes it: which edition that is.
    pub of: Option<Box<Edition>>,
    /// The name that the text has among the project's inputs.
    pub input: String,
    /// The clauses of its first level that are about another standard.
    pub without: Vec<String>,
}

/// The file that says of a text that it is a later one, and of what.
const ABOUT: &str = "about.txt";

/// The file with the marks of a text that has no layouts.
const MARKS: &str = "marks.txt";

/// A part of the standard's text.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Part {
    /// The id of its clause.
    pub id: String,
    /// The id of the first-level clause it is in.
    pub top: String,
    /// The number of its clause.
    pub number: String,
    /// Its lines in `spec.html`.
    pub start: usize,
    pub end: usize,
    /// For a clause of the first level, the lines of its subclauses, and their ids.
    pub without: Vec<(usize, usize, String)>,
}

/// The parts of a standard, in order.
pub fn parts(spec: &Spec) -> Vec<Part> {
    let mut out = Vec::new();
    for top in &spec.clauses {
        let part = |clause: &crate::spec::Clause, without| Part {
            id: clause.id.clone(),
            top: top.id.clone(),
            number: clause.number.clone(),
            start: clause.start,
            end: clause.end,
            without,
        };
        out.push(part(top, top.children.iter().map(|c| (c.start, c.end, c.id.clone())).collect()));
        out.extend(top.children.iter().map(|c| part(c, vec![])));
    }
    out
}

impl Part {
    /// The part's own lines, each with its place. A subclause that is a part of its own is one line that names it.
    pub fn text(&self, spec: &Spec) -> Vec<(At, String)> {
        let mut out = Vec::new();
        let mut i = self.start;
        while i < self.end {
            match self.without.iter().find(|(start, ..)| *start == i) {
                Some((_, end, id)) => {
                    out.push((spec.places[i].clone(), format!("  {{{{clause {id}}}}}")));
                    i = *end;
                }
                None => {
                    out.push((spec.places[i].clone(), spec.lines[i].clone()));
                    i += 1;
                }
            }
        }
        out
    }
}

/// A text that came after an edition. What is written here of one that has not been fetched can still be read, and nothing more: a release has
/// what is made without the texts whose words must not be in it (spec 003 FR14, spec 007 FR12).
pub enum LaterText {
    There(Edition),
    NotFetched { title: String, input: String, of: String },
}

impl LaterText {
    /// The name of the edition that it came after.
    fn edition(&self) -> Option<&str> {
        match self {
            LaterText::There(text) => text.of.as_ref().map(|of| of.name.as_str()),
            LaterText::NotFetched { of, .. } => Some(of),
        }
    }

    /// The text, for whoever cannot do without it.
    pub fn or_else_fetch(self) -> Result<Edition> {
        match self {
            LaterText::There(text) => Ok(text),
            LaterText::NotFetched { title, input, .. } => {
                bail!("{title} is not fetched; run `cargo xtask fetch {input}`")
            }
        }
    }
}

/// The three files of a part.
pub struct Files {
    pub notation: PathBuf,
    pub layout: PathBuf,
    pub words: PathBuf,
}

/// A part's transcription.
#[derive(Clone, Debug)]
pub struct Transcribed {
    pub id: String,
    /// The id of the first-level clause it is in.
    pub top: String,
    pub clauses: Vec<Clause>,
    pub layout: String,
    pub words: Words,
}

impl Edition {
    pub fn new(name: &str, source: &Path) -> Edition {
        let module = module_of(name);
        Edition {
            name: name.to_string(),
            title: format!("ECMA-262, {}", name.to_uppercase()),
            source: source.to_path_buf(),
            file: "spec.html".to_string(),
            data: directory_of(name),
            lean: Path::new("lean/Ecma/Gen").join(&module),
            namespace: format!("Ecma.Gen.{module}"),
            of: None,
            input: "ecma262".to_string(),
            without: vec![],
        }
    }

    /// The edition or the later text with a name.
    pub fn named(versions: &Versions, name: &str) -> Result<Edition> {
        match directory_of(name).join(ABOUT).is_file() {
            true => Edition::later(versions, &directory_of(name))?.or_else_fetch(),
            false => Ok(Edition::new(name, &versions.fetched("ecma262", name)?)),
        }
    }

    /// A text that adds to an edition and changes it: a proposal, or what the standard's draft has after the edition. `about.txt` has
    /// its title, the input that it is, the file there and the edition, a line for each. The edition can be read when the text is not there.
    fn later(versions: &Versions, data: &Path) -> Result<LaterText> {
        let (name, path) = (name_of(data)?, data.join(ABOUT));
        let text = read(&path)?;
        let all = |key| text.lines().filter_map(move |line| line.strip_prefix(key)?.strip_prefix(": "));
        let of = |key| all(key).next().with_context(|| format!("{} does not say its {key}", path.display()));
        let input = of("input")?;
        let version = versions.set(versions::DEFAULT_SET)?.version(input)?;
        let (title, edition) = (of("title")?.to_string(), of("edition")?);
        let Some(source) = versions.if_there(input, version)? else {
            return Ok(LaterText::NotFetched { title, input: input.to_string(), of: edition.to_string() });
        };
        // It is read with the names that the edition's text declares, so that text has to be there, too.
        let edition = Edition::named(versions, edition)?;
        ensure!(edition.of.is_none(), "{} is a later text of a later text", name);
        Ok(LaterText::There(Edition {
            name,
            title,
            source,
            file: of("file")?.to_string(),
            data: data.to_path_buf(),
            lean: edition.lean.clone(),
            namespace: edition.namespace.clone(),
            of: Some(Box::new(edition)),
            input: input.to_string(),
            without: all("without")
                .map(|line| line.split(' ').next().unwrap_or_default().to_string())
                .collect(),
        }))
    }

    /// The later texts of the edition, by their names, and whether each is there.
    pub fn later_texts(&self, versions: &Versions) -> Result<Vec<LaterText>> {
        let mut out = Vec::new();
        for path in sorted(self.data.parent().context("the directory of the editions")?)? {
            if path.join(ABOUT).is_file() {
                out.push(Edition::later(versions, &path)?);
            }
        }
        out.retain(|text| text.edition() == Some(self.name.as_str()));
        Ok(out)
    }

    /// The text, with its changes made when it is a later one.
    pub fn text(&self) -> Result<Spec> {
        self.text_with(if self.of.is_some() { Changes::Made } else { Changes::None })
    }

    fn text_with(&self, changes: Changes) -> Result<Spec> {
        Spec::read(&self.source.join(&self.file), changes)
    }

    /// Fail when a clause of a later text that takes the place of one of the edition was written for other steps than that one has: what the
    /// edition says there would get lost. `about.txt` has the differences that somebody has looked at, by a number made of the lines:
    /// `differs: sec-timestring #0123456789abcdef`.
    pub fn check_old_steps(&self, transcribed: &[Transcribed]) -> Result<()> {
        let Some(of) = &self.of else { return Ok(()) };
        let (now, before) = (of.text()?, self.text_with(Changes::Undone)?);
        let known = self.about("differs")?;
        let mut open: Vec<&String> = known.iter().collect();
        let mut problems = Vec::new();
        for clause in transcribed.iter().flat_map(|part| &part.clauses) {
            let Some(old) = &clause.of else { continue };
            if old.adds {
                let shown = words_of_rows(&before, &clause.id);
                let shows = |line: &String| {
                    format!("{} shows a row that is not new, and only new ones are read: {line}", clause.id)
                };
                problems.extend(shown.first().map(shows));
                continue;
            }
            // A clause that is all new says nothing about what was there.
            let (was, is) = (own_words_of(&before, &clause.id), own_words_of(&now, &old.clause));
            if was == is || was.is_empty() {
                continue;
            }
            let differs = format!("{} #{}", clause.id, places::number_of(&format!("{was:?}{is:?}")));
            match open.iter().position(|line| **line == differs) {
                Some(at) => drop(open.remove(at)),
                None => {
                    let only = |these: &[String], those: &[String]| {
                        these
                            .iter()
                            .filter(|line| !those.contains(line))
                            .map(|line| format!("\n    {line}"))
                            .collect::<String>()
                    };
                    problems.push(format!(
                        "differs: {differs}\n  its text before the changes has:{}\n  the edition has:{}",
                        only(&was, &is),
                        only(&is, &was)
                    ));
                }
            }
        }
        problems.extend(open.iter().map(|line| format!("nothing differs like this any more: {line}")));
        ensure!(
            problems.is_empty(),
            "about.txt of {} says something else:\n{}",
            self.name,
            problems.join("\n")
        );
        Ok(())
    }

    /// The edition's phrasebook, which is data like the transcription. A later text has that of its edition and one of its own.
    pub fn phrasebook(&self) -> Result<Phrasebook> {
        match &self.of {
            Some(of) => of.phrasebook_with(&[self]),
            None => self.phrasebook_with(&[]),
        }
    }

    /// What `phrasebook.txt` of this text has, with the words that it has by their place.
    pub fn own_phrasebook(&self) -> Result<String> {
        let path = self.data.join("phrasebook.txt");
        let text = read(&path)?;
        match self.of {
            Some(_) => places::words(&text, &self.text()?).with_context(|| format!("in {}", path.display())),
            None => Ok(text),
        }
    }

    /// The edition's phrasebook, and after it those of some later texts.
    pub fn phrasebook_with(&self, later: &[&Edition]) -> Result<Phrasebook> {
        let mut all = String::new();
        // Which lines are whose, for what is wrong with one.
        let mut whose = Vec::new();
        for text in [self].iter().chain(later) {
            whose.push(format!("{} from line {}", text.data.display(), all.lines().count() + 1));
            all += text.own_phrasebook()?.trim_end_matches('\n');
            all.push('\n');
        }
        Phrasebook::parse(&all).with_context(|| format!("in {}", whose.join(", ")))
    }

    /// Whether the notation is there. Where the terms of a text do not let us keep what it says, it is made from the text each time.
    pub fn is_committed(&self) -> bool {
        self.data.join("contents.txt").is_file()
    }

    /// The marks of the sentences of a text without layouts, from lines `<unit> <mark>`.
    pub fn marks(&self) -> Result<String> {
        let path = self.data.join(MARKS);
        if path.is_file() { read(&path) } else { Ok(String::new()) }
    }

    /// Write them.
    pub fn write_marks(&self, marks: &BTreeMap<String, String>) -> Result<()> {
        let mut text = format!(
            "# What makes the sentences of {} true here (docs/notation.md, \"Sentences outside the lists\").\n\n",
            self.title
        );
        marks.iter().for_each(|(unit, mark)| text += &format!("{unit} {mark}\n"));
        write(&self.data.join(MARKS), &text)
    }

    /// What `about.txt` says with a word: every line that starts with it.
    fn about(&self, key: &str) -> Result<Vec<String>> {
        let text = read(&self.data.join(ABOUT))?;
        let lines = text.lines().filter_map(|line| line.strip_prefix(key)?.strip_prefix(": "));
        Ok(lines.map(str::to_string).collect())
    }

    /// Whether a clause of a later text's first level is about another standard: `without: sec-temporal-intl amends ECMA-402`.
    pub fn leaves_out(&self, top: &str) -> bool {
        self.without.iter().any(|id| id == top)
    }

    /// The productions that a later text has in the place of some of the edition: `instead: Hat of sec-hats #<number>`.
    pub fn instead(&self) -> Result<Vec<Instead>> {
        let one = |line: String| {
            let read = || {
                let (name, rest) = line.split_once(" of ")?;
                let (clause, number) = rest.split_once(" #")?;
                Some(Instead {
                    name: name.to_string(),
                    clause: clause.to_string(),
                    number: number.to_string(),
                })
            };
            read().with_context(|| format!("not `<name> of <clause> #<number>`: {line}"))
        };
        self.about("instead")?.into_iter().map(one).collect()
    }

    /// The operations that the text can name, with those of the edition that it adds to.
    pub fn names(&self, spec: &Spec, book: &Phrasebook) -> Result<Names> {
        let own = Names::new(spec, book)?;
        let Some(of) = &self.of else { return Ok(own) };
        let text = of.text()?;
        let mut theirs = Names::new(&text, book)?;
        theirs.edition = text.all().iter().map(|clause| clause.id.clone()).collect();
        Ok(own.with(theirs))
    }

    /// The steps that are generated differently from how the edition writes them.
    pub fn corrections(&self) -> Result<Vec<Correction>> {
        let path = self.data.join("corrections.txt");
        match path.is_file() {
            true => corrections::parse(&read(&path)?).with_context(|| format!("in {}", path.display())),
            false => Ok(vec![]),
        }
    }

    /// Where the files of a part are.
    pub fn files(&self, top: &str, id: &str) -> Files {
        let layout = self.data.join("layout").join(top);
        Files {
            notation: self.data.join(top).join(format!("{id}.notation")),
            layout: layout.join(format!("{id}.html")),
            words: layout.join(format!("{id}.words")),
        }
    }

    /// Write the parts of the standard in its order, each with its number.
    pub fn write_contents(&self, spec: &Spec) -> Result<()> {
        let lines: Vec<String> = parts(spec).iter().map(|p| format!("{} {}\n", p.number, p.id)).collect();
        write(&self.data.join("contents.txt"), &lines.concat())
    }

    /// The clauses with something that is not transcribed yet, and how much, as the edition lists them.
    pub fn missing(&self) -> Result<Vec<(String, usize)>> {
        let path = self.data.join("missing.txt");
        let one = |line: &str| {
            let (id, count) = line.split_once(' ')?;
            Some((id.to_string(), count.parse().ok()?))
        };
        let text = read(&path)?;
        let lines = text.lines().filter(|line| !line.starts_with('#'));
        lines.map(|line| one(line).with_context(|| format!("in {}: {line}", path.display()))).collect()
    }

    /// Write that list.
    pub fn write_missing(&self, missing: &[(String, usize)]) -> Result<()> {
        let mut text = "\
# The clauses with something that is not transcribed yet: algorithms, rules, early errors, grammars and
# tables, by their number. `notation draft --write` writes this list, and `gen --check` checks it.
"
        .to_string();
        for (id, count) in missing {
            text += &format!("{id} {count}\n");
        }
        write(&self.data.join("missing.txt"), &text)
    }

    /// The ids of the parts, in the order of the standard.
    fn contents(&self) -> Result<Vec<String>> {
        let text = read(&self.data.join("contents.txt"))?;
        let id =
            |line: &str| Ok(line.split_once(' ').with_context(|| format!("no part: {line}"))?.1.to_string());
        text.lines().map(id).collect()
    }

    /// Read the transcription, by part, in the order of the standard.
    pub fn read(&self) -> Result<Vec<Transcribed>> {
        let contents = self.contents()?;
        let mut out = self.read_all()?;
        for part in &out {
            ensure!(contents.contains(&part.id), "contents.txt has no part {}", part.id);
        }
        out.sort_by_key(|part| contents.iter().position(|id| *id == part.id));
        Ok(out)
    }

    fn read_all(&self) -> Result<Vec<Transcribed>> {
        let mut out = Vec::new();
        for top in sorted(&self.data)? {
            if !top.is_dir() || top.ends_with("layout") {
                continue;
            }
            let top_name = name_of(&top)?;
            for path in sorted(&top)? {
                let name = name_of(&path)?;
                let Some(id) = name.strip_suffix(".notation") else {
                    bail!("not a notation file: {}", path.display())
                };
                let files = self.files(&top_name, id);
                let text = read(&files.notation)?;
                let clauses = file::parse(&text).with_context(|| format!("in {}", path.display()))?;
                let words = if files.words.exists() { read(&files.words)? } else { String::new() };
                let words = Words::parse(&words).with_context(|| format!("in {}", files.words.display()))?;
                let layout = read(&files.layout)?;
                out.push(Transcribed { id: id.to_string(), top: top_name.clone(), clauses, layout, words });
            }
        }
        // What a part without anything in the notation says is in its layout only.
        let known: Vec<String> = out.iter().map(|part| part.id.clone()).collect();
        for top in sorted(&self.data.join("layout"))? {
            for path in sorted(&top)? {
                let name = name_of(&path)?;
                let id = name.strip_suffix(".html").filter(|id| !known.iter().any(|known| known == id));
                let Some(id) = id else { continue };
                let (layout, top) = (read(&path)?, name_of(&top)?);
                let words = Words::default();
                out.push(Transcribed { id: id.to_string(), top, clauses: vec![], layout, words });
            }
        }
        Ok(out)
    }

    /// Write the three files of a part.
    pub fn write(&self, part: &Part, transcribed: &Transcribed) -> Result<()> {
        let files = self.files(&part.top, &part.id);
        if !transcribed.clauses.is_empty() {
            write(&files.notation, &file::show(&transcribed.clauses))?;
        }
        write(&files.layout, &transcribed.layout)?;
        match transcribed.words.0.is_empty() {
            true if files.words.exists() => {
                std::fs::remove_file(&files.words).context("removing a words file")?
            }
            true => {}
            false => write(&files.words, &transcribed.words.show())?,
        }
        Ok(())
    }
}

impl Edition {
    /// Write the generated Lean, and remove what is no longer generated. A file that is right
    /// already keeps its time, so that Lake does not build it again. The result is how many changed.
    pub fn write_lean(&self, files: &BTreeMap<String, String>) -> Result<usize> {
        let mut changed = 0;
        for (path, text) in files {
            let path = self.lean.join(path);
            if std::fs::read_to_string(&path).is_ok_and(|old| old == *text) {
                continue;
            }
            write(&path, text)?;
            changed += 1;
        }
        Ok(changed + self.remove_others(&self.lean, files)?)
    }
}

impl Edition {
    /// Remove what is in a directory of the generated Lean and not among the files, and the directories that have nothing then.
    fn remove_others(&self, dir: &Path, files: &BTreeMap<String, String>) -> Result<usize> {
        let mut removed = 0;
        for path in sorted(dir)? {
            let within = path.strip_prefix(&self.lean)?.to_string_lossy().into_owned();
            if path.is_dir() {
                removed += self.remove_others(&path, files)?;
                if sorted(&path)?.is_empty() {
                    std::fs::remove_dir(&path).with_context(|| format!("removing {}", path.display()))?;
                }
            } else if !files.contains_key(&within) {
                std::fs::remove_file(&path).with_context(|| format!("removing {}", path.display()))?;
                removed += 1;
            }
        }
        Ok(removed)
    }
}

impl Transcribed {
    /// Whether it is in an annex. Annex B changes the grammar and the rules of the clauses.
    pub fn in_annex(&self) -> bool {
        self.top == "sec-additional-ecmascript-features-for-web-browsers"
    }

    /// The part's text as the transcription prints it.
    pub fn print(&self, book: &Phrasebook) -> Result<Vec<String>> {
        Filler { book, words: &self.words }.fill(&self.clauses, &self.layout)
    }

    /// Fail unless the notation says the same when it is written and read again.
    pub fn check_notation(&self) -> Result<()> {
        let again = file::parse(&file::show(&self.clauses))?;
        let mut items = again.iter().zip(&self.clauses).flat_map(|(a, b)| a.items.iter().zip(&b.items));
        let other = items.find(|(a, b)| a != b).map(|(a, b)| format!("{a:?}\n  is not {b:?}"));
        ensure!(
            again == self.clauses,
            "the notation of {} reads back differently: {}",
            self.id,
            other.unwrap_or_default()
        );
        Ok(())
    }
}

/// The lines of a clause that are in no clause under it.
fn own_lines_of<'a>(spec: &'a Spec, id: &str) -> Vec<&'a str> {
    let all = spec.all();
    let Some(clause) = all.iter().find(|clause| clause.id == id) else { return vec![] };
    let is_own = |i: &usize| !clause.children.iter().any(|child| (child.start..child.end).contains(i));
    (clause.start..clause.end).filter(is_own).map(|i| spec.lines[i].trim()).collect()
}

/// What a clause defines, in the words of the text: its heading without the link that it can be, its steps and its grammars. Of a clause that
/// has only the heading there is nothing.
fn own_words_of(spec: &Spec, id: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut heading = String::new();
    // What ends the block that a line is in.
    let mut end = None;
    for line in own_lines_of(spec, id) {
        match end {
            Some(last) if line == last => end = None,
            Some("</h1>") => heading += &format!(" {line}"),
            Some(_) => out.push(line.to_string()),
            None => {
                let blocks =
                    [("<emu-alg", "</emu-alg>"), ("<emu-grammar", "</emu-grammar>"), ("<h1", "</h1>")];
                let block = blocks.iter().find(|(start, _)| line.starts_with(start));
                match line.strip_prefix("<h1>").and_then(|line| line.strip_suffix("</h1>")) {
                    Some(whole) => heading = whole.to_string(),
                    None => end = block.filter(|(_, last)| !line.ends_with(last)).map(|(_, last)| *last),
                }
            }
        }
    }
    if !out.is_empty() {
        out.insert(0, crate::names::linked(heading.trim()).1.trim().to_string());
    }
    out
}

/// What stands in the rows of the tables of a clause.
fn words_of_rows(spec: &Spec, id: &str) -> Vec<String> {
    let mut is_inside = false;
    let mut out = Vec::new();
    for line in own_lines_of(spec, id) {
        is_inside = is_inside && line != "</tr>" || line == "<tr>";
        let words = crate::terms::without_tags(line);
        out.extend((is_inside && !words.trim().is_empty()).then(|| line.to_string()));
    }
    out
}

fn name_of(path: &Path) -> Result<String> {
    let name = path.file_name().and_then(|n| n.to_str()).context("a file name")?;
    Ok(name.to_string())
}

/// Where the transcription with a name is.
fn directory_of(name: &str) -> PathBuf {
    Path::new("spec-data/ecma262").join(name)
}

/// `Es2026`
fn module_of(name: &str) -> String {
    let mut chars = name.chars();
    chars.next().into_iter().flat_map(char::to_uppercase).chain(chars).collect()
}

/// The entries of a directory, by name.
pub fn sorted(dir: &Path) -> Result<Vec<PathBuf>> {
    let entries = std::fs::read_dir(dir).with_context(|| format!("reading {}", dir.display()))?;
    let mut paths = entries.map(|e| Ok(e?.path())).collect::<Result<Vec<_>>>()?;
    paths.sort();
    Ok(paths)
}

/// Read a text file.
pub fn read(path: &Path) -> Result<String> {
    std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))
}

/// Write a text file, with its directory.
pub fn write(path: &Path, text: &str) -> Result<()> {
    if let Some(dir) = path.parent() {
        std::fs::create_dir_all(dir).with_context(|| format!("making {}", dir.display()))?;
    }
    std::fs::write(path, text).with_context(|| format!("writing {}", path.display()))
}
