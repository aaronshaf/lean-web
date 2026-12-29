//! The files of one edition: where its text, its transcription and its generated Lean are.
//!
//! A part of the standard is a clause of the second level (`sec-if-statement`) with everything under
//! it, or a clause of the first level without its subclauses. Each part has a notation file, and
//! beside it, under `layout/`, its layout and its words.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, bail, ensure};

use crate::corrections::{self, Correction};
use crate::file::{self, Clause};
use crate::layout::{Filler, Words};
use crate::phrase::Phrasebook;
use crate::spec::Spec;

/// An edition of ECMA-262. Its name, such as `es2026`, says where everything about it is.
#[derive(Clone, Debug)]
pub struct Edition {
    pub name: String,
    /// `ECMA-262, ES2026`
    pub title: String,
    /// The directory with `spec.html`.
    pub source: PathBuf,
    /// The transcription: `spec-data/ecma262/es2026`.
    pub data: PathBuf,
    /// The generated modules: `lean/Ecma/Gen/Es2026`.
    pub lean: PathBuf,
    /// Their namespace: `Ecma.Gen.Es2026`.
    pub namespace: String,
}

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
    /// The part's own lines, each with its number in `spec.html` from 1. A subclause that is a part
    /// of its own is one line that names it.
    pub fn text(&self, spec: &Spec) -> Vec<(usize, String)> {
        let mut out = Vec::new();
        let mut i = self.start;
        while i < self.end {
            match self.without.iter().find(|(start, ..)| *start == i) {
                Some((_, end, id)) => {
                    out.push((spec.numbers[i], format!("  {{{{clause {id}}}}}")));
                    i = *end;
                }
                None => {
                    out.push((spec.numbers[i], spec.lines[i].clone()));
                    i += 1;
                }
            }
        }
        out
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
        let mut chars = name.chars();
        let module: String = chars.next().into_iter().flat_map(char::to_uppercase).chain(chars).collect();
        Edition {
            name: name.to_string(),
            title: format!("ECMA-262, {}", name.to_uppercase()),
            source: source.to_path_buf(),
            data: Path::new("spec-data/ecma262").join(name),
            lean: Path::new("lean/Ecma/Gen").join(&module),
            namespace: format!("Ecma.Gen.{module}"),
        }
    }

    /// The edition's phrasebook, which is data like the transcription.
    pub fn phrasebook(&self) -> Result<Phrasebook> {
        let path = self.data.join("phrasebook.txt");
        Phrasebook::parse(&read(&path)?).with_context(|| format!("in {}", path.display()))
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
        let mut open = vec![self.lean.clone()];
        while let Some(dir) = open.pop() {
            for path in sorted(&dir)? {
                let within = path.strip_prefix(&self.lean)?.to_string_lossy().into_owned();
                if path.is_dir() {
                    open.push(path);
                } else if !files.contains_key(&within) {
                    std::fs::remove_file(&path).with_context(|| format!("removing {}", path.display()))?;
                    changed += 1;
                }
            }
        }
        Ok(changed)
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
        ensure!(again == self.clauses, "the notation of {} reads back differently", self.id);
        Ok(())
    }
}

fn name_of(path: &Path) -> Result<String> {
    let name = path.file_name().and_then(|n| n.to_str()).context("a file name")?;
    Ok(name.to_string())
}

/// The entries of a directory, by name.
fn sorted(dir: &Path) -> Result<Vec<PathBuf>> {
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
