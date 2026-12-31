//! The file that a run of Lean reads (spec 017 FR3): every file of the locale data that Intl needs, as a tree of elements, a line for each.
//!
//! A line has fields with a tab between them: how deep the element is, its name, each attribute that distinguishes it as `@name=value` and
//! each other one that is a value as `%name=value`, by their names in alphabetical order, and its text behind a `"`. In a value `\` stands in front of `t`, `n`, `r` or itself.
//! A line `# path` stands in front of each file, and the first line says how many there are; the lines after it say where each begins, so that a run
//! reads only those that it asks for.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::Path;

use anyhow::{Context as _, Result, bail, ensure};

use crate::dtd::{DocumentType, Kind};
use crate::xml::{self, Element};

/// The directories of a release that Intl reads.
const DIRECTORIES: [&str; 7] = ["main", "supplemental", "bcp47", "collation", "segments", "rbnf", "validity"];

/// The files that have no XML and are in the format of the Character Database: a line for each entry, whose fields have a `;` between them.
const TABLES: [&str; 1] = ["properties/scriptMetadata"];

/// Every file, by its path without its ending: `main/en_GB`.
pub fn read(release: &Path) -> Result<BTreeMap<String, String>> {
    let common = release.join("data/common");
    let mut types: BTreeMap<String, DocumentType> = BTreeMap::new();
    let mut found = BTreeMap::new();
    for directory in DIRECTORIES {
        let own = common.join(directory);
        let mut count = 0;
        for entry in std::fs::read_dir(&own).with_context(|| format!("reading {}", own.display()))? {
            let path = entry?.path();
            if path.extension().is_none_or(|ending| ending != "xml") {
                continue;
            }
            count += 1;
            let name = path.file_stem().and_then(|name| name.to_str()).context("a file without a name")?;
            let name = format!("{directory}/{name}");
            let source =
                std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
            let root = xml::read(&source).with_context(|| name.clone())?;
            let own_type = match types.get(&root.name) {
                Some(known) => known,
                None => {
                    let read = document_type(&common, &source).with_context(|| name.clone())?;
                    types.entry(root.name.clone()).or_insert(read)
                }
            };
            let mut lines = String::new();
            write_element(&mut lines, &root, 0, own_type).with_context(|| name.clone())?;
            found.insert(name, lines);
        }
        ensure!(count > 0, "{} has no XML", own.display());
    }
    for name in TABLES {
        let path = common.join(format!("{name}.txt"));
        let text = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
        found.insert(name.to_string(), write_table(&text)?);
    }
    Ok(found)
}

/// The entries of a table as elements: the first field tells an entry from the others, and each field has its number for a name.
fn write_table(text: &str) -> Result<String> {
    let mut lines = "0\ttable\n".to_string();
    for line in
        text.lines().map(|line| line.split('#').next().unwrap_or("").trim()).filter(|line| !line.is_empty())
    {
        write!(lines, "1\tentry")?;
        for (i, field) in line.split(';').enumerate() {
            write!(lines, "\t{}{i}={}", if i == 0 { '@' } else { '%' }, escaped(field.trim()))?;
        }
        lines.push('\n');
    }
    Ok(lines)
}

/// The document type that a file names.
fn document_type(common: &Path, source: &str) -> Result<DocumentType> {
    let named = source.split_once("<!DOCTYPE").context("a file without a document type")?.1;
    let path = named.split(['"', '\'']).nth(1).context("a document type without a path")?;
    let name = path.rsplit('/').next().context("a path without a name")?;
    let path = common.join("dtd").join(name);
    let text = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
    DocumentType::read(&text).with_context(|| name.to_string())
}

fn write_element(lines: &mut String, element: &Element, depth: usize, of: &DocumentType) -> Result<()> {
    write!(lines, "{depth}\t{}", element.name)?;
    let mut attributes: Vec<(Kind, &str, String)> = Vec::new();
    for (name, value) in &element.attributes {
        // How far an element has been confirmed is a remark for its document type, and says all the same whether a program takes it (`Intl.Data.Draft`).
        let kind = if name == "draft" { Some(Kind::Value) } else { of.kind(&element.name, name) };
        let Some(kind) = kind else {
            bail!("line {}: the document type has no `{name}` for <{}>", element.line, element.name);
        };
        attributes.push((kind, name, of.value(&element.name, name, value)));
    }
    for (name, kind, value) in of.defaults(&element.name) {
        if element.attributes.iter().all(|(own, _)| own != name) {
            attributes.push((kind, name, value.to_string()));
        }
    }
    // Two elements are the same when the attributes that distinguish them are, in whatever order a file has them.
    attributes.sort_by_key(|(_, name, _)| *name);
    for (kind, name, value) in attributes {
        let mark = match kind {
            Kind::Key => '@',
            Kind::Value => '%',
            Kind::Remark => continue,
        };
        write!(lines, "\t{mark}{name}={}", escaped(&value))?;
    }
    if !element.text.is_empty() {
        write!(lines, "\t\"{}", escaped(&element.text))?;
    }
    lines.push('\n');
    element.children.iter().try_for_each(|child| write_element(lines, child, depth + 1, of))
}

fn escaped(value: &str) -> String {
    value.replace('\\', "\\\\").replace('\t', "\\t").replace('\n', "\\n").replace('\r', "\\r")
}

/// The file: its index, then every file.
pub fn write(version: &str, files: &BTreeMap<String, String>) -> Result<String> {
    let mut index = format!("cldr\t{version}\t{}\n", files.len());
    let mut at = 0;
    for (name, lines) in files {
        writeln!(index, "{name}\t{at}\t{}", lines.len())?;
        at += lines.len();
    }
    Ok(files.values().fold(index, |all, lines| all + lines))
}
