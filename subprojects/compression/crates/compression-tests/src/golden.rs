//! The frames and dictionaries of facebook/zstd's tests (spec 062 FR15): the files that its command has to take and the ones
//! that it has to refuse, the examples of its two texts about what its decoder got wrong, and a dictionary that is none. None
//! says what a frame decodes to, or after how many bytes it is refused, so that is what the pinned decoder says.

use std::path::Path;

use anyhow::{Context as _, Result, ensure};
use conformance::Case;
use serde_json::{Value, json};

use crate::case::{Format, Hex, read_hex};
use crate::node::{Node, is_called};
use crate::vectors::{case, of_reference, read};

/// The example that is no frame, though the text about it says so: it has no content, and so its window and the largest block
/// have no bytes either (RFC 8878 §3.1.1.1.2, §3.1.1.2.4), but its block has two. The pinned decoder refuses it too.
const NO_WINDOW: &str = "Compressed block with 0 literals and 0 sequences";

/// What is wrong with a frame that has to be refused, by the name of its file or of its section.
const WRONG: [(&str, &str); 7] = [
    (NO_WINDOW, "error.blockSize"),
    ("off0.bin.zst", "error.offset"),
    ("truncated_huff_state.zst", "error.weights"),
    ("zeroSeq_extraneous.zst", "error.extraData"),
    ("Matches into a formatted dictionary header", "error.offset"),
    ("Truncated Huffman states", "error.weights"),
    ("Offset == 0", "error.offset"),
];

/// The section about frames without a magic number, which spec 062 leaves out.
const MAGICLESS: &str = "Magicless format";

/// The cases, from the directory of the input.
pub fn cases(zstd: &Path, node: &mut Node) -> Result<Vec<Case>> {
    let mut cases = Vec::new();
    for directory in ["golden-decompression", "golden-decompression-errors"] {
        for (name, frame) in files(&zstd.join("tests").join(directory))? {
            let id = format!("zstd/{directory}/{name}");
            cases.push(match directory {
                "golden-decompression" => taken(node, case(id, Format::ZstdFile, frame, Value::Null))?,
                _ => refused(node, case(id, Format::ZstdFile, frame, Value::Null), &name)?,
            });
        }
    }
    for example in examples(&read(&zstd.join("doc/decompressor_errata.md"))?)? {
        cases.push(match example.title.as_str() {
            MAGICLESS => continue,
            NO_WINDOW => refused(node, example.case("errata"), NO_WINDOW)?,
            _ => taken(node, example.case("errata"))?,
        });
    }
    for example in examples(&read(&zstd.join("doc/decompressor_permissive.md"))?)? {
        cases.push(refused(node, example.case("permissive"), &example.title)?);
    }
    for (name, dictionary) in dictionaries(&read(&zstd.join("tests/invalidDictionaries.c"))?)? {
        let expected = json!({ "ended": "error.dictionaryFormat", "seen": 0 });
        let mut case = case(format!("zstd/invalid-dictionaries/{name}"), Format::Zstd, Vec::new(), expected);
        case.request["dictionary"] = json!(Hex(dictionary));
        let theirs = of_reference(node, &case.request)?;
        ensure!(theirs["ended"] == "error.dictionary_corrupted", "the pinned decoder takes {}", case.id);
        cases.push(case);
    }
    ensure!(cases.len() > 10, "only {} frames in {}", cases.len(), zstd.display());
    Ok(cases)
}

/// What is not there, with the reason.
pub fn left_out(zstd: &Path) -> Result<Vec<(String, String)>> {
    let examples = examples(&read(&zstd.join("doc/decompressor_errata.md"))?)?;
    let magicless = examples.iter().filter(|example| example.title == MAGICLESS);
    let why = "is a frame without a magic number, which spec 062 FR1 leaves out";
    Ok(magicless.map(|example| (example.id("errata"), why.to_string())).collect())
}

/// The files of a directory, by their names, but for those that are for git.
pub fn files(directory: &Path) -> Result<Vec<(String, Vec<u8>)>> {
    let mut files = Vec::new();
    for entry in std::fs::read_dir(directory).with_context(|| format!("reading {}", directory.display()))? {
        let path = entry?.path();
        let name = path.file_name().and_then(|name| name.to_str()).context("a name that is no text")?;
        if !name.starts_with(".git") {
            files.push((name.to_string(), std::fs::read(&path)?));
        }
    }
    files.sort();
    Ok(files)
}

/// A case whose frame has to be taken, with what the pinned decoder makes of it.
fn taken(node: &mut Node, case: Case) -> Result<Case> {
    let expected = of_reference(node, &case.request)?;
    ensure!(expected["ended"] == "done", "the pinned decoder refuses {}: {expected}", case.id);
    Ok(Case { expected, ..case })
}

/// A case whose frame has to be refused: for the reason that is known, if it is, and after as many bytes as the pinned decoder
/// takes to see it.
fn refused(node: &mut Node, case: Case, name: &str) -> Result<Case> {
    let theirs = of_reference(node, &case.request)?;
    let ended = theirs["ended"].as_str().unwrap_or_default();
    let ours = wrong(name);
    let is_same = if ours == "error" { ended.starts_with("error.") } else { is_called(ours, ended) };
    ensure!(is_same, "the pinned decoder says {ended} of {}, not {ours}", case.id);
    Ok(Case { expected: json!({ "ended": ours, "seen": theirs["seen"] }), ..case })
}

/// The error of a frame, by the name of its file or of its section.
fn wrong(name: &str) -> &'static str {
    WRONG.iter().find(|(of, _)| *of == name).map_or("error", |(_, error)| error)
}

/// An example of a text: the title of its section, a frame, and sometimes a dictionary.
struct Example {
    title: String,
    frame: Vec<u8>,
    dictionary: Option<Vec<u8>>,
}

impl Example {
    fn id(&self, text: &str) -> String {
        let words = self.title.split(|c: char| !c.is_ascii_alphanumeric()).filter(|word| !word.is_empty());
        format!("zstd/{text}/{}", words.collect::<Vec<_>>().join("-").to_lowercase())
    }

    fn case(&self, text: &str) -> Case {
        let mut case = case(self.id(text), Format::Zstd, self.frame.clone(), Value::Null);
        if let Some(dictionary) = &self.dictionary {
            case.request["dictionary"] = json!(Hex(dictionary.clone()));
        }
        case
    }
}

/// The examples of a text, such as ``**Example Frame**: `28b5 2ffd 2000 1500 0000 00` ``, below titles that a line of dashes
/// is under. Where the text names a file instead, that is one of the files.
fn examples(text: &str) -> Result<Vec<Example>> {
    let (mut examples, mut title, mut dictionary) = (Vec::new(), "", None);
    let mut before = "";
    for line in text.lines() {
        if line.len() > 3 && line.bytes().all(|byte| byte == b'-') {
            (title, dictionary) = (before.trim(), None);
        }
        let digits = |label: &str| line.strip_prefix(label)?.trim().strip_prefix('`')?.strip_suffix('`');
        if let Some(digits) = digits("**Example Dictionary**:") {
            dictionary = Some(read_hex(&digits.replace(' ', ""))?);
        }
        if let Some(digits) = digits("**Example Frame**:") {
            let frame = read_hex(&digits.replace(' ', "")).with_context(|| title.to_string())?;
            examples.push(Example { title: title.to_string(), frame, dictionary: dictionary.take() });
        }
        before = line;
    }
    Ok(examples)
}

/// The dictionaries of a table of C such as `dictionaries[] = { {one, sizeof(one)}, {NULL, 0}, };`, each with its bytes from
/// an array such as `static const char one[] = { 0x37, 0xa4 };`.
fn dictionaries(source: &str) -> Result<Vec<(&str, Vec<u8>)>> {
    let braces = |start: &str| -> Result<&str> {
        let (_, rest) = source.split_once(start).with_context(|| format!("no `{start}`"))?;
        Ok(rest.split_once("};").with_context(|| format!("no end of `{start}`"))?.0)
    };
    let mut found = Vec::new();
    for entry in braces("dictionaries[] = {")?.split('{').skip(1) {
        let name = entry.split(',').next().unwrap_or_default().trim();
        if name == "NULL" {
            break;
        }
        let numbers = braces(&format!("static const char {name}[] = {{"))?;
        let numbers = numbers.split(',').map(str::trim).filter(|number| !number.is_empty());
        let byte = |number: &str| -> Result<u8> {
            let digits = number.strip_prefix("0x").with_context(|| format!("`{number}` is no byte"))?;
            Ok(u8::from_str_radix(digits, 16)?)
        };
        found.push((name, numbers.map(byte).collect::<Result<_>>()?));
    }
    ensure!(!found.is_empty(), "no dictionaries");
    Ok(found)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 062 FR15: the examples of a text have their titles, and a dictionary belongs to the frame after it.
    #[test]
    fn examples_are_read_from_a_text() {
        let text = "Texts\n=====\n\nOne (1)\n-------\n**Example Dictionary**: `37a4 30ec`\n\n**Example Frame**: `28b5 2f`\n\n\
                    Two\n---\n\n**Example Frame**: see a file\n\nThree\n-----\n**Example Frame**: `00`\n";
        let examples = examples(text).unwrap();
        let shown: Vec<_> =
            examples.iter().map(|e| (e.id("errata"), e.frame.clone(), e.dictionary.clone())).collect();
        assert_eq!(
            shown,
            [
                ("zstd/errata/one-1".to_string(), vec![0x28, 0xb5, 0x2f], Some(vec![0x37, 0xa4, 0x30, 0xec])),
                ("zstd/errata/three".to_string(), vec![0], None),
            ]
        );
    }

    /// spec 062 FR15: the dictionaries of a table of C have the bytes of their arrays, and what is refused has a name when the
    /// file or the title says one.
    #[test]
    fn dictionaries_are_read_as_c_has_them() {
        let table = "static const dictionary dictionaries[] = {\n  {one, sizeof(one)},\n  {NULL, 0},\n};\n";
        let read =
            |array: &str| Ok::<_, anyhow::Error>(dictionaries(&format!("{array}\n{table}"))?[0].1.clone());
        assert_eq!(read("static const char one[] = {\n  0x37, 0xa4,\n  0x00\n};").unwrap(), [0x37, 0xa4, 0]);
        assert!(read("static const char one[] = { 7 };").is_err() && read("").is_err());
        assert!(dictionaries("dictionaries[] = { {NULL, 0} };").is_err());
        assert_eq!((wrong("off0.bin.zst"), wrong("other.zst")), ("error.offset", "error"));
    }
}
