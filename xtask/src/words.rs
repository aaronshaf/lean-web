//! `cargo xtask words`: no words of a text that may not be here are in the repository (spec 003 FR14, DEC-9). Most texts' sentences may be
//! quoted, with their notice; those of some may not, and these are cited by their numbers only. What only such a text has, in runs of a few
//! words, is looked for in every file of the repository and in the messages of the branch. `crates/words` compares; here is which text is
//! which, by `xtask/words.toml`.
//!
//! What is generated mostly needs no look: a generator finds only the inputs that it says it reads (`test-knowledge`, spec 003 FR8), what it
//! has in it is in the repository, and what it makes of such a text is in no release. What is made with a correction of a text may be in one,
//! for it has the corrected number or rule: there the words of the correction are looked for, too.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context as _, Result, ensure};
use serde::{Deserialize, Serialize};
use versions::{DEFAULT_SET, Version, Versions};

use crate::cli::{Args, Verdict};
use crate::modules::{self, Module};
use crate::programs::Programs;
use crate::repo::Repo;
use crate::tree::{self, Finding, Tree};
use crate::{commits, coverage, fetch, generate, layout, processes};

/// Whose words may be here, and what may be said all the same.
const LIST: &str = "xtask/words.toml";

/// The pins: titles of texts, and licenses in their own words.
const PINS: &str = "external.toml";

/// Where what only those texts have is kept, for it takes ten seconds to find.
const KEPT: &str = "target/words";

/// The crate that compares, and the inputs by which it reads PDFs.
pub const PACKAGE: &str = "words";
const NAMES: [&str; 3] = ["adobe-core14-metrics", "adobe-glyph-list", "encoding"];

#[derive(Debug, Default, Deserialize)]
#[serde(deny_unknown_fields)]
struct List {
    /// By the license of a version in `external.toml`: `yes: …`, or `no: …`.
    licenses: BTreeMap<String, String>,
    /// The same for the texts of one input, whatever its license says.
    texts: BTreeMap<String, String>,
    /// The inputs whose words may not be here, and that correct others: what is generated with one may be in a release.
    #[serde(default)]
    corrections: BTreeSet<String>,
    /// What anybody would write though such a text has it too, each with why.
    turns: BTreeMap<String, String>,
}

impl List {
    fn read(text: &str) -> Result<List> {
        let list: List = toml::from_str(text).with_context(|| format!("reading {LIST}"))?;
        for (name, says) in list.licenses.iter().chain(&list.texts) {
            may_be_here(says).with_context(|| format!("{LIST}: `{name}`"))?;
        }
        for (turn, why) in &list.turns {
            ensure!(!why.trim().is_empty(), "{LIST}: `{turn}` has no reason");
        }
        Ok(list)
    }

    /// Whether the words of a version of an input may be here. One that nobody has decided on may not, and an Internet-Draft is decided by
    /// itself, for the notices of drafts differ while their license reads the same.
    fn may_be_here(&self, input: &str, license: &str, is_draft: bool) -> Result<bool> {
        match (self.texts.get(input), self.licenses.get(license)) {
            (Some(says), _) => may_be_here(says),
            (None, Some(says)) if !is_draft => may_be_here(says),
            _ => Ok(false),
        }
    }
}

/// The committed list.
fn list(repo: &Repo) -> Result<List> {
    List::read(&fs::read_to_string(repo.path(LIST)).with_context(|| format!("reading {LIST}"))?)
}

/// Whether a version is an Internet-Draft, by its address.
fn is_draft(pin: &Version) -> bool {
    pin.addresses().any(|address| address.contains("/draft-"))
}

/// `yes: the W3C's` or `no: the ITU's Recommendations`.
fn may_be_here(says: &str) -> Result<bool> {
    let (answer, why) = says.split_once(": ").unwrap_or((says, ""));
    ensure!(
        matches!(answer, "yes" | "no") && !why.trim().is_empty(),
        "`{says}` is neither `yes: …` nor `no: …`"
    );
    Ok(answer == "yes")
}

/// What `words keep` is asked.
#[derive(Debug, Default, Serialize)]
struct Texts {
    texts: BTreeMap<String, Vec<PathBuf>>,
    others: Vec<PathBuf>,
    names: BTreeMap<String, PathBuf>,
}

/// What `words find` is asked.
#[derive(Debug, Default, Serialize)]
struct Files {
    files: Vec<(String, String)>,
    names: Vec<String>,
    turns: Vec<String>,
}

/// A line of what `words find` says.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Found {
    path: String,
    line: usize,
    text: String,
    words: String,
    turn: Option<usize>,
}

pub fn words(repo: &Repo, args: &Args) -> Result<Verdict> {
    let base = args.value("base").map_or_else(|| repo.merge_base(), |rev| Ok(rev.to_string()))?;
    if !with_corrections(&Tree::load(repo)?, &list(repo)?)?.is_empty() {
        generate::write_silently(repo)?;
    }
    let (verdict, without) = check(repo, &base)?;
    if let Some(without) = without {
        println!("{without}");
    }
    Ok(verdict)
}

/// The directories of the modules that are generated with corrections whose words may not be here.
fn with_corrections(tree: &Tree, list: &List) -> Result<Vec<String>> {
    let reads = generate::reads(tree)?;
    let has_one = |package: &String| reads[package].iter().any(|input| list.corrections.contains(input));
    let own = generate::packages(tree)?.into_iter().filter(|(package, _)| has_one(package));
    Ok(own.flat_map(|(_, writes)| writes).collect())
}

/// The files that git has, the messages of the commits since this one, and what is generated with corrections, as it is here. With what it
/// went without: a server need not keep every text.
pub fn check(repo: &Repo, base: &str) -> Result<(Verdict, Option<String>)> {
    check_with(repo, &built(repo)?, base)
}

fn check_with(repo: &Repo, program: &Path, base: &str) -> Result<(Verdict, Option<String>)> {
    let list = list(repo)?;
    let versions = Versions::load(&repo.root)?;
    let mut findings = unused(&list, &versions);
    let Read { texts, says, without } = texts(repo, &versions, &list)?;
    let kept = keep(repo, program, &texts, &says)?;
    let tree = Tree::load(repo)?;
    findings.extend(rules(&tree, &versions, &list)?);
    let known: BTreeSet<&str> = versions.inputs().map(|(name, _)| name).collect();
    let files = tree.files.iter().filter(|(path, _)| is_asked(path, &known));
    let mut files: Vec<(String, String)> = files.map(|(path, text)| (path.clone(), text.clone())).collect();
    let of_the_files = files.len();
    let commits = commits::since(repo, base)?.into_iter();
    files.extend(commits.map(|commit| (format!("commit {}", commit.hash), commit.message)));
    let messages = files.len() - of_the_files;
    let directories = with_corrections(&tree, &list)?;
    if !directories.is_empty() {
        let is_one = |module: &Module| directories.iter().any(|own| module.path.starts_with(own));
        let generated = modules::load(repo)?.into_iter().filter(is_one);
        files.extend(generated.map(|module| (module.path, module.text)));
        ensure!(files.len() > of_the_files + messages, "what is generated is not here: `cargo xtask gen`");
    }
    let generated = files.len() - of_the_files - messages;
    let titles: BTreeSet<String> = versions.inputs().map(|(_, input)| input.title.clone()).collect();
    let turns: Vec<String> = list.turns.keys().cloned().collect();
    let asked = Files { files, names: titles.into_iter().collect(), turns: turns.clone() };
    let mut find = Command::new(program);
    let said = processes::answer(find.arg("find").arg(&kept), &serde_json::to_string(&asked)?);
    let mut needed = BTreeSet::new();
    for line in said.context("looking for words")?.lines() {
        let found: Found = serde_json::from_str(line).with_context(|| format!("`{line}`"))?;
        match found.turn {
            Some(turn) => drop(needed.insert(turn)),
            None => findings.push(Finding::new(&found.path, found.line, message(&found))),
        }
    }
    // The text that has a turn can be one of those that are not here.
    let unneeded = turns.iter().enumerate().filter(|(i, _)| without.is_empty() && !needed.contains(i));
    findings.extend(unneeded.map(|(_, turn)| {
        Finding::new(LIST, 0, format!("`[turns]`: nothing says `{turn}`, or no such text has it"))
    }));
    // A file in another encoding would be passed over, and nobody would know.
    for path in
        tree.binary.iter().filter(|path| path.ends_with(".md") || path.ends_with(".txt") || is_source(path))
    {
        findings.push(Finding::new(
            path,
            0,
            "is not UTF-8, so nobody can say whose words are in it (spec 003 FR14)",
        ));
    }
    let verdict = tree::report("words", &mut findings);
    let count = texts.texts.len();
    println!(
        "words: {of_the_files} files, {messages} messages and {generated} generated modules against {count} texts whose words may not be \
         here"
    );
    let without = without.into_iter().collect::<Vec<_>>().join(", ");
    Ok((
        verdict,
        (!without.is_empty()).then(|| format!("without the words of these, which are not here: {without}")),
    ))
}

/// Files of rules (`crates/units`) of texts whose words may be here. Where a text has one, its sentences are named by their places and not
/// quoted, so that whoever has not the text could not say what a comment is held to.
fn rules(tree: &Tree, versions: &Versions, list: &List) -> Result<Vec<Finding>> {
    let mut found = Vec::new();
    for path in tree.files.keys() {
        let (_, inside) = layout::part(path);
        let ["spec-data", input, version, "rules.txt"] = inside.split('/').collect::<Vec<_>>()[..] else {
            continue;
        };
        let pin =
            versions.inputs().find(|(name, _)| *name == input).and_then(|(_, own)| own.versions.get(version));
        let Some(pin) = pin else {
            found.push(Finding::new(path, 0, format!("{PINS} has no {input} {version}")));
            continue;
        };
        if list.may_be_here(input, &pin.license, is_draft(pin))? {
            let message = "is of a text whose words may be here: its sentences are quoted (spec 004 FR25)";
            found.push(Finding::new(path, 0, message));
        }
    }
    Ok(found)
}

fn message(found: &Found) -> String {
    format!(
        "has words of {}, which may not be here (spec 003 FR14): “{}”. Cite its section and say it in other words, or quote a text that may \
         be quoted. What anybody would write gets a line in `[turns]` of {LIST}",
        found.text, found.words
    )
}

/// Whether a file is one that people write: Lean, Rust, a program of `tests/`, or a list.
fn is_source(path: &str) -> bool {
    path.rsplit_once('.').is_some_and(|(_, end)| {
        ["lean", "rs", "toml", "js", "mjs", "ts", "html", "json", "case"].contains(&end)
    })
}

/// The files that are looked at. The pins have titles of texts and say their licenses, the list has what it lets pass, and a notice,
/// `spec-data/<input>/<version>/LICENSE.md`, says a text's terms word for word, which is what it is for.
fn is_asked(path: &str, inputs: &BTreeSet<&str>) -> bool {
    let (_, inside) = layout::part(path);
    let parts: Vec<&str> = inside.split('/').collect();
    let is_a_notice = matches!(parts[..], ["spec-data", input, _, "LICENSE.md"] if inputs.contains(input));
    path != PINS && path != LIST && !is_a_notice
}

/// Lines of the list that are about nothing: a license that no version has, and a text that is no input.
fn unused(list: &List, versions: &Versions) -> Vec<Finding> {
    let pins = versions.inputs().flat_map(|(_, input)| input.versions.values());
    let licenses: BTreeSet<&str> = pins.map(|pin| pin.license.as_str()).collect();
    let inputs: BTreeSet<&str> = versions.inputs().map(|(name, _)| name).collect();
    let of_licenses = list.licenses.keys().filter(|license| !licenses.contains(license.as_str()));
    let of_licenses = of_licenses.map(|license| format!("no version in {PINS} has the license `{license}`"));
    let of_texts = list.texts.keys().chain(&list.corrections).filter(|name| !inputs.contains(name.as_str()));
    let of_texts = of_texts.map(|name| format!("{PINS} has no input `{name}`"));
    of_licenses.chain(of_texts).map(|message| Finding::new(LIST, 0, message)).collect()
}

/// The inputs whose words are looked at: every text, whether its words may be here or not. Of a suite, a program or its source nothing is
/// quoted, so nobody has to decide on its license.
pub fn inputs(repo: &Repo, versions: &Versions) -> Result<BTreeSet<String>> {
    let (list, no_text) = (list(repo)?, coverage::no_text_of_inputs(repo)?);
    let (mut found, mut wrong) = (BTreeSet::new(), BTreeSet::new());
    for (name, input) in versions.inputs() {
        for pin in input.versions.values() {
            if list.licenses.contains_key(&pin.license) || list.texts.contains_key(name) {
                found.insert(name.to_string());
            } else if !no_text.is_whole(name) {
                wrong.insert(format!("`{}`, of {name}", pin.license));
            }
        }
    }
    let wrong = wrong.into_iter().collect::<Vec<_>>().join("; ");
    ensure!(
        wrong.is_empty(),
        "{LIST} does not say whether the words of these licenses may be here (spec 003 FR14): {wrong}"
    );
    Ok(found)
}

/// The texts that are here.
struct Read {
    texts: Texts,
    /// Which these are, and whether their words may be here. With others, or another answer for one, there is something else to look for.
    says: String,
    /// The texts that are not here and may be gone, as their server does not keep them: nobody has looked for the words of these.
    without: BTreeSet<String>,
}

fn texts(repo: &Repo, versions: &Versions, list: &List) -> Result<Read> {
    let no_text = coverage::no_text_of_inputs(repo)?;
    let read_ones = inputs(repo, versions)?;
    let mut read = Read { texts: Texts::default(), says: String::new(), without: BTreeSet::new() };
    let mut needed = BTreeSet::new();
    for (name, input) in versions.inputs().filter(|(name, _)| read_ones.contains(*name)) {
        for (version, pin) in &input.versions {
            let may = list.may_be_here(name, &pin.license, is_draft(pin))?;
            let Some(directory) = versions.if_there(name, version)? else {
                let may_be_gone = input.kept_for.is_some() || pin.by_hand.is_some();
                let missing = if may_be_gone { &mut read.without } else { &mut needed };
                missing.insert(name.to_string());
                continue;
            };
            read.says += &format!("{name} {version} {} {may}\n", pin.hash);
            // Tests and pictures beside a text are no part of it, and what they say is no sentence of it.
            let files =
                coverage::files(&directory)?.into_iter().filter(|path| !may || !no_text.has(name, path));
            let files = files.map(|path| directory.join(path));
            match may {
                true => read.texts.others.extend(files),
                false => drop(read.texts.texts.insert(format!("{name} {version}"), files.collect())),
            }
        }
    }
    // Without one whose words may not be here, nobody would find them. Without one of the others, what is quoted from it can look like another's.
    let needed: Vec<String> = needed.into_iter().collect();
    ensure!(needed.is_empty(), "not here, and it takes every text: `cargo xtask fetch {}`", needed.join(" "));
    let has_pdf =
        |files: &Vec<PathBuf>| files.iter().any(|path| path.extension().is_some_and(|end| end == "pdf"));
    if read.texts.texts.values().any(has_pdf) || has_pdf(&read.texts.others) {
        let set = versions.set(DEFAULT_SET)?;
        for name in NAMES {
            read.texts.names.insert(name.to_string(), set.directory(name)?);
        }
    }
    Ok(read)
}

/// The file with what only those texts have, written if it is not there. It is another one for other texts, and for another program.
fn keep(repo: &Repo, program: &Path, texts: &Texts, says: &str) -> Result<PathBuf> {
    let own = fs::read(program).with_context(|| format!("reading {}", program.display()))?;
    let name = fetch::sha256(format!("{}\n{says}", fetch::sha256(&own)).as_bytes());
    let place = repo.path(KEPT);
    let kept = place.join(&name[..32]);
    if kept.is_file() {
        return Ok(kept);
    }
    // What was kept for others is not needed again: they are here no longer.
    let _ = fs::remove_dir_all(&place);
    fs::create_dir_all(&place).with_context(|| format!("creating {}", place.display()))?;
    let mut keep = Command::new(program);
    let said = processes::answer(keep.arg("keep").arg(&kept), &serde_json::to_string(texts)?);
    print!("{}", said.context("reading the texts whose words may not be here")?);
    Ok(kept)
}

/// Where the plain text of PDFs is kept.
const PLAIN: &str = "target/plain";

/// A file with what a PDF says, for whoever looks for a string in it: in the PDF itself it is compressed.
pub fn plain(repo: &Repo, pdf: &Path) -> Result<PathBuf> {
    let program = built(repo)?;
    let hash = |path: &Path| -> Result<String> {
        let bytes = fs::read(path).with_context(|| format!("reading {}", path.display()))?;
        Ok(fetch::sha256(&bytes))
    };
    let name = fetch::sha256(format!("{}\n{}", hash(&program)?, hash(pdf)?).as_bytes());
    let place = repo.path(PLAIN);
    let kept = place.join(&name[..32]);
    if !kept.is_file() {
        let versions = Versions::load(&repo.root)?;
        let set = versions.set(DEFAULT_SET)?;
        let names = NAMES.map(|name| Ok((name, set.directory(name)?)));
        let names: BTreeMap<&str, PathBuf> = names.into_iter().collect::<Result<_>>()?;
        fs::create_dir_all(&place).with_context(|| format!("creating {}", place.display()))?;
        let mut text = Command::new(program);
        processes::answer(text.arg("text").arg(pdf).arg(&kept), &serde_json::to_string(&names)?)
            .with_context(|| format!("reading {}", pdf.display()))?;
    }
    Ok(kept)
}

/// The program that compares, built now.
fn built(repo: &Repo) -> Result<PathBuf> {
    Ok(Programs::build(repo)?.path(PACKAGE))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::repo::Scratch;

    /// A text that nobody may quote, and one that anybody may. They are made up here.
    const LAMPS: &str = "Every lamp of the harbour is lit before the third bell rings, and its keeper writes the hour into the green book. A \
                         keeper who sleeps pays seven shells.";
    const BOATS: &str = "A keeper who sleeps pays seven shells. No boat leaves while the tide turns.";

    const LICENSES: &str =
        "[licenses]\n\"free\" = \"yes: it says so\"\n\"all rights\" = \"no: nobody asked\"\n";

    /// A repository with these files, which pins the two texts and has them, and the commit that all of them came with.
    fn with_texts(name: &str, files: &[(&str, &str)]) -> (Scratch, String) {
        let scratch = Scratch::new(name);
        let pin = |name: &str, title: &str, license: &str| {
            let hash = "0".repeat(64);
            format!(
                "[{name}]\ntitle = \"{title}\"\nused-by = [\"coverage\"]\nlatest = {{ fixed = \"it is one\" }}\n[{name}.versions.1]\n\
                 files = {{ \"a.txt\" = \"https://example.com/{name}\" }}\nhash = \"sha256:{hash}\"\nlicense = \"{license}\"\n"
            )
        };
        let external = pin("lamps", "Lamps of the harbour", "all rights") + &pin("boats", "Boats", "free");
        for (path, text) in [
            ("external/lamps/1/a.txt", LAMPS),
            ("external/boats/1/a.txt", BOATS),
            (".gitignore", "external/\ntarget/\n"),
            (PINS, &external),
            ("versions.toml", "[latest]\nlamps = \"1\"\nboats = \"1\"\n"),
            ("xtask/coverage.toml", "[texts]\n[no-text]\n[left-out]\n[not-pinned]\n[runs]\n"),
            (LIST, &format!("{LICENSES}[texts]\n[turns]\n")),
        ]
        .into_iter()
        .chain(files.iter().copied())
        {
            let path = scratch.0.path(path);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, text).unwrap();
        }
        for name in ["lamps", "boats"] {
            let directory = scratch.0.path(format!("external/{name}/1"));
            fs::write(versions::stamp_path(&directory), format!("sha256:{}\n", "0".repeat(64))).unwrap();
        }
        let commit = scratch.commit(&[], "Pin the two texts");
        (scratch, commit)
    }

    /// Whether everything passes, and what it went without.
    fn passes(scratch: &Scratch, base: &str) -> Result<(bool, Option<String>)> {
        let program = built(&Repo::find()?)?;
        let (verdict, without) = check_with(&scratch.0, &program, base)?;
        Ok((verdict == Verdict::Pass, without))
    }

    /// spec 003 FR14: words of a text that may not be here are refused in every file and in the message of a commit, and those of one that may be
    /// quoted are not. Where they may stand is in the pins, in the list and in a notice.
    #[test]
    fn words_are_of_texts_that_may_be_here() {
        let quoted = "its keeper writes the hour into the green book";
        let of = |files: &[(&str, &str)]| {
            let (scratch, base) = with_texts("words", files);
            passes(&scratch, &base).unwrap()
        };
        assert_eq!(
            of(&[("a.md", "“A keeper who sleeps pays seven shells.”"), ("b.md", "Lamps §1")]),
            (true, None)
        );
        for path in ["a.md", "lean/Ecma/A.lean", "spec-data/lamps/1/a.txt", "tests/a.js"] {
            assert_eq!(of(&[(path, quoted)]), (false, None), "{path}");
        }
        assert_eq!(of(&[("spec-data/lamps/1/LICENSE.md", quoted)]), (true, None));
        assert_eq!(of(&[("subprojects/net/spec-data/lamps/1/LICENSE.md", quoted)]), (true, None));
        for path in [
            "docs/spec-data/lamps/1/LICENSE.md",
            "spec-data/lamps/LICENSE.md",
            "spec-data/goats/1/LICENSE.md",
        ] {
            assert_eq!(of(&[(path, quoted)]), (false, None), "{path}");
        }

        // A text that is quoted has no file of rules.
        assert_eq!(of(&[("spec-data/lamps/1/rules.txt", "# 1")]), (true, None));
        assert_eq!(of(&[("spec-data/boats/1/rules.txt", "# 1")]), (false, None));
        assert_eq!(of(&[("subprojects/net/spec-data/lamps/2/rules.txt", "# 1")]), (false, None));

        let (scratch, base) = with_texts("words-message", &[]);
        scratch.commit(&[("a.md", Some("nothing"))], &format!("Say something\n\nThere, {quoted}."));
        assert!(!passes(&scratch, &base).unwrap().0);
        let after = scratch.commit(&[("a.md", Some("more"))], "Say more");
        assert!(passes(&scratch, &after).unwrap().0);
        // What is in another encoding is no text to be looked at.
        fs::write(scratch.0.path("b.md"), b"Gr\xF6\xDFe").unwrap();
        assert!(!passes(&scratch, &after).unwrap().0);
    }

    /// spec 003 FR14: a text on which nobody has decided counts as one whose words may not be here, an Internet-Draft too, whatever others with
    /// its license are; a line that is about nothing is refused; and what anybody would write passes by its line, with a reason.
    #[test]
    fn the_list_says_whose_words_may_be_here() {
        let list = |rest: &str| List::read(&format!("{LICENSES}{rest}"));
        let own = list("[texts]\na = \"yes: read\"\nb = \"no: read\"\n[turns]\n").unwrap();
        for (input, license, is_draft, may) in [
            ("c", "free", false, true),
            ("c", "all rights", false, false),
            ("c", "another", false, false),
            ("c", "free", true, false),
            ("a", "free", true, true),
            ("a", "all rights", false, true),
            ("b", "free", false, false),
        ] {
            assert_eq!(
                own.may_be_here(input, license, is_draft).unwrap(),
                may,
                "{input} {license} {is_draft}"
            );
        }
        assert!(list("[texts]\na = \"maybe: who knows\"\n[turns]\n").is_err());
        assert!(list("[texts]\na = \"yes\"\n[turns]\n").is_err());
        assert!(list("[texts]\n[turns]\n\"a b c\" = \" \"\n").is_err());

        let quoted = ("a.md", "The keeper writes the hour into the green book");
        let of = |list: &str| {
            let (scratch, base) = with_texts("words-list", &[quoted, (LIST, list)]);
            passes(&scratch, &base).map(|(passes, _)| passes)
        };
        let turns = |turn: &str| format!("{LICENSES}[texts]\n[turns]\n\"{turn}\" = \"anybody\"\n");
        assert!(of(&turns("keeper writes the hour into the green book")).unwrap());
        assert!(!of(&turns("writes the hour into the green book")).unwrap());
        assert!(
            !of(&format!(
                "{}\"seven shells\" = \"nobody\"\n",
                turns("keeper writes the hour into the green book")
            ))
            .unwrap()
        );
        assert!(of(&format!("{LICENSES}[texts]\nlamps = \"yes: asked\"\n[turns]\n")).unwrap());
        assert!(
            !of(&format!("{LICENSES}[texts]\nlamps = \"yes: asked\"\ngoats = \"no: a\"\n[turns]\n")).unwrap()
        );
        assert!(
            !of(&format!("{LICENSES}\"none\" = \"yes: a\"\n[texts]\nlamps = \"yes: asked\"\n[turns]\n"))
                .unwrap()
        );
        assert!(of("[licenses]\n\"free\" = \"yes: a\"\n[texts]\n[turns]\n").is_err());
    }

    /// spec 003 FR14: what is generated with a correction may be in a release, so its words are looked for there. What is made of another such text
    /// is in none.
    #[test]
    fn what_is_made_with_a_correction_has_none_of_its_words() {
        let module = "-- The keeper writes the hour into the green book.\ndef hour := 3\n";
        let of = |corrections: &str, reads: &str, module: &str| {
            let list = format!("corrections = [{corrections}]\n{LICENSES}[texts]\n[turns]\n");
            let manifest = format!(
                "[package]\nname = \"dns\"\n[package.metadata.gen]\nwrites = \"lean/Net/Gen/\"\nreads = [\"{reads}\"]\n"
            );
            let (scratch, base) = with_texts(
                "words-corrections",
                &[
                    (".gitignore", "external/\ntarget/\nGen/\n"),
                    (LIST, &list),
                    ("subprojects/net/crates/dns/Cargo.toml", &manifest),
                    ("subprojects/net/lean/Net/Gen/A.lean", module),
                    ("lean/README.md", ""),
                ],
            );
            passes(&scratch, &base).unwrap().0
        };
        assert!(!of("\"lamps\"", "lamps", module));
        assert!(of("\"lamps\"", "lamps", "def hour := 3\n"));
        assert!(of("\"lamps\"", "boats", module) && of("", "lamps", module));
        assert!(!of("\"goats\"", "boats", ""));
    }

    /// spec 003 FR14: without all texts nobody can say whose words are whose. One that its server does not keep may be missing, and whoever looked
    /// says so. `fetch` brings the others, those too that no other command reads.
    #[test]
    fn a_missing_text_is_said() {
        for name in ["lamps", "boats"] {
            let (scratch, base) = with_texts("words-missing", &[("a.md", "nothing")]);
            fs::remove_dir_all(scratch.0.path(format!("external/{name}"))).unwrap();
            let why = passes(&scratch, &base).unwrap_err().to_string();
            assert!(why.contains(&format!("`cargo xtask fetch {name}`")), "{why}");
            let external = fs::read_to_string(scratch.0.path(PINS)).unwrap();
            let at = external.find(&format!("[{name}]\n")).unwrap() + format!("[{name}]\n").len();
            let external = format!("{}kept-for = \"a week\"\n{}", &external[..at], &external[at..]);
            fs::write(scratch.0.path(PINS), external).unwrap();
            let (passes, without) = passes(&scratch, &base).unwrap();
            assert!(passes && without.unwrap().ends_with(&format!(": {name}")));
        }
        let repo = Repo::find().unwrap();
        let all = inputs(&repo, &Versions::load(&repo.root).unwrap()).unwrap();
        assert!(["ecma262", "h264", "gif89a", "rfc1951"].iter().all(|name| all.contains(*name)));
        assert!(!all.contains("chromium"));
    }

    /// spec 003 FR14: every pinned text has a license that the committed list knows, and an Internet-Draft has a line of its own.
    #[test]
    fn the_committed_list_knows_every_text() {
        let repo = Repo::find().unwrap();
        let list = list(&repo).unwrap();
        let versions = Versions::load(&repo.root).unwrap();
        assert_eq!(unused(&list, &versions), []);
        let texts = inputs(&repo, &versions).unwrap();
        for (name, input) in versions.inputs().filter(|(name, _)| texts.contains(*name)) {
            let is_draft = input.versions.values().any(is_draft);
            assert!(!is_draft || list.texts.contains_key(name), "{name} is an Internet-Draft");
        }
        for (name, may) in [
            ("ecma262", true),
            ("ecma402", false),
            ("uax31", false),
            ("unicode", true),
            ("tc39-temporal", false),
        ] {
            let input = versions.inputs().find(|(own, _)| *own == name).unwrap().1;
            let license = &input.versions.values().next().unwrap().license;
            assert_eq!(list.may_be_here(name, license, false).unwrap(), may, "{name}");
        }
    }
}
