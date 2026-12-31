//! What a reader of texts has answered to `coverage`, kept by all that it could see (spec 004 FR25, spec 002 FR10). The web's reader takes half a minute for its
//! 427 texts, and every count of any subsystem asks it, for a unit of one text can call units of another.
//!
//! The manifest of a reader says what it reads of the repository besides its inputs (`sees` in `[package.metadata.coverage]`). It is started where nothing else
//! can be read: a directory with links to these paths, in which all that stands beside them is there and closed. So one that reads more than it says fails, and
//! by the program, its inputs, these files and the names beside them its answer is always the same. A reader whose manifest does not say it is asked each time.
//!
//! One thing such a place cannot tell: whoever only asks whether something is there, inside of a closed directory, hears that it is not. So a machine that lands
//! (`counts::is_own`) asks each reader in the checkout itself, and holds what was kept to that (`in_the_checkout`): nothing that lands rests on a kept answer.

use std::ffi::OsString;
use std::fs;
use std::os::unix::fs::{PermissionsExt as _, symlink};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::SystemTime;

use anyhow::{Context as _, Result, ensure};
use serde::Serialize;
use serde::de::DeserializeOwned;
use sha2::{Digest as _, Sha256};

use crate::repo;

/// Where the answers are, for each reader, below the root of the checkout, and how many of each stay.
const KEPT: &str = "target/coverage/answers";
const MOST: usize = 4;

/// The files that say which inputs there are. Who reads them finds an input by itself.
const PINS: &str = "external.toml";
const INPUTS: &str = "external";

/// Run a reader at the root of a checkout, or take what it has printed before when it saw the same. `inputs` are those that it is given, by their names.
pub fn ask(command: &Command, sees: &[String], inputs: &[(String, PathBuf)]) -> Result<String> {
    let root = command.get_current_dir().context("a reader runs at the root of a checkout")?.to_path_buf();
    let program = PathBuf::from(command.get_program());
    let name = program.file_name().context("a reader is a program")?.to_owned();
    let number = || number(&root, &program, sees, inputs);
    let before = number()?;
    let kept = root.join(KEPT).join(&name);
    if let Some(number) = &before
        && let Ok(answer) = fs::read_to_string(kept.join(number))
    {
        is_used(&kept.join(number))?;
        return Ok(answer);
    }
    let view = View::of(&root, &name, sees)?;
    if !view.is_closed()? {
        // Whoever may read everything sees more than its manifest says, and nobody knows what.
        return repo::output(&mut there(command, &root));
    }
    let answer = repo::output(&mut there(command, &view.place)).with_context(|| {
        format!(
            "{} runs where only this of the repository can be read (`sees` in its Cargo.toml): {}",
            name.display(),
            sees.join(", ")
        )
    })?;
    // Something can have changed while it ran.
    if let Some(before) = before.filter(|before| number().is_ok_and(|now| now.as_ref() == Some(before))) {
        keep(&kept, &before, &answer)?;
    }
    Ok(answer)
}

/// What a reader answers in the checkout, where it sees everything. It fails when that is something else than what it answers where it sees only what its manifest
/// says, or what was kept of that.
pub fn in_the_checkout(command: &Command, sees: &[String], inputs: &[(String, PathBuf)]) -> Result<String> {
    let root = command.get_current_dir().context("a reader runs at the root of a checkout")?;
    let (answer, here) = std::thread::scope(|scope| {
        let answer = scope.spawn(|| ask(command, sees, inputs));
        let here = repo::output(&mut there(command, root));
        (answer.join().expect("no thread panicked"), here)
    });
    let (answer, here) = (answer?, here?);
    let differ = answer.lines().zip(here.lines()).find(|(answer, here)| answer != here);
    let (seen, of_all) = differ.unwrap_or(("one more or less", "one more or less"));
    ensure!(
        answer == here,
        "{} answers something else where only this of the repository can be read (`sees` in its Cargo.toml): {}. The first line that differs: `{seen}`, and \
         `{of_all}` in the checkout",
        command.get_program().display(),
        sees.join(", "),
    );
    Ok(here)
}

/// What somebody answers, or what was kept of that under the same number. With `is_held` it is asked each time, and what was kept is held to it: so does a machine that lands.
pub fn kept<T: Serialize + DeserializeOwned>(
    place: &Path,
    number: Option<&str>,
    is_held: bool,
    ask: impl Fn() -> Result<T>,
) -> Result<T> {
    let Some(number) = number else { return ask() };
    let before = fs::read_to_string(place.join(number)).ok();
    if let Some(before) = &before
        && !is_held
    {
        is_used(&place.join(number))?;
        return serde_json::from_str(before)
            .with_context(|| format!("reading {}", place.join(number).display()));
    }
    let answer = ask()?;
    let text = serde_json::to_string(&answer)?;
    ensure!(
        before.is_none_or(|before| before == text),
        "{} has another answer than what was kept under the same number: something decides it that is not in that number",
        place.display()
    );
    keep(place, number, &text)?;
    Ok(answer)
}

/// A number for these parts, each with its name.
pub fn number_of_parts(parts: &[(String, String)]) -> String {
    let mut hash = Sha256::new();
    for part in parts.iter().flat_map(|(name, text)| [name, text]) {
        hash.update((part.len() as u64).to_le_bytes());
        hash.update(part);
    }
    hash.finalize().iter().map(|byte| format!("{byte:02x}")).collect()
}

/// Say that an answer was used just now, for the ones used last stay. What is written says so with this too: the system gives a file that it writes a time that is up to a
/// hundredth of a second behind the clock, so that it would look older than one that was used before it.
fn is_used(path: &Path) -> Result<()> {
    let file = fs::File::options().write(true).open(path);
    let file = file.with_context(|| format!("opening {}", path.display()))?;
    file.set_modified(SystemTime::now()).with_context(|| format!("using {}", path.display()))
}

/// The same command in another directory.
fn there(command: &Command, directory: &Path) -> Command {
    let mut same = Command::new(command.get_program());
    same.args(command.get_args()).current_dir(directory);
    for (variable, value) in command.get_envs() {
        match value {
            Some(value) => same.env(variable, value),
            None => same.env_remove(variable),
        };
    }
    same
}

/// A number for all that decides an answer: the program, the inputs that it is given by the hashes beside them, the files that it sees, and the names of what is
/// closed beside these. None when an input has no such hash.
fn number(
    root: &Path,
    program: &Path,
    sees: &[String],
    inputs: &[(String, PathBuf)],
) -> Result<Option<String>> {
    let mut hash = Sha256::new();
    let mut add = |name: &str, content: &[u8]| {
        for part in [name.as_bytes(), content] {
            hash.update((part.len() as u64).to_le_bytes());
            hash.update(part);
        }
    };
    add("program", &read(program)?);
    for (name, directory) in inputs {
        let Some(stamp) = versions::stamp(directory) else { return Ok(None) };
        let version = directory.file_name().unwrap_or_default().to_string_lossy();
        add(&format!("input {name} {version}"), stamp.as_bytes());
    }
    for path in sees {
        for (path, file) in files(root, path)? {
            add(&path, &read(&file)?);
        }
    }
    for place in places(root, "", sees)? {
        add(&place.path, if place.is_seen { b"seen" } else { b"closed" });
    }
    if sees.iter().any(|path| path == PINS) {
        let all = files_in(&root.join(INPUTS), INPUTS, 2)?;
        for (path, file) in all.into_iter().filter(|(path, _)| path.ends_with(".sha256")) {
            add(&path, &read(&file)?);
        }
    }
    Ok(Some(hash.finalize().iter().map(|byte| format!("{byte:02x}")).collect()))
}

/// What a view has at a path: a link to it, or something that is closed.
struct Place {
    path: String,
    is_seen: bool,
    is_directory: bool,
}

/// The places of a view, those that stand beside what is seen included, the outer ones first. A directory on the way to one that is seen is no place itself.
fn places(root: &Path, inside: &str, sees: &[String]) -> Result<Vec<Place>> {
    let mut all = Vec::new();
    for entry in entries(&root.join(inside))? {
        let path = [inside, &entry.to_string_lossy()].concat();
        let is_seen = sees.contains(&path) || path == INPUTS && sees.iter().any(|path| path == PINS);
        let below = format!("{path}/");
        if !is_seen && sees.iter().any(|own| own.starts_with(&below)) {
            all.extend(places(root, &below, sees)?);
        } else {
            let is_directory = root.join(&path).is_dir();
            all.push(Place { path, is_seen, is_directory });
        }
    }
    Ok(all)
}

fn read(path: &Path) -> Result<Vec<u8>> {
    fs::read(path).with_context(|| format!("reading {}", path.display()))
}

/// The files at a path of the repository or below it, by their paths there, in order.
fn files(root: &Path, path: &str) -> Result<Vec<(String, PathBuf)>> {
    let place = root.join(path);
    ensure!(place.exists(), "`sees` in the manifest of a reader names {path}, which is not there");
    if place.is_file() { Ok(vec![(path.to_string(), place)]) } else { files_in(&place, path, usize::MAX) }
}

fn files_in(place: &Path, path: &str, levels: usize) -> Result<Vec<(String, PathBuf)>> {
    let mut found = Vec::new();
    for entry in entries(place)? {
        let (place, path) = (place.join(&entry), format!("{path}/{}", entry.to_string_lossy()));
        if place.is_file() {
            found.push((path, place));
        } else if levels > 1 && place.is_dir() {
            found.extend(files_in(&place, &path, levels - 1)?);
        }
    }
    Ok(found)
}

fn entries(directory: &Path) -> Result<Vec<OsString>> {
    let all = fs::read_dir(directory).with_context(|| format!("reading {}", directory.display()))?;
    let mut names = all.map(|entry| Ok(entry?.file_name())).collect::<Result<Vec<_>>>()?;
    names.sort();
    Ok(names)
}

/// Write an answer beside the newest ones of the same reader. Another run may do the same at the same time.
pub fn keep(kept: &Path, key: &str, answer: &str) -> Result<()> {
    fs::create_dir_all(kept)?;
    let part = kept.join(format!(".{key}.{}", std::process::id()));
    fs::write(&part, answer)?;
    is_used(&part)?;
    fs::rename(&part, kept.join(key))?;
    let mut all: Vec<_> = entries(kept)?
        .into_iter()
        .filter_map(|name| Some((fs::metadata(kept.join(&name)).ok()?.modified().ok()?, name)))
        .collect();
    all.sort();
    for (_, name) in all.iter().rev().skip(MOST) {
        let _ = fs::remove_file(kept.join(name));
    }
    Ok(())
}

/// A directory where a reader sees some paths of the repository, and no others. It is outside of the checkout, and gone when the reader has ended.
struct View {
    place: PathBuf,
    /// Something in it that is closed.
    closed: PathBuf,
}

/// What nobody may read, and what is in it neither.
const CLOSED: u32 = 0o000;

impl View {
    fn of(root: &Path, name: &OsString, sees: &[String]) -> Result<View> {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let number = NEXT.fetch_add(1, Ordering::Relaxed);
        let name = format!("lean-web-{}-{}-{number}", name.display(), std::process::id());
        let place = std::env::temp_dir().join(name);
        fs::create_dir_all(&place).with_context(|| format!("creating {}", place.display()))?;
        let view = View { closed: place.join(".closed"), place };
        View::close(&view.closed, false)?;
        for Place { path, is_seen, is_directory } in places(root, "", sees)? {
            let to = view.place.join(&path);
            if let Some(around) = to.parent() {
                fs::create_dir_all(around)?;
            }
            match is_seen {
                true => {
                    symlink(root.join(&path), &to).with_context(|| format!("linking {}", to.display()))?
                }
                false => View::close(&to, is_directory)?,
            }
        }
        Ok(view)
    }

    fn close(place: &Path, is_directory: bool) -> Result<()> {
        if is_directory { fs::create_dir(place) } else { fs::write(place, "") }
            .and_then(|()| fs::set_permissions(place, fs::Permissions::from_mode(CLOSED)))
            .with_context(|| format!("closing {}", place.display()))
    }

    /// Whether what is closed is so for us: some users may read every file.
    fn is_closed(&self) -> Result<bool> {
        Ok(fs::read(&self.closed).is_err())
    }

    /// Remove a directory of the view with what is closed in it, and nothing that a link leads to.
    fn remove(directory: &Path) -> std::io::Result<()> {
        for entry in fs::read_dir(directory)? {
            let entry = entry?;
            match entry.file_type()?.is_dir() {
                true => {
                    fs::set_permissions(entry.path(), fs::Permissions::from_mode(0o700))?;
                    View::remove(&entry.path())?;
                }
                false => fs::remove_file(entry.path())?,
            }
        }
        fs::remove_dir(directory)
    }
}

impl Drop for View {
    fn drop(&mut self) {
        let _ = View::remove(&self.place);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR25: the answers that were used last stay, by one clock for one that was only read and one that is written right behind it, however close they are. The system gives a
    /// file that is written the time of its own last tick, unless somebody has asked for a time since then: so each round waits for a tick.
    #[test]
    fn the_answers_used_last_stay() {
        let place = std::env::temp_dir().join(format!("lean-web-used-{}", std::process::id()));
        let time = |name: &str| fs::metadata(place.join(name)).unwrap().modified().unwrap();
        keep(&place, "read", "0").unwrap();
        for i in 0..40 {
            let written = format!("written-{i}");
            std::thread::sleep(std::time::Duration::from_millis(5));
            is_used(&place.join("read")).unwrap();
            keep(&place, &written, "0").unwrap();
            assert!(time("read") <= time(&written), "{i}");
        }
        assert_eq!(fs::read_dir(&place).unwrap().count(), MOST);
        assert!(place.join("read").exists() && place.join("written-39").exists());
        fs::remove_dir_all(&place).unwrap();
    }

    /// spec 004 FR25, spec 002 FR10: what somebody has answered is taken again under the same number, and asked for under another one or none; the newest few stay.
    #[test]
    fn an_answer_is_kept_by_its_number() {
        let place = std::env::temp_dir().join(format!("lean-web-kept-{}", std::process::id()));
        let asked = std::cell::Cell::new(0);
        let ask = |number: Option<&str>| -> u32 {
            kept(&place, number, false, || {
                asked.set(asked.get() + 1);
                Ok(asked.get())
            })
            .unwrap()
        };
        assert_eq!([Some("a"), Some("a"), Some("b"), Some("a"), None, None].map(ask), [1, 1, 2, 1, 3, 4]);
        for number in ["c", "d", "e", "f"] {
            ask(Some(number));
        }
        assert!(fs::read_dir(&place).unwrap().count() == MOST && !place.join("a").exists());
        assert_eq!(ask(Some("a")), 9);
        // Where what was kept is held to what is asked now, another answer under the same number is an error.
        assert_eq!(kept(&place, Some("a"), true, || Ok(9)).unwrap(), 9);
        let why = kept(&place, Some("a"), true, || Ok(10)).unwrap_err().to_string();
        assert!(why.contains("something decides it that is not in that number"), "{why}");
        // What cannot be read is no answer.
        fs::write(place.join("a"), "nothing").unwrap();
        assert!(kept(&place, Some("a"), false, || Ok(1)).is_err());
        fs::remove_dir_all(&place).unwrap();
        let of = |parts: &[(&str, &str)]| {
            let parts: Vec<(String, String)> =
                parts.iter().map(|(name, text)| (name.to_string(), text.to_string())).collect();
            number_of_parts(&parts)
        };
        assert!(of(&[("a", "b")]) == of(&[("a", "b")]) && of(&[("a", "bc")]) != of(&[("ab", "c")]));
    }

    /// A checkout with a reader that prints what is in some files, and counts how often it runs.
    struct Checkout(PathBuf);

    impl Checkout {
        fn new(name: &str) -> Checkout {
            let root = std::env::temp_dir().join(format!("lean-web-answers-{name}-{}", std::process::id()));
            for directory in ["lean/A", "docs", "external/text/1", "target"] {
                fs::create_dir_all(root.join(directory)).unwrap();
            }
            let own = Checkout(root);
            for (path, text) in [
                ("lean/A/B.lean", "b"),
                ("docs/open.md", "open"),
                ("docs/other.md", "other"),
                ("external/text/1.sha256", "sha256:1"),
                ("external.toml", "pins"),
                ("runs", ""),
            ] {
                own.write(path, text);
            }
            own.program("cat lean/A/B.lean docs/open.md");
            own
        }

        fn write(&self, path: &str, text: &str) {
            fs::write(self.0.join(path), text).unwrap();
        }

        /// Another process writes the program: whatever this one starts at the same moment, in another test, has its open files for as long as it takes to begin, and a
        /// file that somebody can write cannot be started.
        fn program(&self, script: &str) {
            let runs = self.0.join("runs");
            self.write("reader.txt", &format!("#!/bin/sh\necho >> {}\n{script}\n", runs.display()));
            let mut install = Command::new("install");
            install.args(["-m", "755"]).args([self.0.join("reader.txt"), self.0.join("reader")]);
            assert!(install.status().unwrap().success());
        }

        fn with<T>(&self, sees: &[&str], f: impl Fn(&Command, &[String], &[(String, PathBuf)]) -> T) -> T {
            let mut command = Command::new(self.0.join("reader"));
            command.current_dir(&self.0);
            let sees: Vec<String> = sees.iter().map(ToString::to_string).collect();
            f(&command, &sees, &[("text".to_string(), self.0.join("external/text/1"))])
        }

        fn ask(&self, sees: &[&str]) -> Result<String> {
            self.with(sees, ask)
        }

        /// What it answers, and how often it has run.
        fn asked(&self, sees: &[&str]) -> (String, usize) {
            let answer = self.ask(sees).unwrap();
            (answer, fs::read_to_string(self.0.join("runs")).unwrap().lines().count())
        }
    }

    impl Drop for Checkout {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    /// spec 004 FR25, spec 002 FR10: what a reader answered is taken again as long as its program, its inputs and all that it sees are the same.
    #[test]
    fn answers_are_kept_by_what_a_reader_sees() {
        let own = Checkout::new("kept");
        let sees = ["lean", "docs/open.md"];
        let asked = || own.asked(&sees);
        assert_eq!((asked(), asked()), (("bopen".into(), 1), ("bopen".into(), 1)));
        // What it does not see changes nothing.
        own.write("docs/other.md", "something else");
        own.write("external.toml", "other pins");
        assert_eq!(asked(), ("bopen".into(), 1));
        own.write("lean/A/B.lean", "c");
        assert_eq!(asked(), ("copen".into(), 2));
        // A file that nobody has committed is one as well. When it is gone, all is as it was.
        own.write("lean/A/C.lean", "");
        assert_eq!(asked(), ("copen".into(), 3));
        fs::remove_file(own.0.join("lean/A/C.lean")).unwrap();
        assert_eq!(asked(), ("copen".into(), 3));
        // It can ask for the names beside what it sees.
        own.write("docs/more.md", "");
        assert_eq!(asked(), ("copen".into(), 4));
        own.write("external/text/1.sha256", "sha256:2");
        assert_eq!(asked(), ("copen".into(), 5));
        own.program("cat docs/open.md lean/A/B.lean");
        assert_eq!(asked(), ("openc".into(), 6));
        // Of an input without a hash nobody knows whether it is the same.
        fs::remove_file(own.0.join("external/text/1.sha256")).unwrap();
        assert_eq!((asked(), asked()), (("openc".into(), 7), ("openc".into(), 8)));
        own.write("external/text/1.sha256", "sha256:1");
        for i in 0..2 * MOST {
            own.write("lean/A/B.lean", &i.to_string());
            asked();
        }
        assert_eq!(entries(&own.0.join(KEPT).join("reader")).unwrap().len(), MOST);
    }

    /// spec 004 FR25: a reader that reads something of the repository that its manifest does not name fails, and is not told that it is not there. One that only
    /// asks whether it is there is found by asking it in the checkout as well.
    #[test]
    fn a_reader_reads_nothing_that_it_does_not_name() {
        let own = Checkout::new("closed");
        for sees in [&["lean"][..], &["lean", "docs/other.md"], &["docs/open.md"]] {
            let why = format!("{:#}", own.ask(sees).unwrap_err());
            assert!(why.contains("`sees` in its Cargo.toml") && why.contains("Permission denied"), "{why}");
        }
        assert!(own.ask(&["lean", "nothing"]).is_err());
        own.program("test -f docs/open.md && test -d lean && echo there");
        assert_eq!(own.ask(&["docs/other.md"]).unwrap(), "there\n");
        assert_eq!(own.with(&["docs/other.md"], in_the_checkout).unwrap(), "there\n");
        // Whoever sees the pins finds the inputs by itself.
        own.program("cat external/text/1.sha256");
        assert_eq!(own.ask(&["external.toml"]).unwrap(), "sha256:1");
        assert!(own.ask(&["lean"]).is_err());
        assert!(own.with(&["external.toml"], in_the_checkout).is_ok());
        own.program("if test -f docs/open.md; then echo there; else echo no; fi");
        let why = format!("{:#}", own.with(&["lean"], in_the_checkout).unwrap_err());
        assert!(why.contains("The first line that differs: `no`, and `there` in the checkout"), "{why}");
        // Nothing of a view stays, and what its links lead to does.
        let view = View::of(&own.0, &"view".into(), &["lean".to_string()]).unwrap();
        let place = view.place.clone();
        assert!(place.join("lean/A/B.lean").is_file() && fs::read(place.join("docs/open.md")).is_err());
        drop(view);
        assert!(!place.exists() && own.0.join("lean/A/B.lean").is_file());
    }
}
