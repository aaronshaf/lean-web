#![forbid(unsafe_code)]
//! What a reader of texts asks the repository for, written down (spec 004 FR25, spec 002 FR10).
//!
//! What a reader says of its texts hangs on its own sources, on the texts, and on what the repository has about these: the comments that cite them, the Lean that a mark names, who has read which. `cargo xtask
//! coverage` keeps what it has said, and takes that again as long as all of these are the same. So it has to know what the reader has asked for, and what was not there belongs to that: a page that somebody writes tomorrow
//! can make another answer of it.
//!
//! A reader that is watched is started where nothing of the repository is but what its manifest says that it opens by itself, and [`CHECKOUT`] says where the repository stands. So it finds nothing else but by the crates
//! that ask here, `units` and `versions`, and each question is a line of the file that [`ASKED`] names, once. The questions are:
//!
//! - `file <path>`: what is in a file, or that there is none; `there <path>`: whether a file is there; `list <path>`: which names a directory has;
//! - `about <text>`: all that the repository says of a text by that name, and `erratum <number>` (`units::Tree`); `scope <text>`: which of its sections do not count;
//! - `lean <name>`: what the declarations with a name say, wherever they stand;
//! - `pin <input>`: what is pinned of an input, and which version each set has; `pins`: all of that of every input; `input <name> <version>`: what is there of it on this machine.
//!
//! `units::Questions` and `versions::Versions::number_of` answer each with a number: a reader says only what it has asked. Where nobody watches, this crate does nothing but read.

use std::cell::RefCell;
use std::collections::HashSet;
use std::fs::File;
use std::io::{Result, Write as _};
use std::path::{Component, Path, PathBuf};
use std::sync::{Mutex, OnceLock, PoisonError};

/// Says where the repository is, to a reader that is watched.
pub const CHECKOUT: &str = "LEAN_WEB_CHECKOUT";

/// The file into which its questions go.
pub const ASKED: &str = "LEAN_WEB_ASKED";

struct Watched {
    checkout: PathBuf,
    /// The questions that are written already, and where they are.
    asked: Mutex<(HashSet<String>, File)>,
}

fn watched() -> Option<&'static Watched> {
    static WATCHED: OnceLock<Option<Watched>> = OnceLock::new();
    let watched = WATCHED.get_or_init(|| {
        let (checkout, asked) = (std::env::var_os(CHECKOUT)?, std::env::var_os(ASKED)?);
        let file = File::options().append(true).create(true).open(&asked);
        // Without the file nobody would know what was asked.
        let file = file.unwrap_or_else(|why| panic!("{ASKED} is {}: {why}", asked.display()));
        Some(Watched { checkout: checkout.into(), asked: Mutex::new((HashSet::new(), file)) })
    });
    watched.as_ref()
}

/// Write a question down, once.
pub fn note(question: &str) {
    thread_local! {
        /// What this thread has asked before: some ask the same for each of a hundred thousand sentences, and all threads at once.
        static BEFORE: RefCell<HashSet<String>> = RefCell::default();
    }
    let Some(watched) = watched() else { return };
    if BEFORE.with_borrow(|before| before.contains(question)) {
        return;
    }
    assert!(!question.contains('\n'), "a question is one line: {question}");
    BEFORE.with_borrow_mut(|before| before.insert(question.to_string()));
    let mut asked = watched.asked.lock().unwrap_or_else(PoisonError::into_inner);
    if asked.0.insert(question.to_string()) {
        // Each in one call, for nobody says when a program ends.
        let written = asked.1.write_all(format!("{question}\n").as_bytes());
        written.unwrap_or_else(|why| panic!("writing down `{question}`: {why}"));
    }
}

/// Where something of the repository is, by its path from the root: there, whatever directory the program was started in. A path from the root of the machine is as it is.
pub fn place(path: impl AsRef<Path>) -> PathBuf {
    of(watched().map(|own| own.checkout.as_path()), path.as_ref())
}

fn of(checkout: Option<&Path>, path: &Path) -> PathBuf {
    match checkout {
        // What stands there is named as it would be without `./`.
        Some(checkout) if path.is_relative() => path
            .components()
            .filter(|part| *part != Component::CurDir)
            .fold(checkout.to_path_buf(), |all, part| all.join(part)),
        _ => path.to_path_buf(),
    }
}

/// A number for some words in their order: another one when they are cut otherwise.
pub fn number_of<T: AsRef<str>>(all: impl IntoIterator<Item = T>) -> u64 {
    // FNV-1a, 64 bits, with the length of each in front.
    let step = |hash: u64, byte: u8| (hash ^ u64::from(byte)).wrapping_mul(0x100_0000_01B3);
    all.into_iter().fold(0xCBF2_9CE4_8422_2325, |hash, one| {
        let one = one.as_ref().as_bytes();
        let hash = (one.len() as u64).to_le_bytes().into_iter().fold(hash, step);
        one.iter().copied().fold(hash, step)
    })
}

/// The path from the root of the repository; none for what is not in it.
fn within(checkout: &Path, path: &Path) -> Option<String> {
    let path = of(Some(checkout), path);
    Some(path.strip_prefix(checkout).ok()?.to_string_lossy().into_owned())
}

/// Say that something of the repository is asked for. What is in `external/`, the files of a text, is known by its pin.
fn ask(kind: &str, path: &Path) {
    let within = watched().and_then(|own| within(&own.checkout, path));
    if let Some(path) = within.filter(|path| path != "external" && !path.starts_with("external/")) {
        note(&format!("{kind} {path}"));
    }
}

/// What is in a file of the repository.
pub fn read(path: impl AsRef<Path>) -> Result<String> {
    ask("file", path.as_ref());
    known::read(path)
}

/// Whether a file is there.
pub fn is_file(path: impl AsRef<Path>) -> bool {
    ask("there", path.as_ref());
    known::is_file(path)
}

/// What is in a directory, in the order of the names, each as it is called from where the directory is.
pub fn entries(directory: impl AsRef<Path>) -> Result<Vec<PathBuf>> {
    ask("list", directory.as_ref());
    known::entries(directory)
}

/// The same for what a question has already that is written down by whoever asks for it: `about <text>` for all comments that name the text.
pub mod known {
    use super::{Path, PathBuf, Result, place};

    pub fn read(path: impl AsRef<Path>) -> Result<String> {
        std::fs::read_to_string(place(path))
    }

    pub fn is_file(path: impl AsRef<Path>) -> bool {
        place(path).is_file()
    }

    pub fn is_dir(path: impl AsRef<Path>) -> bool {
        place(path).is_dir()
    }

    /// What is in a directory, in the order of the names, each as it is called from where the directory is.
    pub fn entries(directory: impl AsRef<Path>) -> Result<Vec<PathBuf>> {
        let directory = directory.as_ref();
        let all = std::fs::read_dir(place(directory))?;
        let mut all = all.map(|entry| Ok(directory.join(entry?.file_name()))).collect::<Result<Vec<_>>>()?;
        all.sort();
        Ok(all)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR25: something of the repository is found where the checkout is, and a path from the root of the machine stays; and a question has the path from the root of the repository, however it was
    /// written.
    #[test]
    fn a_path_is_of_the_checkout() {
        let checkout = Path::new("/work/tree");
        let place = |path: &str| of(Some(checkout), Path::new(path)).display().to_string();
        assert_eq!(place("docs/a.md"), "/work/tree/docs/a.md");
        assert_eq!(place("./docs/./a.md"), "/work/tree/docs/a.md");
        assert_eq!(place("/tmp/a.md"), "/tmp/a.md");
        assert_eq!(of(None, Path::new("./docs/a.md")), Path::new("./docs/a.md"));
        let own = |path: &str| within(checkout, Path::new(path));
        for path in ["docs/a.md", "./docs/a.md", "/work/tree/docs/a.md"] {
            assert_eq!(own(path).as_deref(), Some("docs/a.md"));
        }
        assert_eq!(own("/work/trees/docs/a.md"), None);
        assert_eq!(number_of(["a", "b"]), number_of(["a", "b"]));
        assert!(number_of(["a", "b"]) != number_of(["ab"]) && number_of(["", "a"]) != number_of(["a", ""]));
        // Nobody watches this test: it reads where it stands, and writes nothing down.
        let all = known::entries("src").unwrap();
        assert_eq!(all, [Path::new("src/lib.rs")]);
        assert!(is_file("src/lib.rs") && !is_file("src/no.rs") && known::is_dir("./src"));
        assert_eq!(read("src/lib.rs").unwrap(), known::read("./src/lib.rs").unwrap());
        assert!(watched().is_none());
    }
}
