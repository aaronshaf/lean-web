//! `cargo xtask differential libraries`: the Lean of each library of C beside the same C as clang compiles it (spec 021 FR25, spec 060 FR3). A search makes up calls that reach every
//! line of the compiled library; then both do them, and after each call every byte that can be reached has to be the same, and every call of a function that somebody gave.

use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context, Result, bail, ensure};
use processors::in_parallel;

use crate::clang::{Clang, PACKAGE};
use crate::config::{LIBRARIES, Library};
use crate::tree::search;
use crate::{libraries, tree, units};

/// The names of C's functions that the compiled library calls here instead: they look at every byte that they read and write.
const OWN: &[&str] = &[
    "malloc",
    "calloc",
    "realloc",
    "free",
    "memcpy",
    "memmove",
    "memset",
    "memcmp",
    "strlen",
    "strcmp",
    "strncmp",
    "memchr",
    "strchr",
    "strrchr",
    "strcpy",
    "vsnprintf",
    "snprintf",
];

const RUNTIME: &str = include_str!("runtime.c");

fn run(command: &mut Command) -> Result<()> {
    let output = command.output().with_context(|| format!("starting {:?}", command.get_program()))?;
    ensure!(
        output.status.success(),
        "{:?}: {}",
        command.get_program(),
        String::from_utf8_lossy(&output.stderr)
    );
    Ok(())
}

/// A library made ready to be compared, in a directory of its own: the compiled one, and what both sides know of it.
pub fn prepare(clang: &Clang, library: &Library) -> Result<PathBuf> {
    let own = clang.out().join(library.module);
    std::fs::create_dir_all(&own)?;
    let (_, calls) = tree::library(&libraries::read(clang, library)?, library)?;
    // The scripts of the last time name functions by their numbers, which are other ones in another table.
    let table = own.join("table.txt");
    if std::fs::read_to_string(&table).is_ok_and(|old| old != calls.table) {
        std::fs::remove_file(own.join(search::SCRIPTS)).ok();
    }
    std::fs::write(table, &calls.table)?;
    let compiler = std::env::var("CC").unwrap_or_else(|_| "cc".to_string());
    let outside: Vec<&str> =
        calls.table.lines().filter_map(|line| line.strip_prefix("outside ")?.split(' ').nth(1)).collect();
    let mut objects = Vec::new();
    let wrappers: Vec<(&String, &String)> = calls.wrappers.iter().collect();
    let made = in_parallel(&wrappers, |(name, text)| -> Result<PathBuf> {
        let (source, object) = (own.join(name), own.join(format!("{name}.o")));
        std::fs::write(&source, text)?;
        clang.compile(library, &source, &object)?;
        // What clang itself calls gets the other names, too.
        let mut command = Command::new("objcopy");
        for name in OWN.iter().chain(&outside) {
            command.arg(format!("--redefine-sym={name}=x_{name}"));
        }
        run(command.arg(&object))?;
        Ok(object)
    });
    objects.extend(made.into_iter().collect::<Result<Vec<_>>>()?);
    for (name, text) in [("runtime", RUNTIME), ("list", &calls.list)] {
        let (source, object) = (own.join(format!("{name}.c")), own.join(format!("{name}.o")));
        std::fs::write(&source, text)?;
        run(Command::new(&compiler)
            .args(["-O2", "-g", "-fPIC", "-w", "-c", "-o"])
            .arg(&object)
            .arg(&source))?;
        objects.push(object);
    }
    run(Command::new(&compiler)
        .args(["-g", "-no-pie", "-o"])
        .arg(own.join("c-calls"))
        .args(&objects)
        .args(["-lm", "-lpthread"]))?;
    Ok(own)
}

/// `compare libraries --runner <executable> --input <name>=<directory>… --found <directory> --seed <n> --seconds <n>`, or with `--case <file>…`, which does only these.
pub fn main(args: &[String]) -> Result<bool> {
    let (mut runner, mut found, mut seconds, mut seed) = (PathBuf::new(), PathBuf::new(), 30, 0);
    let (mut inputs, mut cases) = (std::collections::BTreeMap::new(), Vec::new());
    ensure!(args.first().is_some_and(|name| name == "libraries"), "the comparisons: libraries");
    for pair in args[1..].chunks(2) {
        let [option, value] = pair else { bail!("{} has no value", pair[0]) };
        match option.as_str() {
            "--runner" => runner = value.into(),
            "--found" => found = value.into(),
            "--seconds" => seconds = value.parse()?,
            "--seed" => seed = value.parse()?,
            "--case" => cases.push(PathBuf::from(value)),
            "--input" => {
                let (name, directory) = value.split_once('=').context("--input is <name>=<directory>")?;
                inputs.insert(name.to_string(), PathBuf::from(directory));
            }
            _ => bail!("no option {option}"),
        }
    }
    let input = |name: &str| inputs.get(name).with_context(|| format!("`--input {name}=` is missing"));
    let clang = Clang::new(input(PACKAGE)?, input(units::TEXT)?, &libraries::scratch(Path::new(".")))?;
    let mut good = true;
    // A case says of which library it is: its file is called `Histogram-…`.
    let is_asked = |library: &Library| {
        cases.is_empty()
            || cases.iter().any(|case| {
                case.file_name()
                    .is_some_and(|name| name.to_string_lossy().starts_with(&format!("{}-", library.module)))
            })
    };
    for library in LIBRARIES.iter().filter(|library| is_asked(library)) {
        let own = prepare(&clang, library)?;
        println!("{}, made from {}", library.module, library.folder);
        let scripts = if cases.is_empty() {
            search::search(&own, seconds / LIBRARIES.len() as u64 + 1, processors::share(), seed)?
        } else {
            let name = format!("{}-", library.module);
            let of_it = cases
                .iter()
                .filter(|case| case.file_name().is_some_and(|n| n.to_string_lossy().starts_with(&name)));
            of_it
                .map(|case| {
                    std::fs::read_to_string(case).with_context(|| format!("reading {}", case.display()))
                })
                .collect::<Result<_>>()?
        };
        good &= search::compare(&own, &runner, library.module, &scripts, processors::share(), &found)?;
    }
    Ok(good)
}
