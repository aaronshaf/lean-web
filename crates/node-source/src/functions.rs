//! Which functions a program of Node reaches (spec 021 FR25, DEC-8): clang compiles each source file of the release for debugging, and says of every function where it stands, what it
//! calls and whose place it takes. From `node::Start` on, everything that is called or pointed to is reached; the rest is there for nobody, and a linker leaves it out.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use anyhow::{Context, Result};
use processors::in_parallel;

use crate::clang::Clang;
use crate::config::{self, LIBRARIES};
use crate::files;

/// The function with which the release's `main` begins (`src/node_main.cc`).
const START: &str = "_ZN4node5StartEiPPc";

/// What stands before everything else runs: the variables of C++ that are computed.
const BEFORE: &str = "llvm.global_ctors";

/// A function or a variable of a file, by its name for the linker.
#[derive(Default)]
struct Entry {
    /// Where it stands in Node's source, as `src/env.cc:12`, when it is a function that somebody wrote.
    place: Option<String>,
    /// Its name there.
    name: String,
    /// What it calls, and what it takes the place of.
    uses: BTreeSet<String>,
}

/// A place at which a function stands, and what is there: one of a template has a name for each thing that it is filled in with.
#[derive(Default)]
pub struct Reached {
    pub names: BTreeSet<String>,
    /// The places of the functions that these need.
    pub uses: BTreeSet<String>,
    /// The source file of `src/` that it is in, or through which a program came to it first.
    pub file: String,
}

/// The names after `@` in a line: `@puts`, `@"operator x"`.
fn named(line: &str) -> impl Iterator<Item = String> + '_ {
    line.match_indices('@').filter_map(|(at, _)| {
        let rest = &line[at + 1..];
        if let Some(rest) = rest.strip_prefix('"') {
            return rest.split('"').next().map(str::to_string);
        }
        let end = rest.find(|c: char| !(c.is_alphanumeric() || "_.$-".contains(c))).unwrap_or(rest.len());
        (end > 0).then(|| rest[..end].to_string())
    })
}

/// The value of a field of a line of debug information: `line: 57`, `name: "DecodeData"`.
fn field<'t>(line: &'t str, name: &str) -> Option<&'t str> {
    let rest = &line[line.find(&format!("{name}: "))? + name.len() + 2..];
    match rest.strip_prefix('"') {
        Some(rest) => rest.split('"').next(),
        None => rest.split([',', ')']).next().map(str::trim),
    }
}

/// A file as clang compiles it, in LLVM's language.
fn read(text: &str) -> BTreeMap<String, Entry> {
    let mut files: BTreeMap<&str, String> = BTreeMap::new();
    let mut functions: BTreeMap<&str, (&str, &str, &str)> = BTreeMap::new();
    for (id, rest) in
        text.lines().filter(|line| line.starts_with('!')).filter_map(|line| line.split_once(" = "))
    {
        let of = |name: &str| field(rest, name).unwrap_or("");
        if rest.starts_with("!DIFile(") {
            files.insert(id, format!("{}/{}", of("directory"), of("filename")));
        } else if rest.contains("!DISubprogram(") {
            functions.insert(id, (of("name"), of("file"), of("line")));
        }
    }
    let place_of = |line: &str| -> Option<(String, String)> {
        let (name, file, at) = functions.get(line.rsplit_once("!dbg ")?.1.split(' ').next()?)?;
        let file = files.get(file)?;
        let top = ["/deps/", "/src/"].iter().filter_map(|top| file.find(top)).min()?;
        // What clang makes itself, such as the start of the variables of a file, has no line.
        (!at.is_empty()).then(|| (format!("{}:{at}", &file[top + 1..]), name.to_string()))
    };
    let mut out: BTreeMap<String, Entry> = BTreeMap::new();
    let mut now: Option<String> = None;
    for line in text.lines() {
        // The debug information of a line names no function.
        let own = line.split(", !dbg ").next().unwrap_or(line);
        if line == "}" {
            now = None;
        } else if let Some(function) = &now {
            out.get_mut(function).expect("the function that is read").uses.extend(named(own));
        } else if line.starts_with("define ") || line.starts_with('@') {
            let mut names = named(own);
            let Some(linked) = names.next() else { continue };
            let (place, name) = place_of(line).filter(|_| line.starts_with("define ")).unzip();
            out.insert(
                linked.clone(),
                Entry { place, name: name.unwrap_or_default(), uses: names.collect() },
            );
            now = line.starts_with("define ").then_some(linked);
        }
    }
    out
}

/// A function or a variable: the file that has it, and its name for the linker.
type One<'t> = (usize, &'t str);

/// All files as a linker sees them.
struct Linked<'t> {
    files: &'t [(String, BTreeMap<String, Entry>)],
    /// The first file that has something of this name.
    of: BTreeMap<&'t str, usize>,
}

impl<'t> Linked<'t> {
    fn of(files: &'t [(String, BTreeMap<String, Entry>)]) -> Linked<'t> {
        let mut of: BTreeMap<&str, usize> = BTreeMap::new();
        for (i, (_, file)) in files.iter().enumerate() {
            file.keys().for_each(|name| {
                of.entry(name).or_insert(i);
            });
        }
        Linked { files, of }
    }

    fn entry(&self, one: One) -> &'t Entry {
        &self.files[one.0].1[one.1]
    }

    /// What one uses. A function that several files have is the first one's; one that a file keeps to itself is its own.
    fn used(&self, one: One<'t>) -> impl Iterator<Item = One<'t>> {
        let find = move |name: &'t String| {
            let i = if self.files[one.0].1.contains_key(name) { one.0 } else { *self.of.get(&name[..])? };
            Some((i, &name[..]))
        };
        self.entry(one).uses.iter().filter_map(find)
    }

    /// The places of the functions that one uses, by itself or by a table that has them.
    fn places_used(&self, one: One<'t>) -> BTreeSet<String> {
        let (mut out, mut seen) = (BTreeSet::new(), BTreeSet::new());
        let mut left: Vec<One> = self.used(one).collect();
        while let Some(next) = left.pop() {
            if !seen.insert(next) {
                continue;
            }
            match &self.entry(next).place {
                Some(place) => drop(out.insert(place.clone())),
                None => left.extend(self.used(next)),
            }
        }
        out
    }

    /// What is reached from `start`, and from what stands before it.
    fn from(&self, start: &'t str) -> BTreeMap<String, Reached> {
        let is_own = |file: &str| file.starts_with("src/") && file.ends_with(".cc");
        let mut left: Vec<(One, &str)> = Vec::new();
        let begins = self.of.get(start).map(|i| (*i, start));
        let first = begins.map_or("", |one| self.files[one.0].0.as_str());
        for (i, (file, has)) in self.files.iter().enumerate() {
            if has.contains_key(BEFORE) {
                left.push(((i, BEFORE), if is_own(file) { file } else { first }));
            }
        }
        left.extend(begins.map(|one| (one, first)));
        let mut seen: BTreeSet<One> = left.iter().map(|(one, _)| *one).collect();
        let mut out: BTreeMap<String, Reached> = BTreeMap::new();
        while let Some((one, by)) = left.pop() {
            let entry = self.entry(one);
            let own = entry.place.as_ref().and_then(|place| place.rsplit_once(':')).map(|(file, _)| file);
            let by = own.filter(|file| is_own(file)).unwrap_or(by);
            if let Some(place) = &entry.place {
                let own = out.entry(place.clone()).or_default();
                if own.file.is_empty() {
                    own.file = by.to_string();
                }
                own.names.insert(entry.name.clone());
                own.uses.extend(self.places_used(one).into_iter().filter(|other| other != place));
            }
            left.extend(self.used(one).filter(|next| seen.insert(*next)).map(|next| (next, by)));
        }
        out
    }
}

/// Every place of a function that a program reaches.
pub fn reached(clang: &Clang, source: &Path) -> Result<BTreeMap<String, Reached>> {
    let mut all = files::with_ending(source, "src", ".cc")?;
    all.retain(|name| !config::is_left_out(name) && !config::is_no_program(name));
    all.extend(config::SOURCES.iter().map(|name| name.to_string()));
    all.extend(
        LIBRARIES
            .iter()
            .flat_map(|library| library.files.iter().map(|file| format!("{}/{file}", library.folder))),
    );
    let files = in_parallel(&all, |name| -> Result<_> {
        let text = clang.for_debugging(name).with_context(|| format!("compiling {name}"))?;
        Ok((name.clone(), read(&String::from_utf8_lossy(&text))))
    });
    let files = files.into_iter().collect::<Result<Vec<_>>>()?;
    Ok(Linked::of(&files).from(START))
}

#[cfg(test)]
mod tests {
    use super::*;

    const ONE: &str = r#"
@table = internal constant [1 x ptr] [ptr @by_pointer], align 8
@llvm.global_ctors = appending global [1 x { i32, ptr, ptr }] [{ i32, ptr, ptr } { i32 65535, ptr @__cxx_global_var_init, ptr null }]
define internal void @__cxx_global_var_init() section ".text.startup" !dbg !9 {
  call void @before(), !dbg !10
}
define void @before() !dbg !8 {
}
define i32 @start(i32 %0) #0 !dbg !4 {
  %1 = load ptr, ptr @table, align 8, !dbg !10
  %2 = call i32 @shared(i32 1), !dbg !10
}
define internal i32 @by_pointer(i32 %0) !dbg !5 {
  %1 = call i32 @other(i32 %0), !dbg !10
}
define void @nobody() !dbg !6 {
  call void @by_pointer(), !dbg !10
}
define linkonce_odr i32 @shared(i32 %0) !dbg !7 {
}
!1 = !DIFile(filename: "src/one.cc", directory: "/x/node")
!2 = !DIFile(filename: "src/two.h", directory: "/x/node")
!4 = distinct !DISubprogram(name: "Start", linkageName: "start", scope: !1, file: !1, line: 3, type: !3)
!5 = distinct !DISubprogram(name: "ByPointer", scope: !1, file: !1, line: 5, type: !3)
!6 = distinct !DISubprogram(name: "Nobody", scope: !1, file: !1, line: 7, type: !3)
!7 = distinct !DISubprogram(name: "Shared<1>", scope: !2, file: !2, line: 1, type: !3)
!8 = distinct !DISubprogram(name: "Before", scope: !1, file: !1, line: 9, type: !3)
!9 = distinct !DISubprogram(name: "__cxx_global_var_init", scope: !1, file: !1, type: !3)
"#;
    const TWO: &str = r#"
define i32 @other(i32 %0) !dbg !4 {
  %1 = call i32 @shared(i32 2), !dbg !10
  %2 = call i32 @puts(ptr null), !dbg !10
}
define linkonce_odr i32 @shared(i32 %0) !dbg !7 {
}
!1 = !DIFile(filename: "deps/two.c", directory: "/x/node")
!2 = !DIFile(filename: "src/two.h", directory: "/x/node")
!4 = distinct !DISubprogram(name: "other", scope: !1, file: !1, line: 2, type: !3)
!7 = distinct !DISubprogram(name: "Shared<2>", scope: !2, file: !2, line: 1, type: !3)
"#;

    /// spec 021 FR25: what a program reaches is counted: what is called, what a table points to, and what runs before `main`, but nothing that nobody calls.
    #[test]
    fn what_a_program_reaches_is_counted() {
        let files = [("src/one.cc".to_string(), read(ONE)), ("deps/two.c".to_string(), read(TWO))];
        let found = Linked::of(&files).from("start");
        let places: Vec<&str> = found.keys().map(String::as_str).collect();
        assert_eq!(places, ["deps/two.c:2", "src/one.cc:3", "src/one.cc:5", "src/one.cc:9", "src/two.h:1"]);
        let uses = |place: &str| found[place].uses.iter().map(String::as_str).collect::<Vec<_>>();
        assert_eq!(uses("src/one.cc:3"), ["src/one.cc:5", "src/two.h:1"]);
        assert_eq!(uses("src/one.cc:5"), ["deps/two.c:2"]);
        assert_eq!(uses("deps/two.c:2"), ["src/two.h:1"]);
        assert!(found.values().all(|one| one.file == "src/one.cc"));
        assert_eq!(
            found["src/two.h:1"].names,
            BTreeSet::from(["Shared<1>".to_string(), "Shared<2>".to_string()])
        );
    }
}
