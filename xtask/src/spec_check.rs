//! `cargo xtask spec-check`: the rules of specs/README.md (spec 003 FR6, spec 006 FR3, FR7).

use std::collections::{BTreeMap, BTreeSet};

use anyhow::Result;

use crate::citations::{self, Citation, Item};
use crate::cli::{Args, Command, Verdict};
use crate::commits;
use crate::diff;
use crate::layout;
use crate::lean;
use crate::repo::{self, Repo};
use crate::specs::{self, Entry, Requirement, Spec};
use crate::tree::{self, Finding, Tree};

/// Requirements of one spec, by how far their verification is.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Coverage {
    pub requirements: usize,
    /// With at least one entry that resolves.
    pub resolved: usize,
}

pub fn spec_check(repo: &Repo, args: &Args) -> Result<Verdict> {
    if args.flag("citations") {
        let tree = Tree::load(repo)?;
        for line in shown_citations(&tree, &specs::read(&tree).0) {
            println!("{line}");
        }
    }
    check_repo(repo, args.flag("coverage"))
}

/// Every citation, with what the cited requirement, decision or question is called, for whoever reads whether it still
/// means that.
fn shown_citations(tree: &Tree, specs: &BTreeMap<u16, Spec>) -> Vec<String> {
    let mut shown = Vec::new();
    for (path, text) in &tree.files {
        for Citation { spec: number, item, line } in citations::citations(text) {
            let spec = specs.get(&number);
            let (item, title) = match item {
                Some(item) => (format!(" {item}"), spec.and_then(|spec| spec.titles.get(&item)).cloned()),
                None => (String::new(), spec.map(|spec| spec.id.clone())),
            };
            let title = title.unwrap_or("which does not exist".to_string());
            shown.push(format!("{path}:{line}: spec {number:03}{item} ({title})"));
        }
    }
    shown
}

/// The line of a commit's message that says that the citations of something still mean it, although it has another title now.
const HOLDS: &str = "Citations-hold:";

/// A requirement, a decision or a question that has another title than at `base`: each citation of it in another file is
/// changed too, or a commit of the branch says that they still hold (spec 003 FR18). After a renumbering the number that is
/// cited is still there, and means something else.
pub fn check_renamed(repo: &Repo, base: &str, tree: &Tree, messages: &str) -> Result<Vec<Finding>> {
    let git = |args: &[&str]| repo::output(repo.command("git").args(args));
    let mut before = Tree::default();
    let files = git(&["ls-tree", "-r", "-z", "--name-only", base])?;
    for path in files.split('\0').filter(|path| path.ends_with("/spec.md")) {
        before.files.insert(path.to_string(), git(&["show", &format!("{base}:{path}")])?);
    }
    let (now, _) = specs::read(tree);
    let old: BTreeSet<&str> = files.split('\0').collect();
    let mut changed: BTreeSet<(String, usize)> =
        diff::added(repo, &["diff", base])?.into_iter().map(|line| (line.path, line.line)).collect();
    // What git does not know yet is not in the difference.
    for (path, text) in tree.files.iter().filter(|(path, _)| !old.contains(path.as_str())) {
        changed.extend((1..=text.lines().count()).map(|line| (path.clone(), line)));
    }
    Ok(left_behind(tree, &specs::read(&before).0, &now, &changed, messages))
}

fn left_behind(
    tree: &Tree,
    before: &BTreeMap<u16, Spec>,
    now: &BTreeMap<u16, Spec>,
    changed: &BTreeSet<(String, usize)>,
    messages: &str,
) -> Vec<Finding> {
    let title = |specs: &BTreeMap<u16, Spec>, number: u16, item: Item| -> Option<String> {
        specs.get(&number)?.titles.get(&item).cloned()
    };
    let hold: BTreeSet<(u16, Option<Item>)> = commits::labelled(messages, HOLDS)
        .iter()
        .flat_map(|line| citations::citations(line))
        .map(|citation| (citation.spec, citation.item))
        .collect();
    let mut findings = Vec::new();
    for (path, text) in &tree.files {
        for Citation { spec: number, item, line } in citations::citations(text) {
            let Some(item) = item.filter(|item| !hold.contains(&(number, Some(*item)))) else { continue };
            let is_own = now.get(&number).is_some_and(|spec| spec.path == *path);
            if is_own || changed.contains(&(path.clone(), line)) {
                continue;
            }
            if let (Some(old), Some(new)) = (title(before, number, item), title(now, number, item))
                && old != new
            {
                let message = format!(
                    "cites spec {number:03} {item}, which was `{old}` and is `{new}`: change it, or say in a commit \
                     that every citation still means it: `{HOLDS} spec {number:03} {item}` (spec 003 FR18)"
                );
                findings.push(Finding::new(path, line, message));
            }
        }
    }
    findings
}

/// Check the working tree; `coverage` prints how each requirement stands.
pub fn check_repo(repo: &Repo, coverage: bool) -> Result<Verdict> {
    let tree = Tree::load(repo)?;
    let checked = check(&tree, crate::COMMANDS);
    let mut findings = checked.findings;
    let verdict = tree::report("spec-check", &mut findings);
    if coverage {
        for line in &checked.lines {
            println!("{line}");
        }
    }
    let total = checked.coverage.values().fold(Coverage::default(), |a, c| Coverage {
        requirements: a.requirements + c.requirements,
        resolved: a.resolved + c.resolved,
    });
    println!(
        "spec-check: {} specs ({} Active), {} requirements, {} with a verification that resolves, {} citations checked",
        checked.coverage.len(),
        checked.active,
        total.requirements,
        total.resolved,
        checked.citations,
    );
    Ok(verdict)
}

/// What `check` found.
pub struct Checked {
    pub findings: Vec<Finding>,
    pub coverage: BTreeMap<u16, Coverage>,
    pub active: usize,
    pub citations: usize,
    /// One line per requirement, for `--coverage`.
    pub lines: Vec<String>,
}

pub fn check(tree: &Tree, commands: &[Command]) -> Checked {
    let (specs, mut findings) = specs::read(tree);
    check_index(tree, &specs, &mut findings);
    check_owners(tree, &specs, &mut findings);
    let citations = check_citations(tree, &specs, &mut findings);
    let tests = tests(tree);
    check_plans(&tests, &specs, &mut findings);
    for command in commands {
        for req in command.serves {
            if !specs.get(&req.0).is_some_and(|s| s.has(Item::Requirement(req.1))) {
                findings.push(Finding::new(
                    "xtask/src/main.rs",
                    0,
                    format!("`{}` serves {req}, which does not exist", command.name),
                ));
            }
        }
    }
    let resolver = Resolver { tree, tests: &tests, commands };
    let mut coverage = BTreeMap::new();
    let mut lines = Vec::new();
    for spec in specs.values() {
        let mut count = Coverage::default();
        for requirement in &spec.requirements {
            count.requirements += 1;
            let standing = check_requirement(spec, requirement, &resolver, &mut findings);
            count.resolved += usize::from(standing.is_ok());
            let shown = standing.err().unwrap_or_else(|| "resolves".to_string());
            lines.push(format!("  spec {:03} FR{:<3} {shown}", spec.number, requirement.number));
        }
        lines.push(format!("{}: {} of {} resolve", spec.id, count.resolved, count.requirements));
        coverage.insert(spec.number, count);
    }
    let active = specs.values().filter(|s| s.is_active()).count();
    Checked { findings, coverage, active, citations, lines }
}

/// Whether a requirement has a verification that resolves; if not, why. In an Active spec that is
/// a finding, and so is any entry that names something missing.
fn check_requirement(
    spec: &Spec,
    requirement: &Requirement,
    resolver: &Resolver,
    findings: &mut Vec<Finding>,
) -> Result<(), String> {
    let number = requirement.number;
    let row = spec.rows.iter().find(|r| r.requirement == number).ok_or("no row")?;
    let entries = row.entries.iter().map(|entry| resolver.resolve(spec.number, requirement, entry));
    let (counts, missing): (Vec<_>, Vec<_>) = entries.partition(Result::is_ok);
    let missing: Vec<String> = missing.into_iter().filter_map(Result::err).collect();
    let resolves = counts.contains(&Ok(true));
    if spec.is_active() {
        let mut find = |message| findings.push(Finding::new(&spec.path, row.line, message));
        for why in &missing {
            find(format!("FR{number} of an Active spec: {why}"));
        }
        if !resolves {
            find(format!("FR{number} of an Active spec has no verification that resolves"));
        }
    }
    if resolves { Ok(()) } else { Err(missing.join("; ")) }
}

/// specs/README.md lists every spec, those of the sub-projects too.
fn check_index(tree: &Tree, specs: &BTreeMap<u16, Spec>, findings: &mut Vec<Finding>) {
    let index = "specs/README.md";
    let Some(text) = tree.files.get(index) else { return findings.push(Finding::new(index, 0, "missing")) };
    for spec in specs.values() {
        let link = spec.path.strip_prefix("specs/").map_or(format!("../{}", spec.path), str::to_string);
        if !text.contains(&format!("({link})")) {
            findings.push(Finding::new(index, 0, format!("does not list {}", spec.id)));
        }
    }
}

/// The owner of a spec is a lane of the milestones spec's `## Lanes`.
fn check_owners(tree: &Tree, specs: &BTreeMap<u16, Spec>, findings: &mut Vec<Finding>) {
    let Some(text) = specs.get(&6).and_then(|s| tree.files.get(&s.path)) else { return };
    let lanes: BTreeSet<&str> = text
        .lines()
        .skip_while(|l| *l != "## Lanes")
        .skip(1)
        .take_while(|l| !l.starts_with("## "))
        .filter_map(|l| l.strip_prefix("- **")?.split_once("**:").map(|(name, _)| name))
        .collect();
    for spec in specs.values() {
        for owner in &spec.owners {
            if !lanes.contains(owner.as_str()) {
                findings.push(Finding::new(
                    &spec.path,
                    1,
                    format!("owner `{owner}` is not a lane of spec 006"),
                ));
            }
        }
    }
}

/// Everything cited anywhere in the repository exists. The number of citations checked.
fn check_citations(tree: &Tree, specs: &BTreeMap<u16, Spec>, findings: &mut Vec<Finding>) -> usize {
    let mut count = 0;
    for (path, text) in &tree.files {
        for citation in citations::citations(text) {
            count += 1;
            let number = citation.spec;
            let message = match (specs.get(&number), citation.item) {
                (None, _) => format!("cites spec {number:03}, which does not exist"),
                (Some(spec), Some(item)) if !spec.has(item) => {
                    format!("cites spec {number:03} {item}, which does not exist")
                }
                _ => continue,
            };
            findings.push(Finding::new(path, citation.line, message));
        }
    }
    count
}

/// A lane writes its plan before its first code (spec 006 FR3): a spec that a test protects has a
/// plan.md. The coordinator's specs are rules that every lane's tests protect, and are exempt.
fn check_plans(tests: &[Test], specs: &BTreeMap<u16, Spec>, findings: &mut Vec<Finding>) {
    let mut told = BTreeSet::new();
    for test in tests {
        for (number, _) in &test.protects {
            let Some(spec) = specs.get(number) else { continue };
            if !spec.has_plan && spec.owners != ["coordinator"] && told.insert(*number) {
                let message = format!(
                    "`{}` protects spec {number:03}, which has no plan.md yet: its lane writes specs/{}/plan.md before its first code (spec 006 FR3)",
                    test.name, spec.id
                );
                findings.push(Finding::new(&test.path, 0, message));
            }
        }
    }
}

/// A Rust test, a Lean theorem, or a Lean definition that a `#guard` runs.
#[derive(Clone, Debug)]
struct Test {
    path: String,
    /// Full in Lean.
    name: String,
    is_theorem: bool,
    /// What its comment says it protects: the citations it starts with.
    protects: Vec<(u16, Item)>,
}

impl Test {
    /// Whether it is called `name`, or ends with it after a dot.
    fn is_called(&self, name: &str) -> bool {
        self.name.strip_suffix(name).is_some_and(|rest| rest.is_empty() || rest.ends_with('.'))
    }
}

struct Resolver<'a> {
    tree: &'a Tree,
    tests: &'a [Test],
    commands: &'a [Command],
}

impl Resolver<'_> {
    /// Whether a verification entry holds its requirement; an error, saying why, if it names
    /// something that does not exist. A review beside other entries is allowed on any requirement,
    /// and counts only for one marked *(review)*.
    fn resolve(&self, spec: u16, requirement: &Requirement, entry: &Entry) -> Result<bool, String> {
        match entry {
            Entry::Todo(what) => Err(format!("TODO {what}").trim_end().to_string()),
            Entry::Review => Ok(requirement.review),
            Entry::Test(name) => {
                let mut named = self.tests.iter().filter(|t| t.is_called(name)).peekable();
                named.peek().ok_or_else(|| format!("no test `{name}`"))?;
                let wanted = (spec, Item::Requirement(requirement.number));
                match named.any(|t| t.protects.contains(&wanted)) {
                    true => Ok(true),
                    false => Err(format!(
                        "the comment of `{name}` does not start with spec {spec:03} {}",
                        wanted.1
                    )),
                }
            }
            Entry::Xtask(line) => self.command(line),
            Entry::Suite(name) => self.suite(name),
            Entry::Theorem(name) => match self.tests.iter().any(|t| t.is_theorem && t.is_called(name)) {
                true => Ok(true),
                false => Err(format!("no theorem {name}")),
            },
        }
    }

    /// A slice of a suite, `test262/language/asi`, that the suite's expectations say is run. A suite of a
    /// sub-project, `crypto/cavp`, can be named without a slice.
    fn suite(&self, name: &str) -> Result<bool, String> {
        let not_run = || format!("suite {name} does not run yet");
        let (first, rest) = name.split_once('/').ok_or_else(not_run)?;
        let (suite, slice) = match layout::is_sub_project(first) {
            true => rest.split_once('/').map_or((rest, None), |(suite, slice)| (suite, Some(slice))),
            false => (first, Some(rest)),
        };
        let name = format!("{suite}/{}.txt", versions::DEFAULT_SET);
        let mut files = layout::under(self.tree, "tests/expectations/");
        let path = files.find(|(_, inside)| *inside == name).ok_or_else(not_run)?.0;
        let text = &self.tree.files[path];
        let expected = conformance::Expectations::read(text).map_err(|why| format!("{path}: {why:#}"))?;
        let runs = slice.map_or(!expected.slices.is_empty(), |slice| expected.runs(slice));
        if runs { Ok(true) } else { Err(not_run()) }
    }

    fn command(&self, line: &str) -> Result<bool, String> {
        let argv: Vec<String> = line.split_whitespace().map(str::to_string).collect();
        match crate::cli::parse(self.commands, &argv) {
            Ok(_) => Ok(true),
            Err(why) => Err(format!("`xtask {line}`: {why}")),
        }
    }
}

/// Every test of the repository.
fn tests(tree: &Tree) -> Vec<Test> {
    let mut tests = Vec::new();
    for (path, text) in tree.under("", ".rs") {
        let mut comment = String::new();
        let mut is_test = false;
        for line in text.lines().map(str::trim) {
            if let Some(doc) = line.strip_prefix("///") {
                comment.push_str(doc);
                comment.push('\n');
            } else if line == "#[test]" {
                is_test = true;
            } else if !line.starts_with("#[") {
                if is_test && let Some((name, _)) = line.strip_prefix("fn ").and_then(|l| l.split_once('(')) {
                    let (path, name) = (path.to_string(), name.to_string());
                    tests.push(Test { path, name, is_theorem: false, protects: protects(&comment) });
                }
                comment.clear();
                is_test = false;
            }
        }
    }
    for (path, text) in tree.under("", ".lean") {
        let is_test = |d: &lean::Declaration| d.kind != lean::Kind::Definition { guarded: false };
        for declaration in lean::declarations(text).into_iter().filter(is_test) {
            tests.push(Test {
                path: path.to_string(),
                name: declaration.name,
                is_theorem: declaration.kind == lean::Kind::Theorem,
                protects: protects(&declaration.comment),
            });
        }
    }
    tests
}

/// What a test's comment says it protects: `spec 003 FR6, FR7: …`, at its start.
fn protects(comment: &str) -> Vec<(u16, Item)> {
    let text = comment.trim_start_matches(['/', '-', '!']).trim_start();
    match text.split_once(':') {
        Some((head, _)) if head.starts_with("spec") => {
            citations::citations(head).iter().filter_map(|c| Some((c.spec, c.item?))).collect()
        }
        _ => Vec::new(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cli::{Arg, Req};
    use crate::repo::Scratch;

    const COMMANDS: &[Command] = &[Command {
        name: "demo",
        summary: "A command for these tests.",
        serves: &[Req(901, 1)],
        args: &[Arg::Flag { name: "check", help: "check" }],
        run: |_, _| Ok(Verdict::Pass),
    }];

    const SPEC: &str = "**ID**: `901-demo` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: demo · **Builds on**: none

# Demo

## Intent

To test the check.

## Requirements

- **FR1 — One.** It MUST hold.
- **FR2 — Two.** *(review)* It MUST read well,
  and more.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `TODO one_holds` (with `x`) | unit |
| FR2 | `review: the wording` | review |

## Decision log

### DEC-1 — Demo

Because.
";

    const INDEX: &str = "- [901 demo](901-demo/spec.md)";

    /// The findings on a tree of the demo spec and more files. In the files and in the findings,
    /// `§` stands for `spec`, so that this file cites nothing itself.
    fn findings(spec: &str, more: &[(&str, &str)]) -> Vec<String> {
        let spec = spec.replace('§', "spec");
        let mut tree = Tree::of(&[("specs/901-demo/spec.md", &spec), ("specs/README.md", INDEX)]);
        for (path, text) in more {
            tree.files.insert(path.to_string(), text.replace('§', "spec"));
        }
        let mut findings = check(&tree, COMMANDS).findings;
        findings.sort();
        findings.iter().map(|f| f.to_string().replace("spec 90", "§ 90")).collect()
    }

    /// spec 003 FR18: a citation is shown with the title of what it cites.
    #[test]
    fn citations_are_shown_with_titles() {
        let page = "See § 901 FR1.\n§ 901 DEC-1, § 901 and § 901 FR9.".replace('§', "spec");
        let tree = Tree::of(&[("specs/901-demo/spec.md", SPEC), ("a.md", &page)]);
        let shown = shown_citations(&tree, &specs::read(&tree).0);
        let shown: Vec<String> = shown.iter().map(|line| line.replace("spec 90", "§ 90")).collect();
        let expected = [
            "a.md:1: § 901 FR1 (One)",
            "a.md:2: § 901 DEC-1 (Demo)",
            "a.md:2: § 901 (901-demo)",
            "a.md:2: § 901 FR9 (which does not exist)",
        ];
        assert_eq!(shown, expected);
    }

    /// spec 003 FR18: who gives a requirement another title changes what cites it, or says that it still holds.
    #[test]
    fn renamed_requirements_are_cited_anew() {
        let own = "specs/901-demo/spec.md";
        let page = "See § 901 FR1.\nAnd § 901 FR1, FR2.".replace('§', "spec");
        let trees = [SPEC, &SPEC.replace("FR1 — One.", "FR1 — Zero.")].map(|spec| {
            Tree::of(&[(own, &format!("{spec}See § 901 FR1.\n").replace('§', "spec")), ("a.md", &page)])
        });
        let [before, now] = [&trees[0], &trees[1]].map(|tree| specs::read(tree).0);
        let left = |changed: &[usize], messages: &str| -> Vec<String> {
            let changed = changed.iter().map(|line| ("a.md".to_string(), *line)).collect();
            let found = left_behind(&trees[1], &before, &now, &changed, &messages.replace('§', "spec"));
            found.iter().map(|finding| finding.to_string().replace("spec 90", "§ 90")).collect()
        };
        assert_eq!(left(&[1, 2], ""), Vec::<String>::new());
        let found = left(&[1], "");
        let start = "a.md:2: cites § 901 FR1, which was `One` and is `Zero`";
        assert!(found.len() == 1 && found[0].starts_with(start), "{found:?}");
        assert_eq!(left(&[], "").len(), 2);
        assert_eq!(left(&[], "Name it (§ 901 FR1)\n\nCitations-hold: § 901 FR2").len(), 2);
        assert_eq!(left(&[], "Name it\n\nCitations-hold: § 901 FR1–FR2"), Vec::<String>::new());
    }

    /// spec 003 FR18: the titles of the base are found by the numbers of the specs, and what is new or not committed yet
    /// counts as changed.
    #[test]
    fn titles_are_compared_with_the_base() {
        let scratch = Scratch::new("renamed");
        let write = |path: &str, text: &str| {
            let path = scratch.0.path(path);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, text).unwrap();
        };
        let spec = |title: &str| SPEC.replace("FR1 — One.", &format!("FR1 — {title}."));
        let page = "See § 901 FR1.\n".replace('§', "spec");
        write("specs/901-demo/spec.md", &spec("One"));
        write("a.md", &page);
        scratch.commit(&[], "Start");
        // Its directory has another name now.
        std::fs::remove_dir_all(scratch.0.path("specs/901-demo")).unwrap();
        write("specs/901-other/spec.md", &spec("Zero"));
        write("b.md", &page);
        let found = || {
            let tree = Tree::load(&scratch.0).unwrap();
            let found = check_renamed(&scratch.0, "HEAD", &tree, "").unwrap();
            found.into_iter().map(|finding| (finding.path, finding.line)).collect::<Vec<_>>()
        };
        assert_eq!(found(), [("a.md".to_string(), 1)]);
        write("a.md", &format!("Read it. {page}"));
        assert_eq!(found(), []);
    }

    /// One change to the demo spec, and what the check must say about it.
    fn refused(from: &str, to: &str, message: &str) {
        assert!(SPEC.contains(from), "the demo spec has no `{from}`");
        let found = findings(&SPEC.replacen(from, to, 1), &[]);
        assert!(found.iter().any(|f| f.contains(message)), "`{from}` → `{to}`: no `{message}` in {found:#?}");
    }

    /// spec 003 FR6: a well-formed spec passes.
    #[test]
    fn a_good_spec_passes() {
        assert_eq!(findings(SPEC, &[]), Vec::<String>::new());
    }

    /// spec 003 FR6: each rule of specs/README.md on one spec refuses a spec that breaks it.
    #[test]
    fn malformed_specs_are_refused() {
        for (from, to, message) in [
            ("`901-demo`", "`902-demo`", "the ID is `901-demo`"),
            ("2026-12-28", "Dec 28 2026", "is not a date"),
            ("**Status**: Draft", "**Status**: Done", "a spec is Draft or Active"),
            (" · **Owner**: demo", "", "the first line of a spec is"),
            ("**Builds on**: none", "**Builds on**: nothing", "`Builds on` names specs"),
            ("**Builds on**: none", "**Builds on**: § 903", "cites § 903, which does not exist"),
            ("## Intent", "## Purpose", "no section `Intent`"),
            ("## Decision log", "## Decision log\n\n## Terms", "section `Requirements` is out of order"),
            ("**FR2 — Two.**", "**FR1 — Two.**", "FR1 is numbered twice"),
            ("**FR2 — Two.**", "**FR2: Two.**", "a requirement is"),
            ("It MUST hold", "It holds", "FR1 promises nothing"),
            ("| FR1 |", "| FR3 |", "FR1 has no row"),
            ("| FR1 |", "| FR3 |", "a row for FR3, which is not a requirement"),
            ("| FR2 |", "| FR1 |", "FR1 has two rows"),
            ("| unit |", "| tests |", "level `tests`"),
            ("`TODO one_holds`", "`one holds`", "`one holds` is no verification entry"),
            ("`TODO one_holds`", "`review: one`", "FR1 is checked by review alone"),
            ("`TODO one_holds` (with `x`)", "later", "FR1 has no verification entry"),
            ("### DEC-1 — Demo", "### Demo", "a decision is"),
            ("Because.", "Because.\n\n### DEC-1 — Again\n\nTwice.", "DEC-1 is numbered twice"),
        ] {
            refused(from, to, message);
        }
    }

    /// spec 003 FR6: directories, the index and citations are checked across the repository.
    #[test]
    fn repository_rules_are_checked() {
        for (path, text, message) in [
            ("specs/902-Other/spec.md", "", "a spec's directory is `NNN-slug`"),
            ("specs/902-other/notes.md", "", "holds spec.md and an optional plan.md"),
            ("specs/902-other/notes.md", "", "no spec.md"),
            ("specs/901-other/spec.md", SPEC, "number 901 is already used by 901-demo"),
            ("docs/a.md", "see § 901 FR3", "docs/a.md:1: cites § 901 FR3, which does not exist"),
            ("docs/a.md", "see\n§ 901 DEC-2", "docs/a.md:2: cites § 901 DEC-2, which does not exist"),
            (
                "lean/A.lean",
                "/-- § 901 FR1: x -/\ntheorem x : True := trivial",
                "`x` protects § 901, which has no plan.md",
            ),
        ] {
            let found = findings(SPEC, &[(path, text)]);
            assert!(found.iter().any(|f| f.contains(message)), "{path}: no `{message}` in {found:#?}");
        }
        let test = ("lean/A.lean", "/-- § 901 FR1: x -/\ntheorem x : True := trivial");
        assert_eq!(findings(SPEC, &[test, ("specs/901-demo/plan.md", "# Plan")]), Vec::<String>::new());
        // A mention explains; only a test's own citation says that the spec is being built.
        let mention = ("lean/A.lean", "/-- A number (§ 901 FR1). -/\ntheorem x : True := trivial");
        assert_eq!(findings(SPEC, &[mention]), Vec::<String>::new());
    }

    /// spec 006 FR7: an Active spec needs a verification that resolves for every requirement, and
    /// `spec-check` holds it there.
    #[test]
    fn active_specs_need_resolving_entries() {
        let active = SPEC.replace("Draft", "Active");
        let with = |entry: &str| active.replace("`TODO one_holds`", entry);
        let plan = ("specs/901-demo/plan.md", "# Plan");
        let rust = ("xtask/src/a.rs", "/// § 901 FR1: it holds.\n#[test]\nfn one_holds() {}\n");
        let lean = (
            "lean/A.lean",
            "namespace A\n/-- § 901 FR1: it holds. -/\ntheorem one_holds : True := trivial\n",
        );
        let slices = ("tests/expectations/test262/latest.txt", "run language/asi\n");
        let guard =
            ("lean/A.lean", "/-- § 901 FR1: it holds. -/\ndef one_holds : Bool := true\n#guard one_holds\n");
        for (entry, files) in [
            ("`one_holds`", &[rust, plan][..]),
            ("`one_holds`", &[lean, plan]),
            ("`one_holds`", &[guard, plan]),
            ("`theorem A.one_holds`", &[lean, plan]),
            ("`theorem one_holds`", &[lean, plan]),
            ("`xtask demo --check`", &[]),
            ("`suite test262/language/asi`", &[slices]),
            ("`suite test262/language/asi/a.js`", &[slices]),
            ("`xtask demo --check`; `review: and by reading`", &[]),
        ] {
            assert_eq!(findings(&with(entry), files), Vec::<String>::new(), "for {entry}");
        }
        let uncited = ("xtask/src/a.rs", "#[test]\nfn one_holds() {}\n");
        for (entry, files, message) in [
            ("`TODO one_holds`", &[rust, plan][..], "TODO one_holds"),
            ("`one_holds`", &[], "no test `one_holds`"),
            ("`one_holds`", &[uncited], "the comment of `one_holds` does not start with § 901 FR1"),
            ("`theorem B.one_holds`", &[lean, plan], "no theorem B.one_holds"),
            ("`xtask demo --chek`", &[], "unknown option --chek"),
            ("`xtask other`", &[], "unknown command `other`"),
            ("`suite test262/language/asi`", &[], "suite test262/language/asi does not run yet"),
            ("`suite test262/language`", &[slices], "suite test262/language does not run yet"),
            ("`suite wpt/dom`", &[slices], "suite wpt/dom does not run yet"),
        ] {
            let found = findings(&with(entry), files);
            assert!(found.iter().any(|f| f.contains(message)), "{entry}: no `{message}` in {found:#?}");
        }
    }

    /// spec 003 FR6: a bare `TODO`, with what is to do in plain text after it, is told as something to
    /// be built, and not as a missing test of that name.
    #[test]
    fn a_bare_todo_is_to_be_built() {
        let spec = SPEC.replace("Draft", "Active").replace("`TODO one_holds`", "`TODO` both halves");
        let found = findings(&spec, &[]);
        assert!(found.iter().any(|f| f.ends_with("FR1 of an Active spec: TODO")), "{found:#?}");
        assert!(!found.iter().any(|f| f.contains("no test")), "{found:#?}");
    }

    /// spec 003 FR6: the requirements the command line says it serves exist.
    #[test]
    fn served_requirements_exist() {
        let found = findings(&SPEC.replace("FR1", "FR3"), &[]);
        assert!(
            found.iter().any(|f| f.contains("`demo` serves § 901 FR1, which does not exist")),
            "{found:#?}"
        );
    }
}
