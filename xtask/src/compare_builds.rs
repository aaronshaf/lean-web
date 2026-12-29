//! `cargo xtask compare-builds`: what slean and stock Lean build from the same sources says the same (spec 005 FR11). What is
//! proved is proved of stock Lean's build, and what runs is slean's. `lean/CompareBuilds.lean`, beside this crate's `src/`, compares
//! the declarations.

use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::process::Command;

use anyhow::{Context as _, Result, bail, ensure};

use crate::axioms::{self, Fact};
use crate::cli::{Args, Verdict};
use crate::modules::Module;
use crate::repo::Repo;
use crate::stock::{self, Built, Toolchain};
use crate::tree::{self, Finding};
use crate::{lake, processes};

/// The Lean program.
const PROGRAM: &str = "CompareBuilds";

pub fn compare_builds(repo: &Repo, args: &Args) -> Result<Verdict> {
    let libraries: Vec<&str> = args.positional.iter().map(String::as_str).collect();
    ensure!(lake::build_libraries(repo, &libraries)? == Verdict::Pass, "the libraries do not build");
    let Built { stock, directory, modules } = stock::built(repo, &libraries)?;
    // Each of the two is wholly its own Lean's, or a build could be compared with itself: `Stock::find` has made sure of that.
    println!("one side:  {}\nthe other: {}", Toolchain::pinned(repo)?.identity(repo)?, stock.identity);
    let builds = [repo.path(lake::BUILD).join(lake::MODULES), directory];
    let program = stock.compiled(repo, PROGRAM)?;
    let mut compared = compare(&mut stock.command(repo, &program, &builds[1]), &builds, &modules)?;
    // What the declarations do not say: which theorems a source file has, and whose compiled code is another.
    let facts = |built: &PathBuf| -> Result<BTreeSet<Fact>> {
        let (facts, _) = axioms::facts(repo, &stock, built, &modules)?;
        // With another proof a theorem can rest on others of the three axioms.
        Ok(facts.into_iter().map(Fact::without_axioms).collect())
    };
    for fact in facts(&builds[0])?.symmetric_difference(&facts(&builds[1])?) {
        compared.findings.push(Finding::new(OF_FACTS, 0, format!("only one of the two builds has {fact:?}")));
    }
    let verdict = tree::report("compare-builds", &mut compared.findings);
    println!("compare-builds: {} declarations of {} modules", compared.declarations, modules.len());
    show_proofs(&compared.proofs).iter().for_each(|line| println!("  {line}"));
    Ok(verdict)
}

/// Which theorems have another proof, and why. Each has the one that stock Lean has judged, so none of this is wrong here; but
/// slean means to give the same proofs, but for the differences that it lists.
fn show_proofs(proofs: &BTreeMap<Reason, Vec<Proof>>) -> Vec<String> {
    let mut lines = Vec::new();
    for (reason, proofs) in proofs {
        let places: usize = proofs.iter().map(|proof| proof.places).sum();
        let why = match reason {
            Some(name) => format!("slean lists that: {name}"),
            None => "slean does not list why, so its authors should know".to_string(),
        };
        lines.push(format!("{} theorems have another proof, at {places} places; {why}", proofs.len()));
        lines.extend(
            proofs.iter().map(|Proof { theorem, places, first }| format!("  {theorem}: {places}, {first}")),
        );
    }
    lines
}

/// Why a proof is another one: the name of the difference in slean's list, or nothing when it has none.
type Reason = Option<String>;

/// A theorem with another proof.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Proof {
    theorem: String,
    /// At how many places the two proofs part for this reason, and what the first of them has.
    places: usize,
    first: String,
}

/// Whose facts are compared too.
const OF_FACTS: &str = "axioms";

/// What there is to say about two builds.
#[derive(Debug, Default, PartialEq, Eq)]
struct Compared {
    findings: Vec<Finding>,
    declarations: usize,
    /// The theorems that have another proof, which they may. One with two reasons is there twice.
    proofs: BTreeMap<Reason, Vec<Proof>>,
}

fn compare(program: &mut Command, builds: &[PathBuf; 2], modules: &[Module]) -> Result<Compared> {
    let names: String = modules.iter().map(|module| format!("{}\n", module.name)).collect();
    let text = processes::answer(program.args(builds), &names).context(PROGRAM)?;
    let paths: BTreeMap<&str, &str> = modules.iter().map(|m| (m.name.as_str(), m.path.as_str())).collect();
    let mut compared = Compared::default();
    let mut has_ended = false;
    for line in text.lines() {
        let number = |text: &str| text.parse::<usize>().with_context(|| format!("{PROGRAM}: `{line}`"));
        match line.split('\t').collect::<Vec<_>>()[..] {
            ["differs", module, name, what] => {
                let path = paths.get(module).copied().unwrap_or(module);
                let message = format!("`{name}` is not the same when stock Lean builds it: {what}");
                compared.findings.push(Finding::new(path, 0, message));
            }
            ["proof", _, theorem, places, first, ref reason @ ..] if reason.len() < 2 => {
                let reason = reason.first().map(|reason| reason.to_string());
                let proof =
                    Proof { theorem: theorem.to_string(), places: number(places)?, first: first.to_string() };
                compared.proofs.entry(reason).or_default().push(proof);
            }
            ["compared", declarations] => {
                compared.declarations = number(declarations)?;
                has_ended = true;
            }
            _ => bail!("{PROGRAM} printed `{line}`"),
        }
    }
    ensure!(has_ended, "{PROGRAM} did not come to the end");
    Ok(compared)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::repo;
    use crate::stock::Stock;

    /// Two builds of modules for a test, removed at the end.
    struct Two {
        repo: Repo,
        stock: Stock,
        root: PathBuf,
        builds: [PathBuf; 2],
    }

    impl Two {
        fn new(name: &str) -> Two {
            let repo = Repo::find().unwrap();
            let root = std::env::temp_dir().join(format!("lean-web-{name}-{}", std::process::id()));
            let builds = ["one", "other"].map(|name| root.join(name));
            builds.iter().for_each(|build| std::fs::create_dir_all(build).unwrap());
            Two { stock: Stock::find(&repo).unwrap(), repo, root, builds }
        }

        fn build(&self, build: usize, module: &str, text: &str) {
            self.build_with(&self.stock.toolchain, build, module, text);
        }

        fn build_with(&self, lean: &Toolchain, build: usize, module: &str, text: &str) {
            let directory = &self.builds[build];
            let source = directory.join(format!("{module}.lean"));
            std::fs::write(&source, text).unwrap();
            let mut lean = lean.on(&self.repo, &lean.program("lean"), directory);
            lean.env("SLEAN_PACK", "0").arg("--root").arg(directory).arg(&source);
            repo::output(lean.arg("-o").arg(source.with_extension("olean"))).unwrap();
        }

        /// What the comparison says of a module.
        fn compare(&self, module: &str) -> Compared {
            let program = self.stock.compiled(&self.repo, PROGRAM).unwrap();
            let modules = [Module::new(&format!("lean/{module}.lean"), "")];
            let mut command = self.stock.command(&self.repo, &program, &self.builds[1]);
            compare(&mut command, &self.builds, &modules).unwrap()
        }
    }

    impl Drop for Two {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.root);
        }
    }

    /// spec 005 FR11: a theorem with another proof is told with the place where the two part, and why, when slean lists that:
    /// for the eleventh atom of `omega`, and for no tenth.
    #[test]
    fn another_proof_says_where_it_parts() {
        let two = Two::new("proofs");
        let names: Vec<String> = (0..10).map(|i| format!("a{i}")).collect();
        let goal = |atoms: usize| {
            let names = &names[..atoms - 1];
            let steps: Vec<String> = names.windows(2).map(|w| format!("(_ : {} < {})", w[0], w[1])).collect();
            let (first, last) = (&names[0], &names[names.len() - 1]);
            format!(
                "theorem t{atoms} ({} x y : Nat) {} (_ : {last} < x * y) : {first} + {} < x * y := by omega\n",
                names.join(" "),
                steps.join(" "),
                names.len() - 1
            )
        };
        let text = goal(10) + &goal(11);
        two.build_with(&Toolchain::pinned(&two.repo).unwrap(), 0, "M", &text);
        two.build(1, "M", &text);
        let Compared { findings, proofs, .. } = two.compare("M");
        assert_eq!(findings, []);
        let [(Some(reason), of)] = &proofs.iter().collect::<Vec<_>>()[..] else { panic!("{proofs:#?}") };
        assert_eq!(*reason, "`omega` looks up an atom past the tenth");
        assert!(of.len() == 1 && of[0].theorem.starts_with("t11"), "{of:#?}");
        assert!(of[0].first.starts_with("atom 11 of 11, (HMul.hMul "), "{of:#?}");
        let shown = show_proofs(&proofs);
        assert_eq!(
            shown[0],
            format!("1 theorems have another proof, at 1 places; slean lists that: {reason}")
        );
        assert!(shown.len() == 2 && shown[1].starts_with("  t11"), "{shown:#?}");
        // One that has no such name.
        two.build(0, "M", "theorem t : 1 + 1 = 2 := rfl\n");
        two.build(1, "M", "theorem t : 1 + 1 = 2 := Nat.add_comm 1 1 ▸ rfl\n");
        let proofs = two.compare("M").proofs;
        assert!(proofs.len() == 1 && proofs[&None].len() == 1 && proofs[&None][0].places > 0, "{proofs:#?}");
        assert!(show_proofs(&proofs)[0].contains("does not list"), "{proofs:#?}");
    }

    /// spec 005 FR11: two builds are the same when each declaration is, down to the names of its binders. What is another one,
    /// or in one build alone, is found, also in a part of a module that others do not see, and another proof of the same
    /// theorem is only told.
    #[test]
    fn builds_that_differ_are_found() {
        const TEXT: &str = "theorem t : 1 + 1 = 2 := rfl\ndef f (n : Nat) : Nat := n + 1\n\
            inductive T | a | b (n : Nat)\nstructure P where\n  x : Nat\n";
        let two = Two::new("two-builds");
        two.build(0, "M", TEXT);
        two.build(0, "S", "module\ndef hidden : Nat := 1\npublic def seen : Nat := 1\n");
        for (hidden, found) in [(1, 0), (2, 1)] {
            two.build(1, "S", &format!("module\ndef hidden : Nat := {hidden}\npublic def seen : Nat := 1\n"));
            let Compared { findings, declarations, .. } = two.compare("S");
            assert!(findings.len() == found && declarations > 1, "{hidden}: {declarations}, {findings:#?}");
            assert!(
                findings.iter().all(|finding| finding.to_string().ends_with("its value")),
                "{findings:#?}"
            );
        }
        for (from, to, expected) in [
            ("", "", Ok(0)),
            (":= rfl", ":= by rfl", Ok(1)),
            ("1 + 1 = 2", "2 = 2", Err(("t", "its type"))),
            ("n + 1", "n + 2", Err(("f", "its value"))),
            (
                "(n : Nat) : Nat := n + 1",
                "(m : Nat) : Nat := m + 1",
                Err(("f", "the names of binders in its type")),
            ),
            ("| a |", "|", Err(("T", "what makes up the type"))),
            ("theorem t", "theorem u", Err(("t", "it is only in the first build"))),
            ("def f", "axiom x : 1 = 2\ndef f", Err(("x", "it is only in the second build"))),
            ("theorem t", "import Std\ntheorem t", Err(("M", "what it imports"))),
        ] {
            two.build(1, "M", &TEXT.replacen(from, to, 1));
            let Compared { findings, declarations, proofs } = two.compare("M");
            let messages: Vec<String> = findings.iter().map(Finding::to_string).collect();
            match expected {
                Ok(others) => {
                    let proofs: usize = proofs.values().map(Vec::len).sum();
                    assert_eq!((messages.len(), proofs), (0, others), "{to}: {messages:#?}");
                }
                Err((name, what)) => {
                    let message =
                        format!("lean/M.lean: `{name}` is not the same when stock Lean builds it: {what}");
                    assert!(messages.contains(&message), "{to}: {messages:#?}");
                }
            }
            assert!(declarations > 20, "{to}");
        }
    }
}
