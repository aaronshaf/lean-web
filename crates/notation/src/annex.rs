//! Annex B as a program of its own: the standard with what the annex adds to it and puts in the place
//! of other definitions (spec 010 FR2). A profile chooses between it and the standard without the annex
//! (spec 012 FR9).

use std::collections::BTreeSet;

use anyhow::{Context, Result, bail, ensure};

use crate::alternatives::{Alternatives, alternative_id};
use crate::edition::Transcribed;
use crate::file::{Header, Item, Kind};
use crate::grammar::{self, Production, Symbol};
use crate::parse;
use crate::term::Term;

/// The standard with its annex.
pub struct Merged {
    pub parts: Vec<Transcribed>,
    /// Alternatives that are processed as another one, with a block around each function declaration
    /// that stands where that one has a statement (B.3.3).
    pub as_blocks: Vec<(String, String)>,
}

/// One rule or list of early errors for one alternative: what it defines, and the alternative.
type Key = (Option<String>, String);

/// Put the annex's parts after the others, with the definitions that it changes changed.
pub fn merge(main: &[&Transcribed], annex: &[&Transcribed]) -> Result<Merged> {
    let mut main: Vec<Transcribed> = main.iter().map(|part| (*part).clone()).collect();
    let mut annex: Vec<Transcribed> = annex.iter().map(|part| (*part).clone()).collect();
    let mut as_blocks = Vec::new();
    // The nonterminals whose alternatives are not those of the main text any more.
    let mut changed = BTreeSet::new();
    for clause in annex.iter_mut().flat_map(|part| &mut part.clauses) {
        let mut items = Vec::new();
        for item in std::mem::take(&mut clause.items) {
            let Item::Extension(facts, productions) = item else {
                items.push(item);
                continue;
            };
            let extension = Extension::read(&facts).with_context(|| format!("in clause {}", clause.id))?;
            let mut new = Vec::new();
            for production in productions {
                let known = production_of(&mut main, &production.name);
                match known {
                    Some(known) if extension.augments => {
                        extension.augment(known, &production, &mut items, &mut as_blocks)?;
                    }
                    Some(known) => {
                        changed.insert(production.name.clone());
                        *known = production;
                    }
                    None => new.push(production),
                }
            }
            if !new.is_empty() {
                items.push(Item::Grammar(new));
            }
        }
        clause.items = items;
    }
    redefine(&mut main, &mut annex)?;
    override_rules(&mut main, &annex, &changed)?;
    main.extend(annex);
    Ok(Merged { parts: main, as_blocks })
}

fn production_of<'a>(parts: &'a mut [Transcribed], name: &str) -> Option<&'a mut Production> {
    let items = parts.iter_mut().flat_map(|part| &mut part.clauses).flat_map(|clause| &mut clause.items);
    items
        .filter_map(|item| if let Item::Grammar(productions) = item { Some(productions) } else { None })
        .flatten()
        .find(|p| p.name == name)
}

/// What the text says about some productions of the annex.
struct Extension {
    /// Whether they add alternatives to those of the main text, or are there instead.
    augments: bool,
    /// “This production only applies when parsing non-strict code.”
    sloppy: bool,
    /// “… is processed as if each matching occurrence of” this nonterminal “was the sole
    /// |StatementListItem| of a |BlockStatement|”.
    block: Option<String>,
}

impl Extension {
    fn read(facts: &[Term]) -> Result<Extension> {
        let mut out = Extension { augments: false, sloppy: false, block: None };
        for fact in facts {
            match (fact.parts()[0].text(), fact.parts()[1].parts()) {
                ("augments", _) => out.augments = true,
                ("extends", _) => {}
                ("nonstrict", _) => out.sloppy = true,
                ("block", [of]) => {
                    out.sloppy = true;
                    out.block = Some(of.parts().first().context("a block around what?")?.text().to_string());
                }
                _ => bail!("said about a grammar: {fact:?}"),
            }
        }
        Ok(out)
    }

    /// Add the alternatives of `more` to a production.
    fn augment(
        &self,
        known: &mut Production,
        more: &Production,
        items: &mut Vec<Item>,
        as_blocks: &mut Vec<(String, String)>,
    ) -> Result<()> {
        ensure!(known.params == more.params, "other parameters: {}", more.name);
        let before = known.each();
        if let Some(block) = &self.block {
            for (i, added) in more.each().iter().enumerate() {
                let statement = |symbol: &Symbol| match symbol {
                    Symbol::Nonterminal(name, _) if name == block => "Statement".to_string(),
                    other => other.nonterminal().map_or_else(|| grammar::show_symbol(other), str::to_string),
                };
                let processed: Vec<String> = added.symbols.iter().map(statement).collect();
                let same = |old: &grammar::Alternative| {
                    let old = old.symbols.iter();
                    old.map(|s| s.nonterminal().map_or_else(|| grammar::show_symbol(s), str::to_string))
                        .eq(processed.iter().cloned())
                };
                let at = before.iter().position(same).context("no alternative with a statement there")?;
                let id = alternative_id(&known.name, before.len() + i);
                as_blocks.push((id, alternative_id(&known.name, at)));
            }
        }
        if self.sloppy {
            let error = parse::error("error if IsStrict(thisNode) is true")?;
            items.push(Item::Errors(vec![more.clone()], vec![error]));
        }
        let all = before.into_iter().chain(more.each()).collect();
        known.alternatives = grammar::Alternatives::Lines(all);
        Ok(())
    }
}

/// New steps for an abstract operation take the place of those in the main text. Its header there has
/// the types.
fn redefine(main: &mut [Transcribed], annex: &mut [Transcribed]) -> Result<()> {
    for item in annex.iter_mut().flat_map(|part| &mut part.clauses).flat_map(|clause| &mut clause.items) {
        let Item::Algorithm(header, _) = item else { continue };
        if header.kind != Kind::Redefinition {
            continue;
        }
        let mut found = None;
        for clause in main.iter_mut().flat_map(|part| &mut part.clauses) {
            let same = |item: &Item| matches!(item, Item::Algorithm(h, _) if h.name == header.name);
            if let Some(at) = clause.items.iter().position(same) {
                found = Some(clause.items.remove(at));
            }
        }
        let Some(Item::Algorithm(old, _)) = found else { bail!("no operation {} to redefine", header.name) };
        ensure!(old.params.len() == header.params.len(), "other parameters: {}", header.name);
        let params = old.params.iter().zip(&header.params).map(|(old, new)| {
            Term::node("param", vec![old.parts()[0].clone(), new.parts()[1].clone(), old.parts()[2].clone()])
        });
        *header = Header { params: params.collect(), ..old };
    }
    Ok(())
}

/// The rules and early errors of the main text that the annex has others for, or whose alternative is
/// not in the grammar with the annex, are left out.
fn override_rules(main: &mut [Transcribed], annex: &[Transcribed], changed: &BTreeSet<String>) -> Result<()> {
    let view: Vec<&Transcribed> = main.iter().chain(annex).collect();
    let all = Alternatives::new(&view)?;
    let mut others: BTreeSet<Key> = BTreeSet::new();
    each_rule(annex, |operation, productions| {
        for case in all.cases(productions)? {
            others.insert((operation.map(str::to_string), case.alternative));
        }
        Ok(())
    })?;
    let keep = |operation: Option<&str>, production: &Production| -> Result<bool> {
        match all.cases(std::slice::from_ref(production)) {
            Ok(cases) => Ok(!cases
                .iter()
                .any(|c| others.contains(&(operation.map(str::to_string), c.alternative.clone())))),
            Err(_) if changed.contains(&production.name) => Ok(false),
            Err(e) => Err(e),
        }
    };
    for clause in main.iter_mut().flat_map(|part| &mut part.clauses) {
        let mut operation: Option<String> = None;
        let mut items = Vec::new();
        for item in std::mem::take(&mut clause.items) {
            if let Some(name) = operation_of(&item) {
                operation = Some(name.to_string());
            }
            match item {
                Item::Rule(productions, steps) => {
                    let left = only(&productions, |p| keep(operation.as_deref(), p))?;
                    if !left.is_empty() {
                        items.push(Item::Rule(left, steps));
                    }
                }
                Item::Errors(productions, errors) => {
                    let left = only(&productions, |p| keep(None, p))?;
                    if !left.is_empty() {
                        items.push(Item::Errors(left, errors));
                    }
                }
                other => items.push(other),
            }
        }
        clause.items = items;
    }
    Ok(())
}

/// The operation whose rules come after an item.
fn operation_of(item: &Item) -> Option<&str> {
    match item {
        Item::Rules(name) => Some(name),
        Item::Algorithm(Header { kind: Kind::Sdo, name, .. }, _) => Some(name),
        _ => None,
    }
}

/// Visit the rules, with their operation, and the early errors, without one.
fn each_rule(
    parts: &[Transcribed],
    mut visit: impl FnMut(Option<&str>, &[Production]) -> Result<()>,
) -> Result<()> {
    for clause in parts.iter().flat_map(|part| &part.clauses) {
        let mut operation = None;
        for item in &clause.items {
            operation = operation_of(item).or(operation);
            match item {
                Item::Rule(productions, _) => visit(operation, productions)?,
                Item::Errors(productions, _) => visit(None, productions)?,
                _ => {}
            }
        }
    }
    Ok(())
}

/// The alternatives of some productions that pass, each as a production of its own.
fn only(productions: &[Production], keep: impl Fn(&Production) -> Result<bool>) -> Result<Vec<Production>> {
    let mut out = Vec::new();
    for production in productions {
        for alternative in production.each() {
            let alternatives = grammar::Alternatives::Lines(vec![alternative]);
            let one = Production { alternatives, ..production.clone() };
            if keep(&one)? {
                out.push(one);
            }
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::program::{Files, Target, generate};

    const MAIN: &str = "\
clause sec-a

  grammar
    If :
      `if` Statement `else` Statement
      `if` Statement

    Statement :
      `;`

    Item ::
      `old`

  sdo Size(): integer

  rule If : `if` Statement `else` Statement
    return 2

  rule If : `if` Statement
    return 1

  rule Item :: `old`
    return 3

  operation Twice(n: integer): integer
    return n + n
";

    const ANNEX: &str = "\
clause sec-b

  extension
    where augments(symbol |If|, ~sec-a~)
    where block(symbol |Function|)
    If :
      `if` Function `else` Statement
      `if` Function

  extension
    where extends(~sec-a~)
    Item ::
      `new`
      `old`

    Function :
      `function`

  rules Size

  rule Item :: `old`
    return 4

  redefinition Twice(m)
    return 2 * m
";

    fn part(id: &str, text: &str) -> Transcribed {
        let clauses = crate::file::parse(text).expect("the notation reads");
        assert_eq!(crate::file::show(&clauses), text);
        let words = crate::layout::Words::default();
        Transcribed { id: id.into(), top: id.into(), clauses, layout: String::new(), words }
    }

    fn generated() -> Files {
        let book = crate::phrase::Phrasebook::parse("[atom]\n@var($x)\n  _$x_\n").expect("it reads");
        let target = Target { namespace: "Test.Gen", title: "A test", types: &[] };
        generate(&target, &book, &[&part("sec-a", MAIN)], &[&part("sec-b", ANNEX)]).expect("it generates")
    }

    /// spec 010 FR2: an annex adds alternatives and takes the place of productions, rules and
    /// algorithms, and an alternative with a function declaration is processed as the one with a
    /// statement.
    #[test]
    fn an_annex_changes_what_it_defines() {
        let files = generated();
        let has = |file: &str, text: &str| assert!(files[file].contains(text), "{text} in {}", files[file]);
        has("AnnexB/Program.lean", ".node n%\"If.4\" n%\"If.2\"");
        has("AnnexB/Program.lean", ".node n%\"If.3\" n%\"If.1\"");
        has("AnnexB/Clauses.lean", "def «EarlyErrors@If.3»");
        // Another place among the alternatives, and other steps.
        has(
            "AnnexB/Clauses.lean",
            "def «Size@Item.2» : Body :=\n  .steps [.return_ 0x01 (.lit (.math 4 1))]",
        );
        // The parameter has the type it has in the main text.
        has("AnnexB/Clauses.lean", "def «Twice» : Alg :=");
        has("AnnexB/Clauses.lean", "n%\"m\"");
        assert!(!files["AnnexB/Program.lean"].contains("Size@Item.1"));
    }

    /// spec 010 FR2: the program with an annex says nothing again that the annex leaves as it is.
    #[test]
    fn an_annex_repeats_nothing() {
        let files = generated();
        for (file, name) in [
            ("AnnexB/Grammar.lean", "«Statement»"),
            ("AnnexB/Clauses.lean", "«Size@If.1»"),
            ("AnnexB/Program.lean", "schemas"),
        ] {
            assert!(!files[file].contains(&format!("def {name} ")), "{}", files[file]);
        }
        assert!(files["Program.lean"].contains("Size@Item.1"));
        assert!(files["Clauses/A.lean"].contains("def «Size@Item.1»"));
    }
}
