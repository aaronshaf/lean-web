//! The nodes of a nonterminal with arguments. `|A[+B]|` stands for a nonterminal of its own (§5.1.5.4), and a Parse Node of ours does not
//! say with which arguments it was made. The production that it is part of does: `C : A[+B]` gives them. So steps that ask a tree for
//! its `|A[+B]|` get an operation that looks for the `|A|` among the children of the `|C|`.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context, Result, bail, ensure};
use notation::grammar::{Argument, Lookahead, Production, Symbol};

use crate::edition::Transcribed;
use crate::file::{self, Item};
use crate::term::{Line, Term};

/// For each nonterminal the productions that have it on their right-hand side, each with the arguments that they give it.
pub type Uses = BTreeMap<String, Vec<(String, Vec<Argument>)>>;

/// Put a call of such an operation in the place of `#itemsIn(symbol |A[+B]|, node)`, and the operation in the clause that asks first.
pub fn put_in(parts: &mut [Transcribed]) -> Result<()> {
    let uses = uses(parts);
    let mut known = BTreeSet::new();
    for clause in parts.iter_mut().flat_map(|part| &mut part.clauses) {
        let mut asked = Vec::new();
        for item in &mut clause.items {
            match item {
                Item::Algorithm(_, steps) | Item::Rule(_, steps) | Item::Property(_, _, steps) => {
                    in_steps(steps, &mut asked)?;
                }
                Item::Errors(_, errors) => {
                    for error in errors {
                        *error = called(error, &mut asked)?;
                    }
                }
                _ => {}
            }
        }
        for symbol in asked {
            if known.insert(symbol.clone()) {
                let item = operation(&symbol, &uses).with_context(|| format!("in clause {}", clause.id))?;
                clause.items.push(item);
            }
        }
    }
    Ok(())
}

pub fn uses(parts: &[Transcribed]) -> Uses {
    fn of(symbol: &Symbol, production: &Production, out: &mut Uses) {
        match symbol {
            Symbol::Nonterminal(name, arguments) => {
                out.entry(name.clone()).or_default().push((production.name.clone(), arguments.clone()));
            }
            Symbol::Optional(inner) | Symbol::ButNot(inner, ..) => of(inner, production, out),
            // What comes next is no part of the production.
            Symbol::Lookahead(_, Lookahead::Sequence(_) | Lookahead::Set(_) | Lookahead::Nonterminal(_)) => {}
            _ => {}
        }
    }
    let mut out = Uses::new();
    for item in parts.iter().flat_map(|part| &part.clauses).flat_map(|clause| &clause.items) {
        let (Item::Grammar(productions) | Item::Extension(_, productions)) = item else { continue };
        for production in productions {
            for alternative in production.each() {
                alternative.symbols.iter().for_each(|symbol| of(symbol, production, &mut out));
            }
        }
    }
    out
}

fn in_steps(steps: &mut [Line], asked: &mut Vec<String>) -> Result<()> {
    steps.iter_mut().try_for_each(|line| {
        line.step = called(&line.step, asked)?;
        in_steps(&mut line.body, asked)
    })
}

/// The term with calls of the operations that `asked` gets the symbols of.
fn called(term: &Term, asked: &mut Vec<String>) -> Result<Term> {
    if let Term::Node("prim", parts) = term
        && let [Term::Node("symbol", symbol), rest @ ..] = parts[1].parts()
        && symbol[0].text().contains('[')
    {
        let (name, symbol) = (parts[0].text(), symbol[0].text());
        ensure!(name == "itemsIn" && rest.len() == 1, "#{name} does not know the arguments of |{symbol}|");
        asked.push(symbol.to_string());
        return Ok(Term::node(
            "call",
            vec![Term::word(name_of(symbol)), Term::List(vec![called(&rest[0], asked)?])],
        ));
    }
    let mut each = |parts: &[Term]| parts.iter().map(|part| called(part, asked)).collect::<Result<Vec<_>>>();
    Ok(match term {
        Term::Node(head, parts) => Term::Node(head, each(parts)?),
        Term::List(parts) => Term::List(each(parts)?),
        Term::Word(_) | Term::Meta(_) => term.clone(),
    })
}

fn name_of(symbol: &str) -> String {
    format!("NodesOf {symbol}")
}

/// The operation that finds the nodes of `|A[+B]|` in a tree, in the order of the text.
fn operation(symbol: &str, uses: &Uses) -> Result<Item> {
    let (name, arguments) = symbol.split_once('[').context("no arguments")?;
    let mut arguments: Vec<&str> = arguments.trim_end_matches(']').split(',').map(str::trim).collect();
    arguments.sort_unstable();
    let given = uses.get(name).with_context(|| format!("no production has |{name}|"))?;
    let mut parents: Vec<&str> = Vec::new();
    for (parent, theirs) in given {
        let mut shown: Vec<String> = theirs.iter().map(|a| format!("{}{}", a.mode, a.param)).collect();
        shown.sort_unstable();
        // `A[?B]` hands on what the production was made with itself.
        let hands_on = theirs.iter().any(|argument| argument.mode == '?');
        ensure!(
            !hands_on,
            "whether a |{name}| in |{parent}| is |{symbol}| is not known from the grammar alone"
        );
        if shown == arguments && !parents.contains(&parent.as_str()) {
            parents.push(parent);
        }
    }
    let [parent] = parents.as_slice() else {
        bail!("|{symbol}| stands in {} productions, and one is known how to look for", parents.len())
    };
    let others = given.iter().any(|(other, theirs)| {
        other == parent && {
            let shown = theirs.iter().map(|a| format!("{}{}", a.mode, a.param));
            shown.collect::<Vec<_>>().iter().any(|one| !arguments.contains(&one.as_str()))
        }
    });
    ensure!(!others, "|{parent}| has |{name}| with other arguments, too");
    ensure!(
        !is_in_itself(name, uses),
        "a |{name}| can be in another one, and only the outermost ones are asked for"
    );
    let text = format!(
        "\
clause sec-a

  operation {}(node: Parse Node): List of Parse Node
    assert not #isInstanceOf(node, symbol |{name}|)
    let found = « »
    for each parent in #nodesIn(symbol |{parent}|, node)
      for each child in #children(parent)
        if #isInstanceOf(child, symbol |{name}|) then #append(child, found)
    return found
",
        name_of(symbol)
    );
    let clause = file::parse(&text)?.remove(0);
    clause.items.into_iter().next().context("an operation")
}

/// Whether a node of the nonterminal can have another one somewhere under it.
fn is_in_itself(name: &str, uses: &Uses) -> bool {
    let mut open = vec![name];
    let mut seen: Vec<&str> = Vec::new();
    while let Some(next) = open.pop() {
        for (parent, _) in uses.get(next).into_iter().flatten() {
            if parent == name {
                return true;
            }
            if !seen.contains(&parent.as_str()) {
                seen.push(parent);
                open.push(parent);
            }
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::print;

    const TEXT: &str = "\
clause sec-letters

  grammar
    Text :::
      Offset
      Offset Name

    Offset :::
      Digits[+Long]

    Name :::
      `a` Digits[~Long]

    Digits[Long] :::
      `1`
      [+Long] `2`

  operation Read(node: Parse Node): List of Parse Node
    let first = #children(node)[0]
    if #isInstanceOf(first, symbol |Offset|) then
      return #itemsIn(symbol |Digits[+Long]|, node)
    return #itemsIn(symbol |Digits[+Long]|, first)
";

    fn of(text: &str) -> Result<Vec<Item>> {
        let clauses = file::parse(text)?;
        let (id, layout, words) = ("sec-letters".to_string(), String::new(), Default::default());
        let mut parts = vec![Transcribed { top: id.clone(), id, clauses, layout, words }];
        put_in(&mut parts)?;
        Ok(parts.remove(0).clauses.remove(0).items)
    }

    /// spec 010 FR1 (§5.1.5.4): the nodes of `|A[+B]|` are those that a production made with these arguments, and not every `|A|`: one operation
    /// finds them for all steps that ask.
    #[test]
    fn a_nonterminal_with_arguments_is_another_one() {
        let items = of(TEXT).expect("it is known");
        let shown = |steps: &[Line]| {
            let mut out = String::new();
            print::lines(steps, 0, &mut out);
            out
        };
        let [Item::Grammar(_), Item::Algorithm(_, steps), Item::Algorithm(header, found)] = items.as_slice()
        else {
            panic!("{items:?}")
        };
        let called = "NodesOf Digits[+Long](node)";
        assert!(shown(steps).contains(&format!("return {called}")), "{}", shown(steps));
        assert_eq!(header.name, "NodesOf Digits[+Long]");
        let expected = "\
assert not #isInstanceOf(node, symbol |Digits|)
let found = « »
for each parent in #nodesIn(symbol |Offset|, node)
  for each child in #children(parent)
    if #isInstanceOf(child, symbol |Digits|) then #append(child, found)
return found
";
        assert_eq!(shown(found), expected);
    }

    /// spec 010 FR1: where the grammar alone does not say with which arguments a node was made, nobody guesses.
    #[test]
    fn a_node_whose_arguments_are_not_known_is_refused() {
        for (old, new, expected) in [
            (
                "Digits[~Long]",
                "Digits[?Long]",
                "whether a |Digits| in |Name| is |Digits[+Long]| is not known",
            ),
            ("Digits[~Long]", "Digits[+Long]", "|Digits[+Long]| stands in 2 productions"),
            ("Digits[+Long]\n\n", "Digits[~Long]\n\n", "|Digits[+Long]| stands in 0 productions"),
            (
                "Digits[+Long]\n\n",
                "Digits[+Long] Digits[~Long]\n\n",
                "|Offset| has |Digits| with other arguments, too",
            ),
            ("[+Long] `2`", "[+Long] `2` Text", "a |Digits| can be in another one"),
            (
                "#itemsIn(symbol |Digits[+Long]|, node)",
                "#nodesIn(symbol |Digits[+Long]|, node)",
                "#nodesIn does not know the arguments",
            ),
        ] {
            assert_eq!(TEXT.matches(old).count(), 1, "{old}");
            let error = format!("{:#}", of(&TEXT.replace(old, new)).unwrap_err());
            assert!(error.contains(expected), "{error}");
        }
    }
}
