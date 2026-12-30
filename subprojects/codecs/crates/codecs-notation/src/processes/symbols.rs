//! How each syntax element is read as a symbol: a section says for one after the other which array of probabilities it has.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result, ensure};

use crate::processes::meaning::set;
use crate::processes::steps::Steps;
use crate::processes::tree::Node;
use crate::processes::{Reader, State};
use crate::readings::Reading;
use crate::scopes::{self, Routine};
use crate::tree::{Expr, Function, Stmt};
use crate::words;

/// Where a text says which probabilities a symbol has.
pub const SECTION: &str = "8.3.2";

/// How the words call the array of probabilities that they choose.
const CDF: &str = "cdf";

/// How the probabilities of a symbol are chosen.
struct Symbol {
    /// What is computed for it.
    context: Vec<Stmt>,
    /// Where `cdf` is given the array.
    cdf: Vec<Stmt>,
}

/// The same with something else that is done with the array, in each case.
fn given_to(own: &Stmt, what: &dyn Fn(Expr) -> Stmt) -> Stmt {
    let inside = |one: &Stmt| Box::new(given_to(one, what));
    match own {
        Stmt::Set(Expr::Name(name), _, value) if name == CDF => what(value.clone()),
        Stmt::If(condition, yes, no) => {
            Stmt::If(condition.clone(), inside(yes), no.as_ref().map(|no| inside(no)))
        }
        Stmt::Block(all) => Stmt::Block(all.iter().map(|one| given_to(one, what)).collect()),
        other => other.clone(),
    }
}

/// Whether some statements give `cdf` a value.
fn chooses(all: &[Stmt]) -> bool {
    let mut has = false;
    for own in all {
        own.walk(&mut |one| has |= matches!(one, Stmt::Set(Expr::Name(name), ..) if name == CDF));
    }
    has
}

impl Reader<'_> {
    /// The functions that read each element: the paragraphs from its name on, up to the next one.
    pub fn symbols(&mut self, nodes: &[Node]) -> Result<Vec<Routine>> {
        let mut groups: Vec<(String, Vec<&Node>)> = Vec::new();
        for node in nodes {
            if let [mark, name, end, ..] = node.signs()
                && mark.text == "**"
                && end.text == "**"
            {
                groups.push((name.text.clone(), vec![]));
            }
            if let Some((_, own)) = groups.last_mut() {
                own.push(node);
            }
        }
        let mut known: BTreeMap<String, Symbol> = BTreeMap::new();
        let mut all = Vec::new();
        for (name, nodes) in groups {
            let own = match self.symbol(&nodes, &known) {
                Ok(own) => own,
                Err(why) => {
                    let number = nodes.first().map_or(0, |own| own.number);
                    self.open(number, &format!("{name}: {why:#}"), &mut Steps::default());
                    continue;
                }
            };
            let read = |cdf| Stmt::Return(Some(Expr::Call("read_symbol".into(), vec![cdf])));
            let mut body = own.context.clone();
            body.extend(own.cdf.iter().map(|own| given_to(own, &read)));
            all.push(Routine {
                section: self.section.clone(),
                first: 0,
                function: Function { name: scopes::symbol(&name), parameters: vec![], body },
                outputs: vec![],
                own: BTreeSet::new(),
                kind: scopes::Kind::Symbol,
            });
            known.insert(name, own);
        }
        Ok(all)
    }

    fn symbol(&mut self, nodes: &[&Node], known: &BTreeMap<String, Symbol>) -> Result<Symbol> {
        let mut context = Steps::default();
        let mut cdf: Option<Vec<Stmt>> = None;
        let known = |name: &str| known.get(name).with_context(|| format!("nothing is known of {name}"));
        for node in nodes {
            let mut inside = Steps::default();
            let mut is_choice = false;
            if let Some(Reading::As(name, other)) = self.by_hand(node) {
                // An array that is chosen as for another element.
                let other = known(other)?;
                context.all.extend(other.context.iter().cloned());
                context.all.extend(other.cdf.iter().map(|own| given_to(own, &|cdf| set(name, cdf))));
                self.state(node.number, State::ByHand);
            } else if node.is_words() && self.by_hand(node).is_none() {
                let own = words::probabilities(node.signs(), self.phrases)
                    .with_context(|| format!("paragraph {}", node.number))?;
                self.state(node.number, State::Read);
                if let Some(other) = &own.like {
                    context.all.extend(known(other)?.context.iter().cloned());
                }
                context.all.extend(own.context.map(|(name, value)| set(&name, value)));
                if let Some(own) = own.cdf {
                    ensure!(cdf.is_none(), "it has two arrays");
                    cdf = Some(vec![set(CDF, own)]);
                }
                self.list(&node.children, &mut inside)?;
                is_choice = own.is_choice;
            } else {
                self.node(node, &mut inside)?;
                // By hand, too, an array is what `cdf` is given.
                is_choice = node.is_words() && chooses(&inside.all);
            }
            if is_choice {
                ensure!(cdf.is_none(), "it has two arrays");
                cdf = Some(inside.all);
            } else {
                context.all.append(&mut inside.all);
            }
        }
        Ok(Symbol { context: context.all, cdf: cdf.context("nothing says what its probabilities are")? })
    }
}
