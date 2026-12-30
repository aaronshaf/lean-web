//! The parser of §3.1 for a grammar: “Parsing uses a LALR(1) parser (one token of lookahead) [DeRemer1969]”.
//!
//! What §1.2 abbreviates is written out first. `x *` is a list of its own, `L : | L x`, and so are `x +`, `x ?` and a group; the same
//! abbreviation is the same list wherever it stands. The states are those of the LR(0) automaton, and what can follow in each is
//! merged over all ways that lead to it: that is what LALR(1) is, and the text's tokens depend on it, for a token is the longest one
//! “that is also a valid lookahead token for the current parser state”.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use anyhow::{Result, ensure};

use crate::grammar::{Grammar, Item};

/// A token or a list of alternatives, by its number.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Symbol {
    Token(usize),
    List(usize),
}

/// A list of alternatives: a rule, or what an abbreviation stands for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Of {
    /// The rule with this number.
    Rule(usize),
    Item(Item),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Production {
    pub list: usize,
    pub symbols: Vec<Symbol>,
}

/// The grammar without abbreviations. Token 0 is the end of the text, list 0 the first rule.
#[derive(Clone, Debug)]
pub struct Plain {
    /// The tokens, each as the item that names it.
    pub tokens: Vec<Item>,
    pub lists: Vec<Of>,
    pub productions: Vec<Production>,
}

impl Plain {
    pub fn new(grammar: &Grammar) -> Plain {
        let mut out = Plain {
            tokens: vec![],
            lists: (0..grammar.rules.len()).map(Of::Rule).collect(),
            productions: vec![],
        };
        let rules: BTreeMap<&str, usize> =
            grammar.rules.iter().enumerate().map(|(i, rule)| (rule.name.as_str(), i)).collect();
        for (list, rule) in grammar.rules.iter().enumerate() {
            for alternative in &rule.alternatives {
                let symbols = out.symbols(alternative, &rules);
                out.productions.push(Production { list, symbols });
            }
        }
        // An abbreviation can have others in it, so the list grows while it is gone through.
        let mut at = grammar.rules.len();
        while let Some(Of::Item(item)) = out.lists.get(at).cloned() {
            let own = Symbol::List(at);
            let all: Vec<Vec<Symbol>> = match &item {
                Item::Group(alternatives) => {
                    alternatives.iter().map(|one| out.symbols(one, &rules)).collect()
                }
                Item::Optional(inner) => vec![vec![], out.symbols(std::slice::from_ref(inner), &rules)],
                Item::Many(inner) => {
                    let inner = out.symbols(std::slice::from_ref(inner), &rules);
                    vec![vec![], [vec![own], inner].concat()]
                }
                Item::Some(inner) => {
                    let inner = out.symbols(std::slice::from_ref(inner), &rules);
                    vec![inner.clone(), [vec![own], inner].concat()]
                }
                _ => vec![],
            };
            out.productions.extend(all.into_iter().map(|symbols| Production { list: at, symbols }));
            at += 1;
        }
        out
    }

    fn symbols(&mut self, items: &[Item], rules: &BTreeMap<&str, usize>) -> Vec<Symbol> {
        let mut out = Vec::new();
        for item in items {
            out.push(match item {
                Item::Rule(name) => Symbol::List(rules[name.as_str()]),
                // §3.1: “A parser using the standard approach can either ignore the synthetic token, or equivalently, always
                // successfully match it to an empty string.”
                Item::Named(name) if name == "_disambiguate_template" => continue,
                Item::Word(_) | Item::Named(_) | Item::Pattern(_) => {
                    let known = self.tokens.iter().position(|token| token == item);
                    let place = known.unwrap_or_else(|| {
                        self.tokens.push(item.clone());
                        self.tokens.len() - 1
                    });
                    Symbol::Token(place + 1)
                }
                item => {
                    let is_same = |of: &Of| matches!(of, Of::Item(other) if other == item);
                    let known = self.lists.iter().position(is_same);
                    Symbol::List(known.unwrap_or_else(|| {
                        self.lists.push(Of::Item(item.clone()));
                        self.lists.len() - 1
                    }))
                }
            });
        }
        out
    }
}

/// What a state does with a token.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Action {
    /// Take the token and go to this state.
    Shift(usize),
    /// What has been read last is what this production says.
    Reduce(usize),
    /// The text is a whole module.
    Accept,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct State {
    /// By the number of the token.
    pub actions: BTreeMap<usize, Action>,
    /// Where to go from here after a list of alternatives.
    pub after: BTreeMap<usize, usize>,
}

/// A production with a place in it: what is before the place has been read.
type Dotted = (usize, usize);

type Tokens = BTreeSet<usize>;

/// The production that has the first rule and the end of the text.
struct Automaton<'a> {
    plain: &'a Plain,
    /// The productions of each list.
    of: Vec<Vec<usize>>,
    /// The tokens that what a list stands for can begin with, and whether it can be nothing.
    first: Vec<(Tokens, bool)>,
}

/// The states of the parser, the first one first.
pub fn states(plain: &Plain) -> Result<Vec<State>> {
    let mut of = vec![Vec::new(); plain.lists.len()];
    plain.productions.iter().enumerate().for_each(|(i, production)| of[production.list].push(i));
    ensure!(of.iter().all(|all| !all.is_empty()), "a list without an alternative");
    let mut automaton = Automaton { plain, of, first: vec![(Tokens::new(), false); plain.lists.len()] };
    automaton.find_first();
    automaton.states()
}

impl Automaton<'_> {
    /// One more production than there are: the module, and then the end.
    fn symbols(&self, production: usize) -> &[Symbol] {
        const START: &[Symbol] = &[Symbol::List(0)];
        self.plain.productions.get(production).map_or(START, |production| &production.symbols)
    }

    fn start(&self) -> usize {
        self.plain.productions.len()
    }

    fn find_first(&mut self) {
        loop {
            let mut has_grown = false;
            for production in &self.plain.productions {
                let (tokens, can_be_nothing) = self.first_of(&production.symbols);
                let own = &mut self.first[production.list];
                let before = (own.0.len(), own.1);
                own.0.extend(tokens);
                own.1 |= can_be_nothing;
                has_grown |= before != (own.0.len(), own.1);
            }
            if !has_grown {
                return;
            }
        }
    }

    fn first_of(&self, symbols: &[Symbol]) -> (Tokens, bool) {
        let mut out = Tokens::new();
        for symbol in symbols {
            match symbol {
                Symbol::Token(token) => {
                    out.insert(*token);
                    return (out, false);
                }
                Symbol::List(list) => {
                    let (tokens, can_be_nothing) = &self.first[*list];
                    out.extend(tokens);
                    if !can_be_nothing {
                        return (out, false);
                    }
                }
            }
        }
        (out, true)
    }

    /// Everything that can come next where these can, each with what can follow it. `None` in `follow` stands for what follows the
    /// item that all of this is from.
    fn closure(&self, kernel: &BTreeMap<Dotted, Tokens>) -> BTreeMap<Dotted, Tokens> {
        let mut out = kernel.clone();
        let mut open: Vec<Dotted> = kernel.keys().copied().collect();
        while let Some((production, place)) = open.pop() {
            let symbols = self.symbols(production);
            let Some(Symbol::List(list)) = symbols.get(place) else { continue };
            let (mut follow, can_be_nothing) = self.first_of(&symbols[place + 1..]);
            if can_be_nothing {
                follow.extend(&out[&(production, place)]);
            }
            for next in &self.of[*list] {
                let is_new = !out.contains_key(&(*next, 0));
                let own = out.entry((*next, 0)).or_default();
                let before = own.len();
                own.extend(&follow);
                if is_new || own.len() > before {
                    open.push((*next, 0));
                }
            }
        }
        out
    }

    /// The items after each symbol that can come next.
    fn after(&self, items: &BTreeMap<Dotted, Tokens>) -> BTreeMap<Symbol, BTreeMap<Dotted, Tokens>> {
        let mut out: BTreeMap<Symbol, BTreeMap<Dotted, Tokens>> = BTreeMap::new();
        for ((production, place), follow) in items {
            if let Some(symbol) = self.symbols(*production).get(*place) {
                out.entry(*symbol).or_default().insert((*production, place + 1), follow.clone());
            }
        }
        out
    }

    fn states(&self) -> Result<Vec<State>> {
        // The states by what has been read in them, whatever follows. What follows is added as it is found, and a state that gets
        // more is gone through again.
        let mut numbers: HashMap<Vec<Dotted>, usize> = HashMap::new();
        let mut kernels = vec![BTreeMap::from([((self.start(), 0), Tokens::from([0]))])];
        numbers.insert(kernels[0].keys().copied().collect(), 0);
        let mut open = BTreeSet::from([0]);
        while let Some(at) = open.pop_first() {
            for (_, kernel) in self.after(&self.closure(&kernels[at])) {
                let key: Vec<Dotted> = kernel.keys().copied().collect();
                match numbers.get(&key) {
                    None => {
                        numbers.insert(key, kernels.len());
                        open.insert(kernels.len());
                        kernels.push(kernel);
                    }
                    Some(place) => {
                        for (item, follow) in kernel {
                            let own = kernels[*place].entry(item).or_default();
                            let before = own.len();
                            own.extend(follow);
                            if own.len() > before {
                                open.insert(*place);
                            }
                        }
                    }
                }
            }
        }
        let mut out = Vec::new();
        for (at, kernel) in kernels.iter().enumerate() {
            let items = self.closure(kernel);
            let mut state = State::default();
            for (symbol, kernel) in self.after(&items) {
                let key: Vec<Dotted> = kernel.keys().copied().collect();
                match symbol {
                    Symbol::Token(token) => state.set(token, Action::Shift(numbers[&key]), at)?,
                    Symbol::List(list) => {
                        state.after.insert(list, numbers[&key]);
                    }
                }
            }
            for ((production, place), follow) in &items {
                if *place == self.symbols(*production).len() {
                    let action = if *production == self.start() {
                        Action::Accept
                    } else {
                        Action::Reduce(*production)
                    };
                    for token in follow {
                        state.set(*token, action, at)?;
                    }
                }
            }
            out.push(state);
        }
        Ok(out)
    }
}

impl State {
    /// A grammar for which a state could do two things with a token is not LALR(1).
    fn set(&mut self, token: usize, action: Action, at: usize) -> Result<()> {
        let before = self.actions.insert(token, action);
        ensure!(
            before.is_none_or(|before| before == action),
            "state {at} could do two things with token {token}: {before:?} and {action:?}"
        );
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::grammar::Rule;

    fn plain(rules: &[&str]) -> Plain {
        Plain::new(&Grammar::new(rules.iter().map(|rule| Rule::parse(rule).unwrap()).collect()).unwrap())
    }

    /// Whether a parser with these states takes a text, whose tokens are its words.
    fn takes(plain: &Plain, states: &[State], text: &str) -> bool {
        let number = |word: &str| {
            1 + plain.tokens.iter().position(|token| token.to_string() == format!("'{word}'")).unwrap()
        };
        let mut tokens: Vec<usize> = text.split_whitespace().map(number).collect();
        tokens.push(0);
        let (mut stack, mut at) = (vec![0], 0);
        loop {
            match states[stack[stack.len() - 1]].actions.get(&tokens[at]) {
                Some(Action::Shift(to)) => {
                    stack.push(*to);
                    at += 1;
                }
                Some(Action::Reduce(production)) => {
                    let production = &plain.productions[*production];
                    stack.truncate(stack.len() - production.symbols.len());
                    stack.push(states[stack[stack.len() - 1]].after[&production.list]);
                }
                Some(Action::Accept) => return true,
                None => return false,
            }
        }
    }

    /// spec 067 FR1: the states take what the grammar has and nothing else, for a grammar whose tokens can follow only in some states (it
    /// is LALR(1), and not SLR(1)).
    #[test]
    fn states_take_what_the_grammar_has() {
        let plain = plain(&["s : l '=' r | r", "l : '*' r | 'x'", "r : l"]);
        let states = states(&plain).unwrap();
        for (text, is_one) in [
            ("x", true),
            ("x = * x", true),
            ("* * x = x", true),
            ("x = x = x", false),
            ("= x", false),
            ("*", false),
            ("", false),
        ] {
            assert_eq!(takes(&plain, &states, text), is_one, "{text}");
        }
    }

    /// spec 067 FR1: what the notation abbreviates is there none, one or several times.
    #[test]
    fn abbreviations_are_lists() {
        let plain = plain(&["s : 'a' ( ',' 'a' | '-' ) * ',' ? 'b' + _disambiguate_template"]);
        assert_eq!((plain.lists.len(), plain.productions.len()), (5, 9));
        let states = states(&plain).unwrap();
        for (text, is_one) in [
            ("a b", true),
            ("a , a - , a , b b b", true),
            ("a ,", false),
            ("a , , b", false),
            ("a - a b", false),
        ] {
            assert_eq!(takes(&plain, &states, text), is_one, "{text}");
        }
    }

    /// spec 067 FR1: a grammar that is not LALR(1) has no states: one with two trees for a text, and one that is LR(1).
    #[test]
    fn a_conflict_is_refused() {
        let ambiguous = plain(&["s : s '+' s | 'x'"]);
        assert!(states(&ambiguous).is_err());
        let merged = plain(&["s : 'a' e 'a' | 'b' e 'b' | 'a' f 'b' | 'b' f 'a'", "e : 'x'", "f : 'x'"]);
        assert!(states(&merged).is_err());
    }
}
