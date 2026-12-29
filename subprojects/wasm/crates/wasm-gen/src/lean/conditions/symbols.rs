//! What the symbols of grammars ask for, worked out from the source; `gram` writes the same for Lean.
//!
//! The two share how a symbol is printed, `gram::expansion` and `gram::implicit`.

use spectec::subst::Subst;

use super::*;
use crate::lean::gram::Letter;
use crate::lean::terms::{count_of, quoted};

/// The string of a symbol on the left side of an equation. The right side has the same symbol with the same string.
#[derive(Clone)]
pub struct Known {
    symbol: String,
    value: Option<String>,
    /// The iterations around it, from the outside in; the term is the sequence of them all.
    around: Vec<String>,
    term: Term,
}

/// The symbol without the value that it is given.
fn bare(g: &Sym) -> &Sym {
    if let AttrG(_, g1) = &g.it { g1 } else { g }
}

fn kind(ite: &IterExp) -> String {
    spectec::print::iter(&ite.iter)
}

/// The iteration with what its variables range over.
fn whole(ite: &IterExp) -> String {
    ite.vars.iter().fold(kind(ite), |all, (x, e)| all + " " + &x.it + " in " + &text(e))
}

impl Conditions<'_> {
    /// What has this name for all elements, for the one that this is about.
    fn one(&self, all: &Term) -> Term {
        (0..self.depth).fold(all.clone(), |of, _| element_of(&of))
    }

    fn string(&mut self, grammar: &str) -> Term {
        self.uses += 1;
        let string = string_of(grammar, self.uses);
        self.new.push(string.clone());
        string
    }

    fn know(&mut self, g: &Sym, suffix: &str, value: Option<&Exp>, term: &Term) {
        let symbol = spectec::print::sym(g) + suffix;
        self.known_strings.push(Known { symbol, value: value.map(text), around: vec![], term: term.clone() });
    }

    /// The string that the left side has for the symbol, with the same value if it has several.
    fn again(&self, g: &Sym, suffix: &str, value: Option<&Exp>) -> Option<Term> {
        let symbol = spectec::print::sym(g) + suffix;
        let all: Vec<&Known> = self
            .known_strings
            .iter()
            .filter(|k| self.is_right && k.around.is_empty() && k.symbol == symbol)
            .collect();
        // With a value it is the one that has it, and without one there has to be only one.
        let value = value.map(text);
        let mut same = all.iter().filter(|k| value.is_none() || k.value == value);
        let found = same.next().filter(|_| same.next().is_none());
        (!all.is_empty()).then(|| found.map_or_else(|| unknown(&symbol), |k| k.term.clone()))
    }

    /// The grammar of a symbol whose phrases can be written several as one.
    fn phrases<'g>(&self, g: &'g Sym) -> Option<(&'g Id, &'g [Arg])> {
        let VarG(x, args) = &bare(g).it else { return None };
        self.lang.phrases.contains(&x.it).then_some((x, args.as_slice()))
    }

    /// The conditions of a symbol, with the value that it has to have. Gives the string that it derives.
    pub fn symbol(&mut self, g: &Sym, value: Option<Value>) -> Term {
        self.symbols += 1;
        let number = self.symbols;
        let says = |what: &str| format!("{what} {number} of {}", spectec::print::sym(g));
        let is_text = self.format != Letter::Byte;
        match &g.it {
            EpsG => sequence(vec![]),
            TextG(s) if self.format == Letter::Token => sequence(vec![quoted(s)]),
            TextG(s) if s.is_empty() => sequence(vec![]),
            TextG(s) => apply("toList", &[&quoted(s)]),
            NumG(n) => {
                let n = word(&n.to_string());
                if let Some(v) = value {
                    self.add(Kind::Sign("="), operation(v.term, "=", n.clone()), says("letter"));
                }
                let letter =
                    if is_text { character(&n).unwrap_or_else(|| unknown("a character")) } else { n };
                sequence(vec![letter])
            }
            SeqG(gs) => {
                let strings: Vec<Term> = gs.iter().map(|g| self.symbol(g, None)).collect();
                let strings = strings.into_iter().filter(|s| *s != sequence(vec![]));
                strings.reduce(joined).unwrap_or_else(|| sequence(vec![]))
            }
            // The alternatives are a proposition of their own.
            AltG(gs) => {
                let name = format!("{}.or{}", self.of, self.alternatives.len() + 1);
                self.alternatives.push((name.clone(), gs.clone()));
                let string = self.string(&name);
                let string = self.one(&string);
                self.add(Kind::Holds, call(word(&name), vec![string.clone()]), says("one of"));
                string
            }
            RangeG(a, b) => {
                // A value that is read from a letter says which one it is.
                let letter = self.letter(value.as_ref().and_then(|v| v.exp)).unwrap_or_else(|| {
                    self.letters += 1;
                    let letter = letter_of(self.letters);
                    self.new.push(letter.clone());
                    if let Some(v) = value {
                        let term = operation(apply("toNat", &[&letter]), "=", v.term);
                        self.add(Kind::Sign("="), term, says("letter"));
                    }
                    letter
                });
                let read = if is_text { apply("toNat", &[&letter]) } else { letter.clone() };
                let last = if is_text { u32::from(char::MAX) } else { 0xFF };
                if let NumG(n) = a.it
                    && n > 0
                {
                    let term = operation(word(&n.to_string()), "≤", read.clone());
                    self.add(Kind::Sign("≤"), term, says("from"));
                }
                if let NumG(n) = b.it
                    && n < last
                {
                    let term = operation(read, "≤", word(&n.to_string()));
                    self.add(Kind::Sign("≤"), term, says("to"));
                }
                sequence(vec![letter])
            }
            VarG(x, args) => {
                let written = value.as_ref().and_then(|v| v.exp);
                if let Some(string) = self.again(g, "", written) {
                    return string;
                }
                if args.iter().any(|a| matches!(&a.it, GramA(g) if self.phrases(g).is_some())) {
                    let string = self.written_out(x, args, written);
                    self.know(g, "", written, &string);
                    return string;
                }
                self.arguments_defined(args);
                let grammar = self.grammar(&x.it);
                let string = self.string(&grammar);
                self.know(g, "", written, &self.one(&string));
                let unnamed = (value.is_none() && !self.is_unit(g)).then(|| value_of(self.uses));
                self.new.extend(unnamed.clone());
                self.sizes.push((spectec::print::sym(g), string.clone()));
                let string = self.one(&string);
                let mut rest = vec![string.clone()];
                rest.extend(unnamed.as_ref().map(|v| self.one(v)));
                rest.extend(value.map(|v| v.term));
                // What a grammar of characters derives is one token of a sequence of tokens.
                let is_token = self.format == Letter::Token && self.lang.letter(&x.it) == Letter::Char;
                let given = self.given(args);
                let term = if is_token {
                    call(word("Lexeme"), [vec![call(word(&grammar), given)], rest].concat())
                } else {
                    call(word(&grammar), [given, rest].concat())
                };
                self.add(Kind::Holds, term, says("holds"));
                string
            }
            AttrG(e, g1) => {
                let known = match &g1.it {
                    IterG(g2, ite) if self.phrases(g2).is_some() => self.again(bare(g2), &kind(ite), Some(e)),
                    _ => self.again(g1, "", Some(e)),
                };
                if let Some(string) = known {
                    return string;
                }
                self.value(e);
                let term = self.term(e);
                let string = self.symbol(g1, Some(Value { exp: Some(e), term }));
                // An iteration with a value is known as a whole.
                if matches!(&g1.it, IterG(g2, _) if self.phrases(g2).is_none()) {
                    self.know(g1, "", Some(e), &string);
                }
                string
            }
            IterG(g1, ite) if self.phrases(g1).is_some() => self.several(g1, ite, value, says("several")),
            IterG(..) if self.is_right && value.is_some() => unknown("a value for each on the right side"),
            IterG(g1, ite) if self.is_right => self.repeated(g1, ite),
            IterG(g1, ite) => self.each_symbol(g1, ite, value, &says),
        }
    }

    fn each_symbol(
        &mut self,
        g: &Sym,
        ite: &IterExp,
        value: Option<Value>,
        says: &dyn Fn(&str) -> String,
    ) -> Term {
        let is_opt = matches!(ite.iter, Iter::Opt);
        let flat = if is_opt { "getD" } else { "flatten" };
        for (_, source) in &ite.vars {
            self.value(source);
        }
        let mut inner = self.inner(ite);
        inner.known_strings = vec![];
        let one = value.as_ref().map(|v| Value { exp: None, term: element_of(&v.term) });
        let string = inner.symbol(g, one);
        // The sequences that the elements are of. What is new for each element is a sequence too.
        let mut all: Vec<Term> = ite.vars.iter().map(|(_, source)| self.term(source)).collect();
        all.extend(value.map(|v| v.term));
        all.extend(inner.new.iter().map(|new| self.one(new)));
        (self.symbols, self.uses, self.letters) = (inner.symbols, inner.uses, inner.letters);
        (self.sizes, self.alternatives, self.counts) = (inner.sizes, inner.alternatives, inner.counts);
        for k in inner.known_strings {
            let around = [vec![whole(ite)], k.around].concat();
            let term = all.iter().find(|xs| element_of(xs) == k.term).cloned();
            self.known_strings.push(Known { around, term: term.unwrap_or_else(|| unknown(&k.symbol)), ..k });
        }
        let Some(first) = all.first().cloned() else {
            // A text that is there again and again: it only matters how often.
            self.counts += 1;
            let count = count_of(self.counts);
            match &ite.iter {
                Iter::Opt => self.relate(count.clone(), "≤", word("1")),
                Iter::List1 => self.relate(count.clone(), "≠", word("0")),
                Iter::List => {}
                Iter::ListN(..) => self.add(Kind::Holds, unknown("so many texts"), says("count")),
            }
            return apply("flatten", &[&apply("replicate", &[&count, &string])]);
        };
        match &ite.iter {
            Iter::ListN(n, _) => {
                self.nat(n);
                let length = apply(".length", &[&first]);
                self.relate(length, "=", self.term(n));
            }
            Iter::List1 => self.relate(first.clone(), "≠", sequence(vec![])),
            _ => {}
        }
        all.iter().skip(1).for_each(|other| self.as_long(&first, other, ite));
        self.new.extend(inner.new);
        for (i, c) in inner.all.into_iter().enumerate() {
            let over = zipped(used(&all, &c.premise));
            self.put_each(over, vec![c.premise], says(&format!("each {i}")));
        }
        apply(flat, &[&strings(&all, string)])
    }

    /// An iteration on the right side of an equation: nothing in it is new, and it goes over what the left side has.
    fn repeated(&mut self, g: &Sym, ite: &IterExp) -> Term {
        let mut inner = self.inner(ite);
        let here = |k: &&Known| k.around.first() == Some(&whole(ite));
        let all: Vec<Term> = self.known_strings.iter().filter(here).map(|k| k.term.clone()).collect();
        let of = |k: &Known| Known { around: k.around[1..].to_vec(), term: element_of(&k.term), ..k.clone() };
        inner.known_strings = self.known_strings.iter().filter(here).map(of).collect();
        // Those outside of the iteration are there too.
        inner.known_strings.extend(self.known_strings.iter().filter(|k| k.around.is_empty()).cloned());
        let string = inner.symbol(g, None);
        if !inner.new.is_empty() || !inner.all.is_empty() || all.is_empty() {
            return unknown("something new on the right side of an equation");
        }
        (self.symbols, self.uses) = (inner.symbols, inner.uses);
        apply(if matches!(ite.iter, Iter::Opt) { "getD" } else { "flatten" }, &[&strings(&all, string)])
    }

    /// Phrases of a grammar that can be written several as one: the proposition for sequences of them holds.
    fn several(&mut self, g: &Sym, ite: &IterExp, value: Option<Value>, says: String) -> Term {
        let suffix = kind(ite);
        if !matches!(ite.iter, Iter::Opt | Iter::List) {
            return unknown("so many phrases");
        }
        let whole = match &g.it {
            AttrG(e, _) if value.is_none() => {
                let typ = ph(IterT(e.note.clone(), Iter::List), g.at);
                Some(exp(IterE(e.clone(), ite.clone()), g.at, typ))
            }
            _ => None,
        };
        let written = whole.as_ref().or(value.as_ref().and_then(|v| v.exp));
        if let Some(string) = self.again(bare(g), &suffix, written) {
            return string;
        }
        let Some((x, args)) = self.phrases(g) else { return unknown("phrases") };
        self.arguments_defined(args);
        let grammar = format!("{}.many", self.grammar(&x.it));
        if let Some(e) = &whole {
            self.value(e);
        }
        let string = self.string(&grammar);
        let string = self.one(&string);
        self.know(bare(g), &suffix, written, &string);
        let values = match (&whole, value) {
            (Some(e), _) => self.term(e),
            (_, Some(v)) => v.term,
            _ => {
                let v = value_of(self.uses);
                self.new.push(v.clone());
                self.one(&v)
            }
        };
        let values = if matches!(ite.iter, Iter::Opt) { apply("toList", &[&values]) } else { values };
        let all = [self.given(args), vec![string.clone(), values]].concat();
        self.add(Kind::Holds, call(word(&grammar), all), says);
        string
    }

    /// A grammar with a parameter, for such phrases: what its production says of them.
    fn written_out(&mut self, x: &Id, args: &[Arg], value: Option<&Exp>) -> Term {
        let Some(g) = self.lang.types.env.grams.get(&x.it).cloned() else { return unknown(&x.it) };
        let mut s = Subst::default();
        for (p, a) in g.params.iter().zip(args) {
            match (&p.it, &a.it) {
                (TypP(x), TypA(t)) => s.add_typ(x, t.clone()),
                (GramP(x, ..), GramA(g)) => s.add_gram(x, g.clone()),
                _ => return unknown(&x.it),
            }
        }
        // It has one variable, which is its value.
        let ([p], Some(value)) = (g.prods.as_slice(), value) else { return unknown(&x.it) };
        let [q] = p.quants.as_slice() else { return unknown(&x.it) };
        let ExpP(y, _) = &q.it else { return unknown(&x.it) };
        if ranged_in_whole(&p.exp).is_none_or(|z| z.it != y.it) {
            return unknown(&x.it);
        }
        s.add_var(y, value.clone());
        let string = self.symbol(&s.sym(&p.sym), None);
        s.prems(&p.prems).iter().for_each(|p| self.premise(p));
        string
    }

    fn arguments_defined(&mut self, args: &[Arg]) {
        for a in args {
            if let ExpA(e) = &a.it {
                self.value(e);
            }
        }
    }

    /// What a grammar is given: first the grammars, then the values.
    fn given(&self, args: &[Arg]) -> Vec<Term> {
        let grammars = args.iter().filter_map(|a| match &a.it {
            GramA(g) => match &g.it {
                VarG(x, args) => Some(call(word(&self.grammar(&x.it)), self.given(args))),
                _ => Some(word("«no grammar»")),
            },
            _ => None,
        });
        grammars.chain(self.arguments(args, &self.elements)).collect()
    }

    fn is_unit(&self, g: &Sym) -> bool {
        let VarG(x, _) = &g.it else { return false };
        let unit = |t: &Typ| matches!(&t.it, TupT(ts) if ts.is_empty());
        self.lang.types.env.grams.get(&x.it).is_some_and(|g| unit(&g.typ))
    }
}

/// The variable whose elements the expression has, one after the other.
fn ranged_in_whole(e: &Exp) -> Option<Id> {
    let IterE(e1, ite) = &e.it else { return None };
    match ranged_in(e1, ite)?.it {
        VarE(ref x) => Some(x.clone()),
        _ => None,
    }
}

/// The sequence with this string for each element of what the string is made of.
fn strings(all: &[Term], string: Term) -> Term {
    let premise = Premise { kind: Kind::Holds, term: string, each: vec![] };
    mapped(zipped(used(all, &premise)), premise.term)
}
