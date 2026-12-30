//! Writes programs. How they can be written is data (`grammar.txt`); this file chooses among the ways, and
//! knows which names are declared and what is allowed where.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result, ensure};
use numbers::Random;

use crate::tree::{Kind, Node, Part};

const GRAMMAR: &str = include_str!("grammar.txt");

/// One line of the grammar.
struct Line {
    /// Only inside of such a thing.
    inside: Option<&'static str>,
    /// Taken when the program has become large enough.
    is_small: bool,
    weight: u64,
    pieces: Vec<Piece>,
    /// How deep the smallest thing is that can be written with it.
    height: usize,
}

/// A piece of a line's text.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Piece {
    Text(&'static str),
    One(&'static str),
    Many(&'static str),
    Enter(&'static str),
    Leave,
    /// The name this line declared as its first, second, ….
    Name(usize),
}

pub struct Grammar {
    sorts: BTreeMap<&'static str, Vec<Line>>,
}

/// Sorts that the generator writes itself.
const NAMES: [&str; 10] =
    ["let", "letobject", "letarray", "letfunction", "var", "fun", "class", "param", "count", "label"];
const OTHERS: [&str; 4] = ["name", "tag", "code", "nothing"];

/// Higher than anything that can be written.
const NEVER: usize = usize::MAX / 2;

fn pieces(text: &'static str) -> Result<Vec<Piece>> {
    let mut found = Vec::new();
    let mut rest = text;
    while let Some(at) = rest.find('$') {
        // `${` is JavaScript's own.
        let (before, mark) = rest.split_at(at);
        if mark.starts_with("${") {
            let (own, after) = rest.split_at(at + 2);
            found.push(Piece::Text(own));
            rest = after;
            continue;
        }
        found.push(Piece::Text(before));
        if let Some(after) = mark.strip_prefix("$$") {
            found.push(Piece::Text(&mark[..1]));
            rest = after;
            continue;
        }
        let mark = &mark[1..];
        if let Some(after) = mark.strip_prefix(']') {
            found.push(Piece::Leave);
            rest = after;
        } else if let Some(after) = mark.strip_prefix('[') {
            let (word, after) = after.split_once(']').context("`$[` without its `]`")?;
            found.push(Piece::Enter(word));
            rest = after;
        } else {
            let end = mark.find(|c: char| !c.is_ascii_alphanumeric()).unwrap_or(mark.len());
            let (word, after) = mark.split_at(end);
            ensure!(!word.is_empty(), "`$` without a word");
            let (piece, after) = match (word.parse::<usize>(), after.strip_prefix('*')) {
                (Ok(number), _) => (Piece::Name(number), after),
                (_, Some(after)) => (Piece::Many(word), after),
                _ => (Piece::One(word), after),
            };
            found.push(piece);
            rest = after;
        }
    }
    found.push(Piece::Text(rest));
    found.retain(|piece| *piece != Piece::Text(""));
    Ok(found)
}

impl Grammar {
    pub fn load() -> Result<Grammar> {
        Grammar::read(GRAMMAR)
    }

    pub fn read(text: &'static str) -> Result<Grammar> {
        let mut sorts: BTreeMap<&'static str, Vec<Line>> = BTreeMap::new();
        for (i, line) in text.lines().enumerate().filter(|(_, l)| !l.is_empty() && !l.starts_with('#')) {
            let read = || -> Result<(&'static str, Line)> {
                let mut words = line.splitn(3, ' ');
                let mut next = || words.next().context("a sort, a weight and a text");
                let (sort, weight, text) = (next()?, next()?.parse()?, next()?);
                let (sort, inside) =
                    sort.split_once('@').map_or((sort, None), |(s, inside)| (s, Some(inside)));
                let (sort, is_small) = sort.strip_suffix('!').map_or((sort, false), |sort| (sort, true));
                Ok((sort, Line { inside, is_small, weight, pieces: pieces(text)?, height: NEVER }))
            };
            let (sort, line) = read().with_context(|| format!("grammar.txt, line {}: {line}", i + 1))?;
            sorts.entry(sort).or_default().push(line);
        }
        let mut grammar = Grammar { sorts };
        grammar.measure();
        for (sort, lines) in &grammar.sorts {
            ensure!(grammar.height(sort) < NEVER, "no `{sort}` ever ends");
            for word in lines.iter().flat_map(|line| &line.pieces).filter_map(Piece::sort) {
                let is_known =
                    grammar.sorts.contains_key(word) || NAMES.contains(&word) || OTHERS.contains(&word);
                ensure!(is_known, "nothing says what `{word}` is");
            }
        }
        Ok(grammar)
    }

    /// The height of the smallest thing of a sort that can be written everywhere.
    fn height(&self, sort: &str) -> usize {
        match self.sorts.get(sort) {
            Some(lines) => {
                lines.iter().filter(|l| l.inside.is_none()).map(|l| l.height).min().unwrap_or(NEVER)
            }
            None => 0,
        }
    }

    fn measure(&mut self) {
        loop {
            let heights: BTreeMap<&str, usize> =
                self.sorts.keys().map(|sort| (*sort, self.height(sort))).collect();
            let mut has_changed = false;
            for line in self.sorts.values_mut().flatten() {
                // A few of something can be none, but then the line does nothing: it counts as if it had one.
                let holes = line.pieces.iter().filter_map(Piece::sort);
                let holes = holes.map(|word| heights.get(word).copied().unwrap_or(0));
                let height = holes.max().unwrap_or(0).saturating_add(1).min(NEVER);
                has_changed |= height != line.height;
                line.height = height;
            }
            if !has_changed {
                return;
            }
        }
    }
}

impl Line {
    /// Whether it can be taken inside of these.
    fn is_allowed(&self, flags: &BTreeSet<&str>) -> bool {
        self.inside.is_none_or(|inside| match inside.strip_prefix('!') {
            Some(word) => !flags.contains(word),
            None => flags.contains(inside),
        })
    }
}

impl Piece {
    fn sort(&self) -> Option<&'static str> {
        match self {
            Piece::One(word) | Piece::Many(word) => Some(word),
            _ => None,
        }
    }
}

/// The names that are most of the time taken where a sort is needed, by their first letters.
fn fitting(sort: &str) -> &'static [char] {
    match sort {
        "object" => &['o', 'u', 'v'],
        "array" | "iterable" => &['l', 'm', 'n'],
        "function" => &['f', 'g', 'h', 'j', 'k'],
        "constructor" => &['A', 'B', 'C'],
        _ => &[],
    }
}

/// What a sort is for the one who makes a program smaller.
fn kind(sort: &str) -> Kind {
    match sort {
        "statement" | "top" | "setup" => Kind::Statement,
        "expression" | "number" | "string" | "boolean" | "bigint" | "symbol" | "conversion" | "object"
        | "array" | "iterable" | "function" | "constructor" | "promise" | "builtin" | "source" | "key"
        | "name" => Kind::Expression,
        _ => Kind::Other,
    }
}

/// Names a thing can declare: apart by what declares them, since `let` cannot declare what `var` has, and by
/// what they are for.
fn pool(sort: &str) -> &'static [&'static str] {
    match sort {
        "let" => &["a", "b", "c", "d"],
        "letobject" => &["o", "u", "v"],
        "letarray" => &["l", "m", "n"],
        "letfunction" => &["j", "k"],
        "var" => &["x", "y", "z"],
        "fun" => &["f", "g", "h"],
        "class" => &["A", "B", "C"],
        _ => &["p", "q", "r"],
    }
}

/// Where the generator is.
#[derive(Clone, Default)]
struct Scope {
    names: BTreeSet<String>,
    flags: BTreeSet<&'static str>,
}

/// What of the place around it holds inside of a thing. A name is always seen.
fn kept(what: &str) -> &'static [&'static str] {
    if what.contains("arrow") {
        &["function", "method", "private", "sloppy"]
    } else if what.starts_with("class") {
        &["private"]
    } else if what.contains("function") || what.contains("method") {
        &["private", "sloppy"]
    } else if what == "code" {
        &["sloppy"]
    } else {
        &["function", "return", "method", "private", "sloppy", "generator", "async", "loop", "switch"]
    }
}

/// The engines, by their profiles: which one a program is for holds everywhere in it.
const ENGINES: [&str; 3] = ["v8", "spidermonkey", "javascriptcore"];

pub struct Writer<'a> {
    grammar: &'a Grammar,
    random: Random,
    scopes: Vec<Scope>,
    /// Names that have no value yet, for what is being written declares them, each with the place of its scope.
    soon: Vec<(usize, String)>,
    /// How many more things may be written that need others inside of them.
    left: usize,
    tags: usize,
}

/// The deepest that things are inside of each other.
const DEEPEST: usize = 14;

impl Writer<'_> {
    /// One thing of a sort by itself, outside of any program.
    pub fn thing(grammar: &Grammar, sort: &'static str, random: Random) -> Node {
        let mut writer =
            Writer { grammar, random, scopes: vec![Scope::default()], soon: Vec::new(), left: 200, tags: 0 };
        writer.write(sort, 0)
    }

    /// The program of a seed for an engine, and its mode.
    pub fn program(grammar: &Grammar, engine: &'static str, seed: u64) -> (Node, &'static str) {
        let mut random = Random(seed);
        let is_strict = random.below(2) == 0;
        let left = usize::try_from(40 + random.below(200)).unwrap_or(40);
        let mut flags = BTreeSet::from([engine]);
        if !is_strict {
            flags.insert("sloppy");
        }
        let scopes = vec![Scope { flags, ..Scope::default() }];
        let mut writer = Writer { grammar, random, scopes, soon: Vec::new(), left, tags: 0 };
        (writer.write("program", 0), if is_strict { "strict" } else { "non-strict" })
    }

    fn scope(&mut self) -> &mut Scope {
        self.scopes.last_mut().expect("the outermost scope is never left")
    }

    fn write(&mut self, sort: &'static str, depth: usize) -> Node {
        // A statement gets a part of what is left, so that the first one does not take it all.
        let left = self.left;
        if sort == "statement" || sort == "top" {
            let part = left / if sort == "top" { 2 } else { 3 };
            self.left = 6 + usize::try_from(self.random.below(part as u64 + 1)).unwrap_or(0);
        }
        let share = self.left;
        self.left = self.left.saturating_sub(1);
        let node = self.fill(sort, depth);
        self.left = left.saturating_sub(share - self.left);
        node
    }

    fn fill(&mut self, sort: &'static str, depth: usize) -> Node {
        let grammar = self.grammar;
        let flags = &self.scopes.last().expect("the outermost scope is never left").flags;
        let lines = &grammar.sorts[sort];
        let mut allowed: Vec<&Line> = lines.iter().filter(|line| line.is_allowed(flags)).collect();
        if self.left == 0 || depth >= DEEPEST {
            let least = allowed.iter().map(|line| line.height).min().unwrap_or(0);
            let has_small = allowed.iter().any(|line| line.is_small);
            allowed.retain(|line| if has_small { line.is_small } else { line.height == least });
        }
        let mut at = self.random.below(allowed.iter().map(|line| line.weight).sum::<u64>().max(1));
        let line = allowed.iter().find(|line| {
            let is_it = at < line.weight;
            at = at.saturating_sub(line.weight);
            is_it
        });
        let line = line.expect("a sort has a line that is allowed everywhere");

        let mut parts = Vec::new();
        let mut declared: Vec<String> = Vec::new();
        let soon = self.soon.len();
        for piece in &line.pieces {
            match *piece {
                Piece::Text(text) => {
                    parts.push(Part::Text(text.to_string()));
                    // After a declaration, or its head, its names have their values.
                    if text.contains([';', ')', '{']) {
                        for (scope, name) in self.soon.split_off(soon) {
                            self.scopes.get_mut(scope).map(|scope| scope.names.insert(name));
                        }
                    }
                }
                Piece::One(word) => parts.push(self.one(sort, word, depth + 1, &mut declared)),
                Piece::Many(word) => {
                    let most = if self.left == 0 { 1 } else { 4 };
                    let count = self.random.below(most);
                    let items = (0..count).map(|_| self.write(word, depth + 1)).collect();
                    let separator = match word {
                        "statement" | "top" | "classmember" => "\n",
                        _ => ", ",
                    };
                    parts.push(Part::Many { separator, items });
                }
                Piece::Enter(what) => self.enter(what),
                Piece::Leave => self.leave(),
                Piece::Name(number) => parts.push(Part::Text(declared[number - 1].clone())),
            }
        }
        Node { kind: kind(sort), parts }
    }

    /// One thing of a sort, for a text of the sort `of`.
    fn one(&mut self, of: &str, word: &'static str, depth: usize, declared: &mut Vec<String>) -> Part {
        match word {
            "nothing" => Part::Text(String::new()),
            "tag" => {
                self.tags += 1;
                Part::Text(format!("'t{}'", self.tags))
            }
            "name" => Part::One(Node::text(kind("name"), &self.name(of))),
            "code" => {
                self.enter("code");
                let items = (0..1 + self.random.below(2)).map(|_| self.write("statement", depth)).collect();
                self.leave();
                Part::Code(Node { kind: Kind::Other, parts: vec![Part::Many { separator: "\n", items }] })
            }
            "count" | "label" => {
                self.tags += 1;
                declared.push(format!("{}{}", if word == "count" { "i" } else { "L" }, self.tags));
                Part::Text(declared[declared.len() - 1].clone())
            }
            _ if NAMES.contains(&word) => {
                let name = self.declare(word);
                declared.push(name.clone());
                Part::Text(name)
            }
            // `yield` and `await` are not allowed in parameters.
            "params" | "param" => {
                let flags = self.scope().flags.clone();
                self.scope().flags.retain(|flag| *flag != "generator" && *flag != "async");
                let node = self.write(word, depth);
                self.scope().flags = flags;
                Part::One(node)
            }
            _ => Part::One(self.write(word, depth)),
        }
    }

    /// A name that this scope does not have; for `var`, which can declare one again, any, and for a function one that
    /// no scope around it has (known: function-of-a-name-around-it).
    fn declare(&mut self, sort: &str) -> String {
        let pool = pool(sort);
        let first = usize::try_from(self.random.below(pool.len() as u64)).unwrap_or(0);
        let place = self.scopes.len() - 1;
        let from = if sort == "fun" { 0 } else { place };
        let is_taken = |name: &str| {
            self.scopes[from..].iter().any(|scope| scope.names.contains(name))
                || self.soon.iter().any(|(at, soon)| *at == place && soon == name)
        };
        let free = (0..pool.len())
            .map(|i| pool[(first + i) % pool.len()])
            .find(|name| sort == "var" || !is_taken(name));
        let name = match free {
            Some(name) => name.to_string(),
            None => {
                self.tags += 1;
                format!("{}{}", pool[0], self.tags)
            }
        };
        self.soon.push((place, name.clone()));
        name
    }

    /// A name that has a value, for a text of the sort `of`: most of the time one that fits there.
    fn name(&mut self, of: &str) -> String {
        let mut all: BTreeSet<&String> = self.scopes.iter().flat_map(|scope| &scope.names).collect();
        // Now and then a declaration sees its own name, which has no value yet.
        if self.random.below(40) > 0 {
            all.retain(|name| !self.soon.iter().any(|(_, soon)| soon == *name));
        }
        let fits: Vec<&String> = all.iter().filter(|name| name.starts_with(fitting(of))).copied().collect();
        let names: Vec<&String> =
            if !fits.is_empty() && self.random.below(6) > 0 { fits } else { all.into_iter().collect() };
        let at = usize::try_from(self.random.below(names.len().max(1) as u64)).unwrap_or(0);
        // When there is none, something that is there everywhere.
        names.get(at).map_or("undefined".to_string(), |name| name.to_string())
    }

    fn leave(&mut self) {
        self.scopes.pop();
        let place = self.scopes.len();
        self.soon.retain(|(at, _)| *at < place);
    }

    fn enter(&mut self, what: &'static str) {
        let mut scope = Scope::default();
        let kept = kept(what);
        let holds = |flag: &&str| kept.contains(flag) || ENGINES.contains(flag);
        scope.flags.extend(self.scope().flags.iter().copied().filter(holds));
        for word in what.split(' ') {
            match word {
                "function" | "arrow" => drop(scope.flags.insert("return")),
                "class" => scope.flags.extend(["private", "method"]),
                _ => {}
            }
            if !matches!(word, "arrow" | "block" | "class" | "code") {
                scope.flags.insert(word);
            }
        }
        self.scopes.push(scope);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR6: the same seed writes the same program, another seed another one, and every name in the
    /// grammar is one that something writes.
    #[test]
    fn programs_depend_on_the_seed_only() {
        let grammar = Grammar::load().unwrap();
        let program = |seed| Writer::program(&grammar, "v8", seed).0.to_string();
        assert_eq!(program(7), program(7));
        let all: BTreeSet<String> = (0..50).map(program).collect();
        assert!(all.len() > 40, "{} programs of 50 seeds", all.len());
        assert!((0..500).all(|seed| program(seed).len() < 100_000));
    }

    /// spec 004 FR6: a mistake in the grammar is found when it is read.
    #[test]
    fn a_wrong_grammar_is_refused() {
        assert!(Grammar::read("program 1 $thing*\nthing 1 a\n").is_ok());
        for (text, why) in [
            ("program 1 $thing\n", "nothing says what `thing` is"),
            ("program 1 $program\n", "no `program` ever ends"),
            ("program 1 $a\na@b 1 x\n", "no `a` ever ends"),
            ("program x y\n", "line 1"),
            ("program 1 $[function\n", "line 1"),
        ] {
            let refused = format!("{:#}", Grammar::read(text).err().unwrap());
            assert!(refused.contains(why), "{refused}");
        }
    }

    #[test]
    fn lines_are_taken_apart() {
        use Piece::*;
        assert_eq!(
            pieces("a$[loop]$b* `${$c}` $1$]").unwrap(),
            [Text("a"), Enter("loop"), Many("b"), Text(" `${"), One("c"), Text("}` "), Name(1), Leave]
        );
    }
}
