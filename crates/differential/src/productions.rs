//! Texts written from the transcribed grammar of ECMA-262 (spec 010), Annex B's productions among them (spec 015 FR7).
//!
//! What a text of a nonterminal is here is only what its productions say: restrictions, early errors and white space
//! between tokens are left to chance, so a text is often no program. What the engines and the semantics say about
//! those is as much of a test as what they say about programs.

use std::collections::BTreeMap;
use std::path::Path;

use anyhow::{Context as _, Result, ensure};
use notation::grammar::{Alternative, Argument, Symbol, productions};
use numbers::Random;

/// More tokens than any text has.
const NEVER: usize = usize::MAX / 1000;

struct Nonterminal {
    /// Its grammatical parameters; the first one is the lowest bit of its arguments.
    params: Vec<String>,
    /// Its texts are single tokens, or parts of one: `::` and `:::`.
    is_lexical: bool,
    alternatives: Vec<Alternative>,
}

/// An instance of a nonterminal: its name and its arguments.
type Instance = (String, u32);

pub struct Productions {
    all: BTreeMap<String, Nonterminal>,
    /// How many tokens the shortest text of an instance has.
    least: BTreeMap<Instance, usize>,
    /// What each goal symbol reaches.
    from: BTreeMap<&'static str, From>,
}

/// Where each instance is reached from: an instance, one of its alternatives, and the place in it.
type From = BTreeMap<Instance, (Instance, usize, usize)>;

/// What programs are texts of.
pub const GOALS: [&str; 2] = ["Script", "Module"];
/// What the body of a regular expression literal is parsed as (§22.2.1).
const PATTERN: &str = "Pattern";
const COMMENT: &str = "Comment";

/// The names that are used, most of them with a meaning somewhere.
const NAMES: [&str; 22] = [
    "a",
    "b",
    "a",
    "b",
    "async",
    "of",
    "let",
    "static",
    "await",
    "yield",
    "get",
    "set",
    "eval",
    "arguments",
    "as",
    "from",
    "target",
    "meta",
    "constructor",
    "prototype",
    "undefined",
    "enum",
];
/// The same with an escape, and others that need more than ASCII.
const ODD_NAMES: [&str; 12] = [
    "\\u0061wait",
    "yi\\u0065ld",
    "l\\u{65}t",
    "\\u0061",
    "stat\\u0069c",
    "\\u{61}sync",
    "\\u0065val",
    "\\u0074his",
    "π",
    "𠮷",
    "a\\u200c",
    "v\\u0061r",
];

impl Productions {
    /// Those of an edition, from the files of its transcription.
    pub fn load(directory: &Path) -> Result<Productions> {
        let mut texts = Vec::new();
        let mut open = vec![directory.to_path_buf()];
        while let Some(path) = open.pop() {
            if path.is_dir() {
                for entry in
                    std::fs::read_dir(&path).with_context(|| format!("reading {}", path.display()))?
                {
                    open.push(entry?.path());
                }
            } else if path.extension().is_some_and(|extension| extension == "notation") {
                let text =
                    std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
                texts.push((path, text));
            }
        }
        texts.sort();
        let mut all = BTreeMap::new();
        for (path, text) in &texts {
            add(&mut all, text).with_context(|| format!("in {}", path.display()))?;
        }
        ensure!(!all.is_empty(), "{} has no grammar", directory.display());
        for (cover, covered) in texts.iter().flat_map(|(_, text)| covers(text)) {
            cover_too(&mut all, cover, covered);
        }
        let mut read = Productions { all, least: BTreeMap::new(), from: BTreeMap::new() };
        for goal in GOALS {
            ensure!(read.all.contains_key(goal), "{} has no {goal}", directory.display());
            let from = read.reach((goal.to_string(), 0));
            read.from.insert(goal, from);
        }
        // What stands inside of tokens and between them.
        for arguments in 0..8 {
            read.reach((PATTERN.to_string(), arguments));
        }
        read.reach((COMMENT.to_string(), 0));
        Ok(read)
    }

    /// Find what an instance reaches, nearest first, and from where, and how short the texts of each one can be.
    fn reach(&mut self, start: Instance) -> From {
        let mut from = From::new();
        let mut found = vec![start.clone()];
        let mut next = 0;
        while let Some(instance) = found.get(next).cloned() {
            next += 1;
            for (i, alternative) in self.available(&instance) {
                for (j, symbol) in alternative.symbols.iter().enumerate() {
                    let Some(inner) = self.instance(symbol, &instance) else { continue };
                    if inner != start && !from.contains_key(&inner) {
                        from.insert(inner.clone(), (instance.clone(), i, j));
                        found.push(inner);
                    }
                }
            }
        }
        for instance in &found {
            self.least.entry(instance.clone()).or_insert(NEVER);
        }
        // Until nothing gets shorter.
        loop {
            let mut is_done = true;
            for instance in &found {
                let least = self.available(instance).map(|(_, a)| self.least_of(a, instance)).min();
                let least = least.unwrap_or(NEVER).min(NEVER);
                if self.least.get(instance).is_some_and(|known| least < *known) {
                    self.least.insert(instance.clone(), least);
                    is_done = false;
                }
            }
            if is_done {
                return from;
            }
        }
    }

    /// The alternatives that the arguments of an instance let through.
    fn available<'a>(
        &'a self,
        (name, arguments): &'a Instance,
    ) -> impl Iterator<Item = (usize, &'a Alternative)> + use<'a> {
        let known = self.all.get(name);
        let params: &[String] = known.map_or(&[], |known| &known.params);
        let alternatives: &[Alternative] = known.map_or(&[], |known| &known.alternatives);
        let holds = move |guard: &Argument| {
            let bit =
                params.iter().position(|param| *param == guard.param).map_or(0, |bit| arguments >> bit & 1);
            (bit == 1) == (guard.mode == '+')
        };
        alternatives.iter().enumerate().filter(move |(_, a)| a.guards.iter().all(holds))
    }

    /// The instance that a symbol of an alternative of `outer` stands for.
    fn instance(&self, symbol: &Symbol, outer: &Instance) -> Option<Instance> {
        let (name, arguments) = match symbol {
            Symbol::Nonterminal(name, arguments) => (name, arguments),
            Symbol::Optional(inner) | Symbol::ButNot(inner, _, _) => return self.instance(inner, outer),
            _ => return None,
        };
        let known = self.all.get(name)?;
        let of_outer = |param: &String| {
            let params = self.all.get(&outer.0).map(|known| &known.params);
            params
                .and_then(|params| params.iter().position(|p| p == param))
                .is_some_and(|bit| outer.1 >> bit & 1 == 1)
        };
        let is_set = |param: &String| {
            arguments.iter().find(|a| a.param == *param).is_some_and(|a| match a.mode {
                '?' => of_outer(param),
                mode => mode == '+',
            })
        };
        let bits =
            known.params.iter().enumerate().filter(|(_, param)| is_set(param)).map(|(bit, _)| 1 << bit);
        Some((name.clone(), bits.sum()))
    }

    fn least_of(&self, alternative: &Alternative, outer: &Instance) -> usize {
        alternative.symbols.iter().map(|symbol| self.least_in(symbol, outer)).sum()
    }

    /// How many tokens a symbol needs at least.
    fn least_in(&self, symbol: &Symbol, outer: &Instance) -> usize {
        match symbol {
            Symbol::Optional(_)
            | Symbol::NoLineTerminator
            | Symbol::Lookahead(..)
            | Symbol::OnlyIf(_)
            | Symbol::Empty => 0,
            Symbol::Terminal(_) | Symbol::Named(_) | Symbol::Prose(_) | Symbol::Interval(..) => 1,
            Symbol::ButNot(inner, _, _) => self.least_in(inner, outer),
            Symbol::Nonterminal(..) => {
                let instance = self.instance(symbol, outer);
                instance.and_then(|instance| self.least.get(&instance).copied()).unwrap_or(1)
            }
        }
    }

    /// The tokens of a text of the goal symbol, which has a production in it that chance picks, so that all of them
    /// come up; `size` is about how many tokens that production gets.
    pub fn text(&self, goal: &str, size: usize, random: &mut Random) -> Vec<String> {
        let from = &self.from[goal];
        let instances: Vec<&Instance> = from
            .keys()
            .filter(|(name, _)| self.all.get(name).is_some_and(|known| !known.is_lexical))
            .collect();
        let mut out = Vec::new();
        let target = instances[below(random, instances.len())];
        // The way from the goal symbol to it.
        let mut way = Vec::new();
        let mut at = target;
        while let Some((outer, i, j)) = from.get(at) {
            way.push((outer, *i, *j));
            at = outer;
        }
        way.reverse();
        self.along(&way, target, size, random, &mut out);
        out
    }

    /// A comment (§12.4), Annex B's kinds among them. One that goes on to the end of its line has that end with it.
    pub fn comment(&self, random: &mut Random) -> String {
        let size = below(random, 6);
        let text = self.letters(&(COMMENT.to_string(), 0), size, random);
        if text.starts_with("/*") { text } else { text + "\n" }
    }

    /// Write the texts around the target, and the target.
    fn along(
        &self,
        way: &[(&Instance, usize, usize)],
        target: &Instance,
        size: usize,
        random: &mut Random,
        out: &mut Vec<String>,
    ) {
        let Some(((outer, i, j), rest)) = way.split_first() else {
            return self.expand(target, size, random, out);
        };
        for (at, symbol) in self.all[&outer.0].alternatives[*i].symbols.iter().enumerate() {
            match at == *j {
                true => self.along(rest, target, size, random, out),
                // What stands around it is short, most of the time.
                false => self.symbol(symbol, outer, below(random, 8) / 5, random, out),
            }
        }
    }

    /// Write a text of an instance with about `size` tokens, or as many as it needs.
    fn expand(&self, instance: &Instance, size: usize, random: &mut Random, out: &mut Vec<String>) {
        let Some(known) = self.all.get(&instance.0) else { return };
        if known.is_lexical || instance.0 == "Identifier" || instance.0 == "RegularExpressionLiteral" {
            out.push(self.token(instance, random));
            return;
        }
        let least = self.least.get(instance).copied().unwrap_or(1);
        let ways: Vec<(&Alternative, usize)> =
            self.available(instance).map(|(_, a)| (a, self.least_of(a, instance))).collect();
        let ways: Vec<(&Alternative, usize)> =
            ways.into_iter().filter(|(_, needed)| *needed <= size.max(least)).collect();
        if ways.is_empty() {
            return;
        }
        // An expression goes down a long chain of nonterminals, each of which has an alternative with only the next.
        let weight =
            |a: &Alternative| if a.symbols.len() == 1 && a.label.as_deref() != Some(COVERED) { 3 } else { 1 };
        let mut at = below(random, ways.iter().map(|(a, _)| weight(a)).sum());
        let mut chosen = ways[0];
        for way in ways {
            chosen = way;
            if at < weight(way.0) {
                break;
            }
            at -= weight(way.0);
        }
        let (alternative, needed) = chosen;
        let mut left = size.saturating_sub(needed);
        for symbol in &alternative.symbols {
            let more = below(random, left + 1);
            left -= more;
            self.symbol(symbol, instance, self.least_in(symbol, instance) + more, random, out);
        }
    }

    fn symbol(
        &self,
        symbol: &Symbol,
        outer: &Instance,
        size: usize,
        random: &mut Random,
        out: &mut Vec<String>,
    ) {
        match symbol {
            Symbol::Terminal(text) => out.push(text.clone()),
            Symbol::Optional(inner) => {
                if size > 0 && self.least_in(inner, outer) <= size {
                    self.symbol(inner, outer, size, random, out);
                }
            }
            Symbol::ButNot(inner, _, _) => self.symbol(inner, outer, size, random, out),
            Symbol::Nonterminal(..) => match self.instance(symbol, outer) {
                Some(instance) => self.expand(&instance, size, random, out),
                None => out.push("a".to_string()),
            },
            Symbol::Named(name) => out.push(named(name).to_string()),
            Symbol::Prose(_) | Symbol::Interval(..) => out.push("a".to_string()),
            Symbol::NoLineTerminator | Symbol::Lookahead(..) | Symbol::OnlyIf(_) | Symbol::Empty => {}
        }
    }

    /// A token.
    fn token(&self, instance: &Instance, random: &mut Random) -> String {
        match instance.0.as_str() {
            "Identifier" | "IdentifierName" => match below(random, 12) {
                0 => ODD_NAMES[below(random, ODD_NAMES.len())].to_string(),
                1 => self.letters(&("ReservedWord".to_string(), 0), 1, random),
                _ => NAMES[below(random, NAMES.len())].to_string(),
            },
            "RegularExpressionLiteral" => {
                let mut flags: Vec<char> = "dgimsuvy".chars().filter(|_| below(random, 6) == 0).collect();
                if below(random, 20) == 0 {
                    flags.push(['g', 'x', 'u', 'v'][below(random, 4)]);
                }
                let has = |flag: char| u32::from(flags.contains(&flag));
                let (unicode, sets) = (has('u') | has('v'), has('v'));
                let pattern =
                    (PATTERN.to_string(), unicode | sets << 1 | u32::from(below(random, 3) != 0) << 2);
                let pattern = self.letters(&pattern, below(random, 9), random);
                format!("/{}/{}", if pattern.is_empty() { "a" } else { &pattern }, String::from_iter(flags))
            }
            _ => self.letters(instance, below(random, 4), random),
        }
    }

    /// A text of a lexical nonterminal, where nothing is between the symbols.
    fn letters(&self, instance: &Instance, size: usize, random: &mut Random) -> String {
        let pool: &[&str] = match instance.0.as_str() {
            "SourceCharacter" => &[
                "a", "0", " ", "b", "-", "'", "\"", "`", "\\", "/", "*", "é", "😀", "\u{2028}", "\n", "}",
                "]", ")",
            ],
            "UnicodeIDStart" => &["a", "b", "u", "n", "x", "π", "𠮷"],
            "UnicodeIDContinue" => &["a", "0", "1", "n", "_", "\u{301}", "𠮷"],
            "GroupName" => &["<a>", "<b>", "<a>", "<$>", "<\\u0061>", "<𠮷>", "<0>"],
            _ => &[],
        };
        if !pool.is_empty() {
            return pool[below(random, pool.len())].to_string();
        }
        let mut out = Vec::new();
        let least = self.least.get(instance).copied().unwrap_or(1);
        let ways: Vec<&Alternative> = self
            .available(instance)
            .filter(|(_, a)| self.least_of(a, instance) <= size.max(least))
            .map(|(_, a)| a)
            .collect();
        if ways.is_empty() {
            return String::new();
        }
        let alternative = ways[below(random, ways.len())];
        let mut left = size.saturating_sub(self.least_of(alternative, instance));
        for symbol in &alternative.symbols {
            let more = below(random, left + 1);
            left -= more;
            let size = self.least_in(symbol, instance) + more;
            let mut inner = symbol;
            if let Symbol::Optional(optional) = symbol {
                if size == 0 || self.least_in(optional, instance) > size {
                    continue;
                }
                inner = optional;
            }
            let excluded: &[Symbol] = if let Symbol::ButNot(_, excluded, _) = inner { excluded } else { &[] };
            // Chance does not find it at once, and now and then it stays wrong.
            for _ in 0..20 {
                let mut text = Vec::new();
                match self.instance(inner, instance) {
                    Some(instance) => text.push(self.letters(&instance, size, random)),
                    None => self.symbol(inner, instance, size, random, &mut text),
                }
                let text = text.concat();
                if !excluded.iter().any(|symbol| self.is_text_of(symbol, &text)) {
                    out.push(text);
                    break;
                }
            }
        }
        out.concat()
    }

    /// Whether a symbol stands for this text, by alternatives with one symbol.
    fn is_text_of(&self, symbol: &Symbol, text: &str) -> bool {
        match symbol {
            Symbol::Terminal(terminal) => terminal == text,
            Symbol::Named(name) => named(name) == text,
            Symbol::Nonterminal(name, _) => self.all.get(name).is_some_and(|known| {
                known
                    .alternatives
                    .iter()
                    .any(|a| matches!(&a.symbols[..], [one] if self.is_text_of(one, text)))
            }),
            _ => false,
        }
    }

    /// Every nonterminal that a program can have, and whether its texts are tokens.
    #[cfg(test)]
    fn names(&self) -> impl Iterator<Item = (&str, bool)> {
        self.all.iter().map(|(name, known)| (name.as_str(), known.is_lexical))
    }
}

/// A place in a list of `n`.
pub fn below(random: &mut Random, n: usize) -> usize {
    usize::try_from(random.below(n.max(1) as u64)).expect("it is less than a usize")
}

/// A code point by the name that the standard gives it (§12.2, §12.3).
fn named(name: &str) -> &'static str {
    match name.split(' ').next().unwrap_or(name) {
        "TAB" => "\t",
        "VT" => "\u{b}",
        "FF" => "\u{c}",
        "ZWNBSP" => "\u{feff}",
        "LF" => "\n",
        "CR" => "\r",
        "LS" => "\u{2028}",
        "PS" => "\u{2029}",
        "ZWNJ" => "\u{200c}",
        "ZWJ" => "\u{200d}",
        _ => " ",
    }
}

/// The label of an alternative that no production has.
const COVERED: &str = "covered";

/// What nonterminals cover (§5.1.5), by the static semantics in a file: `|A| must cover |B|` and
/// `#covered(symbol |B|, |A|)`.
fn covers(text: &str) -> Vec<(&str, &str)> {
    let name = |text: &'_ str| -> Option<usize> { text.strip_prefix('|')?.find('|') };
    let mut found = Vec::new();
    for line in text.lines() {
        if let Some((cover, covered)) = line.split_once(" must cover ") {
            let cover = cover.strip_suffix('|').and_then(|cover| cover.rsplit_once('|'));
            if let (Some((_, cover)), Some(end)) = (cover, name(covered)) {
                found.push((cover, &covered[1..=end]));
            }
        }
        if let Some((_, rest)) = line.split_once("#covered(symbol ")
            && let Some(end) = name(rest)
            && let Some(cover) = rest[end + 2..].strip_prefix(", ")
        {
            let cover = cover.strip_prefix("this ").unwrap_or(cover);
            // Without a name in bars it is about a variable.
            if let Some(last) = name(cover) {
                found.push((&cover[1..=last], &rest[1..=end]));
            }
        }
    }
    found
}

/// Give a nonterminal what it covers as one more alternative: the productions of the cover grammar alone hardly ever
/// come out as a parameter list or a pattern.
fn cover_too(all: &mut BTreeMap<String, Nonterminal>, cover: &str, covered: &str) {
    let Some(params) = all.get(covered).map(|known| known.params.clone()) else { return };
    let arguments = params.into_iter().map(|param| Argument { mode: '?', param }).collect();
    let symbols = vec![Symbol::Nonterminal(covered.to_string(), arguments)];
    if let Some(known) = all.get_mut(cover)
        && !known.alternatives.iter().any(|a| a.symbols == symbols)
    {
        known.alternatives.push(Alternative { guards: vec![], symbols, label: Some(COVERED.to_string()) });
    }
}

/// Add the productions of a file of the notation: what is under `grammar` and `extension`. A nonterminal that has
/// productions already gets the alternatives that it does not have.
fn add(all: &mut BTreeMap<String, Nonterminal>, text: &str) -> Result<()> {
    let mut lines = text.lines().peekable();
    while let Some(line) = lines.next() {
        if !matches!(line.trim_end(), "  grammar" | "  extension") {
            continue;
        }
        let mut block = Vec::new();
        while let Some(line) = lines.next_if(|line| line.is_empty() || line.starts_with("    ")) {
            let line = line.strip_prefix("    ").unwrap_or(line);
            if !line.starts_with("where ") {
                block.push(line);
            }
        }
        for production in productions(&block)? {
            let is_lexical = production.colons != ":";
            let new = production.each();
            let known = all.entry(production.name.clone()).or_insert_with(|| Nonterminal {
                params: production.params.clone(),
                is_lexical,
                alternatives: Vec::new(),
            });
            for param in production.params {
                if !known.params.contains(&param) {
                    known.params.push(param);
                }
            }
            for alternative in new {
                let is_known =
                    |a: &Alternative| a.symbols == alternative.symbols && a.guards == alternative.guards;
                if !known.alternatives.iter().any(is_known) {
                    known.alternatives.push(alternative);
                }
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn read() -> Productions {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../spec-data/ecma262/es2026");
        Productions::load(&root).unwrap()
    }

    /// spec 015 FR7: everything of the syntactic grammar comes up: Annex B's productions, and what only a cover
    /// grammar leads to. `NativeFunction` is what a built-in function shows as its source text (§20.2.3.5): no
    /// program has it.
    #[test]
    fn every_nonterminal_comes_up() {
        let productions = read();
        let is_reached =
            |name: &str| productions.from.values().any(|from| from.keys().any(|(n, _)| n == name));
        let unreached: Vec<&str> = productions
            .names()
            .filter(|(name, is_lexical)| !is_lexical && !GOALS.contains(name) && !is_reached(name))
            .map(|(name, _)| name)
            .collect();
        assert_eq!(unreached, ["NativeFunction", "NativeFunctionAccessor"]);
        assert!(is_reached("FunctionDeclaration") && is_reached("ArrowFormalParameters"));
    }

    /// spec 015 FR7: what covers what is read from the static semantics.
    #[test]
    fn covers_are_read() {
        let text = "    |A| must cover |B|\n    when |L| is an (|O| | |P|): |L| must cover |Q|\n    \
                    let x = #covered(symbol |B|, this |C|)\n    let y = #covered(symbol |B|, lhs)\n";
        assert_eq!(covers(text), [("A", "B"), ("L", "Q"), ("C", "B")]);
    }

    /// spec 015 FR7: the text of a seed is always the same, and about as long as asked for.
    #[test]
    fn texts_depend_on_the_seed_only() {
        let productions = read();
        for goal in GOALS {
            for seed in 0..300 {
                let write = || productions.text(goal, 6, &mut Random(seed));
                let text = write();
                assert_eq!(text, write());
                assert!(!text.is_empty() && text.len() < 80, "{seed}: {}", text.join(" "));
            }
        }
    }
}
