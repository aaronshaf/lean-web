//! The grammar of Web IDL, as the text has it (spec 020 FR2): its productions, and the regular expressions that say which characters its
//! terminals are.
//!
//! “This section defines an LL(1) grammar whose start symbol, |Definitions|, matches an entire IDL fragment.” (Web IDL, IDL grammar) The
//! productions stand there once whole, and each section of the text shows those that it is about again. `gen` takes them from the page as
//! they are, so there is no transcription that could say something else, and compares every section's with the whole grammar.

use std::collections::BTreeMap;

use anyhow::{Context, Result, bail, ensure};
use notation::grammar::{Alternative, Alternatives, Production, Symbol};
use notation::whatwg::{Element, Node};

use crate::code::{self, Code, Definitions, Module, atom};
use crate::lean;

/// The heading that the whole grammar stands under, and the one whose examples show how a grammar is written.
const WHOLE: &str = "idl-grammar";
const CONVENTIONS: &str = "no-index";

/// How a production is written, and one that matches nothing.
const COLONS: &str = "::";
const EPSILON: &str = "ε";

/// A symbol of the grammar with its text, as an element of a line.
enum Piece {
    Nonterminal(String),
    /// A token that is written as it stands.
    Token(String),
    /// A token that a regular expression matches: |identifier|.
    Class(String),
    Text(String),
}

fn text_of(nodes: &[Node]) -> String {
    nodes
        .iter()
        .map(|node| match node {
            Node::Text(text) => text.words.clone(),
            Node::Element(element) => text_of(&element.children),
        })
        .collect()
}

fn pieces(element: &Element) -> Vec<Piece> {
    element
        .children
        .iter()
        .map(|node| match node {
            Node::Text(text) => Piece::Text(text.words.clone()),
            Node::Element(element) => {
                let text = text_of(&element.children);
                match element.name.as_str() {
                    "emu-nt" => Piece::Nonterminal(text),
                    "emu-t" if element.has_class("regex") => Piece::Class(text),
                    "emu-t" => Piece::Token(text),
                    _ => Piece::Text(text),
                }
            }
        })
        .collect()
}

/// The productions of a block: `|A| ::` on a line, and an alternative on each line under it.
fn block(element: &Element) -> Result<Vec<Production>> {
    let mut lines: Vec<Vec<Piece>> = vec![vec![]];
    for piece in pieces(element) {
        match piece {
            Piece::Text(text) => {
                for (i, part) in text.split('\n').enumerate() {
                    if i > 0 {
                        lines.push(vec![]);
                    }
                    if !part.trim().is_empty() {
                        lines.last_mut().expect("there is one").push(Piece::Text(part.trim().to_string()));
                    }
                }
            }
            piece => lines.last_mut().expect("there is one").push(piece),
        }
    }
    let mut out: Vec<Production> = Vec::new();
    for line in lines.iter().filter(|line| !line.is_empty()) {
        if let [Piece::Nonterminal(name), Piece::Text(colons)] = &line[..]
            && colons == COLONS
        {
            let alternatives = Alternatives::Lines(vec![]);
            out.push(Production {
                name: name.clone(),
                params: vec![],
                colons: ":".to_string(),
                alternatives,
            });
            continue;
        }
        let symbols = match &line[..] {
            [Piece::Text(text)] if text == EPSILON => vec![Symbol::Empty],
            line => line
                .iter()
                .map(|piece| match piece {
                    Piece::Nonterminal(name) | Piece::Class(name) => {
                        Ok(Symbol::Nonterminal(name.clone(), vec![]))
                    }
                    Piece::Token(text) => Ok(Symbol::Terminal(text.clone())),
                    Piece::Text(text) => bail!("`{text}` stands among the symbols of a production"),
                })
                .collect::<Result<_>>()?,
        };
        let production = out.last_mut().context("symbols in front of the first production")?;
        let Alternatives::Lines(alternatives) = &mut production.alternatives else { bail!("it has lines") };
        alternatives.push(Alternative { guards: vec![], symbols, label: None });
    }
    Ok(out)
}

/// A regular expression, with what the text uses of them: alternatives, groups, classes, `.`, `?`, `*`, `+` and `*?`.
///
/// “Symbols in sans-serif font that begin with a lowercase letter are terminal symbols that are matched by the regular expressions (using Perl
/// 5 regular expression syntax) as follows” (Web IDL, IDL grammar).
#[derive(Clone, Debug, PartialEq, Eq)]
enum Pattern {
    Class(Vec<(u32, u32)>),
    Sequence(Vec<Pattern>),
    Either(Vec<Pattern>),
    Optional(Box<Pattern>),
    Many(Box<Pattern>),
    /// `x*?` in front of a fixed text.
    UpTo(Box<Pattern>, String),
}

/// The highest code point that is a scalar value.
const LAST: u32 = 0x10FFFF;

struct Reader<'a> {
    rest: std::iter::Peekable<std::str::Chars<'a>>,
}

impl Reader<'_> {
    /// `a|b|c`
    fn alternatives(&mut self) -> Result<Pattern> {
        let mut out = vec![self.sequence()?];
        while self.rest.next_if_eq(&'|').is_some() {
            out.push(self.sequence()?);
        }
        Ok(if out.len() == 1 { out.remove(0) } else { Pattern::Either(out) })
    }

    fn sequence(&mut self) -> Result<Pattern> {
        let mut out = Vec::new();
        while self.rest.peek().is_some_and(|c| !matches!(c, '|' | ')')) {
            let one = self.one()?;
            match self.rest.next_if(|c| matches!(c, '?' | '*' | '+')) {
                None => out.push(one),
                Some('?') => out.push(Pattern::Optional(Box::new(one))),
                // “`*?`”: as few as possible, so what follows them is only at the end.
                Some(times) if self.rest.next_if_eq(&'?').is_some() => {
                    ensure!(times == '*', "`{times}?` is not known");
                    let last = self.sequence()?;
                    let last = last
                        .fixed()
                        .with_context(|| format!("`{times}?` is known in front of a fixed text only"))?;
                    ensure!(!last.is_empty(), "`{times}?` at the end matches as little as it can");
                    out.push(Pattern::UpTo(Box::new(one), last));
                }
                Some('*') => out.push(Pattern::Many(Box::new(one))),
                Some(_) => out.extend([one.clone(), Pattern::Many(Box::new(one))]),
            }
        }
        Ok(if out.len() == 1 { out.remove(0) } else { Pattern::Sequence(out) })
    }

    fn one(&mut self) -> Result<Pattern> {
        let c = self.rest.next().context("the expression ends")?;
        let single = |c: char| Pattern::Class(vec![(c.into(), c.into())]);
        Ok(match c {
            '(' => {
                let inner = self.alternatives()?;
                ensure!(self.rest.next() == Some(')'), "a group without its end");
                inner
            }
            '[' => Pattern::Class(self.class()?),
            // “.” is every character but the end of a line.
            '.' => Pattern::Class(vec![(0, 0x09), (0x0B, LAST)]),
            '\\' => single(self.escaped()?),
            '$' | '^' | '{' | '}' | '?' | '*' | '+' => bail!("`{c}` stands where a character does"),
            c => single(c),
        })
    }

    fn escaped(&mut self) -> Result<char> {
        Ok(match self.rest.next().context("a `\\` at the end")? {
            't' => '\t',
            'n' => '\n',
            'r' => '\r',
            c if c.is_ascii_punctuation() => c,
            c => bail!("`\\{c}` is not known"),
        })
    }

    /// `0-9A-Z]` or `^"]`: the code points, as ranges.
    fn class(&mut self) -> Result<Vec<(u32, u32)>> {
        let is_other = self.rest.next_if_eq(&'^').is_some();
        let mut ranges: Vec<(u32, u32)> = Vec::new();
        loop {
            let c = match self.rest.next().context("a class without its end")? {
                ']' => break,
                '\\' => self.escaped()?,
                c => c,
            };
            let mut after = self.rest.clone();
            let end = match (after.next(), after.next()) {
                (Some('-'), Some(end)) if end != ']' => {
                    self.rest = after;
                    end
                }
                _ => c,
            };
            ensure!(c <= end, "the range from `{c}` to `{end}`");
            ranges.push((c.into(), end.into()));
        }
        ranges.sort_unstable();
        if !is_other {
            return Ok(ranges);
        }
        let mut others = Vec::new();
        let mut from = 0;
        for (first, last) in ranges {
            if from < first {
                others.push((from, first - 1));
            }
            from = from.max(last + 1);
        }
        others.push((from, LAST));
        Ok(others)
    }
}

impl Pattern {
    /// The text that it matches when it matches only one.
    fn fixed(&self) -> Option<String> {
        match self {
            Pattern::Class(ranges) => match ranges.as_slice() {
                [(first, last)] if first == last => char::from_u32(*first).map(String::from),
                _ => None,
            },
            Pattern::Sequence(all) => all.iter().map(Pattern::fixed).collect(),
            _ => None,
        }
    }

    /// The expression as `Web.Idl.Pattern`.
    fn code(&self) -> Code {
        let joined = |head: &str, all: &[Pattern], none: &str| {
            let mut all = all.iter().rev().map(Pattern::code);
            let last = all.next().unwrap_or_else(|| atom(none));
            all.fold(last, |more, one| code::apply(head, vec![one, more]))
        };
        match self {
            Pattern::Class(ranges) => {
                let range = |(first, last): &(u32, u32)| atom(format!("({first:#X}, {last:#X})"));
                code::apply(".oneOf", vec![Code::List(ranges.iter().map(range).collect())])
            }
            Pattern::Sequence(all) => joined(".both", all, ".empty"),
            Pattern::Either(all) => joined(".either", all, ".nothing"),
            Pattern::Optional(one) => code::apply(".either", vec![one.code(), atom(".empty")]),
            Pattern::Many(one) => code::apply(".many", vec![one.code()]),
            Pattern::UpTo(one, last) => code::apply(".upTo", vec![one.code(), code::code_points(last)]),
        }
    }
}

/// A terminal's regular expression.
fn terminal(name: &str, pattern: &str) -> Result<Pattern> {
    let context = || format!("the regular expression of |{name}|: {pattern}");
    let inner = pattern.strip_prefix('/').and_then(|rest| rest.strip_suffix('/')).with_context(context)?;
    let mut reader = Reader { rest: inner.chars().peekable() };
    let read = reader.alternatives().with_context(context)?;
    ensure!(reader.rest.peek().is_none(), "{}: a `)` without its beginning", context());
    Ok(read)
}

/// The grammar of a page: the productions of its tokens, and those of its characters. Nothing where the text has none.
pub struct Grammar {
    pub syntactic: Vec<Production>,
    /// The terminals that a regular expression matches, in their order.
    terminals: Vec<(String, Pattern)>,
}

impl Grammar {
    /// How many productions and how many regular expressions it has.
    pub fn sizes(&self) -> (usize, usize) {
        (self.syntactic.len(), self.terminals.len())
    }
}

/// What stands under a heading, up to the next one.
#[derive(Default)]
struct Found<'a> {
    heading: String,
    blocks: Vec<(String, &'a Element)>,
    tables: Vec<(String, &'a Element)>,
}

fn find<'a>(element: &'a Element, found: &mut Found<'a>) {
    for node in &element.children {
        let Node::Element(child) = node else { continue };
        let is_heading = matches!(child.name.as_str(), "h1" | "h2" | "h3" | "h4" | "h5" | "h6");
        if is_heading && !child.attribute("id").is_empty() {
            found.heading = child.attribute("id").to_string();
        }
        match child.name.as_str() {
            "pre" if child.has_class("grammar") && !child.has_class(CONVENTIONS) => {
                found.blocks.push((found.heading.clone(), child))
            }
            "table" if child.has_class("grammar") => found.tables.push((found.heading.clone(), child)),
            _ => find(child, found),
        }
    }
}

/// The cells of a table's rows, as text.
fn rows(table: &Element, out: &mut Vec<Vec<String>>) {
    for node in &table.children {
        let Node::Element(child) = node else { continue };
        match child.name.as_str() {
            "tr" => {
                let cell = |node: &Node| match node {
                    Node::Element(cell) => Some(text_of(&cell.children).trim().to_string()),
                    Node::Text(_) => None,
                };
                out.push(child.children.iter().filter_map(cell).collect());
            }
            _ => rows(child, out),
        }
    }
}

/// The grammar that a page defines, compared with what its other sections show of it.
pub fn of_page(page: &Element) -> Result<Option<Grammar>> {
    let mut found = Found::default();
    find(page, &mut found);
    let (whole, parts): (Vec<_>, Vec<_>) = found.blocks.iter().partition(|(heading, _)| heading == WHOLE);
    let [(_, whole)] = &whole[..] else {
        ensure!(whole.is_empty(), "`{WHOLE}` has {} grammars", whole.len());
        return Ok(None);
    };
    let syntactic = block(whole)?;
    let by_name: BTreeMap<&str, &Production> = syntactic.iter().map(|p| (p.name.as_str(), p)).collect();
    ensure!(by_name.len() == syntactic.len(), "a nonterminal has two productions");
    for (heading, part) in &parts {
        for production in block(part).with_context(|| format!("under {heading}"))? {
            let name = &production.name;
            let same = by_name.get(name.as_str()).is_some_and(|whole| **whole == production);
            ensure!(same, "|{name}| under {heading} is not the one of the whole grammar");
        }
    }
    let mut terminals = Vec::new();
    for (_, table) in found.tables.iter().filter(|(heading, _)| heading == WHOLE) {
        let mut cells = Vec::new();
        rows(table, &mut cells);
        for row in cells {
            let [name, equals, pattern] = &row[..] else {
                bail!("a row of the terminals has {} cells", row.len())
            };
            ensure!(equals == "=", "the terminal |{name}| {equals} …");
            terminals.push((name.clone(), terminal(name, pattern)?));
        }
    }
    let known =
        |name: &str| by_name.contains_key(name) || terminals.iter().any(|(terminal, _)| terminal == name);
    for production in &syntactic {
        for symbol in production.each().iter().flat_map(|alternative| &alternative.symbols) {
            if let Symbol::Nonterminal(name, _) = symbol {
                ensure!(
                    known(name),
                    "|{name}|, in the production of |{}|, has no production",
                    production.name
                );
            }
        }
    }
    Ok(Some(Grammar { syntactic, terminals }))
}

/// The module with a definition for each production, a table of all, and what the parser asks for: the terminals and the tokens.
pub fn module(grammar: &Grammar, title: &str, namespace: &str) -> Result<String> {
    let mut definitions = Definitions::new();
    for production in &grammar.syntactic {
        let code = lean::production(production, &lean::Named::new())?;
        code::define(&code::definition(&production.name), "Production", "", &code, &mut definitions);
    }
    let entry = |p: &Production| (p.name.clone(), atom(code::definition(&p.name)));
    let table = code::table(grammar.syntactic.iter().map(entry).collect());
    let doc = "Every production by its left-hand side.";
    code::define("productions", "NameMap Production", doc, &table, &mut definitions);
    let terminals = grammar
        .terminals
        .iter()
        .map(|(name, pattern)| code::apply("Prod.mk", vec![code::name(name), pattern.code()]));
    let doc = "The terminals that a regular expression matches, each with it.";
    code::define(
        "terminals",
        "List (Name × Web.Idl.Pattern)",
        doc,
        &Code::List(terminals.collect()),
        &mut definitions,
    );
    let mut tokens: Vec<&str> = Vec::new();
    for production in &grammar.syntactic {
        let Alternatives::Lines(lines) = &production.alternatives else { continue };
        for symbol in lines.iter().flat_map(|line| &line.symbols) {
            if let Symbol::Terminal(text) = symbol
                && !tokens.contains(&text.as_str())
            {
                tokens.push(text);
            }
        }
    }
    let tokens = Code::List(tokens.into_iter().map(code::code_points).collect());
    let doc = "The “other terminal symbols from the grammar”, which are written as they stand.";
    code::define("tokens", "List (List Nat)", doc, &tokens, &mut definitions);
    let imports =
        ["Ecma.Notation.Grammar", "Ecma.Notation.NameMap", "Web.Idl.Pattern"].map(str::to_string).to_vec();
    let doc = format!("The grammar of {title}: how an IDL fragment is written.");
    Ok(code::module(&Module { imports, doc, definitions, ..Module::default() }, namespace))
}

#[cfg(test)]
mod tests {
    use super::*;
    use notation::grammar;
    use notation::whatwg;

    const PAGE: &str = "<h2 id=names>Names</h2><pre class=grammar id=prod-Name><emu-nt><a href=#prod-Name>Name</a></emu-nt> ::
    <emu-t>const</emu-t> <emu-t class=regex><a href=#prod-word>word</a></emu-t>
    ε
</pre><h2 id=conventions>How it is written</h2><pre class=\"grammar no-index\"><emu-nt>Example</emu-nt> ::
    <emu-nt>Other</emu-nt>  // nothing
</pre><h2 id=idl-grammar>IDL grammar</h2><table class=\"data grammar\"><tbody><tr>
<td id=prod-word><emu-t class=regex>word</emu-t><td><code>=</code>
<td><code class=regex><span class=mute>/</span>[_-]?[a-z][^\"a-z]*<span class=mute>/</span></code></table>
<pre class=grammar><emu-nt id=index-prod-Name><a href=#index-prod-Name>Name</a></emu-nt> ::
    <emu-t>const</emu-t> <emu-t class=regex><a href=#prod-word>word</a></emu-t>
    ε

<emu-nt id=index-prod-Names><a href=#index-prod-Names>Names</a></emu-nt> ::
    <emu-nt><a href=#index-prod-Name>Name</a></emu-nt> <emu-t>;</emu-t>
</pre>";

    fn read(page: &str) -> Result<Grammar> {
        of_page(&whatwg::page(page).expect("a page")).map(|grammar| grammar.expect("it has a grammar"))
    }

    /// spec 020 FR2: the productions are those of the page, and a section that shows one otherwise is found. What the page shows to say how a
    /// grammar is written is none of it.
    #[test]
    fn the_grammar_of_a_page_is_read() {
        let found = read(PAGE).expect("the grammar is read");
        let shown = grammar::show_productions(&found.syntactic);
        assert_eq!(shown, ["Name :", "  `const` word", "  [empty]", "", "Names :", "  Name `;`"]);
        assert_eq!(found.terminals.iter().map(|(name, _)| name).collect::<Vec<_>>(), ["word"]);
        let other = PAGE.replacen("<emu-t>const</emu-t>", "<emu-t>static</emu-t>", 1);
        let error = read(&other).err().expect("it is refused");
        assert_eq!(error.to_string(), "|Name| under names is not the one of the whole grammar");
        let unknown =
            PAGE.replacen("<emu-nt><a href=#index-prod-Name>Name</a></emu-nt>", "<emu-nt>Nome</emu-nt>", 1);
        assert!(read(&unknown).err().expect("it is refused").to_string().contains("|Nome|"));
    }

    /// spec 020 FR2: a regular expression becomes the same one as data. What one is not made of here is refused.
    #[test]
    fn regular_expressions_are_data() {
        let read = |pattern: &str| terminal("t", pattern).expect("it reads");
        let one = |c: char| Pattern::Class(vec![(c.into(), c.into())]);
        let many = |one: Pattern| Pattern::Many(Box::new(one));
        assert_eq!(
            read("/a|b*c/"),
            Pattern::Either(vec![one('a'), Pattern::Sequence(vec![many(one('b')), one('c')])])
        );
        let digit = Pattern::Class(vec![(0x30, 0x39)]);
        assert_eq!(
            read("/-?[0-9]+/"),
            Pattern::Sequence(vec![Pattern::Optional(Box::new(one('-'))), digit.clone(), many(digit)])
        );
        assert_eq!(read("/[^\"a-z]/"), Pattern::Class(vec![(0, 0x21), (0x23, 0x60), (0x7B, LAST)]));
        let any = Pattern::Either(vec![Pattern::Class(vec![(0, 9), (0xB, LAST)]), one('\n')]);
        let comment =
            Pattern::Sequence(vec![one('/'), one('*'), Pattern::UpTo(Box::new(any), "*/".to_string())]);
        assert_eq!(read("/\\/\\*(.|\\n)*?\\*\\//"), comment);
        for wrong in ["/a*?/", "/a*?b?/", "/a+?b/", "/a{2}/", "/(a/", "/a)/", "a"] {
            assert!(terminal("t", wrong).is_err(), "{wrong}");
        }
    }
}
