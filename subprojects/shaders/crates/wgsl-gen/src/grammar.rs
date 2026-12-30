//! The rules of WGSL's grammar, in the notation of §1.2: a rule has alternatives, and what stands in one is a rule, a token or a group,
//! which can be optional (`?`) or be there several times (`*`, `+`).

use std::collections::BTreeMap;
use std::fmt;

use anyhow::{Context as _, Result, bail, ensure};
use notation::whatwg::{Element, Node};

use crate::page::{self, Block, words};
use crate::pattern::Pattern;

/// What stands in an alternative.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Item {
    /// Another rule, by its name.
    Rule(String),
    /// A token that is written as it is: `'if'`.
    Word(String),
    /// A token with a name for each of its uses, `_shift_left`, and those that only template lists have: `_template_args_start`.
    Named(String),
    /// A token that a pattern describes: `/[0-9]+/`.
    Pattern(Pattern),
    Group(Vec<Vec<Item>>),
    /// None or one.
    Optional(Box<Item>),
    /// None or more.
    Many(Box<Item>),
    /// One or more.
    Some(Box<Item>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rule {
    pub name: String,
    pub alternatives: Vec<Vec<Item>>,
    /// Whether a stroke stands before the first alternative too, as in the list of reserved words.
    has_first_stroke: bool,
}

/// What the markup of an alternative consists of.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Atom {
    Item(Item),
    /// `(`, `)`, `|`, `?`, `*` or `+`, which are signs of the notation where nothing else is around them.
    Sign(char),
}

/// A line of a rule as the page has it, without white space, and the alternatives in it.
#[derive(Clone, Debug)]
pub struct Line {
    pub words: String,
    pub alternatives: Vec<Vec<Item>>,
}

/// Read a rule, and its lines.
pub fn read(block: &Block) -> Result<(Rule, Vec<Line>)> {
    let mut name = String::new();
    let mut colon = String::new();
    let (mut lines, mut has_first_stroke): (Vec<Line>, _) = (Vec::new(), false);
    for node in &block.element.children {
        match node {
            Node::Text(text) => colon.push_str(text.trim()),
            Node::Element(child) if child.name == "dfn" => {
                name = words(&child.children);
                ensure!(child.attribute("id") == format!("syntax-{name}"), "the id of `{name}`");
            }
            Node::Element(child) if child.name == "p" => {
                let mut atoms = atoms(&child.children).with_context(|| format!("in the rule `{name}`"))?;
                let has_stroke = atoms.first() == Some(&Atom::Sign('|'));
                if has_stroke {
                    atoms.remove(0);
                }
                if lines.is_empty() {
                    has_first_stroke = has_stroke;
                } else {
                    ensure!(has_stroke, "two alternatives of `{name}` have no stroke between them");
                }
                let mut rest = atoms.as_slice();
                // An alternative can be on the same line as the one before it.
                let alternatives = choices(&mut rest).with_context(|| format!("in the rule `{name}`"))?;
                ensure!(rest.is_empty(), "`{name}`: nothing opens what `)` closes");
                lines.push(Line { words: page::squeezed(&words(&child.children)), alternatives });
            }
            Node::Element(child) => bail!("`{name}`: a rule has no <{}>", child.name),
        }
    }
    ensure!(!name.is_empty() && colon == ":" && !lines.is_empty(), "`{name}` is no rule");
    let alternatives = lines.iter().flat_map(|line| line.alternatives.clone()).collect();
    Ok((Rule { name, alternatives, has_first_stroke }, lines))
}

fn atoms(nodes: &[Node]) -> Result<Vec<Atom>> {
    let mut out = Vec::new();
    for node in nodes {
        match node {
            Node::Text(text) => {
                for c in text.chars().filter(|c| !c.is_whitespace()) {
                    ensure!("()|?*+".contains(c), "`{c}` is no sign of the notation");
                    out.push(Atom::Sign(c));
                }
            }
            Node::Element(child) if child.name == "span" && child.has_class("choice") => {
                let text = words(&child.children);
                ensure!(matches!(text.as_str(), "" | "|"), "`{text}` is no stroke");
                out.extend(text.chars().map(Atom::Sign));
            }
            Node::Element(child) if matches!(child.name.as_str(), "a" | "code") => {
                out.push(Atom::Item(item(child)?));
            }
            Node::Element(child) => bail!("an alternative has no <{}>", child.name),
        }
    }
    Ok(out)
}

/// A name or a token. Where the text has a link, its target has to say the same.
fn item(element: &Element) -> Result<Item> {
    let text = words(&element.children);
    let is_code = element.name == "code" || page::elements(element).any(|child| child.name == "code");
    let target = element.attribute("href").trim_start_matches('#');
    let is_link = element.name == "a";
    if let Some(word) = text.strip_prefix('\'').and_then(|rest| rest.strip_suffix('\'')) {
        ensure!(is_code && !word.is_empty(), "`{text}` is no token");
        ensure!(!is_link || target.starts_with("syntax_"), "`{text}` leads to {target}");
        return Ok(Item::Word(word.to_string()));
    }
    if text.starts_with('/') {
        ensure!(is_code && !is_link, "`{text}` is a link");
        return Ok(Item::Pattern(Pattern::read(&text)?));
    }
    ensure!(is_link, "`{text}` is neither a token nor the name of a rule");
    if target == format!("syntax_sym-{text}") {
        return Ok(Item::Named(text));
    }
    ensure!(target == format!("syntax-{text}"), "`{text}` leads to {target}");
    Ok(Item::Rule(text))
}

impl Rule {
    /// Read a rule that is printed as `Display` prints it, for the corrections. White space says nothing.
    pub fn parse(text: &str) -> Result<Rule> {
        let (name, rest) = text.trim().split_once(':').context("a rule has a colon")?;
        let mut atoms = Vec::new();
        for word in rest.split_whitespace() {
            let quoted = word
                .strip_prefix('\'')
                .and_then(|rest| rest.strip_suffix('\''))
                .filter(|word| !word.is_empty());
            let mut signs = word.chars();
            atoms.push(match (quoted, signs.next(), signs.next()) {
                (Some(word), ..) => Atom::Item(Item::Word(word.to_string())),
                (None, Some(sign), None) if "()|?*+".contains(sign) => Atom::Sign(sign),
                (None, Some('/'), _) => Atom::Item(Item::Pattern(Pattern::read(word)?)),
                (None, Some('_'), _) => Atom::Item(Item::Named(word.to_string())),
                (None, Some('a'..='z'), _) => Atom::Item(Item::Rule(word.to_string())),
                _ => bail!("`{word}` is no part of a rule"),
            });
        }
        let name = name.trim().to_string();
        ensure!(!name.is_empty() && !name.contains(char::is_whitespace), "`{name}` is no name of a rule");
        let mut rest = atoms.as_slice();
        let alternatives = choices(&mut rest).with_context(|| format!("in the rule `{name}`"))?;
        ensure!(rest.is_empty(), "`{name}`: nothing opens what `)` closes");
        Ok(Rule { name, alternatives, has_first_stroke: false })
    }
}

/// Alternatives up to the end or to a `)` that closes what is around them.
fn choices(rest: &mut &[Atom]) -> Result<Vec<Vec<Item>>> {
    let mut out = vec![vec![]];
    while let Some((first, after)) = rest.split_first() {
        if *first == Atom::Sign(')') {
            break;
        }
        *rest = after;
        let last = out.last_mut().context("an alternative")?;
        match first {
            Atom::Item(item) => last.push(item.clone()),
            Atom::Sign('(') => {
                let group = choices(rest)?;
                ensure!(rest.first() == Some(&Atom::Sign(')')), "nothing closes what `(` opens");
                *rest = &rest[1..];
                last.push(Item::Group(group));
            }
            Atom::Sign('|') => out.push(vec![]),
            Atom::Sign(sign) => {
                let item = last.pop().with_context(|| format!("nothing is before `{sign}`"))?;
                let item = Box::new(item);
                last.push(match sign {
                    '?' => Item::Optional(item),
                    '*' => Item::Many(item),
                    _ => Item::Some(item),
                });
            }
        }
    }
    ensure!(out.iter().all(|items| !items.is_empty()), "an alternative is empty");
    Ok(out)
}

impl fmt::Display for Item {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Item::Rule(name) | Item::Named(name) => write!(f, "{name}"),
            Item::Word(word) => write!(f, "'{word}'"),
            Item::Pattern(pattern) => write!(f, "{pattern}"),
            Item::Group(alternatives) => write!(f, "( {} )", shown(alternatives, " | ")),
            Item::Optional(item) => write!(f, "{item} ?"),
            Item::Many(item) => write!(f, "{item} *"),
            Item::Some(item) => write!(f, "{item} +"),
        }
    }
}

fn shown(alternatives: &[Vec<Item>], between: &str) -> String {
    let one = |items: &Vec<Item>| items.iter().map(Item::to_string).collect::<Vec<_>>().join(" ");
    alternatives.iter().map(one).collect::<Vec<_>>().join(between)
}

/// The rule as the text writes it, but for white space.
impl fmt::Display for Rule {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let first = if self.has_first_stroke { "| " } else { "" };
        write!(f, "{} :\n{first}{}", self.name, shown(&self.alternatives, "\n| "))
    }
}

impl Item {
    /// The items in this one, itself among them.
    pub fn each<'a>(&'a self, out: &mut Vec<&'a Item>) {
        out.push(self);
        match self {
            Item::Rule(_) | Item::Word(_) | Item::Named(_) | Item::Pattern(_) => {}
            Item::Group(alternatives) => alternatives.iter().flatten().for_each(|item| item.each(out)),
            Item::Optional(item) | Item::Many(item) | Item::Some(item) => item.each(out),
        }
    }
}

/// The grammar: its rules in the order of the text.
#[derive(Clone, Debug)]
pub struct Grammar {
    pub rules: Vec<Rule>,
}

impl Grammar {
    /// Put rules together. Every rule that one names has to be there once.
    pub fn new(rules: Vec<Rule>) -> Result<Grammar> {
        let mut places = BTreeMap::new();
        for rule in &rules {
            ensure!(places.insert(rule.name.as_str(), ()).is_none(), "two rules are called `{}`", rule.name);
        }
        for rule in &rules {
            for item in rule.items() {
                if let Item::Rule(name) = item {
                    ensure!(places.contains_key(name.as_str()), "`{}` names no rule: `{name}`", rule.name);
                }
            }
        }
        Ok(Grammar { rules })
    }
}

impl Rule {
    /// Every item in it, those of groups too.
    pub fn items(&self) -> Vec<&Item> {
        let mut out = Vec::new();
        self.alternatives.iter().flatten().for_each(|item| item.each(&mut out));
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::page::{Kind, Page, squeezed};

    fn rules(html: &str) -> Result<Vec<Rule>> {
        let page = Page::read(html)?;
        page.blocks()?.of(Kind::Rule).map(|block| Ok(read(&block)?.0)).collect()
    }

    const LIST: &str = "<div class=syntax> <dfn id=syntax-list>list</dfn> :\n <p><span class=choice></span> \
        <a href=#syntax-word>word</a> ( <a href='#syntax_sym-comma'><code>','</code></a> <a href=#syntax-word>word</a> | \
        <a href=#syntax_sym-_less_than>_less_than</a> ) * <a href='#syntax_sym-comma'><code>','</code></a> ?</p>\n\
        <p><span class=choice>|</span> <code>/[a-z]+/</code> <a href=#syntax-word>word</a> +</p></div>";

    /// spec 067 FR3: a rule is read with all signs of the notation, and printed as the text has it.
    #[test]
    fn a_rule_goes_around() {
        let rule = rules(LIST).unwrap().remove(0);
        let word = || Item::Rule("word".into());
        let comma = || Item::Word(",".into());
        assert_eq!(
            rule.alternatives[0],
            [
                word(),
                Item::Many(Box::new(Item::Group(vec![
                    vec![comma(), word()],
                    vec![Item::Named("_less_than".into())]
                ]))),
                Item::Optional(Box::new(comma())),
            ]
        );
        assert_eq!(rule.alternatives[1].len(), 2);
        assert_eq!(rule.to_string(), "list :\nword ( ',' word | _less_than ) * ',' ?\n| /[a-z]+/ word +");
        let page = Page::read(LIST).unwrap();
        let blocks = page.blocks().unwrap();
        let text = words(&blocks.of(Kind::Rule).next().unwrap().element.children);
        assert_eq!(squeezed(&rule.to_string()), squeezed(&text));
    }

    /// spec 067 FR3: what is no rule in the notation of §1.2 stops the reader.
    #[test]
    fn what_is_no_rule_is_refused() {
        for (from, to) in [
            ("( <a href='#syntax_sym", "<a href='#syntax_sym"),
            (") *", ""),
            ("_less_than</a> )", "_less_than</a> | )"),
            ("<a href=#syntax-word>word</a> (", "<a href=#syntax-other>word</a> ("),
            ("syntax-list", "syntax-last"),
            ("<span class=choice>|</span>", ""),
            ("<code>/[a-z]+/</code>", "<b>x</b>"),
            ("</dfn> :", "</dfn>"),
            ("word</a> +", "word</a> !"),
        ] {
            assert_eq!(LIST.matches(from).count(), 1, "{from}");
            assert!(rules(&LIST.replace(from, to)).is_err(), "{from}");
        }
    }

    /// spec 067 FR3: a grammar has every rule that it names, each once.
    #[test]
    fn a_grammar_is_whole() {
        let rule = rules(LIST).unwrap().remove(0);
        assert!(Grammar::new(vec![rule.clone()]).is_err());
        let word = Rule {
            name: "word".into(),
            alternatives: vec![vec![Item::Word("a".into())]],
            has_first_stroke: false,
        };
        assert!(Grammar::new(vec![rule.clone(), word.clone()]).is_ok());
        assert!(Grammar::new(vec![rule, word.clone(), word]).is_err());
    }
}
