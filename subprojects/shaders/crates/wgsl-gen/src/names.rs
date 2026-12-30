//! The lists of words that the grammar needs: the keywords (§16.1), the syntactic tokens (§16.3), the names that depend on where they
//! stand (§3.8), and the characters between tokens (§3.2).

use std::collections::BTreeSet;

use anyhow::{Context as _, Result, ensure};
use notation::whatwg::Element;

use crate::grammar::{Grammar, Item};
use crate::page::{Block, Blocks, Kind, elements, squeezed, words};

/// A syntactic token: a sequence of signs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sign {
    /// What the text calls it: `less_than`.
    pub id: String,
    pub text: String,
    /// The name with which the grammar means it where template lists have to be told from operators: `_greater_than`.
    pub name: Option<String>,
    /// Whether the text says `Code points` of it.
    is_plural: bool,
}

/// A token that only stands at the ends of a template list, or for nothing at all.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Marker {
    pub name: String,
    /// The sign that it is in the source.
    pub text: Option<String>,
    /// What the text says of it besides.
    says: Vec<String>,
}

/// A list of names that are no keywords and mean something in one place only: the names of attributes, of built-in values.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Names {
    /// The section that has the list, and its number there: `attribute-names/1`.
    pub place: String,
    pub names: Vec<String>,
}

/// A code point that the text names.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Point {
    pub name: String,
    pub value: char,
}

#[derive(Clone, Debug)]
pub struct Tokens {
    pub keywords: Vec<String>,
    pub reserved: Vec<String>,
    pub signs: Vec<Sign>,
    pub markers: Vec<Marker>,
    pub names: Vec<Names>,
    pub blankspace: Vec<Point>,
}

/// The items of a list, each with its words and its element.
fn items<'a>(block: &Block<'a>) -> impl Iterator<Item = (String, &'a Element)> {
    let items = elements(block.element).filter(|child| child.name == "li");
    items.map(|item| (words(&item.children), item))
}

/// What the text calls a token: `syntax_sym-less_than` is `less_than`.
fn id(item: &Element) -> String {
    let mut open = vec![item];
    while let Some(element) = open.pop() {
        if let Some(id) =
            element.attribute("id").strip_prefix("syntax_sym-").filter(|_| element.name == "dfn")
        {
            return id.to_string();
        }
        // The first one in the order of the page.
        open.extend(elements(element).collect::<Vec<_>>().into_iter().rev());
    }
    String::new()
}

/// What is between two quotation marks: `'if'`.
fn quoted(text: &str) -> Option<&str> {
    text.strip_prefix('\'')?.strip_suffix('\'').filter(|text| !text.is_empty())
}

fn point(text: &str) -> Result<char> {
    let digits = text.strip_prefix("U+").with_context(|| format!("`{text}` is no code point"))?;
    let value = u32::from_str_radix(digits, 16).with_context(|| format!("`{text}` is no code point"))?;
    char::from_u32(value).with_context(|| format!("`{text}` is no character"))
}

impl Sign {
    fn read(text: &str, id: &str) -> Result<Sign> {
        let (first, rest) = text.split_once(" (Code point").context("a token without its code points")?;
        let own = quoted(first).with_context(|| format!("`{first}` is no token"))?;
        let is_plural = rest.starts_with('s');
        let rest = rest.trim_start_matches('s').strip_prefix(": ").context("a colon after `Code point`")?;
        let (points, rest) = rest.split_once(')').context("the code points have no end")?;
        let points = points.split(' ').map(point).collect::<Result<String>>()?;
        ensure!(points == own, "`{own}` has other code points: {points}");
        let name = match rest.strip_prefix(" (also ") {
            Some(rest) => Some(
                rest.strip_suffix(" for template disambiguation)").context("the other name of a token")?,
            ),
            None => None,
        };
        ensure!(name.is_some() || rest.is_empty(), "`{own}` has more: {rest}");
        Ok(Sign { id: id.to_string(), text: own.to_string(), name: name.map(str::to_string), is_plural })
    }

    pub fn shown(&self) -> String {
        let points: Vec<String> = self.text.chars().map(|c| format!("U+{:04X}", u32::from(c))).collect();
        let s = if self.is_plural { "s" } else { "" };
        let name = self.name.as_ref();
        let name = name.map_or(String::new(), |name| format!(" (also {name} for template disambiguation)"));
        format!("'{}' (Code point{s}: {}){name}", self.text, points.join(" "))
    }
}

impl Marker {
    fn read(text: &str) -> Result<Marker> {
        let mut lines = text.lines();
        let name = lines.next().filter(|name| name.starts_with('_')).context("a token has a name")?;
        let is = lines.next().and_then(|line| line.strip_prefix("Text: ")).context("a token has a text")?;
        let sign = match is {
            "None" => None,
            is => Some(Sign::read(is, "")?.text),
        };
        Ok(Marker { name: name.to_string(), text: sign, says: lines.map(str::to_string).collect() })
    }

    pub fn shown(&self) -> String {
        let is = self.text.as_ref().map_or("None".to_string(), |text| {
            Sign { id: String::new(), text: text.clone(), name: None, is_plural: text.len() > 1 }.shown()
        });
        [&[self.name.clone(), format!("Text: {is}")], self.says.as_slice()].concat().join("\n")
    }
}

impl Tokens {
    pub fn read(blocks: &Blocks, reserved: &crate::grammar::Rule) -> Result<Tokens> {
        // The list of a section that a sentence introduces.
        let list = |section: &str, before: &str| -> Result<Vec<(String, String)>> {
            let mut lists =
                blocks.of(Kind::List).filter(|b| b.section.id == section && b.before.ends_with(before));
            let first = lists.next().with_context(|| format!("no list in {section} after `{before}`"))?;
            ensure!(lists.next().is_none(), "two lists in {section} after `{before}`");
            Ok(items(&first).map(|(text, item)| (text, id(item))).collect())
        };
        let words_of = |all: Vec<(String, String)>| all.into_iter().map(|(text, _)| text).collect::<Vec<_>>();
        let keywords = words_of(list("keyword-summary", "")?);
        let is_word = |c: char| c.is_ascii_lowercase() || c == '_';
        ensure!(
            keywords.iter().all(|word| !word.is_empty() && word.chars().all(is_word)),
            "a keyword is a word"
        );
        let (mut signs, mut markers) = (Vec::new(), Vec::new());
        for (text, id) in list("syntactic-tokens", "The syntactic tokens are:")? {
            match text.starts_with('\'') {
                true => {
                    let sign = Sign::read(&text, &id).with_context(|| format!("in `{text}`"))?;
                    ensure!(
                        squeezed(&sign.shown()) == squeezed(&text),
                        "`{text}` is printed as `{}`",
                        sign.shown()
                    );
                    signs.push(sign);
                }
                false => {
                    let marker = Marker::read(&text).with_context(|| format!("in `{text}`"))?;
                    ensure!(
                        squeezed(&marker.shown()) == squeezed(&text),
                        "`{text}` is printed as `{}`",
                        marker.shown()
                    );
                    markers.push(marker);
                }
            }
        }
        let word = |alternative: &Vec<Item>| match alternative.as_slice() {
            [Item::Word(word)] => Ok(word.clone()),
            _ => anyhow::bail!("a reserved word is one word"),
        };
        let mut names = Vec::new();
        for block in blocks.of(Kind::List).filter(|block| block.section.number.starts_with("3.8.")) {
            let all: Vec<String> = items(&block).map(|(text, _)| text).collect();
            let all = all.iter().map(|text| quoted(text).map(str::to_string));
            let all: Option<Vec<String>> = all.collect();
            let all =
                all.with_context(|| format!("a list of §{} has something else", block.section.number))?;
            names.push(Names { place: format!("{}/{}", block.section.id, block.number), names: all });
        }
        let mut blankspace = Vec::new();
        for (text, _) in list("blankspace-and-line-breaks", "the set of code points in Pattern_White_Space:")?
        {
            let (name, rest) = text.split_once(" (").context("a code point has a name")?;
            let value = point(rest.strip_suffix(')').context("a code point in parentheses")?)?;
            blankspace.push(Point { name: name.to_string(), value });
        }
        Ok(Tokens {
            keywords,
            reserved: reserved.alternatives.iter().map(word).collect::<Result<_>>()?,
            signs,
            markers,
            names,
            blankspace,
        })
    }

    /// Every token that the grammar names is in one of the lists, and what a list calls a token, the grammar has: a keyword or a sign
    /// that no rule has would be a token that nothing can use.
    pub fn check(&self, grammar: &Grammar) -> Result<()> {
        let items = || grammar.rules.iter().flat_map(|rule| rule.items());
        let written: BTreeSet<&str> = items()
            .filter_map(|item| if let Item::Word(word) = item { Some(word.as_str()) } else { None })
            .collect();
        let named: BTreeSet<&str> = items()
            .filter_map(|item| if let Item::Named(name) = item { Some(name.as_str()) } else { None })
            .collect();
        let names: BTreeSet<&str> =
            self.names.iter().flat_map(|list| &list.names).map(String::as_str).collect();
        let is_known = |word: &str| {
            self.keywords.iter().any(|k| k == word)
                || self.signs.iter().any(|s| s.text == word)
                || names.contains(word)
        };
        for word in &written {
            ensure!(is_known(word), "no list has the token '{word}'");
            ensure!(!self.reserved.iter().any(|r| r == word), "the reserved word {word} is a token");
        }
        let other: BTreeSet<&str> = self.signs.iter().filter_map(|sign| sign.name.as_deref()).collect();
        let markers: BTreeSet<&str> = self.markers.iter().map(|marker| marker.name.as_str()).collect();
        for name in &named {
            ensure!(other.contains(name) || markers.contains(name), "no list has the token {name}");
        }
        for keyword in &self.keywords {
            ensure!(written.contains(keyword.as_str()), "no rule has the keyword {keyword}");
        }
        for sign in &self.signs {
            let is_used = written.contains(sign.text.as_str())
                || sign.name.as_deref().is_some_and(|n| named.contains(n));
            ensure!(is_used, "no rule has '{}'", sign.text);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::grammar::Rule;

    /// spec 067 FR3: a token is read with its code points and its other name, and printed as the text has it.
    #[test]
    fn a_sign_goes_around() {
        for text in [
            "'>>=' (Code points: U+003E U+003E U+003D) (also _shift_right_assign for template disambiguation)",
            "'@' (Code point: U+0040)",
        ] {
            assert_eq!(Sign::read(text, "x").unwrap().shown(), text);
        }
        let sign = Sign::read(
            "'>=' (Code points: U+003E U+003D) (also _greater_than_equal for template disambiguation)",
            "greater_than_equal",
        )
        .unwrap();
        assert_eq!(
            (sign.id.as_str(), sign.text.as_str(), sign.name.as_deref()),
            ("greater_than_equal", ">=", Some("_greater_than_equal"))
        );
        for text in [
            "'@' (Code point: U+0041)",
            "@ (Code point: U+0040)",
            "'@'",
            "'@' (Code point: 40)",
            "'@' (Code point: U+0040) more",
        ] {
            assert!(Sign::read(text, "x").is_err(), "{text}");
        }
    }

    /// spec 067 FR3: a token of template lists has a name, and a sign or nothing that it looks like.
    #[test]
    fn a_marker_goes_around() {
        let texts = [
            "_args_end\nText: '>' (Code point: U+003E)\nIt ends a list.",
            "_disambiguate_template\nText: None",
        ];
        let markers = texts.map(|text| Marker::read(text).unwrap());
        assert_eq!(markers.each_ref().map(Marker::shown), texts);
        assert_eq!(markers.map(|marker| marker.text), [Some(">".to_string()), None]);
        assert!(Marker::read("args\nText: None").is_err() && Marker::read("_args\nNone").is_err());
    }

    /// spec 067 FR3: the tokens of the grammar are those of the lists, and no list has one that the grammar does not use.
    #[test]
    fn tokens_and_lists_are_the_same() {
        let sign = |text: &str, name: Option<&str>| Sign {
            id: "x".into(),
            text: text.into(),
            name: name.map(str::to_string),
            is_plural: false,
        };
        let tokens = Tokens {
            keywords: vec!["if".into()],
            reserved: vec!["goto".into()],
            signs: vec![sign("@", None), sign(">", Some("_greater_than"))],
            markers: vec![Marker { name: "_start".into(), text: Some("<".into()), says: vec![] }],
            names: vec![Names { place: "a/1".into(), names: vec!["align".into()] }],
            blankspace: vec![],
        };
        let check = |rule: &str| tokens.check(&Grammar::new(vec![Rule::parse(rule).unwrap()]).unwrap());
        assert!(check("a : 'if' '@' _greater_than _start 'align'").is_ok());
        for rule in [
            "a : '@' _greater_than",
            "a : 'if' _greater_than",
            "a : 'if' '@'",
            "a : 'if' '@' _greater_than 'other'",
            "a : 'if' '@' _greater_than _other",
            "a : 'if' '@' _greater_than 'goto'",
        ] {
            assert!(check(rule).is_err(), "{rule}");
        }
    }
}
