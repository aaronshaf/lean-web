//! The grammars of UTS #35, in the notation that its Part 1 describes at `#EBNF`: the one of XML 1.0 (§6), with bounded repetitions, with white space between
//! brackets, and with `\` in front of a character that stands for itself. Three of its parts write it in three ways: in the tables of identifiers and of sets of
//! characters, in paragraphs with `:=` for units, and in preformatted blocks for plural rules.

use std::fmt;

use anyhow::{Context as _, Result, bail, ensure};

use crate::html::What;

/// What stands on the right side of a production, or in a part of it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Expression {
    /// `"root"`, with the quotation mark that the text has.
    Text(String, char),
    /// `[0-9 A-Z a-z]`
    Set(Set),
    Name(String),
    Sequence(Vec<Expression>),
    /// `a | b`
    Choice(Vec<Expression>),
    /// `a?`, `a*`, `a+` and `a{3,8}`: how often at least, and at most.
    Repeated(Box<Expression>, u32, Option<u32>),
}

/// `[…]`: what is in one of the items, or in none of them behind a `^`, and not in what is taken away, `[alphanum-[tTuUxX]]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Set {
    pub is_negated: bool,
    pub items: Vec<Item>,
    pub without: Option<Box<Set>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Item {
    Range(char, char),
    /// All characters that a production matches, by its name.
    Of(String),
    /// `[:Pat_WS:]`: all characters with a property of Unicode, by a name of it.
    Property(String),
    /// Another set in brackets.
    Inside(Set),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Production {
    pub name: String,
    /// The other names that the text gives it ("Also known as …").
    pub also: Vec<String>,
    pub right: Expression,
}

/// A production as it stands on a page: its names, its right side as it is written, and that in the notation, if it is. Some say in a remark where they are defined.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Written {
    pub name: String,
    pub also: Vec<String>,
    pub text: String,
    pub right: std::result::Result<Expression, String>,
}

/// How the headings of a table are that has productions: the first cell of a row is the name, and the second one the right side.
const TABLES: [&[&str]; 2] = [&["", "EBNF"], &["Symbol", "Expression"]];

/// The productions in a piece of a page; none when it is no grammar.
pub fn of_piece(what: &What) -> Result<Vec<Written>> {
    match what {
        What::Table(rows) => {
            let begins = |heading: &[&str], row: &[String]| {
                heading.iter().zip(row).all(|(own, cell)| *own == cell.trim())
            };
            let is_one = rows.first().is_some_and(|row| {
                TABLES.iter().any(|heading| row.len() >= heading.len() && begins(heading, row))
            });
            let of_row = |row: &Vec<String>| {
                let [name, right, ..] = &row[..] else { bail!("a row without a right side") };
                let (name, also) = names(name)?;
                Ok(Written {
                    right: right_side(right).map_err(|why| format!("{why:#}")),
                    text: right.clone(),
                    name,
                    also,
                })
            };
            if is_one { rows[1..].iter().map(of_row).collect() } else { Ok(Vec::new()) }
        }
        What::Block(block) => Ok(of_block(block)),
        What::Paragraph(text) => Ok(of_paragraph(text).into_iter().collect()),
    }
}

/// `ufield` and, on the next line, `(Also known as keyword)`.
fn names(cell: &str) -> Result<(String, Vec<String>)> {
    let words: Vec<&str> = cell.split(|c: char| !is_in_name(c)).filter(|word| !word.is_empty()).collect();
    let (first, rest) = words.split_first().context("a production without a name")?;
    let also = match rest {
        [] => &[],
        ["Also", "known", "as", others @ ..] => others,
        _ => bail!("`{cell}` is not how a production is named"),
    };
    Ok((first.to_string(), also.iter().map(|word| word.to_string()).collect()))
}

/// The productions of a block, if that is what is in it: `name = right side`, with the lines that go on indented. A name with a remark
/// instead of a right side is defined elsewhere.
fn of_block(block: &str) -> Vec<Written> {
    let mut parts: Vec<(String, String)> = Vec::new();
    for own in block.lines().filter(|own| !own.trim().is_empty()) {
        if own.starts_with(char::is_whitespace) {
            let Some((_, right)) = parts.last_mut() else { return Vec::new() };
            right.push('\n');
            right.push_str(own);
            continue;
        }
        // `<choice> = …` has its names in brackets.
        let bare = own.strip_prefix('<').unwrap_or(own);
        let end = bare.find(|c: char| !is_in_name(c)).unwrap_or(bare.len());
        let (name, rest) = bare.split_at(end);
        let rest = rest.strip_prefix('>').unwrap_or(rest).trim_start();
        if name.is_empty() || !(rest.starts_with('=') || rest.starts_with("//")) {
            return Vec::new();
        }
        parts.push((name.to_string(), rest.to_string()));
    }
    let mut found = Vec::new();
    for (name, right) in parts.into_iter().filter(|(_, right)| right.starts_with('=')) {
        // What is no production, but a line of a program: `value = lookup(P, …); …`.
        let bare = right.replace(['<', '>'], " ");
        let Ok(read) = right_side(&right).or_else(|_| right_side(&bare)) else { return Vec::new() };
        found.push(Written { name, also: Vec::new(), text: right, right: Ok(read) });
    }
    found
}

/// A name on a line of its own, and below it the right side: `per`, `:= "per"`. One of them on the page has no `:=`.
fn of_paragraph(text: &str) -> Option<Written> {
    let (name, right) = text.split_once('\n')?;
    let name = name.trim();
    if name.is_empty() || !name.chars().all(is_in_name) || right.trim().is_empty() {
        return None;
    }
    let read = right_side(right).map_err(|why| format!("{why:#}"));
    Some(Written { name: name.to_string(), also: Vec::new(), text: right.to_string(), right: read })
}

fn is_in_name(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_'
}

/// `= …` or `:= …`, and `;` at the end, which some have and some don't.
pub fn right_side(text: &str) -> Result<Expression> {
    let mut parser = Parser { rest: text };
    parser.skip();
    ensure!(parser.take(":=") || parser.take("="), "`=` is missing in front of `{}`", parser.rest.trim());
    let found = parser.choice()?;
    parser.take(";");
    parser.skip();
    ensure!(parser.rest.is_empty(), "`{}` is left over", parser.rest);
    Ok(found)
}

struct Parser<'a> {
    rest: &'a str,
}

impl Parser<'_> {
    fn skip(&mut self) {
        loop {
            self.rest = self.rest.trim_start();
            match self.rest.starts_with("//") {
                true => self.rest = self.rest.find('\n').map_or("", |end| &self.rest[end..]),
                false => return,
            }
        }
    }

    fn take(&mut self, token: &str) -> bool {
        self.skip();
        let rest = self.rest.strip_prefix(token);
        self.rest = rest.unwrap_or(self.rest);
        rest.is_some()
    }

    fn choice(&mut self) -> Result<Expression> {
        let mut all = vec![self.sequence()?];
        while self.take("|") {
            all.push(self.sequence()?);
        }
        Ok(if all.len() == 1 { all.remove(0) } else { Expression::Choice(all) })
    }

    fn sequence(&mut self) -> Result<Expression> {
        let mut all = Vec::new();
        loop {
            self.skip();
            match self.rest.chars().next() {
                None | Some('|' | ')' | ';' | ',') => break,
                Some(_) => all.push(self.repeated()?),
            }
        }
        match all.len() {
            0 => bail!("nothing is in front of `{}`", self.rest),
            1 => Ok(all.remove(0)),
            _ => Ok(Expression::Sequence(all)),
        }
    }

    fn repeated(&mut self) -> Result<Expression> {
        let one = self.one()?;
        let (least, most) = match self.rest.chars().next() {
            Some('?') => (0, Some(1)),
            Some('*') => (0, None),
            Some('+') => (1, None),
            Some('{') => {
                let (bounds, rest) = self.rest[1..].split_once('}').context("`{` without `}`")?;
                self.rest = rest;
                let number = |digits: &str| {
                    digits.trim().parse::<u32>().with_context(|| format!("`{digits}` is no number of times"))
                };
                let bounds = match bounds.split_once(',') {
                    None => (number(bounds)?, Some(number(bounds)?)),
                    Some((least, "")) => (number(least)?, None),
                    Some((least, most)) => (number(least)?, Some(number(most)?)),
                };
                return Ok(Expression::Repeated(Box::new(one), bounds.0, bounds.1));
            }
            _ => return Ok(one),
        };
        self.rest = &self.rest[1..];
        Ok(Expression::Repeated(Box::new(one), least, most))
    }

    fn one(&mut self) -> Result<Expression> {
        let first = self.rest.chars().next().context("something is missing at the end")?;
        match first {
            '(' => {
                self.rest = &self.rest[1..];
                let inside = self.choice()?;
                ensure!(self.take(")"), "`)` is missing in front of `{}`", self.rest);
                Ok(inside)
            }
            '"' | '\'' => {
                let (text, rest) = self.rest[1..].split_once(first).context("a text without an end")?;
                self.rest = rest;
                ensure!(!text.is_empty(), "a text of nothing");
                Ok(Expression::Text(text.to_string(), first))
            }
            '[' => Ok(Expression::Set(self.set()?)),
            _ if first.is_ascii_alphabetic() => {
                let end = self.rest.find(|c: char| !is_in_name(c)).unwrap_or(self.rest.len());
                let (name, rest) = self.rest.split_at(end);
                self.rest = rest;
                Ok(Expression::Name(name.to_string()))
            }
            _ => bail!("`{first}` begins nothing"),
        }
    }

    /// `[…]`. A name in brackets stands for the characters that its production matches.
    fn set(&mut self) -> Result<Set> {
        if let Some(rest) = self.rest.strip_prefix("[:") {
            let (name, rest) = rest.split_once(":]").context("a property without an end")?;
            ensure!(name.chars().all(is_in_name), "`{name}` is no name of a property");
            self.rest = rest;
            return Ok(Set {
                is_negated: false,
                items: vec![Item::Property(name.to_string())],
                without: None,
            });
        }
        self.rest = &self.rest[1..];
        let is_negated = self.rest.starts_with('^');
        self.rest = self.rest.strip_prefix('^').unwrap_or(self.rest);
        let (mut items, mut without) = (Vec::new(), None);
        loop {
            self.rest = self.rest.trim_start();
            if let Some(rest) = self.rest.strip_prefix(']') {
                self.rest = rest;
                ensure!(!items.is_empty(), "an empty set");
                return Ok(Set { is_negated, items, without });
            }
            ensure!(without.is_none(), "`{}` stands behind what is taken away", self.rest);
            if self.rest.starts_with("-[") {
                self.rest = &self.rest[1..];
                without = Some(Box::new(self.set()?));
                continue;
            }
            if self.rest.starts_with('[') {
                let inside = self.set()?;
                items.push(match &inside {
                    Set { is_negated: false, items, without: None }
                        if matches!(items[..], [Item::Property(_)]) =>
                    {
                        items[0].clone()
                    }
                    _ => Item::Inside(inside),
                });
                continue;
            }
            let end = self.rest.find(|c: char| !is_in_name(c)).unwrap_or(self.rest.len());
            // `[A-Z a-z]` and `[uU]` are of characters. Only a name is followed by what is taken away from it.
            if end > 1 && self.rest[end..].starts_with("-[") {
                items.push(Item::Of(self.rest[..end].to_string()));
                self.rest = &self.rest[end..];
                continue;
            }
            let from = self.character()?;
            let is_range = self.rest.starts_with('-') && !self.rest[1..].starts_with([']', '[']);
            let to = match is_range {
                true => {
                    self.rest = &self.rest[1..];
                    self.character()?
                }
                false => from,
            };
            ensure!(from <= to, "`{from}-{to}` has nothing in it");
            items.push(Item::Range(from, to));
        }
    }

    fn character(&mut self) -> Result<char> {
        let mut rest = self.rest.chars();
        let mut next = || rest.next().context("a set without an end");
        let first = next()?;
        if first != '\\' {
            self.rest = rest.as_str();
            return Ok(first);
        }
        let second = next()?;
        let digits = match second {
            'x' => 2,
            'u' => 4,
            'U' => 8,
            c => {
                self.rest = rest.as_str();
                return Ok(c);
            }
        };
        let number = rest.as_str().get(..digits).context("too few digits of a character")?;
        self.rest = &rest.as_str()[digits..];
        ensure!(!self.rest.starts_with(|c: char| c.is_ascii_hexdigit()), "too many digits behind `{number}`");
        let number = u32::from_str_radix(number, 16).with_context(|| format!("`{number}` is no number"))?;
        char::from_u32(number).with_context(|| format!("{number:X} is no character"))
    }
}

impl fmt::Display for Expression {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let inside = |one: &Expression, f: &mut fmt::Formatter<'_>| match one {
            Expression::Sequence(_) | Expression::Choice(_) => write!(f, "({one})"),
            _ => write!(f, "{one}"),
        };
        match self {
            Expression::Text(text, mark) => write!(f, "{mark}{text}{mark}"),
            Expression::Set(set) => write!(f, "{set}"),
            Expression::Name(name) => f.write_str(name),
            Expression::Sequence(all) => all.iter().enumerate().try_for_each(|(i, one)| {
                f.write_str(if i == 0 { "" } else { " " })?;
                inside(one, f)
            }),
            Expression::Choice(all) => all.iter().enumerate().try_for_each(|(i, one)| {
                f.write_str(if i == 0 { "" } else { " | " })?;
                match one {
                    Expression::Choice(_) => write!(f, "({one})"),
                    _ => write!(f, "{one}"),
                }
            }),
            Expression::Repeated(one, least, most) => {
                inside(one, f)?;
                match (least, most) {
                    (0, Some(1)) => f.write_str("?"),
                    (0, None) => f.write_str("*"),
                    (1, None) => f.write_str("+"),
                    (least, None) => write!(f, "{{{least},}}"),
                    (least, Some(most)) if least == most => write!(f, "{{{least}}}"),
                    (least, Some(most)) => write!(f, "{{{least},{most}}}"),
                }
            }
        }
    }
}

impl fmt::Display for Set {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let character = |c: char| match c {
            '\\' | '[' | ']' | '^' | '-' | ' ' => format!("\\{c}"),
            c => c.to_string(),
        };
        f.write_str(if self.is_negated { "[^" } else { "[" })?;
        for item in &self.items {
            match item {
                Item::Range(from, to) if from == to => f.write_str(&character(*from))?,
                Item::Range(from, to) => write!(f, "{}-{}", character(*from), character(*to))?,
                Item::Of(name) => f.write_str(name)?,
                Item::Property(name) => write!(f, "[:{name}:]")?,
                Item::Inside(set) => write!(f, "{set}")?,
            }
        }
        if let Some(without) = &self.without {
            write!(f, "-{without}")?;
        }
        f.write_str("]")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 017 FR3: every form of the notation is read, and what is read says the same again.
    #[test]
    fn the_notation_is_read() {
        let same = |text: &str| {
            right_side(&format!("= {text}")).map(|right| right.to_string()).map_err(|why| format!("{why:#}"))
        };
        for text in [
            "\"hat\" | (lid (sep cap)? | cap) (sep brim)* ",
            "cap{2,3} | cap{5,} | cap{4}",
            "[0-9A-Za-z]+",
            "sep [caps-[tT]]",
            "[^\\^\\-[:Pat_WS:]] | '\\' hat",
            "[[:XID_Start:]]",
        ] {
            assert_eq!(same(text).as_deref(), Ok(text.trim()), "{text}");
        }
        assert_eq!(same("[\\u0041-\\U00000043 \\x44]").as_deref(), Ok("[A-CD]"));
        assert_eq!(
            right_side(":= hat // a remark\n | cap").map(|right| right.to_string()).ok().as_deref(),
            Some("hat | cap")
        );
        for wrong in ["", "hat )", "[z-a]", "hat, cap", "[:hat", "(hat", "@", "1[0-5]", "[\\U000000041]"] {
            assert!(same(wrong).is_err(), "{wrong}");
        }
    }

    /// spec 017 FR3: productions stand in tables, in blocks and in paragraphs, and a block of a program is none.
    #[test]
    fn productions_are_found() {
        let table = |rows: &[&[&str]]| {
            What::Table(rows.iter().map(|row| row.iter().map(|cell| cell.to_string()).collect()).collect())
        };
        let found =
            of_piece(&table(&[&["", "EBNF", "x"], &["hat\n(Also known as cap)", "= \"h\" ;", ""]])).unwrap();
        assert_eq!((found[0].name.as_str(), &found[0].also[..]), ("hat", &["cap".to_string()][..]));
        assert_eq!(of_piece(&table(&[&["Hat", "EBNF of it"], &["a", "= b"]])).unwrap(), []);
        let block = |text: &str| of_piece(&What::Block(text.to_string())).unwrap().len();
        assert_eq!(block("hat = 'h'\n    | cap\ncap // as below\nlid = '='"), 2);
        assert_eq!(block("<hat> = <cap> '|'\n"), 1);
        assert_eq!(block("value = lookup(P, a-b); return value;"), 0);
        let paragraph = |text: &str| of_piece(&What::Paragraph(text.to_string())).unwrap();
        assert!(paragraph("hat\n:= \"h\"\n | cap")[0].right.is_ok());
        assert!(paragraph("hat\n cap lid")[0].right.is_err());
        assert_eq!(paragraph("A hat is\nworn."), []);
    }
}
