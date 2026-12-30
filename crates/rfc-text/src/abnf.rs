//! Rules of grammars in ABNF (RFC 5234), with the strings of RFC 7405 and the lists of RFC 9110, 5.6.1:
//!
//! ```text
//! media-type = type "/" subtype parameters
//! Accept     = #( media-range [ weight ] )
//! ```
//!
//! Two older forms are read too: `|` for `/`, as RFC 2616 had it, and `<label> ::= …` (RFC 1035, 2.3.1). What is read is printed again, word by
//! word, and that has to be the text.

use std::ops::Range;

use anyhow::{Context as _, Result, bail, ensure};

use crate::pages::{Paragraph, indentation};

/// How often an element is there.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Count {
    /// `3DIGIT`
    Exactly(u64),
    /// `*tchar`, `1*DIGIT`, `0*3DIGIT`
    Times(Option<u64>, Option<u64>),
    /// `#element`, `1#element`: a list with commas between its elements.
    List(Option<u64>, Option<u64>),
}

/// The base of a number: `%b`, `%d`, `%x`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Base {
    Binary,
    Decimal,
    Hex,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Element {
    /// `token`
    Rule(String),
    /// `( token / quoted-string )`
    Group(Choice),
    /// `[ weight ]`
    Optional(Choice),
    /// `"abc"`, and with its mark `%s"abc"` or `%i"abc"`.
    Text(Option<char>, String),
    /// `%x0D.0A`: one number, or several one after the other, as the text writes them.
    Values(Base, Vec<String>),
    /// `%x30-39`
    Range(Base, String, String),
    /// `"A".."Z"`, as RFC 2978 has it.
    Letters(String, String),
    /// `<host, see [URI], Section 3.2.2>`: what the notation leaves to words.
    Said(String),
}

/// An element, and how often it is there where that is not once.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Part {
    pub count: Option<Count>,
    pub element: Element,
}

/// Elements one after the other.
pub type Sequence = Vec<Part>;

/// `a / b c`: one sequence of several, and whether the text has `|` between them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Choice {
    pub all: Vec<Sequence>,
    pub has_bars: bool,
}

/// What stands between the name of a rule and its elements.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sign {
    /// `=`
    Is,
    /// `=/`: it adds to what the name is already.
    Adds,
    /// `::=`, with the name in angles.
    Older,
}

/// `name = elements`
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rule {
    pub name: String,
    pub sign: Sign,
    pub is: Choice,
    /// The lines of the text, without the spaces that all of them begin with.
    pub lines: Vec<String>,
    /// The errata whose words are in these lines.
    pub errata: Vec<u32>,
}

/// A piece of a rule as the text writes it.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Token {
    Name(String),
    Count(Count),
    Text(Option<char>, String),
    Numbers(Element),
    Said(String),
    /// `(`, `)`, `[`, `]`, `/`, `|`
    Sign(char),
}

impl Base {
    fn of(letter: char) -> Option<Base> {
        Some(match letter.to_ascii_lowercase() {
            'b' => Base::Binary,
            'd' => Base::Decimal,
            'x' => Base::Hex,
            _ => return None,
        })
    }

    fn letter(self) -> char {
        match self {
            Base::Binary => 'b',
            Base::Decimal => 'd',
            Base::Hex => 'x',
        }
    }

    pub fn number(self, digits: &str) -> Result<u64> {
        let radix = match self {
            Base::Binary => 2,
            Base::Decimal => 10,
            Base::Hex => 16,
        };
        u64::from_str_radix(digits, radix).with_context(|| format!("`{digits}` is no number"))
    }
}

impl Count {
    fn print(self) -> String {
        let end = |own: Option<u64>| own.map_or(String::new(), |own| own.to_string());
        match self {
            Count::Exactly(own) => own.to_string(),
            Count::Times(least, most) => format!("{}*{}", end(least), end(most)),
            Count::List(least, most) => format!("{}#{}", end(least), end(most)),
        }
    }
}

impl Element {
    fn print(&self) -> String {
        match self {
            Element::Rule(name) => name.clone(),
            Element::Group(own) => format!("( {} )", own.print()),
            Element::Optional(own) => format!("[ {} ]", own.print()),
            Element::Text(mark, own) => {
                format!("{}\"{own}\"", mark.map_or(String::new(), |mark| format!("%{mark}")))
            }
            Element::Values(base, own) => format!("%{}{}", base.letter(), own.join(".")),
            Element::Range(base, first, last) => format!("%{}{first}-{last}", base.letter()),
            Element::Letters(first, last) => format!("\"{first}\"..\"{last}\""),
            Element::Said(own) => format!("<{own}>"),
        }
    }
}

impl Choice {
    /// Elements in one line: `element *( OWS "," OWS element )`.
    pub fn read(text: &str) -> Result<Choice> {
        let tokens = tokens(text)?;
        let mut at = 0;
        let is = choice(&tokens, &mut at)?;
        ensure!(at == tokens.len(), "nothing can stand before `{}`", shown(&tokens[at..]));
        ensure!(is.print() == shown(&tokens), "it was read as `{}`", is.print());
        Ok(is)
    }

    pub fn print(&self) -> String {
        let part = |part: &Part| part.count.map_or(String::new(), Count::print) + &part.element.print();
        let sequence = |own: &Sequence| own.iter().map(part).collect::<Vec<_>>().join(" ");
        self.all.iter().map(sequence).collect::<Vec<_>>().join(if self.has_bars { " | " } else { " / " })
    }

    /// Every element of it, and those inside of them.
    pub fn elements(&self) -> Vec<&Element> {
        let mut found = Vec::new();
        for part in self.all.iter().flatten() {
            found.push(&part.element);
            if let Element::Group(own) | Element::Optional(own) = &part.element {
                found.extend(own.elements());
            }
        }
        found
    }
}

impl Rule {
    /// `token = 1*tchar`, with one space between its words.
    pub fn print(&self) -> String {
        let (name, is) = (&self.name, self.is.print());
        match self.sign {
            Sign::Is => format!("{name} = {is}"),
            Sign::Adds => format!("{name} =/ {is}"),
            Sign::Older => format!("<{name}> ::= {is}"),
        }
    }
}

/// The name of a rule that begins in this line, its sign, and what stands behind that.
fn beginning(line: &str) -> Option<(&str, Sign, &str)> {
    let line = line.trim_start();
    if let Some((name, rest)) = line.strip_prefix('<').and_then(|rest| rest.split_once('>')) {
        return Some((name, Sign::Older, rest.trim_start().strip_prefix("::=")?));
    }
    let end = line.find(|c: char| !(c.is_ascii_alphanumeric() || c == '-')).unwrap_or(line.len());
    let (name, rest) = line.split_at(end);
    let rest = rest.trim_start().strip_prefix('=')?;
    let (sign, rest) = rest.strip_prefix('/').map_or((Sign::Is, rest), |rest| (Sign::Adds, rest));
    let is_rule = name.starts_with(|c: char| c.is_ascii_alphabetic())
        && (rest.is_empty() || rest.starts_with([' ', '"', '%', '(', '[', '*', '#', '<']));
    is_rule.then_some((name, sign, rest))
}

/// Whether a rule begins in this line.
pub fn begins(line: &str) -> bool {
    beginning(line).is_some()
}

/// Whether a place of a line is in a comment.
pub fn is_comment(line: &str, column: usize) -> bool {
    without_comment(line).len() <= column
}

/// The lines of a rule, and whether it goes on behind them.
struct Lines<'a>(Vec<&'a str>);

impl Lines<'_> {
    /// What the rule is, without comments, in one line.
    fn text(&self) -> String {
        let rest = beginning(self.0[0]).map_or("", |(.., rest)| rest);
        let own =
            [rest].into_iter().chain(self.0[1..].iter().copied()).map(|line| without_comment(line).trim());
        own.filter(|line| !line.is_empty()).collect::<Vec<_>>().join(" ")
    }

    fn goes_on(&self) -> bool {
        let text = self.text();
        text.is_empty() || text.ends_with(['/', '|']) && !self.ends_with_nothing()
    }

    /// Whether the last of its elements is none at all, which only a comment can say: `/ ; empty`.
    fn ends_with_nothing(&self) -> bool {
        let last = self.0.last().map_or("", |line| line.trim());
        last.starts_with(['/', '|'])
            && last[1..].trim_start().strip_prefix(';').is_some_and(|own| own.trim() == "empty")
    }

    fn rule(&self) -> Result<Rule> {
        let (name, sign, _) = beginning(self.0[0]).context("no rule begins here")?;
        let text = self.text();
        let read = || {
            if self.ends_with_nothing() {
                let mut own = Choice::read(&text[..text.len() - 1])?;
                own.all.push(Vec::new());
                Ok(own)
            } else {
                Choice::read(&text)
            }
        };
        // The older form can say in words what a rule is: `<digit> ::= any one of the ten digits 0 through 9`.
        let is_said = sign == Sign::Older && text.starts_with(|c: char| c.is_ascii_alphabetic());
        let is = if is_said {
            let element = Element::Said(text.clone());
            Choice { all: vec![vec![Part { count: None, element }]], has_bars: false }
        } else {
            read().with_context(|| format!("`{name} = {text}`"))?
        };
        let left = self.0.iter().map(|line| indentation(line)).min().unwrap_or(0);
        let lines = self.0.iter().map(|line| line[left..].trim_end().to_string()).collect();
        Ok(Rule { name: name.to_string(), sign, is, lines, errata: Vec::new() })
    }
}

/// Rules that stand together.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rules {
    pub all: Vec<Rule>,
    /// How many paragraphs have them: a rule can go on behind an empty line.
    pub count: usize,
    /// Which lines of the first one are of them.
    pub lines: Range<usize>,
}

/// The rules that begin in the first of these paragraphs, if one does. There can be comments above them, and a line that stands further to the
/// left; behind them only sentences.
pub fn rules(paragraphs: &[Paragraph]) -> Option<Result<Rules>> {
    let lines = &paragraphs.first()?.lines;
    let is_comment = |line: &str| line.trim_start().starts_with(';');
    let first = lines.iter().position(|line| beginning(line).is_some())?;
    let left = indentation(&lines[first]);
    let is_above = |line: &String| is_comment(line) || indentation(line) < left;
    if !lines[..first].iter().all(is_above) {
        return None;
    }
    let mut all: Vec<Lines> = Vec::new();
    let mut count = 1;
    let mut rest: Option<usize> = None;
    for (n, line) in lines.iter().enumerate().skip(first) {
        match all.last_mut() {
            // The older form goes on in the same column.
            Some(own)
                if indentation(line) > left
                    || is_comment(line)
                    || own.0[0].trim_start().starts_with('<') && beginning(line).is_none() =>
            {
                own.0.push(line);
            }
            _ if beginning(line).is_some() => all.push(Lines(vec![line])),
            _ => {
                rest = Some(n);
                break;
            }
        }
    }
    let last = all.last_mut()?;
    while rest.is_none()
        && last.goes_on()
        && let Some(next) = paragraphs.get(count)
        && next.lines.iter().all(|line| indentation(line) > left)
    {
        last.0.extend(next.lines.iter().map(String::as_str));
        count += 1;
    }
    let read = || {
        if let Some(rest) = rest {
            let is_prose = Paragraph::of(lines[rest..].to_vec()).is_prose();
            ensure!(is_prose, "`{}` is no rule", lines[rest].trim());
        }
        let all = all.iter().map(Lines::rule).collect::<Result<_>>()?;
        Ok(Rules { all, count, lines: first..rest.unwrap_or(lines.len()) })
    };
    Some(read())
}

/// A line without the comment behind `;`, which is none inside of a string or of angles.
fn without_comment(line: &str) -> &str {
    let (mut is_text, mut is_said) = (false, false);
    for (i, c) in line.char_indices() {
        match c {
            '"' if !is_said => is_text = !is_text,
            '<' if !is_text => is_said = true,
            '>' if !is_text => is_said = false,
            ';' if !is_text && !is_said => return &line[..i],
            _ => {}
        }
    }
    line
}

fn shown(tokens: &[Token]) -> String {
    let mut out = String::new();
    for token in tokens {
        let is_behind_a_count = out.ends_with('\u{0}');
        if is_behind_a_count {
            out.pop();
        } else if !out.is_empty() {
            out.push(' ');
        }
        match token {
            Token::Name(own) => out += own,
            Token::Count(own) => {
                out += &own.print();
                out.push('\u{0}');
            }
            Token::Text(mark, own) => out += &Element::Text(*mark, own.clone()).print(),
            Token::Numbers(own) => out += &own.print(),
            Token::Said(own) => out += &format!("<{own}>"),
            Token::Sign(own) => out.push(*own),
        }
    }
    out.trim_end_matches('\u{0}').to_string()
}

fn tokens(text: &str) -> Result<Vec<Token>> {
    let mut found = Vec::new();
    let mut rest = text.trim_start();
    // Nothing can stand between a count and its element.
    let mut is_counted = false;
    while let Some(first) = rest.chars().next() {
        let (token, length) = match first {
            '(' | ')' | '[' | ']' | '/' | '|' => (Token::Sign(first), 1),
            '"' => {
                let end = rest[1..].find('"').with_context(|| format!("no end of `{rest}`"))?;
                let own = rest[1..=end].to_string();
                let last =
                    rest[end + 2..].strip_prefix("..\"").and_then(|last| Some(&last[..last.find('"')?]));
                match last {
                    Some(last) => {
                        (Token::Numbers(Element::Letters(own, last.to_string())), end + 2 + last.len() + 4)
                    }
                    None => (Token::Text(None, own), end + 2),
                }
            }
            '<' => {
                let end = rest.find('>').with_context(|| format!("no end of `{rest}`"))?;
                (Token::Said(rest[1..end].to_string()), end + 1)
            }
            '%' => number(rest)?,
            '0'..='9' | '*' | '#' => count(rest)?,
            _ if first.is_ascii_alphabetic() => {
                let end = rest.find(|c: char| !(c.is_ascii_alphanumeric() || c == '-')).unwrap_or(rest.len());
                (Token::Name(rest[..end].to_string()), end)
            }
            _ => bail!("`{rest}` is no element"),
        };
        let is_element = !matches!(token, Token::Sign(')' | ']' | '/' | '|') | Token::Count(_));
        ensure!(!is_counted || is_element, "a number of times belongs to no element before `{rest}`");
        is_counted = matches!(token, Token::Count(_));
        let is_word = matches!(token, Token::Name(_) | Token::Text(..) | Token::Numbers(_));
        found.push(token);
        let behind = &rest[length..];
        rest = behind.trim_start();
        ensure!(!is_counted || behind.len() == rest.len(), "a number of times stands apart before `{rest}`");
        // `H(data)` is a function, and none of these is one: "1*c-wsp" stands between two elements (RFC 5234, 4).
        let is_apart =
            behind.len() != rest.len() || behind.is_empty() || behind.starts_with([')', ']', '/', '|']);
        ensure!(!is_word || is_apart, "no space stands before `{rest}`");
    }
    ensure!(!is_counted, "a number of times belongs to no element");
    Ok(found)
}

/// `%x0D.0A`, `%x30-39`, `%s"abc"`
fn number(text: &str) -> Result<(Token, usize)> {
    let mark = text[1..].chars().next().context("nothing stands behind `%`")?;
    if let Some(rest) = text[1..].strip_prefix(['s', 'i', 'S', 'I']).and_then(|rest| rest.strip_prefix('"')) {
        let end = rest.find('"').with_context(|| format!("no end of `{text}`"))?;
        return Ok((Token::Text(Some(mark), rest[..end].to_string()), end + 4));
    }
    let base = Base::of(mark).with_context(|| format!("`%{mark}` is no base"))?;
    let end = text[2..]
        .find(|c: char| !(c.is_ascii_hexdigit() || c == '.' || c == '-'))
        .map_or(text.len(), |end| end + 2);
    let own = &text[2..end];
    let element = match own.split_once('-') {
        Some((first, last)) => {
            ensure!(base.number(first)? <= base.number(last)?, "`{own}` is no range");
            Element::Range(base, first.to_string(), last.to_string())
        }
        None => {
            let all: Vec<String> = own.split('.').map(str::to_string).collect();
            all.iter().try_for_each(|own| base.number(own).map(|_| ()))?;
            Element::Values(base, all)
        }
    };
    Ok((Token::Numbers(element), end))
}

/// `1*`, `*2`, `#`, `3`
fn count(text: &str) -> Result<(Token, usize)> {
    let digits = |text: &str| text.find(|c: char| !c.is_ascii_digit()).unwrap_or(text.len());
    let value = |own: &str| if own.is_empty() { Ok(None) } else { own.parse::<u64>().map(Some) };
    let first = digits(text);
    let least = value(&text[..first])?;
    let sign = text[first..].chars().next();
    let (Some(sign @ ('*' | '#')), rest) = (sign, text.get(first + 1..).unwrap_or_default()) else {
        return Ok((Token::Count(Count::Exactly(least.context("no number")?)), first));
    };
    let last = digits(rest);
    let most = value(&rest[..last])?;
    ensure!(
        most.is_none_or(|most| least.unwrap_or(0) <= most && most > 0),
        "`{text}` has no number of times"
    );
    let own = if sign == '*' { Count::Times(least, most) } else { Count::List(least, most) };
    Ok((Token::Count(own), first + 1 + last))
}

fn choice(tokens: &[Token], at: &mut usize) -> Result<Choice> {
    let mut all = vec![sequence(tokens, at)?];
    let bar = Token::Sign('|');
    let has_bars = tokens.get(*at) == Some(&bar);
    let between = if has_bars { bar } else { Token::Sign('/') };
    while tokens.get(*at) == Some(&between) {
        *at += 1;
        all.push(sequence(tokens, at)?);
    }
    Ok(Choice { all, has_bars })
}

fn sequence(tokens: &[Token], at: &mut usize) -> Result<Sequence> {
    let mut found = Vec::new();
    loop {
        let count = match tokens.get(*at) {
            Some(Token::Count(count)) => {
                *at += 1;
                Some(*count)
            }
            _ => None,
        };
        let element = match tokens.get(*at) {
            Some(Token::Name(own)) => Element::Rule(own.clone()),
            Some(Token::Text(mark, own)) => Element::Text(*mark, own.clone()),
            Some(Token::Numbers(own)) => own.clone(),
            Some(Token::Said(own)) => Element::Said(own.clone()),
            Some(Token::Sign(open @ ('(' | '['))) => {
                *at += 1;
                let own = choice(tokens, at)?;
                let close = if *open == '(' { ')' } else { ']' };
                ensure!(
                    tokens.get(*at) == Some(&Token::Sign(close)),
                    "no `{close}` behind `{}`",
                    own.print()
                );
                if *open == '(' { Element::Group(own) } else { Element::Optional(own) }
            }
            _ => break,
        };
        *at += 1;
        found.push(Part { count, element });
    }
    ensure!(!found.is_empty(), "no element before `{}`", shown(&tokens[*at..]));
    Ok(found)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pages::paragraphs;

    fn read(text: &str) -> Option<Result<Rules>> {
        rules(&paragraphs(&text.lines().map(str::to_string).collect::<Vec<_>>()))
    }

    /// spec 069 FR2, spec 003 FR8: every form of an element is read, over lines and with comments, and printed as it was.
    #[test]
    fn rules_are_read_and_printed() {
        for (text, printed) in [
            ("token = 1*tchar", vec!["token = 1*tchar"]),
            (
                "  tchar = \"!\" / \"#\"  ; a comment\n        / DIGIT / ALPHA\n  a=/ %x0D.0A / %x30-39 / %d13 / %b1",
                vec!["tchar = \"!\" / \"#\" / DIGIT / ALPHA", "a =/ %x0D.0A / %x30-39 / %d13 / %b1"],
            ),
            (
                "; above\nAccept = #( media-range [ weight ] )\nx = 3DIGIT 0*3b (1#c) *(\"a;b\")",
                vec!["Accept = #( media-range [ weight ] )", "x = 3DIGIT 0*3b ( 1#c ) *( \"a;b\" )"],
            ),
            (
                "uri-host = <host, see [URI], Section 3.2.2>\nweak = %s\"W/\" %i\"w\"",
                vec!["uri-host = <host, see [URI], Section 3.2.2>", "weak = %s\"W/\" %i\"w\""],
            ),
            ("x = \"A\"..\"Z\" / \"-\"", vec!["x = \"A\"..\"Z\" / \"-\""]),
            ("x = SP \"a\"\n    / SP b\n    / ; empty", vec!["x = SP \"a\" / SP b / "]),
            (
                "  <label> ::= <letter> | <digit>\n  <digit> ::= any one of\n  the ten digits\n  x = a | (b | c)",
                vec![
                    "<label> ::= <letter> | <digit>",
                    "<digit> ::= <any one of the ten digits>",
                    "x = a | ( b | c )",
                ],
            ),
        ] {
            let Rules { all: found, count, .. } = read(text).unwrap().unwrap();
            assert_eq!(found.iter().map(Rule::print).collect::<Vec<_>>(), printed, "{text}");
            assert_eq!(count, 1);
        }
        let found = read("  x = \"a\" ; one\n      \"b\"").unwrap().unwrap();
        assert_eq!(found.all[0].lines, ["x = \"a\" ; one", "    \"b\""]);
    }

    /// spec 069 FR2, spec 003 FR8: a rule can go on behind an empty line, a line above can say what follows, and sentences can stand below.
    #[test]
    fn rules_stand_among_others() {
        let found = read("  x = a /\n\n      b\n\n  y = c").unwrap().unwrap();
        assert_eq!((found.all[0].print().as_str(), found.all.len(), found.count), ("x = a / b", 1, 2));
        let found =
            read("Syntax:\n   x = a\n   y = b\nHere is what they are meant for, in words.").unwrap().unwrap();
        assert_eq!(found.all.iter().map(|own| own.name.as_str()).collect::<Vec<_>>(), ["x", "y"]);
        assert_eq!(found.lines, 1..3);
        // What is no sentence cannot stand below.
        assert!(read("   x = a\n+---+\n| b |").unwrap().is_err());
        assert!(read("   Some words\n   x = a").is_none());
    }

    /// spec 069 FR2, spec 003 FR8: a formula, an example and a sentence are no rules, and neither is what the notation has no form for.
    #[test]
    fn what_is_no_rule_of_abnf_is_refused() {
        for text in ["A field = 4 bits is one", "x <- a b", "; only a comment", "a_b = c"] {
            assert!(read(text).is_none_or(|own| own.is_err()), "{text}");
        }
        for (text, why) in [
            ("a = H(b)", "no space"),
            ("a = b - c", "is no element"),
            ("a = 4", "belongs to no element"),
            ("a = 1* b", "stands apart"),
            ("a = ( b", "no `)`"),
            ("a = b )", "nothing can stand before"),
            ("a = b / / c", "no element before"),
            ("a = b / c | d", "nothing can stand before"),
            ("a = %x39-30", "is no range"),
            ("a = %q1", "is no base"),
            ("a = 3*2b", "has no number of times"),
            ("a = \"b", "no end"),
        ] {
            let found = format!("{:#}", read(text).unwrap().unwrap_err());
            assert!(found.contains(why), "{text}: {found}");
        }
    }
}
