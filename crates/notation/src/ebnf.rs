//! The grammars that texts of W3C write in the EBNF of XML 1.0 (§6): `moveto ::= ( "M" | "m" ) wsp* coordinate_pair_sequence`.
//!
//! A block of them is read whole: each production has its name and its definition, and printing them gives the block's words back, so none is passed over. `web lists` writes the
//! rows into the text's tables (`forms`), and a step finds a production there by its name. One operation that follows such a definition is enough for all grammars of a text.

use crate::forms::Cell;

/// What the definition of a production is made of.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Rule {
    /// `"M"` or `'svgView('`, with the sign that it stands between.
    Text(char, String),
    Name(String),
    /// `#x20`
    CodePoint(String),
    /// `[0-9]`, `[^,()#x20]`, as it stands between the brackets
    Class(String),
    /// `( … )`: it says nothing but where it begins and ends.
    Group(Box<Rule>),
    All(Vec<Rule>),
    One(Vec<Rule>),
    /// `x?`, `x*`, `x+`
    Times(Box<Rule>, char),
    /// `*( x )`, as ABNF writes it (SVG 2, 16.3.2)
    Before(Box<Rule>),
}

/// The name of a production, the sign behind it, which is `::=` or a `=` that stands for it, and its definition.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Production {
    pub name: String,
    sign: String,
    rule: Rule,
}

type Read<T> = Result<T, String>;

const SIGN: &str = "::=";
const BEFORE: &str = "*(";

fn is_of_a_name(c: char) -> bool {
    c.is_ascii_alphanumeric() || matches!(c, '_' | '-')
}

/// The words of a block: names, signs, texts between quotes, classes between brackets. Comments stay out.
fn tokens(text: &str) -> Read<Vec<String>> {
    let mut out = Vec::new();
    let mut rest = text.trim_start();
    // Whether there is a space in front of the next one: `wsp* ( x )` is any number of `wsp`, and `Name *( x )` any number of `x`.
    let mut is_apart = true;
    while let Some(first) = rest.chars().next() {
        let len = match first {
            '/' if rest.starts_with("/*") => {
                let end = rest.find("*/").ok_or("a comment without an end")?;
                rest = rest[end + 2..].trim_start();
                continue;
            }
            '*' if is_apart && rest.starts_with(BEFORE) => BEFORE.len(),
            '"' | '\'' => rest[1..].find(first).ok_or("a text without an end")? + 2,
            '[' => rest.find(']').ok_or("a class without an end")? + 1,
            '#' => rest[1..].find(|c: char| !c.is_ascii_alphanumeric()).map_or(rest.len(), |end| end + 1),
            ':' if rest.starts_with(SIGN) => SIGN.len(),
            c if is_of_a_name(c) => rest.find(|c| !is_of_a_name(c)).unwrap_or(rest.len()),
            '(' | ')' | '|' | '?' | '*' | '+' | '=' => 1,
            other => return Err(format!("`{other}` in a grammar")),
        };
        out.push(rest[..len].to_string());
        is_apart = rest[len..].starts_with(char::is_whitespace);
        rest = rest[len..].trim_start();
    }
    Ok(out)
}

struct Reader<'a> {
    tokens: &'a [String],
    at: usize,
}

impl Reader<'_> {
    fn next(&self) -> Option<&str> {
        self.tokens.get(self.at).map(String::as_str)
    }

    /// Whether a production begins here: a name and `::=`.
    fn begins(&self) -> bool {
        self.next().is_some_and(|name| name.starts_with(is_of_a_name))
            && matches!(self.tokens.get(self.at + 1).map(String::as_str), Some(SIGN | "="))
    }

    fn one(&mut self) -> Read<Rule> {
        let mut all = vec![self.all()?];
        while self.next() == Some("|") {
            self.at += 1;
            all.push(self.all()?);
        }
        Ok(if all.len() == 1 { all.remove(0) } else { Rule::One(all) })
    }

    fn all(&mut self) -> Read<Rule> {
        let mut all = Vec::new();
        while self.next().is_some_and(|next| !matches!(next, "|" | ")")) && !self.begins() {
            all.push(self.times()?);
        }
        match all.len() {
            0 => Err(format!("nothing in front of {:?}", self.next())),
            1 => Ok(all.remove(0)),
            _ => Ok(Rule::All(all)),
        }
    }

    fn times(&mut self) -> Read<Rule> {
        let mut out = self.atom()?;
        while let Some(sign @ ("?" | "*" | "+")) = self.next() {
            out = Rule::Times(Box::new(out), sign.chars().next().expect("a sign"));
            self.at += 1;
        }
        Ok(out)
    }

    fn atom(&mut self) -> Read<Rule> {
        let token = self.next().ok_or("a grammar that ends in the middle")?.to_string();
        self.at += 1;
        let first = token.chars().next().expect("no token is empty");
        let between = || token[1..token.len() - 1].to_string();
        Ok(match first {
            '(' | '*' if token == "(" || token == BEFORE => {
                let inside = Box::new(self.one()?);
                if self.next() != Some(")") {
                    return Err("a group without an end".to_string());
                }
                self.at += 1;
                if token == BEFORE { Rule::Before(inside) } else { Rule::Group(inside) }
            }
            '"' | '\'' => Rule::Text(first, between()),
            '[' => Rule::Class(between()),
            '#' => Rule::CodePoint(token.strip_prefix("#x").ok_or("no code point")?.to_string()),
            c if is_of_a_name(c) => Rule::Name(token),
            _ => return Err(format!("`{token}` where something has to stand")),
        })
    }
}

/// The productions of a block, all of its words.
pub fn read(text: &str) -> Read<Vec<Production>> {
    let tokens = tokens(text)?;
    let mut reader = Reader { tokens: &tokens, at: 0 };
    let mut out = Vec::new();
    while reader.next().is_some() {
        if !reader.begins() {
            return Err(format!("no production begins at {:?}", reader.next()));
        }
        let [name, sign] = [reader.at, reader.at + 1].map(|at| tokens[at].clone());
        reader.at += 2;
        out.push(Production { name, sign, rule: reader.one()? });
    }
    let printed: Vec<String> = out.iter().flat_map(Production::print).collect();
    if printed != tokens {
        return Err("it is printed back with other words".to_string());
    }
    Ok(out)
}

impl Rule {
    fn print(&self, out: &mut Vec<String>) {
        match self {
            Rule::Text(sign, text) => out.push(format!("{sign}{text}{sign}")),
            Rule::Name(name) => out.push(name.clone()),
            Rule::CodePoint(number) => out.push(format!("#x{number}")),
            Rule::Class(class) => out.push(format!("[{class}]")),
            Rule::Group(inside) => {
                out.push("(".to_string());
                inside.print(out);
                out.push(")".to_string());
            }
            Rule::All(all) => all.iter().for_each(|rule| rule.print(out)),
            Rule::One(all) => {
                for (i, rule) in all.iter().enumerate() {
                    if i > 0 {
                        out.push("|".to_string());
                    }
                    rule.print(out);
                }
            }
            Rule::Times(rule, sign) => {
                rule.print(out);
                out.push(sign.to_string());
            }
            Rule::Before(rule) => {
                out.push(BEFORE.to_string());
                rule.print(out);
                out.push(")".to_string());
            }
        }
    }

    /// As a List whose first item says what it is: `« "all of", … »`.
    fn cell(&self) -> Cell {
        let words = |text: &str| Cell::Words(text.to_string());
        let of = |kind: &str, all: Vec<Cell>| Cell::List(std::iter::once(words(kind)).chain(all).collect());
        let each = |all: &[Rule]| all.iter().map(Rule::cell).collect();
        match self {
            Rule::Text(_, text) => of("text", vec![words(text)]),
            Rule::Name(name) => of("production", vec![words(name)]),
            Rule::CodePoint(number) => of("code point", vec![words(number)]),
            Rule::Class(class) => of("class", vec![words(class)]),
            Rule::Group(inside) => inside.cell(),
            Rule::All(all) => of("all of", each(all)),
            Rule::One(all) => of("one of", each(all)),
            Rule::Times(rule, '?') => of("at most one", vec![rule.cell()]),
            Rule::Times(rule, '+') => of("at least one", vec![rule.cell()]),
            Rule::Times(rule, _) | Rule::Before(rule) => of("any number of", vec![rule.cell()]),
        }
    }
}

impl Production {
    fn print(&self) -> Vec<String> {
        let mut out = vec![self.name.clone(), self.sign.clone()];
        self.rule.print(&mut out);
        out
    }

    pub fn definition(&self) -> Cell {
        self.rule.cell()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn shown(cell: &Cell) -> String {
        match cell {
            Cell::Words(words) => words.clone(),
            Cell::List(all) => format!("({})", all.iter().map(shown).collect::<Vec<_>>().join(" ")),
            Cell::Nothing => "-".to_string(),
        }
    }

    fn definitions(text: &str) -> Vec<String> {
        let all = read(text).expect("it reads");
        all.iter().map(|one| format!("{}: {}", one.name, shown(&one.definition()))).collect()
    }

    /// spec 020 FR1, spec 060 FR12: the productions of SVG 2's path data and of its fragment identifiers, with what follows a name on other lines.
    #[test]
    fn productions_are_read_whole() {
        assert_eq!(
            definitions(
                "moveto::=\n    ( \"M\" | \"m\" ) wsp* (pairs)\n\nwsp::= (#x9 | #x20)\nsign::= \"+\"|\"-\""
            ),
            [
                "moveto: (all of (one of (text M) (text m)) (any number of (production wsp)) (production pairs))",
                "wsp: (one of (code point 9) (code point 20))",
                "sign: (one of (text +) (text -))"
            ]
        );
        assert_eq!(
            definitions("Id ::= Name *( \"&\" time ) | View *( \"&\" time )\nSpec = 'view(' Params ')'"),
            [
                "Id: (one of (all of (production Name) (any number of (all of (text &) (production time)))) (all of (production View) (any number of (all of (text &) (production time)))))",
                "Spec: (all of (text view() (production Params) (text )))"
            ]
        );
        assert_eq!(
            definitions("integer ::= [+-]? [0-9]+ /* digits */"),
            ["integer: (all of (at most one (class +-)) (at least one (class 0-9)))"]
        );
    }

    /// spec 020 FR1: what is no such grammar is refused, and never read in part.
    #[test]
    fn other_blocks_are_refused() {
        for text in ["<absoluteURL>", "a ::= (b", "a ::= | b", "a ::= \"b", "a b ::= c", "a ::= b { 2 }"] {
            assert!(read(text).is_err(), "{text}");
        }
    }
}
