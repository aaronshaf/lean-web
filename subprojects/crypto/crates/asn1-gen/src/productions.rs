//! The productions of a text: a name in front of `::=`, and what it can stand for, in bold letters (X.680, 5.2.3). An alternative goes on in the next line
//! where that has no `|` in front of it, and a line can stand on the next page.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result, bail, ensure};
use pdf_text::Document;
use pdf_text::document::Placed;

/// What an alternative has, in its order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Symbol {
    /// A name of another production or of a lexical item.
    Name(String),
    /// `"{"`: a lexical item that is these characters.
    Sign(String),
    /// `BEGIN`: a reserved word.
    Word(String),
    /// `&`: nothing stands between the two items around it (X.680, 5.4).
    Near,
    /// `A B *`, `A B +` and `A ?` (X.680, 5.10).
    Many(Box<Symbol>, Box<Symbol>),
    Some(Box<Symbol>, Box<Symbol>),
    Optional(Box<Symbol>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Production {
    pub name: String,
    /// The clause that defines it.
    pub section: String,
    pub alternatives: Vec<Vec<Symbol>>,
}

/// The productions of a text in their order, and those that its annex has otherwise.
#[derive(Clone, Debug, Default)]
pub struct Grammar {
    pub productions: Vec<Production>,
    pub other: Vec<String>,
}

/// The clauses of X.680 that say what a production is, with examples of some: none of the notation.
const ABOUT_PRODUCTIONS: &str = "5.";

/// A part of a line of a production: a word, a string in quotation marks, or a sign.
fn tokens(line: &str) -> Result<Vec<String>> {
    let mut found = Vec::new();
    let mut rest = line.trim_start();
    while let Some(first) = rest.chars().next() {
        let length = match first {
            // A quotation mark is written `"""`.
            '"' if rest.starts_with("\"\"\"") => 3,
            '"' => rest[1..].find('"').with_context(|| format!("`{line}`: a quotation mark is open"))? + 2,
            '&' | '|' | '*' | '+' | '?' => 1,
            _ if rest.starts_with("::=") => 3,
            _ if first.is_ascii_alphabetic() => {
                rest.find(|c: char| !c.is_ascii_alphanumeric() && c != '-').unwrap_or(rest.len())
            }
            _ => bail!("`{line}`: `{first}` is no sign of a production"),
        };
        found.push(rest[..length].to_string());
        rest = rest[length..].trim_start();
    }
    Ok(found)
}

/// Whether a name is a reserved word: these have no small letters, but for the names of some types, which stand in no production by themselves
/// where a name is meant (X.680, 12.38).
fn is_reserved(name: &str, reserved: &BTreeSet<String>) -> bool {
    reserved.contains(name)
}

impl Production {
    fn read(name: &str, section: &str, tokens: &[String], reserved: &BTreeSet<String>) -> Result<Production> {
        let mut alternatives = Vec::new();
        for alternative in tokens.split(|token| token == "|") {
            let mut symbols: Vec<Symbol> = Vec::new();
            for token in alternative {
                let mut last = || symbols.pop().with_context(|| format!("`{token}` stands behind nothing"));
                let symbol = match token.as_str() {
                    "&" => Symbol::Near,
                    "?" => Symbol::Optional(Box::new(last()?)),
                    "*" | "+" => {
                        let (between, item) = (Box::new(last()?), Box::new(last()?));
                        if token == "*" { Symbol::Many(item, between) } else { Symbol::Some(item, between) }
                    }
                    _ if token.starts_with('"') => Symbol::Sign(token[1..token.len() - 1].to_string()),
                    _ if is_reserved(token, reserved) => Symbol::Word(token.clone()),
                    _ => Symbol::Name(token.clone()),
                };
                symbols.push(symbol);
            }
            ensure!(!symbols.is_empty(), "an alternative of `{name}` has nothing");
            alternatives.push(symbols);
        }
        Ok(Production { name: name.to_string(), section: section.to_string(), alternatives })
    }

    /// As the texts write it.
    pub fn show(&self) -> String {
        let alternatives: Vec<String> = self
            .alternatives
            .iter()
            .map(|symbols| symbols.iter().map(Symbol::show).collect::<Vec<_>>().join(" "))
            .collect();
        format!("{} ::= {}", self.name, alternatives.join(" | "))
    }
}

impl Symbol {
    fn show(&self) -> String {
        match self {
            Symbol::Name(name) | Symbol::Word(name) => name.clone(),
            Symbol::Sign(sign) => format!("\"{sign}\""),
            Symbol::Near => "&".to_string(),
            Symbol::Many(item, between) => format!("{} {} *", item.show(), between.show()),
            Symbol::Some(item, between) => format!("{} {} +", item.show(), between.show()),
            Symbol::Optional(item) => format!("{} ?", item.show()),
        }
    }
}

/// Whether a line stands where the lines of a production do, and is no larger than they are: the back page of a text begins with a bold line, too.
fn goes_on(line: &pdf_text::lines::Line) -> bool {
    line.left() > 100.0 && line.size < 12.0
}

/// The lines of the productions of some sections, each production with its name and its clause.
fn found(document: &Document, is_in: impl Fn(&str) -> bool) -> Result<Vec<(String, String, Vec<String>)>> {
    let mut found: Vec<(String, String, Vec<String>)> = Vec::new();
    for section in document.sections.iter().filter(|section| is_in(&section.name)) {
        let mut is_open = false;
        for Placed { line, .. } in section.blocks.iter().flat_map(|block| &block.lines) {
            let text = line.text();
            let is_bold = line.bold > 0 && (line.size > 9.5 || line.is_fixed);
            // `"::="` is one of the items of the notation.
            let head = text.replace("\"::=\"", "     ").find("::=").filter(|_| is_bold && line.size > 9.5);
            let context = || format!("{}: `{text}`", section.name);
            if let Some(at) = head {
                let name = text[..at].trim();
                ensure!(!name.is_empty() && !name.contains(' '), "{}: a production has one name", context());
                let own = tokens(&text[at + 3..]).with_context(context)?;
                found.push((name.to_string(), section.name.clone(), own));
                is_open = true;
            } else if is_open && is_bold && goes_on(line) && !text.starts_with("Table ") {
                let (_, _, own) = found.last_mut().context("a production is open")?;
                own.extend(tokens(&text).with_context(context)?);
            } else {
                is_open = false;
            }
        }
    }
    Ok(found)
}

/// The reserved words of the notation, from the table of X.680, 12.38: a production has them as they are.
fn reserved() -> Result<BTreeSet<String>> {
    crate::document("x680").and_then(|text| words(&text))
}

/// The words of the clause that lists the reserved ones.
pub fn words(document: &Document) -> Result<BTreeSet<String>> {
    let section = document.section("12.38").context("X.680 has no 12.38")?;
    let mut found = BTreeSet::new();
    for Placed { line, .. } in section.blocks.iter().flat_map(|block| &block.lines) {
        let words: Vec<String> = line.cells.iter().map(|cell| cell.text.trim().to_string()).collect();
        let is_word = |word: &String| {
            !word.is_empty()
                && word.chars().all(|c| c.is_ascii_alphanumeric() || c == '-')
                && word.starts_with(|c: char| c.is_ascii_uppercase())
        };
        if words.iter().all(is_word) && (line.is_fixed || words.len() > 2) {
            found.extend(words);
        }
    }
    Ok(found)
}

/// The productions of a text, held to those of the annex that lists them.
pub fn grammar(document: &Document, annex: &str) -> Result<Grammar> {
    let reserved = reserved()?;
    let is_of_annex = |section: &str| section == annex || section.starts_with(&format!("{annex}."));
    let is_about = |section: &str| section.starts_with(ABOUT_PRODUCTIONS) && annex == "L";
    let read = |all: Vec<(String, String, Vec<String>)>| -> Result<Vec<Production>> {
        let one = |(name, section, tokens): (String, String, Vec<String>)| {
            let production = Production::read(&name, &section, &tokens, &reserved)
                .with_context(|| format!("{section}: {name}"))?;
            let shown = production.show();
            let written = format!("{name} ::= {}", tokens.join(" "));
            ensure!(shown == written, "{section}: `{written}` is read as `{shown}`");
            Ok(production)
        };
        all.into_iter().map(one).collect()
    };
    let productions = read(found(document, |section| !is_of_annex(section) && !is_about(section))?)?;
    let listed = found(document, is_of_annex)?;
    let mut other = Vec::new();
    // One that begins an alternative with nothing in front of it is wrong in the annex, and cannot be read there.
    let (wrong, listed): (Vec<_>, Vec<_>) =
        listed.into_iter().partition(|(_, _, tokens)| tokens.first().is_some_and(|token| token == "|"));
    let mut listed: BTreeMap<String, Production> =
        read(listed)?.into_iter().map(|own| (own.name.clone(), own)).collect();
    for (name, section, tokens) in wrong {
        let own = productions
            .iter()
            .find(|own| own.name == name)
            .with_context(|| format!("{section}: only there is `{name}`"))?;
        let shown = tokens[1..].join(" ");
        ensure!(own.show() == format!("{name} ::= {shown}"), "{section} has another `{name}`: `{shown}`");
        other.push(format!("{name}: the annex begins with `|`"));
    }
    for own in &productions {
        match listed.remove(&own.name) {
            Some(copy) => ensure!(
                copy.alternatives == own.alternatives,
                "{} has `{}`, and the annex `{}`",
                own.section,
                own.show(),
                copy.show()
            ),
            None if other.iter().any(|what| what.starts_with(&format!("{}:", own.name))) => {}
            None => other.push(format!("{}: the annex does not have it", own.name)),
        }
    }
    ensure!(listed.is_empty(), "only the annex has {:?}", listed.keys());
    ensure!(
        productions.iter().all(|own| own
            .alternatives
            .iter()
            .flatten()
            .all(|symbol| *symbol != Symbol::Name(String::new()))),
        "a name is empty"
    );

    Ok(Grammar { productions, other })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn read(line: &str) -> Result<Production> {
        let reserved = ["SET", "OF"].map(str::to_string).into();
        Production::read("Own", "1", &tokens(line)?, &reserved)
    }

    /// spec 063 FR8: a production is read with its alternatives, and prints back as it was written.
    #[test]
    fn a_production_prints_back() -> Result<()> {
        for line in [
            r#"SET OF Type | "{" Item "," * "}" | empty"#,
            r#""<" & name "/>""#,
            "\"\"\" & cstring & \"\"\"",
            r#"Name ? Item ";" +"#,
        ] {
            assert_eq!(read(line)?.show(), format!("Own ::= {line}"));
        }
        let own = read(r#"SET OF Type | "{" Item "," * "}""#)?;
        let name = |text: &str| Symbol::Name(text.into());
        let sign = |text: &str| Symbol::Sign(text.into());
        let word = |text: &str| Symbol::Word(text.into());
        let many = Symbol::Many(Box::new(name("Item")), Box::new(sign(",")));
        assert_eq!(
            own.alternatives,
            [vec![word("SET"), word("OF"), name("Type")], vec![sign("{"), many, sign("}")]]
        );
        Ok(())
    }

    /// spec 063 FR8: what is no production is refused, and never read as part of one.
    #[test]
    fn what_is_no_production_is_refused() {
        for line in ["A | | B", "| A", "* B", "A \"{", "A (B)", "A = B"] {
            assert!(read(line).is_err(), "{line}");
        }
    }
}
