//! The grammars of numbers, which stand beside the text as files of their own (spec 070 FR1), in the notation of ISO/IEC 14977: `=` and `;`
//! around a rule, `,` between what follows each other, `|` between what can stand for each other, `[…]` for what can be missing, `{…}` for
//! what can be there any number of times, and `{…}-` for the same but at least once. `"0 - 9"` is one character from the first to the last.

use anyhow::{Context as _, Result, bail, ensure};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Grammar {
    One(char, char),
    Named(String),
    Both(Box<Grammar>, Box<Grammar>),
    Either(Box<Grammar>, Box<Grammar>),
    Optional(Box<Grammar>),
    Many(Box<Grammar>),
    Several(Box<Grammar>),
    /// What stands in parentheses, which only the order of reading needs.
    Group(Box<Grammar>),
}

#[derive(Debug, PartialEq, Eq)]
pub struct Rule {
    pub name: String,
    pub grammar: Grammar,
}

/// The rule of a file. It has one, between two lines that say so and with a title for the picture of it, which says nothing more.
pub fn read(file: &str) -> Result<Rule> {
    let text = file.trim().strip_prefix("@startebnf").context("it does not begin as such a file")?;
    let text = text.trim_end().strip_suffix("@endebnf").context("it does not end as such a file")?;
    let words = words(text)?;
    let start = usize::from(words.first().is_some_and(|word| word.starts_with('"')));
    let mut reader = Reader { words: &words[start..], at: 0 };
    let name = reader.next()?.to_string();
    ensure!(name.starts_with(char::is_alphabetic), "`{name}` is no name");
    reader.expect("=")?;
    let grammar = reader.either()?;
    reader.expect(";")?;
    ensure!(reader.at == reader.words.len(), "`{name}` is not the only rule");
    let rule = Rule { name, grammar };
    ensure!(self::words(&print(&rule))? == words[start..], "`{}` is read as `{}`", text.trim(), print(&rule));
    Ok(rule)
}

/// Names, texts in quotation marks, and signs.
fn words(text: &str) -> Result<Vec<String>> {
    let mut words = Vec::new();
    let mut rest = text.trim_start();
    while let Some(first) = rest.chars().next() {
        let length = if first == '"' {
            rest[1..].find('"').context("a quotation mark without another one")? + 2
        } else if first.is_alphanumeric() {
            rest.find(|c: char| !(c.is_alphanumeric() || c == '_')).unwrap_or(rest.len())
        } else {
            first.len_utf8()
        };
        words.push(rest[..length].to_string());
        rest = rest[length..].trim_start();
    }
    Ok(words)
}

struct Reader<'a> {
    words: &'a [String],
    at: usize,
}

impl<'a> Reader<'a> {
    fn next(&mut self) -> Result<&'a str> {
        let word = self.words.get(self.at).context("the rule has no end")?;
        self.at += 1;
        Ok(word)
    }

    fn eat(&mut self, sign: &str) -> bool {
        let is_next = self.words.get(self.at).is_some_and(|word| word == sign);
        self.at += usize::from(is_next);
        is_next
    }

    fn expect(&mut self, sign: &str) -> Result<()> {
        let word = self.next()?;
        ensure!(word == sign, "`{word}` stands where `{sign}` has to");
        Ok(())
    }

    fn either(&mut self) -> Result<Grammar> {
        let first = self.both()?;
        Ok(if self.eat("|") { Grammar::Either(first.into(), self.either()?.into()) } else { first })
    }

    fn both(&mut self) -> Result<Grammar> {
        let first = self.one()?;
        Ok(if self.eat(",") { Grammar::Both(first.into(), self.both()?.into()) } else { first })
    }

    fn one(&mut self) -> Result<Grammar> {
        let word = self.next()?;
        let mut inside = |end: &str| -> Result<Box<Grammar>> {
            let grammar = self.either()?;
            self.expect(end)?;
            Ok(grammar.into())
        };
        Ok(match word {
            "(" => Grammar::Group(inside(")")?),
            "[" => Grammar::Optional(inside("]")?),
            "{" => {
                let grammar = inside("}")?;
                if self.eat("-") { Grammar::Several(grammar) } else { Grammar::Many(grammar) }
            }
            _ if word.starts_with('"') => {
                let text = word.trim_matches('"');
                let characters: Vec<char> = text.chars().collect();
                match characters.as_slice() {
                    [one] => Grammar::One(*one, *one),
                    [first, ' ', '-', ' ', last] => Grammar::One(*first, *last),
                    _ => bail!("`{text}` is not one character"),
                }
            }
            _ if word.starts_with(char::is_alphabetic) => Grammar::Named(word.to_string()),
            _ => bail!("`{word}` begins nothing"),
        })
    }
}

/// A rule as its file has it, but for the spaces.
fn print(rule: &Rule) -> String {
    fn of(grammar: &Grammar) -> String {
        match grammar {
            Grammar::One(first, last) if first == last => format!("\"{first}\""),
            Grammar::One(first, last) => format!("\"{first} - {last}\""),
            Grammar::Named(name) => name.clone(),
            Grammar::Both(a, b) => format!("{}, {}", of(a), of(b)),
            Grammar::Either(a, b) => format!("{} | {}", of(a), of(b)),
            Grammar::Optional(a) => format!("[{}]", of(a)),
            Grammar::Many(a) => format!("{{{}}}", of(a)),
            Grammar::Several(a) => format!("{{{}}}-", of(a)),
            Grammar::Group(a) => format!("({})", of(a)),
        }
    }
    format!("{} = {} ;", rule.name, of(&rule.grammar))
}

/// The rules as a module of Lean. The names of what they are for lose what all of them have: `PDF_Object_Number` is `objectNumber`.
pub fn lean(rules: &[&Rule]) -> Result<String> {
    let mut out = "import Pdf.Grammar\n\nnamespace Pdf.Gen\n".to_string();
    for rule in rules {
        let name: String =
            rule.name.strip_prefix("PDF_").unwrap_or(&rule.name).chars().filter(|c| *c != '_').collect();
        let (first, rest) = name.split_at_checked(1).context("a rule without a name")?;
        out += &format!(
            "\n/-- `{}`. -/\ndef {}{rest} : Grammar :=\n  {}\n",
            rule.name,
            first.to_lowercase(),
            term(&rule.grammar)?
        );
    }
    out += "\nend Pdf.Gen\n";
    Ok(out)
}

fn term(grammar: &Grammar) -> Result<String> {
    let made = |kind: &str, parts: &[&Grammar]| {
        let parts = parts.iter().map(|part| match part {
            Grammar::Named(_) => term(part),
            _ => Ok(format!("({})", term(part)?)),
        });
        Ok(format!(".{kind} {}", parts.collect::<Result<Vec<_>>>()?.join(" ")))
    };
    match grammar {
        Grammar::One(first, last) => Ok(format!(".one '{first}' '{last}'")),
        // No file says what these are: the text does, in the sentence that the rule stands beside (7.3.3).
        Grammar::Named(name) if name == "DecimalDigit" => Ok(".digit".to_string()),
        Grammar::Named(name) => bail!("nobody says what `{name}` is"),
        Grammar::Both(a, b) => made("both", &[a, b]),
        Grammar::Either(a, b) => made("either", &[a, b]),
        Grammar::Optional(a) => made("optional", &[a]),
        Grammar::Many(a) => made("many", &[a]),
        Grammar::Several(a) => made("several", &[a]),
        Grammar::Group(a) => term(a),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 070 FR1: a rule is read with all of its signs, and printed back.
    #[test]
    fn rules_are_grammars() {
        let file = "@startebnf \"A Word\"\n\nPDF_Some_Word = \"a\" | \"b - d\", [{\"x\"}-], (DecimalDigit | {\"y\"}) ;\n\n@endebnf";
        let rule = read(file).unwrap();
        assert_eq!(print(&rule), "PDF_Some_Word = \"a\" | \"b - d\", [{\"x\"}-], (DecimalDigit | {\"y\"}) ;");
        let lean = lean(&[&rule]).unwrap();
        let term = ".either (.one 'a' 'a') (.both (.one 'b' 'd') (.both (.optional (.several (.one 'x' 'x'))) (.either .digit (.many \
                    (.one 'y' 'y')))))";
        assert!(lean.contains(&format!("def someWord : Grammar :=\n  {term}\n")), "{lean}");
    }

    /// spec 070 FR1: what is no rule stops the reader.
    #[test]
    fn letters_that_are_no_rule_are_refused() {
        for (file, why) in [
            ("A = \"a\" ;", "does not begin"),
            ("@startebnf\nA = \"a\" ;", "does not end"),
            ("@startebnf\nA = \"a\"\n@endebnf", "no end"),
            ("@startebnf\nA = \"ab\" ;\n@endebnf", "not one character"),
            ("@startebnf\nA = [\"a\" ;\n@endebnf", "where `]` has to"),
            ("@startebnf\nA = \"a\" ; B = \"b\" ;\n@endebnf", "not the only rule"),
            ("@startebnf\nA = * ;\n@endebnf", "begins nothing"),
            ("@startebnf\nA = \"a ;\n@endebnf", "without another"),
        ] {
            let refused = format!("{:#}", read(file).unwrap_err());
            assert!(refused.contains(why), "{file}: {refused}");
        }
        let unknown = read("@startebnf\nA = Letter ;\n@endebnf").unwrap();
        assert!(lean(&[&unknown]).unwrap_err().to_string().contains("nobody says"));
    }
}
