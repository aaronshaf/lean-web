//! The white space that the texts with RFC 2616's form of ABNF leave out. "The grammar described by this specification is word-based. Except
//! where noted otherwise, linear white space (LWS) can be included between any two adjacent words (token or quoted-string), and between
//! adjacent words and separators" (RFC 2616, 2.1). Here it is written down: `OWS` beside a separator, and `RWS` between two words, which would
//! be one word without it (RFC 9110, 5.6.3, which has no line breaks in it any more).

use std::collections::BTreeSet;

use anyhow::{Result, bail, ensure};
use rfc_text::abnf::{Choice, Count, Element, Part, Rule, Sequence};

/// What an element begins or ends with.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Kind {
    Word,
    Separator,
    /// A part of a word, or of something that has no white space in it.
    Other,
}

/// Rules of other texts that are words, or that nothing but words can be: "The value part of an extended parameter (ext-value) is a token" (RFC 8187,
/// 3.2.1), and a `value` is "token | quoted-string" (RFC 6266, 4.1).
const WORDS: [&str; 6] = ["token", "quoted-string", "token68", "ext-token", "ext-value", "value"];

const SEPARATORS: &str = "()<>@,;:\\\"/[]?={} \t";

/// The kinds that something can begin or end with, and whether it can be nothing.
#[derive(Clone, Debug, Default)]
struct Kinds {
    all: BTreeSet<Kind>,
    can_be_nothing: bool,
}

/// The rules of a text.
pub struct Spaces<'a>(pub &'a [Rule]);

impl Spaces<'_> {
    /// The elements of a rule with the white space between them. A word has none.
    pub fn rule(&self, own: &Rule) -> Result<Choice> {
        if WORDS.contains(&own.name.as_str()) { Ok(own.is.clone()) } else { self.choice(&own.is) }
    }

    fn choice(&self, own: &Choice) -> Result<Choice> {
        let all = own.all.iter().map(|own| self.sequence(own)).collect::<Result<_>>()?;
        Ok(Choice { all, has_bars: own.has_bars })
    }

    fn sequence(&self, own: &Sequence) -> Result<Sequence> {
        let mut found = Vec::new();
        let mut before = Kinds { can_be_nothing: true, ..Kinds::default() };
        for part in own {
            let starts = self.part(part, false)?;
            let ends = self.part(part, true)?;
            let gap = gap(&before, &starts)?;
            ensure!(gap.is_none() || !before.can_be_nothing, "white space can be behind nothing");
            let again = if repeats(part) { self::gap(&ends, &starts)? } else { None };
            let element = match &part.element {
                Element::Group(own) => Element::Group(self.choice(own)?),
                Element::Optional(own) => Element::Optional(self.choice(own)?),
                other => other.clone(),
            };
            found.extend(with_gap(gap, again, Part { count: part.count, element }, starts.can_be_nothing)?);
            if !starts.can_be_nothing {
                before = Kinds::default();
            }
            before.all.extend(ends.all);
            before.can_be_nothing &= starts.can_be_nothing;
        }
        Ok(found)
    }

    fn part(&self, part: &Part, is_end: bool) -> Result<Kinds> {
        let mut own = self.element(&part.element, is_end)?;
        let least = match part.count {
            None => 1,
            Some(Count::Exactly(count)) => count,
            Some(Count::Times(least, _) | Count::List(least, _)) => least.unwrap_or(0),
        };
        own.can_be_nothing |= least == 0;
        Ok(own)
    }

    fn element(&self, element: &Element, is_end: bool) -> Result<Kinds> {
        let one = |kind: Kind| Kinds { all: [kind].into(), can_be_nothing: false };
        Ok(match element {
            // One that is meant has the name of its text before its own.
            Element::Rule(name) if WORDS.contains(&name.rsplit(' ').next().unwrap_or(name)) => {
                one(Kind::Word)
            }
            Element::Rule(name) => match self.0.iter().find(|rule| rule.name.eq_ignore_ascii_case(name)) {
                Some(rule) if is_character(&rule.is) => one(Kind::Other),
                Some(rule) => self.of_choice(&rule.is, is_end)?,
                None if is_character_by_name(name) => one(Kind::Other),
                None => bail!("nobody says whether `{name}` is a word"),
            },
            Element::Said(words) => bail!("nobody says whether `{words}` is a word"),
            Element::Group(own) => self.of_choice(own, is_end)?,
            Element::Optional(own) => Kinds { can_be_nothing: true, ..self.of_choice(own, is_end)? },
            Element::Text(_, own) if own.is_empty() => Kinds { can_be_nothing: true, ..Kinds::default() },
            Element::Text(_, own) if own.len() == 1 && SEPARATORS.contains(own.as_str()) => {
                one(Kind::Separator)
            }
            Element::Text(_, own) if !own.contains(|c| SEPARATORS.contains(c)) => one(Kind::Word),
            _ => one(Kind::Other),
        })
    }

    fn of_choice(&self, own: &Choice, is_end: bool) -> Result<Kinds> {
        let mut found = Kinds::default();
        for sequence in &own.all {
            let mut parts: Vec<&Part> = sequence.iter().collect();
            if is_end {
                parts.reverse();
            }
            let mut is_nothing = true;
            for part in parts {
                let own = self.part(part, is_end)?;
                found.all.extend(own.all);
                if !own.can_be_nothing {
                    is_nothing = false;
                    break;
                }
            }
            found.can_be_nothing |= is_nothing;
        }
        Ok(found)
    }
}

/// Whether a rule is one character, which is a part of a word: `NZDIGIT = "1" | "2"`.
fn is_character(own: &Choice) -> bool {
    own.all.iter().all(|sequence| match &sequence[..] {
        [Part { count: None, element: Element::Text(_, own) }] => own.len() == 1,
        [Part { count: None, element: Element::Rule(name) }] => is_character_by_name(name),
        _ => false,
    })
}

/// "Certain basic rules are in uppercase, such as SP, HTAB, CRLF, DIGIT, ALPHA, etc." (RFC 5234, B.1).
fn is_character_by_name(name: &str) -> bool {
    name.chars().all(|c| c.is_ascii_uppercase())
}

fn repeats(part: &Part) -> bool {
    match part.count {
        None => false,
        Some(Count::Exactly(count)) => count > 1,
        Some(Count::Times(_, most)) => most != Some(1),
        // A list has commas between its elements, and white space beside them.
        Some(Count::List(..)) => false,
    }
}

/// The white space between two elements, which has to be the same whatever they end and begin with.
fn gap(before: &Kinds, behind: &Kinds) -> Result<Option<&'static str>> {
    let mut found: BTreeSet<Option<&str>> = BTreeSet::new();
    for one in &before.all {
        for other in &behind.all {
            found.insert(match (one, other) {
                (Kind::Word, Kind::Word) => Some("RWS"),
                (Kind::Word, Kind::Separator) | (Kind::Separator, Kind::Word) => Some("OWS"),
                _ => None,
            });
        }
    }
    ensure!(
        found.len() < 2,
        "there can be more than one kind of white space between {before:?} and {behind:?}"
    );
    Ok(found.pop_first().flatten())
}

/// An element with the white space before it, which is only there when the element is.
fn with_gap(gap: Option<&str>, again: Option<&str>, part: Part, can_be_nothing: bool) -> Result<Sequence> {
    let Some(name) = gap else {
        ensure!(again.is_none(), "white space is between two of the same, and not before the first");
        return Ok(vec![part]);
    };
    let space = Part { count: None, element: Element::Rule(name.to_string()) };
    let behind = |own: Choice| -> Choice {
        let all = match &own.all[..] {
            [one] => [space.clone()].into_iter().chain(one.iter().cloned()).collect(),
            _ => vec![space.clone(), Part { count: None, element: Element::Group(own) }],
        };
        Choice { all: vec![all], has_bars: false }
    };
    let alone = |part: Part| Choice { all: vec![vec![part]], has_bars: false };
    let optional = |own: Choice| vec![Part { count: None, element: Element::Optional(own) }];
    Ok(match (part.count, part.element) {
        (None, Element::Optional(own)) => optional(behind(own)),
        (None, element) if !can_be_nothing => vec![space, Part { count: None, element }],
        // `"Negotiate" auth-data`, where `auth-data` can be nothing.
        (count @ (None | Some(Count::List(..))), element) => {
            let part = Part { count, element };
            if can_be_nothing { optional(behind(alone(part))) } else { vec![space, part] }
        }
        (Some(count @ Count::Times(None | Some(0), most)), element) => {
            ensure!(most == Some(1) || again == gap, "white space is another one between two of the same");
            let own = match element {
                Element::Group(own) => own,
                other => alone(Part { count: None, element: other }),
            };
            vec![Part { count: Some(count), element: Element::Group(behind(own)) }]
        }
        (Some(count), element) if again.is_none() => vec![space, Part { count: Some(count), element }],
        (count, _) => bail!("nobody says where white space stands in {count:?}"),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 069 FR2: white space stands between words and beside separators, only where these are, and also between two of a repetition; never
    /// inside of a word, and not where there is more than one answer.
    #[test]
    fn white_space_is_where_the_words_are() {
        let rule = |name: &str, is: &str| {
            let is = Choice::read(is).unwrap();
            Rule { name: name.into(), sign: rfc_text::abnf::Sign::Is, is, lines: vec![], errata: vec![] }
        };
        let rules = [
            rule("param", "token \"=\" ( token | quoted-string )"),
            rule("data", "1#( [ token68 ] )"),
            rule("NZ", "\"1\" | \"2\""),
            rule("host", "DIGIT | ( NZ DIGIT )"),
            rule("ext-token", "1*ALPHA \"*\""),
        ];
        assert_eq!(Spaces(&rules).rule(&rules[4]).unwrap(), rules[4].is);
        let of = |text: &str| Spaces(&rules).choice(&Choice::read(text).unwrap());
        for (text, spaced) in [
            ("token \"=\" token", "token OWS \"=\" OWS token"),
            ("\"a\" token", "\"a\" RWS token"),
            ("token *( \";\" param )", "token *( OWS \";\" OWS param )"),
            (
                "token [ \"=\" ( token | quoted-string ) ] \";\"",
                "token [ OWS \"=\" OWS ( token | quoted-string ) ] OWS \";\"",
            ),
            ("\"N\" data", "\"N\" [ RWS data ]"),
            ("\"N\" #param", "\"N\" [ RWS #param ]"),
            ("\"N\" 1#param", "\"N\" RWS 1#param"),
            ("token *2token", "token *2( RWS token )"),
            // A character is no word, and neither is what has a separator in it.
            ("NZ DIGIT", "NZ DIGIT"),
            ("\"1\" 2DIGIT \"a\"", "\"1\" 2DIGIT \"a\""),
            ("\"ws:\" \"//\" host", "\"ws:\" \"//\" host"),
        ] {
            assert_eq!(of(text).unwrap().print(), spaced, "{text}");
        }
        for text in [
            "[ token ] \";\"",
            "token ( \"=\" | token )",
            "1*token",
            "token *( token \";\" )",
            "token other",
            "token <what is said>",
        ] {
            let found = of(text).map(|own| own.print());
            assert!(found.is_err(), "{text}: {found:?}");
        }
    }
}
