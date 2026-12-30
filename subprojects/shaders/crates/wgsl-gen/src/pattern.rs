//! The patterns of WGSL's tokens: `/0[xX][0-9a-fA-F]+[iu]?/`. The text writes them as regular expressions between strokes, with classes
//! of characters, groups, alternatives, `?`, `*` and `+`.

use std::fmt;

use anyhow::{Context as _, Result, bail, ensure};

/// A pattern, with `u` behind its second stroke where the text writes it, which stands for code points and not for code units.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Pattern {
    pub whole: Expression,
    is_unicode: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Expression {
    /// One character of these: `[0-9a-f]`. `is_class` is false for a character that stands by itself.
    One {
        of: Vec<Set>,
        is_class: bool,
    },
    /// One after the other.
    Sequence(Vec<Expression>),
    /// One of these, in a group: `(a|b)`.
    Group(Vec<Expression>),
    Either(Vec<Expression>),
    Optional(Box<Expression>),
    Many(Box<Expression>),
    Some(Box<Expression>),
}

/// Characters of a class.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Set {
    Character(char),
    /// Both ends belong to it.
    Range(char, char),
    /// Those with a property of Unicode: `\p{XID_Start}`.
    Property(String),
}

/// Characters that mean something by themselves.
const SIGNS: &str = r"\/()[]{}?*+|.^$";

impl Pattern {
    pub fn read(text: &str) -> Result<Pattern> {
        let inside = text.strip_prefix('/').and_then(|rest| rest.rsplit_once('/'));
        let (inside, flags) = inside.with_context(|| format!("`{text}` is no pattern"))?;
        ensure!(matches!(flags, "" | "u"), "`{text}` has the flag `{flags}`");
        let mut rest = inside;
        let whole = either(&mut rest).with_context(|| format!("in the pattern {text}"))?;
        ensure!(rest.is_empty(), "the pattern {text} goes on after its end: `{rest}`");
        Ok(Pattern { whole, is_unicode: flags == "u" })
    }
}

fn either(rest: &mut &str) -> Result<Expression> {
    let mut all = vec![sequence(rest)?];
    while let Some(after) = rest.strip_prefix('|') {
        *rest = after;
        all.push(sequence(rest)?);
    }
    Ok(if all.len() == 1 { all.remove(0) } else { Expression::Either(all) })
}

fn sequence(rest: &mut &str) -> Result<Expression> {
    let mut all = Vec::new();
    while !rest.is_empty() && !rest.starts_with([')', '|']) {
        let mut one = single(rest)?;
        while let Some(sign) = rest.chars().next().filter(|c| "?*+".contains(*c)) {
            *rest = &rest[1..];
            let inside = Box::new(one);
            one = match sign {
                '?' => Expression::Optional(inside),
                '*' => Expression::Many(inside),
                _ => Expression::Some(inside),
            };
        }
        all.push(one);
    }
    ensure!(!all.is_empty(), "a pattern matches nothing");
    Ok(if all.len() == 1 { all.remove(0) } else { Expression::Sequence(all) })
}

fn single(rest: &mut &str) -> Result<Expression> {
    if let Some(after) = rest.strip_prefix('(') {
        *rest = after;
        let inside = either(rest)?;
        *rest = rest.strip_prefix(')').context("a group has no end")?;
        return Ok(Expression::Group(match inside {
            Expression::Either(all) => all,
            one => vec![one],
        }));
    }
    let Some(after) = rest.strip_prefix('[') else {
        return Ok(Expression::One { of: vec![set(rest)?], is_class: false });
    };
    *rest = after;
    let mut of = Vec::new();
    while !rest.starts_with(']') {
        ensure!(!rest.is_empty(), "a class has no end");
        let one = class_member(rest)?;
        // A stroke at the end of a class is itself.
        let range = rest.strip_prefix('-').filter(|after| !after.starts_with(']'));
        of.push(match (one, range) {
            (Set::Character(low), Some(after)) => {
                *rest = after;
                match class_member(rest)? {
                    Set::Character(high) if low <= high => Set::Range(low, high),
                    _ => bail!("a range that ends below its start"),
                }
            }
            (one, _) => one,
        });
    }
    *rest = &rest[1..];
    ensure!(!of.is_empty(), "a class without a character");
    Ok(Expression::One { of, is_class: true })
}

/// A character of a class, where most signs are themselves.
fn class_member(rest: &mut &str) -> Result<Set> {
    match rest.chars().next().context("a class has no end")? {
        '\\' => set(rest),
        c if "[]^".contains(c) => bail!("`{c}` in a class"),
        c => {
            *rest = &rest[c.len_utf8()..];
            Ok(Set::Character(c))
        }
    }
}

fn set(rest: &mut &str) -> Result<Set> {
    if let Some(after) = rest.strip_prefix("\\p{") {
        let (name, after) = after.split_once('}').context("a property has no end")?;
        *rest = after;
        return Ok(Set::Property(name.to_string()));
    }
    let is_escaped = rest.starts_with('\\');
    let c = rest[usize::from(is_escaped)..].chars().next().context("a pattern ends after `\\`")?;
    ensure!(is_escaped == SIGNS.contains(c), "`{c}` in a pattern");
    *rest = &rest[usize::from(is_escaped) + c.len_utf8()..];
    Ok(Set::Character(c))
}

impl fmt::Display for Pattern {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "/{}/{}", self.whole, if self.is_unicode { "u" } else { "" })
    }
}

impl fmt::Display for Expression {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let joined = |all: &[Expression], between: &str| {
            all.iter().map(Expression::to_string).collect::<Vec<_>>().join(between)
        };
        match self {
            Expression::One { of, is_class } => {
                let inside: String = of.iter().map(|set| set.shown(*is_class)).collect();
                if *is_class { write!(f, "[{inside}]") } else { write!(f, "{inside}") }
            }
            Expression::Sequence(all) => write!(f, "{}", joined(all, "")),
            Expression::Group(all) => write!(f, "({})", joined(all, "|")),
            Expression::Either(all) => write!(f, "{}", joined(all, "|")),
            Expression::Optional(one) => write!(f, "{one}?"),
            Expression::Many(one) => write!(f, "{one}*"),
            Expression::Some(one) => write!(f, "{one}+"),
        }
    }
}

impl Set {
    fn shown(&self, is_class: bool) -> String {
        match self {
            Set::Character(c) if !is_class && SIGNS.contains(*c) => format!("\\{c}"),
            Set::Character(c) => c.to_string(),
            Set::Range(low, high) => format!("{low}-{high}"),
            Set::Property(name) => format!("\\p{{{name}}}"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 067 FR3: patterns are read and printed as the text has them.
    #[test]
    fn patterns_go_around() {
        for text in [
            "/0[iu]?/",
            r"/[0-9]*\.[0-9]+([eE][+-]?[0-9]+)?[fh]?/",
            r"/([_\p{XID_Start}][\p{XID_Continue}]+)|([\p{XID_Start}])/u",
            "/a|(b|cd)*/",
        ] {
            assert_eq!(Pattern::read(text).unwrap().to_string(), text);
        }
        let Expression::Sequence(parts) = Pattern::read("/0[+-][a-f]/").unwrap().whole else {
            panic!("no sequence")
        };
        assert_eq!(
            parts[1],
            Expression::One { of: vec![Set::Character('+'), Set::Character('-')], is_class: true }
        );
        assert_eq!(parts[2], Expression::One { of: vec![Set::Range('a', 'f')], is_class: true });
    }

    /// spec 067 FR3: what the reader does not know stops it.
    #[test]
    fn unknown_patterns_are_refused() {
        for text in [
            "0", "/0", "/0/i", "//", "/(0/", "/0)/", "/[0/", "/[]/", "/[^0]/", "/./", "/[b-a]/", r"/\d/",
            "/a||b/",
        ] {
            assert!(Pattern::read(text).is_err(), "{text}");
        }
    }
}
