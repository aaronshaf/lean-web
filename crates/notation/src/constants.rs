//! The constants that a standard names: `msPerDay = *86400000*<sub>𝔽</sub> = msPerHour × 𝔽(HoursPerDay)`
//! (§21.4.1.2). In the generated Lean their values stand in their place.

use std::collections::BTreeMap;

use anyhow::{Context, Result, bail, ensure};

use crate::edition::Transcribed;
use crate::file::{Header, Item};
use crate::term::{Line, Term};

/// Each constant with its value, a number that is written out.
#[derive(Default)]
pub struct Constants(BTreeMap<String, Term>);

/// A whole number, and whether it is a Number of the language or a mathematical value.
type Whole = (bool, i128);

impl Constants {
    /// The constants that the parts define. A definition that has more than the value has to give it:
    /// 86400000 is msPerHour × HoursPerDay.
    pub fn of(parts: &[Transcribed]) -> Result<Constants> {
        let mut out = Constants::default();
        for item in parts.iter().flat_map(|part| &part.clauses).flat_map(|clause| &clause.items) {
            let Item::Constants(facts) = item else { continue };
            for fact in facts {
                let (name, value, definition) = match fact.parts()[1].parts() {
                    [name, value] => (name, value, None),
                    [name, value, definition] => (name, value, Some(definition)),
                    _ => bail!("not a constant: {fact:?}"),
                };
                let name = name.parts().first().map(Term::text).context("a constant without a name")?;
                let is = out.whole(value).with_context(|| format!("the constant {name}"))?;
                if let Some(definition) = definition {
                    let calculated = out.whole(definition).with_context(|| format!("the constant {name}"))?;
                    ensure!(is == calculated, "{name} is {} by its definition", calculated.1);
                }
                ensure!(out.0.insert(name.to_string(), value.clone()).is_none(), "{name} is defined twice");
            }
        }
        Ok(out)
    }

    fn whole(&self, term: &Term) -> Result<Whole> {
        let number = |text: &str| text.parse::<i128>().with_context(|| format!("not a whole number: {text}"));
        match term {
            Term::Node("math", parts) => Ok((false, number(parts[0].text())?)),
            Term::Node("number", parts) => Ok((true, number(parts[0].text())?)),
            Term::Node("constant", _) => self.whole(self.value(term)?),
            Term::Node("prim", parts) => match (parts[0].text(), parts[1].parts()) {
                ("toNumber", [of]) => Ok((true, self.whole(of)?.1)),
                ("mul", [a, b]) => {
                    let (a, b) = (self.whole(a)?, self.whole(b)?);
                    ensure!(a.0 == b.0, "a Number times a mathematical value");
                    Ok((a.0, a.1.checked_mul(b.1).context("too large a constant")?))
                }
                _ => bail!("not a value of a constant: {term:?}"),
            },
            _ => bail!("not a value of a constant: {term:?}"),
        }
    }

    /// The value of the constant that `term` names.
    fn value(&self, term: &Term) -> Result<&Term> {
        let name = term.parts()[0].text();
        self.0.get(name).with_context(|| format!("no constant {name}"))
    }

    fn term(&self, term: &Term) -> Result<Term> {
        let all = |parts: &[Term]| parts.iter().map(|p| self.term(p)).collect::<Result<Vec<_>>>();
        Ok(match term {
            Term::Node("constant", _) => self.value(term)?.clone(),
            Term::Node(head, parts) => Term::Node(head, all(parts)?),
            Term::List(parts) => Term::List(all(parts)?),
            Term::Word(_) | Term::Meta(_) => term.clone(),
        })
    }

    fn lines(&self, lines: &[Line]) -> Result<Vec<Line>> {
        let one = |line: &Line| {
            let (label, step) = (line.label.clone(), self.term(&line.step)?);
            Ok(Line { label, step, body: self.lines(&line.body)? })
        };
        lines.iter().map(one).collect()
    }

    /// Put the values in the place of the names, in steps and in the types of headers.
    pub fn put_in(&self, parts: &mut [Transcribed]) -> Result<()> {
        for item in parts.iter_mut().flat_map(|part| &mut part.clauses).flat_map(|clause| &mut clause.items) {
            match item {
                Item::Algorithm(header, steps) => {
                    let params = header.params.iter().map(|p| self.term(p)).collect::<Result<_>>()?;
                    let returns = header.returns.as_ref().map(|r| self.term(r)).transpose()?;
                    *header = Header { params, returns, ..header.clone() };
                    *steps = self.lines(steps)?;
                }
                Item::Rule(_, steps) | Item::Property(_, _, steps) => *steps = self.lines(steps)?,
                _ => {}
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parts(definition: &str) -> Vec<Transcribed> {
        let text = format!(
            "\
clause sec-a

  constants
    where constant(@secondsPerDay, 86400)
    where constant(@msPerDay, 86400000𝔽, {definition})

  operation Days(t: Number): Number
    return t / @msPerDay
"
        );
        vec![Transcribed {
            id: "sec-a".into(),
            top: "sec-a".into(),
            clauses: crate::file::parse(&text).expect("the notation reads"),
            layout: String::new(),
            words: crate::layout::Words::default(),
        }]
    }

    /// spec 010 FR1: a constant stands for its value.
    #[test]
    fn a_constant_is_its_value() {
        let mut parts = parts("1000𝔽 * #toNumber(@secondsPerDay)");
        let constants = Constants::of(&parts).expect("they are defined");
        constants.put_in(&mut parts).expect("they are known");
        assert!(crate::file::show(&parts[0].clauses).contains("return t / 86400000𝔽"));
    }

    /// spec 010 FR3: a definition that gives another number than the text says is refused.
    #[test]
    fn a_constant_with_two_values_is_refused() {
        let error =
            Constants::of(&parts("100𝔽 * #toNumber(@secondsPerDay)")).err().expect("the numbers differ");
        assert!(format!("{error:#}").contains("msPerDay is 8640000 by its definition"), "{error:#}");
        let error =
            Constants::of(&parts("1000 * #toNumber(@secondsPerDay)")).err().expect("the types differ");
        assert!(format!("{error:#}").contains("a Number times a mathematical value"), "{error:#}");
    }
}
