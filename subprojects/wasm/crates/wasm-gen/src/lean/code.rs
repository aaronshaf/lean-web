//! The body of a definition, from the steps that come before its result.

use std::collections::BTreeSet;

use anyhow::{Result, bail};

use super::exp::{Step, app, exists, identifiers, operand, paren};

/// Lines of a body. If something in it can be undefined it is a block of `do`, whose result is an `Option`.
#[derive(Clone, Debug)]
pub struct Block {
    pub monadic: bool,
    pub lines: Vec<String>,
}

fn further_in(lines: &[String]) -> impl Iterator<Item = String> + '_ {
    lines.iter().map(|l| format!("  {l}"))
}

impl Block {
    pub fn new(line: impl Into<String>) -> Block {
        Block { monadic: false, lines: vec![line.into()] }
    }

    fn is_none(&self) -> bool {
        matches!(self.lines.as_slice(), [l] if l == "none")
    }

    /// The block after `head`, on the same line if it is one.
    pub fn after(&self, head: &str) -> Vec<String> {
        match (self.monadic, self.lines.as_slice()) {
            (false, [line]) => vec![format!("{head} {line}")],
            (monadic, lines) => {
                let first = if monadic { format!("{head} do") } else { head.to_string() };
                std::iter::once(first).chain(further_in(lines)).collect()
            }
        }
    }

    /// The block as a part of another one of the same kind.
    fn inside(&self, head: &str) -> Vec<String> {
        match self.lines.as_slice() {
            [line] => vec![format!("{head} {line}")],
            lines => std::iter::once(head.to_string()).chain(further_in(lines)).collect(),
        }
    }
}

/// `yes` where the proposition holds, and else `no`.
fn either(prop: &str, yes: &Block, no: &Block) -> Block {
    // `else if` needs no further step in.
    let rest = match no.lines.split_first() {
        Some((first, more)) if first.starts_with("if ") => {
            std::iter::once(format!("else {first}")).chain(more.iter().cloned()).collect()
        }
        _ => no.inside("else"),
    };
    Block {
        monadic: yes.monadic || no.monadic,
        lines: [yes.inside(&format!("if {prop} then")), rest].concat(),
    }
}

/// The steps that give something a name that `end` needs, itself or through others.
fn needed(steps: &[Step], end: &Block) -> Vec<Step> {
    let mut words: BTreeSet<String> = end.lines.iter().flat_map(|l| identifiers(l)).collect();
    let mut out = Vec::new();
    for step in steps.iter().rev() {
        let (name, text) = match step {
            Step::Let { var, term, .. } | Step::Def { var, term } => (var, term),
            Step::Need { name: Some(h), prop } => (h, prop),
            _ => continue,
        };
        if words.contains(name) {
            words.extend(identifiers(text));
            out.insert(0, step.clone());
        }
    }
    out
}

/// `end` after the steps, where `other` is what holds if one of them fails: because a condition does not hold, or because
/// something in it is undefined. The source's evaluator goes on to the next clause in both cases.
pub fn block(steps: &[Step], end: Block, other: &Block) -> Result<Block> {
    if !other.is_none() && steps.iter().any(|s| matches!(s, Step::Let { .. } | Step::Need { .. })) {
        let end = block(&needed(steps, &end), end, &Block::new("none"))?;
        return Ok(either(&exists(steps, "True")?, &end, other));
    }
    let nothing = Block::new("none");
    let mut out = end;
    let mut rest = steps;
    while let Some((step, before)) = rest.split_last() {
        rest = before;
        let fails = other.is_none();
        match step {
            Step::Let { var, term, .. } => {
                if out.lines == [format!("some {}", paren(var))] {
                    out = Block::new(term.clone());
                } else {
                    out.lines.insert(0, format!("let {var} ← {term}"));
                    out.monadic = true;
                }
            }
            Step::Def { var, term } => out.lines.insert(0, format!("let {var} := {term}")),
            Step::Match { pat, sure: true, term } => {
                out.lines.insert(0, format!("let {} := {term}", paren(pat)))
            }
            Step::Match { pat, term, .. } if fails => {
                out.lines.insert(0, format!("let {} := {term} | none", paren(pat)));
                out.monadic = true;
            }
            Step::Match { pat, term, .. } => {
                let mut lines = vec![format!("match {term} with")];
                lines.extend(out.inside(&format!("| {pat} =>")));
                lines.extend(other.inside("| _ =>"));
                out = Block { monadic: out.monadic || other.monadic, lines };
            }
            Step::Need { name: Some(h), prop } => {
                out.lines = out.inside(&format!("if {h} : {prop} then"));
                out.lines.push("else none".into());
            }
            Step::Need { .. } | Step::Cond(_) => {
                // Conditions that follow each other and fail alike are one.
                let of = |s: &Step| match s {
                    Step::Need { name: None, prop } => Some((prop.clone(), true)),
                    Step::Cond(prop) => Some((prop.clone(), fails)),
                    _ => None,
                };
                let (prop, none) = of(step).unwrap_or_default();
                let mut props = vec![prop];
                while let Some((p, true)) = rest.last().and_then(of).map(|(p, n)| (p, n == none)) {
                    props.insert(0, p);
                    rest = &rest[..rest.len() - 1];
                }
                let all = match props.as_slice() {
                    [p] => p.clone(),
                    _ => props.iter().map(|p| operand(p, 34)).collect::<Vec<_>>().join(" ∧ "),
                };
                out = either(&all, &out, if none { &nothing } else { other });
            }
            Step::Graph { prop, .. } => bail!("a relation in a function: {prop}"),
            Step::Any { .. } => bail!("any value in a function"),
        }
    }
    Ok(out)
}

/// `some result` after the steps, on one line.
pub fn optional(steps: &[Step], result: &str) -> Result<String> {
    let mut out = app("some", &[result.to_string()]);
    let mut monadic = false;
    let close = |s: &str, monadic: bool| if monadic { format!("(do {s})") } else { s.to_string() };
    for step in steps.iter().rev() {
        out = match step {
            Step::Let { var, term, .. } if !monadic && out == app("some", std::slice::from_ref(var)) => {
                term.clone()
            }
            Step::Let { var, term, .. } => {
                monadic = true;
                // A block at the end of the term would take what follows.
                let term = if term.contains(" do ") { format!("({term})") } else { term.clone() };
                format!("let {var} ← {term}; {out}")
            }
            Step::Def { var, term } => format!("let {var} := {term}; {out}"),
            Step::Match { pat, sure: true, term } => format!("let {} := {term}; {out}", paren(pat)),
            Step::Match { pat, term, .. } => {
                let inner = close(&out, monadic);
                monadic = false;
                format!("(match {term} with | {pat} => {inner} | _ => none)")
            }
            Step::Cond(_) | Step::Need { .. } => {
                let (head, prop) = match step {
                    Step::Need { name: Some(h), prop } => (format!("{h} : "), prop),
                    Step::Need { prop, .. } | Step::Cond(prop) => (String::new(), prop),
                    _ => unreachable!(),
                };
                let inner = close(&out, monadic);
                monadic = false;
                format!("if {head}{prop} then {inner} else none")
            }
            Step::Graph { prop, .. } => bail!("a relation in a function: {prop}"),
            Step::Any { .. } => bail!("any value in a function"),
        };
    }
    Ok(if monadic { format!("do {out}") } else { out })
}

/// What becomes of a clause, on one line: `result` where the steps hold, and else whether one is false or undefined.
pub fn tried(steps: &[Step], result: &str) -> Result<String> {
    let mut out = app(".taken", &[result.to_string()]);
    for step in steps.iter().rev() {
        out = match step {
            Step::Let { var, term, .. } => {
                format!("(match {term} with | some {var} => {out} | none => .undefined)")
            }
            Step::Def { var, term } => format!("let {var} := {term}; {out}"),
            Step::Match { pat, sure: true, term } => format!("let {} := {term}; {out}", paren(pat)),
            Step::Match { pat, term, .. } => format!("(match {term} with | {pat} => {out} | _ => .no)"),
            Step::Need { name: Some(h), prop } => format!("if {h} : {prop} then {out} else .undefined"),
            Step::Need { prop, .. } => format!("if {prop} then {out} else .undefined"),
            Step::Cond(prop) => format!("if {prop} then {out} else .no"),
            Step::Graph { prop, .. } => bail!("a relation in a function: {prop}"),
            Step::Any { .. } => bail!("any value in a function"),
        };
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 016 FR1: what a definition does where a step fails is what the source says: nothing, or the next clause.
    #[test]
    fn steps_come_before_the_result() {
        let steps = [
            Step::Let { var: "n".into(), term: "f x".into(), typ: "Nat".into() },
            Step::Cond("0 < n".into()),
        ];
        let b = block(&steps, Block::new("some (n - 1)"), &Block::new("none")).unwrap();
        assert!(b.monadic);
        assert_eq!(b.lines, ["let n ← f x", "if 0 < n then some (n - 1)", "else none"]);
        // A condition that does not hold leads to the next clause, and so does one that is undefined.
        let b = block(&steps, Block::new("some 1"), &Block::new("some 0")).unwrap();
        assert!(!b.monadic);
        assert_eq!(b.lines, ["if ∃ n ∈ f x, 0 < n then some 1", "else some 0"]);
        let b = block(&steps, Block::new("some (n - 1)"), &Block::new("some 0")).unwrap();
        assert!(b.monadic);
        assert_eq!(b.lines, ["if ∃ n ∈ f x, 0 < n then", "  let n ← f x", "  some (n - 1)", "else some 0"]);
        assert_eq!(
            tried(&steps, "some 1").unwrap(),
            "(match f x with | some n => if 0 < n then .taken (some 1) else .no | none => .undefined)"
        );
        assert_eq!(
            optional(&steps, "n - 1").unwrap(),
            "do let n ← f x; if 0 < n then some (n - 1) else none"
        );
    }
}
