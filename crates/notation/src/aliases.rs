//! The aliases of an algorithm: where they are defined, and what a closure takes from around it.
//!
//! ECMA-262 says what an Abstract Closure captures. The web standards do not: their "the following series
//! of steps" and "steps that …" refer to the aliases of the algorithm around them. So in a transcription
//! of a web standard a closure has no list of captures, and the generator finds it.
//!
//! Such steps can also change an alias: “Queue a global task … to run these steps: … Increment _completedTasks_.” The alias is the
//! same one in all steps, whenever they run. A closure has values, so one that is captured and set somewhere is a Record with its
//! value in the field [[value]], which is what all of them have.

use std::collections::BTreeSet;

use anyhow::{Result, ensure};

use crate::term::{BEFORE, Line, Term};

/// The aliases that steps define and those they refer to.
#[derive(Default)]
struct Aliases {
    defined: BTreeSet<String>,
    used: BTreeSet<String>,
}

/// Write down what the closures of an algorithm capture, and check that every alias is defined.
pub fn resolve(params: &[Term], lines: &mut Vec<Line>) -> Result<()> {
    let shared = shared(lines)?;
    if !shared.is_empty() {
        // One that is not given has no value to share. A default is one, and is given before.
        let is_open = |param: &&Term| param.parts()[0].text() == "optional" && param.parts().len() < 4;
        let open = params.iter().filter(is_open).map(|param| param.parts()[1].text().to_string());
        let open: BTreeSet<String> = open.filter(|name| shared.contains(name)).collect();
        ensure!(open.is_empty(), "a closure shares {}, which does not have to be given", list(&open));
        share(lines, &shared)?;
        // Behind the steps that give the defaults, which are the last line.
        make_shared(lines, params.iter().map(|param| param.parts()[1].text()), &shared);
    }
    let free = free(params, lines)?;
    ensure!(free.is_empty(), "nothing defines {}", list(&free));
    Ok(())
}

fn var(name: &str) -> Term {
    Term::node("var", vec![Term::word(name)])
}

/// `Record { [[value]]: x }`
fn of_value(value: Term) -> Term {
    Term::node(
        "record",
        vec![Term::word("Record"), Term::List(vec![Term::node("init", vec![Term::word("value"), value])])],
    )
}

/// The aliases that some closure in the steps takes from around it and that some step sets.
fn shared(lines: &[Line]) -> Result<BTreeSet<String>> {
    let set = changed(lines);
    let mut captured = BTreeSet::new();
    if !set.is_empty() {
        taken(lines, &mut captured)?;
    }
    Ok(captured.intersection(&set).cloned().collect())
}

/// Put the values that the steps are given into the Records that the steps have for them.
fn make_shared<'n>(lines: &mut Vec<Line>, given: impl Iterator<Item = &'n str>, shared: &BTreeSet<String>) {
    let one = |name| Line::of(Term::node("set", vec![var(name), of_value(var(name))]));
    let body: Vec<Line> = given.filter(|name| shared.contains(*name)).map(one).collect();
    if !body.is_empty() {
        lines.push(Line { label: None, step: Term::node(BEFORE, vec![]), body });
    }
}

/// The aliases that some closure in the steps takes from around it.
fn taken(lines: &[Line], out: &mut BTreeSet<String>) -> Result<()> {
    fn inside(term: &Term, out: &mut BTreeSet<String>) {
        if let Term::Node("inline", parts) = term {
            out.extend(free_inside(parts));
        }
        term.parts().iter().for_each(|part| inside(part, out));
    }
    for line in lines {
        inside(&line.step, out);
        let mut step = line.step.clone();
        if let Some([params, _]) = closure(&mut step) {
            out.extend(free(params.parts(), &mut line.body.clone())?);
        }
        taken(&line.body, out)?;
    }
    Ok(())
}

/// Put the value of each of these aliases into the field of a Record that every step has.
fn share(lines: &mut [Line], names: &BTreeSet<String>) -> Result<()> {
    fn without(names: &BTreeSet<String>, own: &BTreeSet<String>) -> BTreeSet<String> {
        names.difference(own).cloned().collect()
    }
    fn read(term: &Term, names: &BTreeSet<String>) -> Term {
        match term {
            Term::Node("var", x) if names.contains(x[0].text()) => {
                Term::node("field", vec![term.clone(), Term::word("value")])
            }
            // The parameters of a closure are its own, and what a loop on the line goes over is another one each time.
            Term::Node("inline", parts) if !parts[2].parts().is_empty() => {
                let others = without(names, &names_of(&parts[2]));
                Term::node("inline", vec![read(&parts[0], &others), parts[1].clone(), parts[2].clone()])
            }
            Term::Node(
                head @ ("foreachdo" | "foreachif" | "some" | "every" | "one" | "find" | "filter"),
                parts,
            ) => {
                let others = without(names, &BTreeSet::from([parts[0].text().to_string()]));
                Term::node(head, vec![parts[0].clone(), read(&parts[1], names), read(&parts[2], &others)])
            }
            Term::Node(head, parts) => {
                let inner = |part: &Term| read(part, names);
                let parts: Vec<Term> = parts.iter().map(inner).collect();
                match (*head, parts.as_slice()) {
                    ("let", [name, value]) if names.contains(name.text()) => {
                        Term::node("let", vec![name.clone(), of_value(value.clone())])
                    }
                    ("lets", [all, _]) if all.parts().iter().any(|name| names.contains(name.text())) => {
                        let mut steps = vec![Term::node("lets", parts.clone())];
                        for name in all.parts().iter().filter(|name| names.contains(name.text())) {
                            steps.push(Term::node("set", vec![var(name.text()), of_value(var(name.text()))]));
                        }
                        Term::node("steps", vec![Term::List(steps)])
                    }
                    _ => Term::Node(head, parts),
                }
            }
            Term::List(parts) => Term::List(parts.iter().map(|part| read(part, names)).collect()),
            Term::Word(_) | Term::Meta(_) => term.clone(),
        }
    }
    for line in lines {
        // These two write into an alias in their own way.
        if let Term::Node("catch", parts) = &line.step {
            ensure!(
                !names.contains(parts[1].text()),
                "a closure shares the result that an exception is taken from"
            );
        }
        if let Term::Node("letorjump", parts) = &line.step {
            let is_shared = names.contains(parts[0].text()) || names.contains(parts[2].text());
            ensure!(!is_shared, "a closure shares what a step gives or jumps with");
        }
        // What a loop on the line goes over is its own too, and there is no line where it could be put into a Record.
        let mut looped = BTreeSet::new();
        for (name, step) in loops_on(&line.step) {
            let inside = Line { label: None, step: step.clone(), body: line.body.clone() };
            ensure!(!shared(&[inside])?.contains(name), "a closure shares _{name}_ of a loop on its line");
            looped.insert(name.to_string());
        }
        line.step = read(&line.step, names);
        let names = &without(names, &looped);
        // The parameters of a closure are its own, and one that its steps change and a closure in it takes is one alias for both.
        if let Some([params, _]) = closure(&mut line.step) {
            let own = names_of(params);
            let mine: BTreeSet<String> = shared(&line.body)?.intersection(&own).cloned().collect();
            let is_open = |param: &Term| {
                param.parts()[0].text() == "optional" && mine.contains(param.parts()[1].text())
            };
            ensure!(
                !params.parts().iter().any(is_open),
                "a closure shares what its caller does not have to give"
            );
            share(&mut line.body, &without(names, &own).union(&mine).cloned().collect())?;
            make_shared(&mut line.body, own.iter().map(String::as_str), &mine);
            continue;
        }
        share(&mut line.body, names)?;
        // What a loop goes over is another one each time.
        let looped = match &line.step {
            Term::Node(
                "foreach" | "foreachif" | "foreachpair" | "foreachat" | "ifthrows" | "catch",
                parts,
            ) => parts.as_slice(),
            _ => &[],
        };
        let looped =
            looped.iter().filter_map(|part| if let Term::Word(name) = part { Some(name) } else { None });
        make_shared(&mut line.body, looped.map(String::as_str), names);
    }
    Ok(())
}

/// What the loops on a line go over, each with its step.
fn loops_on(step: &Term) -> Vec<(&str, &Term)> {
    let mut out: Vec<(&str, &Term)> = step.parts().iter().flat_map(loops_on).collect();
    if let Term::Node("foreachdo", parts) = step {
        out.push((parts[0].text(), &parts[2]));
    }
    out
}

/// The aliases of an algorithm that nothing defines.
pub fn undefined(params: &[Term], lines: &mut [Line]) -> BTreeSet<String> {
    free(params, lines).unwrap_or_default()
}

fn list(names: &BTreeSet<String>) -> String {
    names.iter().map(|name| format!("_{name}_")).collect::<Vec<_>>().join(", ")
}

/// The aliases that some steps with parameters take from around them.
fn free(params: &[Term], lines: &mut [Line]) -> Result<BTreeSet<String>> {
    let mut found = Aliases::default();
    found.defined.extend(params.iter().map(|param| param.parts()[1].text().to_string()));
    walk(lines, &mut found)?;
    Ok(found.used.difference(&found.defined).cloned().collect())
}

fn walk(lines: &mut [Line], found: &mut Aliases) -> Result<()> {
    for line in lines {
        inline(&mut line.step);
        term(&line.step, found);
        match closure(&mut line.step) {
            Some([params, captures]) => {
                ensure!(captures.parts().is_empty(), "a web standard does not say what a closure captures");
                let taken = free(params.parts(), &mut line.body)?;
                *captures = Term::List(taken.iter().map(Term::word).collect());
                found.used.extend(taken);
            }
            _ => walk(&mut line.body, found)?,
        }
    }
    Ok(())
}

/// The aliases a step defines and refers to, without the steps under it.
fn term(term: &Term, found: &mut Aliases) {
    if let Term::Node(head, parts) = term {
        let name = |i: usize| parts[i].text().to_string();
        match *head {
            "var" => {
                found.used.insert(name(0));
            }
            "let" | "foreach" | "foreachdo" | "foreachif" | "some" | "every" | "one" | "find" | "filter" => {
                found.defined.insert(name(0));
            }
            "foreachpair" => found.defined.extend([name(0), name(1)]),
            "abortwhen" => found.defined.extend(parts.get(1).map(|alias| alias.text().to_string())),
            "foreachat" => found.defined.extend([name(0), name(2)]),
            "ifthrows" => {
                found.defined.insert(name(1));
            }
            "catch" => {
                found.defined.insert(name(0));
                found.used.insert(name(1));
            }
            "letorjump" => {
                found.defined.insert(name(0));
                found.used.insert(name(2));
            }
            "lets" => found.defined.extend(parts[0].parts().iter().map(|name| name.text().to_string())),
            // The steps under the line have its parameters.
            "closure" => return,
            "inline" => {
                found.used.extend(free_inside(parts));
                return;
            }
            // `#threw(e)` gives the exception a name, and `rest(x)` a parameter to the steps after it.
            "pred" | "prim" if name(0) == "threw" => {
                found.defined.extend(parts[1].parts().iter().map(|name| name.parts()[0].text().to_string()));
                return;
            }
            "rest" => {
                found
                    .defined
                    .extend(parts[0].parts().iter().map(|param| param.parts()[1].text().to_string()));
                return;
            }
            _ => {}
        }
    }
    term_parts(term, found);
}

/// The names of a closure's parameters.
pub fn params_of(params: &Term) -> BTreeSet<String> {
    names_of(params)
}

/// The names of a closure's parameters.
fn names_of(params: &Term) -> BTreeSet<String> {
    params.parts().iter().map(|param| param.parts()[1].text().to_string()).collect()
}

/// The aliases that a closure whose steps are on the line takes from around it.
pub fn free_inside(inline: &[Term]) -> BTreeSet<String> {
    let mut found = Aliases { defined: names_of(&inline[2]), ..Aliases::default() };
    term(&inline[0], &mut found);
    found.used.difference(&found.defined).cloned().collect()
}

/// Write down what the closures whose steps are on the line capture.
fn inline(whole: &mut Term) {
    if let Term::Node("inline", parts) = whole {
        parts[1] = Term::List(free_inside(parts).iter().map(Term::word).collect());
    }
    if let Term::Node(_, parts) | Term::List(parts) = whole {
        parts.iter_mut().for_each(inline);
    }
}

fn term_parts(whole: &Term, found: &mut Aliases) {
    whole.parts().iter().for_each(|part| term(part, found));
}

/// The aliases that an expression refers to, without those that it defines itself.
pub fn used(whole: &Term) -> BTreeSet<String> {
    let mut found = Aliases::default();
    term(whole, &mut found);
    found.used.difference(&found.defined).cloned().collect()
}

/// The closures that a step creates, whose steps are then under it.
pub fn closures(term: &Term) -> Vec<&Term> {
    match term {
        Term::Node("closure" | "jobclosure", _) => vec![term],
        _ => term.parts().iter().flat_map(closures).collect(),
    }
}

/// The aliases that a closure with some parameters and steps takes from around it.
pub fn taken_by(params: &Term, body: &[Line]) -> BTreeSet<String> {
    fn without_captures(lines: &mut [Line]) {
        for line in lines {
            if let Some([_, captures]) = closure(&mut line.step) {
                *captures = Term::List(vec![]);
            }
            without_captures(&mut line.body);
        }
    }
    let mut body = body.to_vec();
    without_captures(&mut body);
    free(params.parts(), &mut body).expect("no closure in it says what it captures")
}

/// Whether a step creates a closure, whose steps are then under it.
pub fn has_closure(term: &Term) -> bool {
    term.is("closure") || term.parts().iter().any(has_closure)
}

/// The parameters and the captures of the closure a step creates.
fn closure(term: &mut Term) -> Option<&mut [Term; 2]> {
    match term {
        Term::Node("closure", parts) => parts.as_mut_slice().try_into().ok(),
        Term::Node(_, parts) | Term::List(parts) => parts.iter_mut().find_map(closure),
        _ => None,
    }
}

/// The aliases that steps set, those of the closures in them included.
fn changed(lines: &[Line]) -> BTreeSet<String> {
    fn set(term: &Term, out: &mut BTreeSet<String>) {
        if let Term::Node("set", parts) = term
            && let Term::Node("var", name) = &parts[0]
        {
            out.insert(name[0].text().to_string());
        }
        term.parts().iter().for_each(|part| set(part, out));
    }
    let mut out = BTreeSet::new();
    for line in lines {
        set(&line.step, &mut out);
        out.extend(changed(&line.body));
    }
    out
}

#[cfg(test)]
mod tests {
    use crate::file::{self, Item};

    fn resolved(steps: &str) -> anyhow::Result<String> {
        let text = format!("clause c\n\n  operation Op(x, optional y)\n{steps}\n");
        let mut clauses = file::parse(&text)?;
        let Item::Algorithm(header, lines) = &mut clauses[0].items[0] else { panic!("an algorithm") };
        super::resolve(&header.params, lines)?;
        Ok(file::show(&clauses))
    }

    /// spec 020 FR1: a closure of a web standard captures the aliases its steps refer to and do not define,
    /// those of a closure inside it included.
    #[test]
    fn closures_capture_what_they_refer_to() {
        let steps = "    let z = x\n    let f = closure(a)\n      let b = a + z\n      let g = closure()\n        return b + y";
        let shown = resolved(steps).expect("the steps resolve");
        assert!(shown.contains("let f = closure(a) captures (y, z)"), "{shown}");
        assert!(shown.contains("let g = closure() captures (b, y)"), "{shown}");
    }

    /// spec 020 FR1: a loop on one line defines its alias, as one with its steps under it does.
    #[test]
    fn a_loop_defines_its_alias() {
        for steps in ["    for each a in x do #append(a, y)", "    for each a in x\n      #append(a, y)"] {
            resolved(steps).expect("the steps resolve");
        }
    }

    /// spec 020 FR1: an alias nothing defines is an error, not a run that stops.
    #[test]
    fn an_alias_is_defined() {
        let error = resolved("    let f = closure(a)\n      return a + w\n    return f")
            .expect_err("w is not defined");
        assert_eq!(error.to_string(), "nothing defines _w_");
    }

    /// spec 020 FR1: an alias that a closure takes from around it and that some step sets is one alias for all of them.
    #[test]
    fn steps_share_what_one_of_them_changes() {
        let steps = "    let n = 0\n    let f = closure(n)\n      return n\n    let g = closure()\n      set n = n + x\n      return n\n    \
                     return n";
        let shown = resolved(steps).expect("the steps resolve");
        assert!(shown.contains("let n = Record { [[value]]: 0 }"), "{shown}");
        assert!(shown.contains("set n.[[value]] = n.[[value]] + x"), "{shown}");
        // The parameter of `f` has the same name and is another one.
        assert!(shown.contains("let f = closure(n)\n      return n\n"), "{shown}");
        assert!(shown.ends_with("return n.[[value]]\n"), "{shown}");
        let shown =
            resolved("    let f = closure()\n      set x = 1\n      return x").expect("x is a parameter");
        assert!(shown.contains("set x = Record { [[value]]: x }"), "{shown}");
        // A closure's own parameter, which a closure in it takes and its steps change.
        let shown = resolved(
            "    let f = closure(n)\n      let g = closure()\n        return n\n      set n = n + 1\n      return g",
        );
        let shown = shown.expect("the steps resolve");
        assert!(
            shown.contains(
                "captures (n)\n        return n.[[value]]\n      set n.[[value]] = n.[[value]] + 1"
            ),
            "{shown}"
        );
        assert!(
            shown.contains("      before the first step\n        set n = Record { [[value]]: n }"),
            "{shown}"
        );
    }

    /// spec 020 FR1: what a loop goes over is another alias each time, also where the loop or the condition is on one line, and one of the
    /// same name that steps share is not meant.
    #[test]
    fn an_item_is_no_shared_alias() {
        let around = |step: &str| {
            let steps = format!(
                "    let n = 0\n    let g = closure()\n      set n = n + 1\n    {step}\n    return n"
            );
            resolved(&steps).expect("the steps resolve")
        };
        for step in [
            "for each n in x do #append(n, y)",
            "if some n in x satisfies (n is y) then return y",
            "for each n in x satisfying (n is y)\n      set y = 1",
        ] {
            let shown = around(step);
            assert!(shown.contains(step), "{shown}");
            assert!(shown.ends_with("return n.[[value]]\n"), "{shown}");
        }
        assert!(
            around("for each n in x\n      #append(n, y)")
                .contains("#append(n.[[value]], y)\n      before the first step")
        );
        // What has no such steps is refused, and not passed over: a result that an exception is taken from, the item of a loop on one line, and
        // what does not have to be given.
        for steps in [
            "    let n = Completion(x)\n    let g = closure()\n      set n = 1\n    catch e of n\n      return e",
            "    for each n in x do perform Op(closure())\n      set n = n + 1\n      return n",
            "    let g = closure()\n      set y = 1\n      return y\n    return g",
            "    let g = closure(optional n)\n      let h = closure()\n        return n\n      set n = 1\n      return h\n    return g",
        ] {
            let error = resolved(steps).expect_err(steps).to_string();
            assert!(error.contains("a closure shares"), "{steps}: {error}");
        }
        // Over lines the item can be shared.
        let shown = resolved(
            "    for each n in x\n      perform Op(closure())\n        set n = n + 1\n        return n",
        );
        assert!(shown.expect("they resolve").contains("set n = Record { [[value]]: n }"));
    }
}
