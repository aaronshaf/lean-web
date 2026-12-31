//! The aliases of an algorithm: where they are defined, and what a closure takes from around it.
//!
//! ECMA-262 says what an Abstract Closure captures. The web standards do not: their "the following series
//! of steps" and "steps that …" refer to the aliases of the algorithm around them. So in a transcription
//! of a web standard a closure has no list of captures, and the generator finds it.
//!
//! Such steps can also change an alias: “Queue a global task … to run these steps: … Increment _completedTasks_.” The alias is the
//! same one in all steps, whenever they run. A closure has values, so one that is captured and set somewhere is a Record with its
//! value in the field [[value]], which is what all of them have.
//!
//! A text can also begin a variable with “Set”: “Set the *"in path"* flag to false.” (SVG 2 §11.5) The first step that sets an alias which no step
//! lets be something is the one that defines it, when no step before it speaks of the alias or is left out. A closure before it can read the alias, for its steps
//! run later: “If _deviceLost_ …” in the steps that `mapAsync()` of WebGPU keeps for the case that it fails, and then “Set _deviceLost_ to `true`.”
//!
//! What does not have to be given has no value then, and `size is present` asks for that. Where closures share it, its Record has the field [[value]] only when it
//! has one, and the question is one about the field.
//!
//! And the steps of a closure can be about an alias that has no value yet: “perform _pullAlgorithm_” (Streams §4.9.1) is in the steps of _pullAlgorithm_
//! itself. The Record of such an alias is made before the first step, and the step that says what it is puts the value into it.

use std::collections::BTreeSet;

use anyhow::{Result, bail, ensure};

use crate::given;
use crate::term::{BEFORE, Line, Term, UNTRANSCRIBED};

/// The aliases that steps define and those they refer to.
#[derive(Default)]
struct Aliases {
    defined: BTreeSet<String>,
    used: BTreeSet<String>,
}

/// Write down what the closures of an algorithm capture, and check that every alias is defined.
pub fn resolve(params: &[Term], lines: &mut Vec<Line>) -> Result<()> {
    let begun = introduce(params, lines);
    make_early(&params.iter().map(|param| param.parts()[1].text().to_string()).collect(), &begun, lines)?;
    let shared = shared(lines)?;
    if !shared.is_empty() {
        // One that is not given has no value to share. A default is one, and is given before.
        let is_open = |param: &&Term| param.parts()[0].text() == "optional" && param.parts().len() < 4;
        let open = params.iter().filter(is_open).map(|param| param.parts()[1].text().to_string());
        let open: BTreeSet<String> = open.filter(|name| shared.contains(name)).collect();
        ask_for_the_field(lines, &open);
        share(lines, &shared)?;
        // Behind the steps that give the defaults, which are the last line.
        make_shared(lines, params.iter().map(|param| param.parts()[1].text()), &shared, &open);
    }
    let free = free(params, lines)?;
    ensure!(free.is_empty(), "nothing defines {}", list(&free));
    Ok(())
}

fn var(name: &str) -> Term {
    Term::node("var", vec![Term::word(name)])
}

/// `x is present` is `x has field [[value]]` for a parameter that is a Record in all steps: `share` leaves the name in such a question as it is.
fn ask_for_the_field(lines: &mut [Line], open: &BTreeSet<String>) {
    fn ask(term: &mut Term, open: &BTreeSet<String>) {
        if let Term::Node("present", parts) = term
            && let Term::Node("var", name) = &parts[0]
            && open.contains(name[0].text())
        {
            *term = Term::node(HAS_VALUE, vec![name[0].clone(), Term::word("value")]);
            return;
        }
        match term {
            Term::Node(_, parts) | Term::List(parts) => parts.iter_mut().for_each(|part| ask(part, open)),
            Term::Word(_) | Term::Meta(_) => {}
        }
    }
    for line in lines {
        ask(&mut line.step, open);
        ask_for_the_field(&mut line.body, open);
    }
}

/// Such a question before `share` has seen it: its name is no value yet.
const HAS_VALUE: &str = "hasvalue";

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

/// Make the first step that sets an alias which nothing defines the one that defines it. No step before it speaks of the alias, and none is left
/// out there, which could have said what it is: “Set _idx_ to _idx_ + 1” defines nothing. Nor does it when nothing reads the alias, for that is what
/// a name with a mistake looks like, or when a step can read it where it has no value yet (`given`). The names of these aliases.
pub fn introduce(params: &[Term], lines: &mut [Line]) -> BTreeSet<String> {
    let before = lines.to_vec();
    let mut refused = BTreeSet::new();
    loop {
        let begun = begin(params, lines, &refused);
        let given::Wrong { unsure, unread } = given::follow(&begun, params, lines);
        if unsure.is_empty() && unread.is_empty() {
            return begun;
        }
        refused.extend(unsure.into_iter().chain(unread));
        lines.clone_from_slice(&before);
    }
}

/// The same, without these.
fn begin(params: &[Term], lines: &mut [Line], refused: &BTreeSet<String>) -> BTreeSet<String> {
    struct Seen<'r> {
        refused: &'r BTreeSet<String>,
        /// What the steps define themselves, and what is there around them.
        known: BTreeSet<String>,
        /// What a step spoke of so far.
        named: BTreeSet<String>,
        is_left_out: bool,
        begun: BTreeSet<String>,
    }
    fn name_all(term: &Term, out: &mut BTreeSet<String>) {
        if let Term::Node("var", name) = term {
            out.insert(name[0].text().to_string());
        }
        term.parts().iter().for_each(|part| name_all(part, out));
    }
    /// What the steps of a closure set. That they read an alias says nothing of where it begins: they run at another time.
    fn set_under(lines: &[Line], out: &mut BTreeSet<String>) {
        fn set_by(step: &Term, out: &mut BTreeSet<String>) {
            if let Term::Node("set", parts) = step
                && parts[0].is("var")
            {
                out.insert(parts[0].parts()[0].text().to_string());
            }
            step.parts().iter().for_each(|part| set_by(part, out));
        }
        for line in lines {
            set_by(&line.step, out);
            set_under(&line.body, out);
        }
    }
    fn one(step: &mut Term, seen: &mut Seen) {
        match step {
            Term::Node("set", parts) if parts[0].is("var") => {
                let name = parts[0].parts()[0].clone();
                name_all(&parts[1], &mut seen.named);
                let is_first = !seen.is_left_out
                    && !seen.refused.contains(name.text())
                    && !seen.named.contains(name.text())
                    && !seen.known.contains(name.text());
                seen.named.insert(name.text().to_string());
                if is_first {
                    seen.known.insert(name.text().to_string());
                    seen.begun.insert(name.text().to_string());
                    *step = Term::node("let", vec![name, parts[1].clone()]);
                }
            }
            Term::Node(
                "steps" | "ifthen" | "elseifthen" | "ifgoeson" | "elseifgoeson" | "ifthenelse" | "elsedo"
                | "goeson",
                parts,
            )
            | Term::List(parts) => parts.iter_mut().for_each(|part| one(part, seen)),
            _ => name_all(step, &mut seen.named),
        }
    }
    /// The steps of the algorithm or of one closure, without those of the closures in it.
    fn own(lines: &mut [Line], seen: &mut Seen) {
        for line in lines {
            one(&mut line.step, seen);
            seen.is_left_out |= line.step.is(UNTRANSCRIBED);
            match closure(&mut line.step.clone()) {
                Some(_) => set_under(&line.body, &mut seen.named),
                None => own(&mut line.body, seen),
            }
        }
    }
    fn closures_of(lines: &mut [Line], seen: &mut Seen) {
        for line in lines {
            match closure(&mut line.step.clone()) {
                Some([params, _]) => {
                    let own =
                        scope(names_of(params), &mut line.body, &seen.known, seen.is_left_out, seen.refused);
                    seen.begun.extend(own);
                }
                None => closures_of(&mut line.body, seen),
            }
        }
    }
    fn scope(
        params: BTreeSet<String>,
        lines: &mut [Line],
        around: &BTreeSet<String>,
        is_left_out: bool,
        refused: &BTreeSet<String>,
    ) -> BTreeSet<String> {
        let mut found = Aliases::default();
        // One whose closures cannot be read is refused by `resolve`.
        if walk(&mut lines.to_vec(), &mut found).is_err() {
            return BTreeSet::new();
        }
        let known = found.defined.into_iter().chain(params).chain(around.iter().cloned()).collect();
        let mut seen = Seen { refused, known, named: BTreeSet::new(), is_left_out, begun: BTreeSet::new() };
        own(lines, &mut seen);
        closures_of(lines, &mut seen);
        seen.begun
    }
    let params = params.iter().map(|param| param.parts()[1].text().to_string()).collect();
    scope(params, lines, &BTreeSet::new(), false, refused)
}

/// Give the aliases that a closure takes before they have a value a Record that is there from the start. So does one that is `begun` with “Set” and
/// that a closure shares, for no step says that it is there: another branch can be the first that sets it.
fn make_early(known: &BTreeSet<String>, begun: &BTreeSet<String>, lines: &mut Vec<Line>) -> Result<()> {
    let mut all = Aliases::default();
    walk(&mut lines.to_vec(), &mut all)?;
    let mut names = BTreeSet::new();
    early(lines, &mut known.clone(), &all.defined, false, &mut names)?;
    names
        .extend(shared(lines)?.into_iter().filter(|name| begun.contains(name) && all.defined.contains(name)));
    if !names.is_empty() {
        share(lines, &names)?;
        // Each `let` of them makes a Record now, and the closures have the one from before the first step.
        fill(lines, &names)?;
        let none = || Term::node("record", vec![Term::word("Record"), Term::List(vec![])]);
        let body = names.iter().map(|name| Line::of(Term::node("let", vec![Term::word(name), none()])));
        lines.push(Line { label: None, step: Term::node(BEFORE, vec![]), body: body.collect() });
    }
    early_in_closures(begun, lines)
}

/// The same for the steps of each closure.
fn early_in_closures(begun: &BTreeSet<String>, lines: &mut [Line]) -> Result<()> {
    for line in lines {
        match closure(&mut line.step.clone()) {
            Some([params, _]) => make_early(&names_of(params), begun, &mut line.body)?,
            None => early_in_closures(begun, &mut line.body)?,
        }
    }
    Ok(())
}

/// The aliases that closures in some steps take from around them, and that have no value yet: only the step that makes the closure or a later one
/// says what they are. `all` is what some step defines; what none does is for `resolve` to say.
fn early(
    lines: &[Line],
    known: &mut BTreeSet<String>,
    all: &BTreeSet<String>,
    is_in_a_loop: bool,
    out: &mut BTreeSet<String>,
) -> Result<()> {
    fn inside(term: &Term, out: &mut BTreeSet<String>) {
        if let Term::Node("inline", parts) = term {
            out.extend(free_inside(parts));
        }
        term.parts().iter().for_each(|part| inside(part, out));
    }
    const LOOPS: &[&str] = &[
        "while",
        "until",
        "repeat",
        "repeatwith",
        "foreach",
        "foreachif",
        "foreachpair",
        "foreachtuple",
        "foreachat",
    ];
    for line in lines {
        let (mut taken, mut own) = (BTreeSet::new(), Aliases::default());
        inside(&line.step, &mut taken);
        term(&line.step, &mut own);
        let has_closure = closure(&mut line.step.clone()).map(|[params, _]| {
            taken.extend(taken_by(params, &line.body));
        });
        // What a loop on the line goes over is there when its step makes the closure.
        let looped: Vec<&str> = loops_on(&line.step).into_iter().map(|(name, _)| name).collect();
        taken.retain(|name| !known.contains(name) && all.contains(name) && !looped.contains(&name.as_str()));
        ensure!(
            taken.is_empty() || !is_in_a_loop && looped.is_empty(),
            "a closure in a loop takes {}, which has no value yet",
            list(&taken)
        );
        out.extend(taken);
        known.extend(own.defined);
        if has_closure.is_none() {
            let is_a_loop = matches!(line.step, Term::Node(head, _) if LOOPS.contains(&head));
            early(&line.body, known, all, is_in_a_loop || is_a_loop, out)?;
        }
    }
    Ok(())
}

/// `let x = Record { [[value]]: y }` puts _y_ into the Record that _x_ is already.
fn fill(lines: &mut [Line], names: &BTreeSet<String>) -> Result<()> {
    fn go(term: &mut Term, names: &BTreeSet<String>) -> Result<()> {
        match term {
            Term::Node("steps", parts) => {
                let Term::List(steps) = &mut parts[0] else { return Ok(()) };
                return steps.iter_mut().try_for_each(|step| go(step, names));
            }
            Term::Node("ifthen" | "elseifthen" | "ifgoeson" | "elseifgoeson", parts) => {
                return go(&mut parts[1], names);
            }
            Term::Node("ifthenelse", parts) => {
                return parts[1..].iter_mut().try_for_each(|step| go(step, names));
            }
            Term::Node("elsedo" | "goeson", parts) => return go(&mut parts[0], names),
            Term::Node("let", parts) if names.contains(parts[0].text()) => {
                let Term::Node("record", record) = &parts[1] else { bail!("`share` makes a Record") };
                let value = record[1].parts()[0].parts()[1].clone();
                let field = Term::node("field", vec![var(parts[0].text()), Term::word("value")]);
                *term = Term::node("set", vec![field, value]);
            }
            _ => {}
        }
        let mut found = Aliases::default();
        self::term(term, &mut found);
        found.defined.retain(|name| names.contains(name));
        ensure!(found.defined.is_empty(), "a closure takes {} before a step finds it", list(&found.defined));
        Ok(())
    }
    for line in lines {
        go(&mut line.step, names)?;
        let own = closure(&mut line.step.clone()).map(|[params, _]| names_of(params)).unwrap_or_default();
        fill(&mut line.body, &names.difference(&own).cloned().collect())?;
    }
    Ok(())
}

/// Put the values that the steps are given into the Records that the steps have for them. The Record of one that is `open` and was not given has nothing in it.
fn make_shared<'n>(
    lines: &mut Vec<Line>,
    given: impl Iterator<Item = &'n str>,
    shared: &BTreeSet<String>,
    open: &BTreeSet<String>,
) {
    let one = |name: &str| {
        let set = Term::node("set", vec![var(name), of_value(var(name))]);
        if !open.contains(name) {
            return Line::of(set);
        }
        let none = Term::node("record", vec![Term::word("Record"), Term::List(vec![])]);
        let is_given = Term::node("present", vec![var(name)]);
        Line::of(Term::node("ifthenelse", vec![is_given, set, Term::node("set", vec![var(name), none])]))
    };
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
            Term::Node(HAS_VALUE, x) => Term::node("hasfield", vec![var(x[0].text()), x[1].clone()]),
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
            make_shared(&mut line.body, own.iter().map(String::as_str), &mine, &BTreeSet::new());
            continue;
        }
        share(&mut line.body, names)?;
        // What a loop goes over is another one each time.
        let looped = match &line.step {
            Term::Node(
                "foreach" | "foreachif" | "foreachpair" | "foreachat" | "ifthrows" | "catch",
                parts,
            ) => parts.as_slice(),
            Term::Node("foreachtuple", parts) => parts[0].parts(),
            _ => &[],
        };
        let looped =
            looped.iter().filter_map(|part| if let Term::Word(name) = part { Some(name) } else { None });
        make_shared(&mut line.body, looped.map(String::as_str), names, &BTreeSet::new());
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
    introduce(params, lines);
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

/// The name that a word is; none for a place of a pattern, where every name can stand.
fn name_of(term: &Term) -> Option<String> {
    match term {
        Term::Word(name) => Some(name.clone()),
        _ => None,
    }
}

/// The aliases a step defines and refers to, without the steps under it.
fn term(term: &Term, found: &mut Aliases) {
    if let Term::Node(head, parts) = term {
        let name = |i: usize| parts.get(i).and_then(name_of);
        match *head {
            "var" => found.used.extend(name(0)),
            "let" | "foreach" | "foreachdo" | "foreachif" | "some" | "every" | "one" | "find" | "filter" => {
                found.defined.extend(name(0));
            }
            "foreachpair" => found.defined.extend(name(0).into_iter().chain(name(1))),
            "foreachtuple" => found.defined.extend(parts[0].parts().iter().filter_map(name_of)),
            "abortwhen" => found.defined.extend(name(1)),
            "foreachat" => found.defined.extend(name(0).into_iter().chain(name(2))),
            "ifthrows" => found.defined.extend(name(1)),
            "catch" => {
                found.defined.extend(name(0));
                found.used.extend(name(1));
            }
            "letorjump" => {
                found.defined.extend(name(0));
                found.used.extend(name(2));
            }
            "lets" => found.defined.extend(parts[0].parts().iter().filter_map(name_of)),
            // The steps under the line have its parameters.
            "closure" => return,
            "inline" => {
                found.used.extend(free_inside(parts));
                return;
            }
            // `#threw(e)` gives the exception a name, and `rest(x)` a parameter to the steps after it.
            "pred" | "prim" if name(0).is_some_and(|name| name == "threw") => {
                let names = parts[1].parts().iter().filter_map(|name| name.parts().first());
                found.defined.extend(names.filter_map(name_of));
                return;
            }
            "rest" => {
                found.defined.extend(names_of(&parts[0]));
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
    params.parts().iter().filter_map(|param| param.parts().get(1).and_then(name_of)).collect()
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

    /// spec 020 FR1: a text can begin a variable with “Set”. The first such step defines it, and the steps of a closure that set it too share it.
    #[test]
    fn a_step_that_sets_what_nothing_defines_defines_it() {
        let shown = resolved(
            "    if x is null then set y = 1; set n = 0 else set n = 1\n    set n = n + 1\n    let f = closure(a)\n      set n = a\n      set m = n\n      set m = 2\n      \
             return m\n    return n",
        );
        let shown = shown.expect("the steps resolve");
        // Both branches write into the Record that the closure has too.
        assert!(shown.contains("then set y = 1; set n.[[value]] = 0 else set n.[[value]] = 1"), "{shown}");
        assert!(
            shown.contains("      set n.[[value]] = a\n      let m = n.[[value]]\n      set m = 2\n"),
            "{shown}"
        );
        assert!(shown.ends_with("    before the first step\n      let n = Record {  }\n"), "{shown}");
        let shown = resolved("    if x is null then set n = 0 else set n = 1\n    return n")
            .expect("the steps resolve");
        assert!(shown.contains("    if x is null then let n = 0 else set n = 1\n    return n\n"), "{shown}");
        // What a closure sets is its own when nothing around it has the name.
        assert!(resolved("    let f = closure()\n      set m = 1\n      return m\n    return m").is_err());
        assert!(resolved("    set n.[[a]] = 1\n    return x").is_err());
        // “Set _n_ to _n_ + 1” speaks of a value that something gave, and so does a step that asks for it before.
        assert!(resolved("    set n = n + 1\n    return n").is_err());
        assert!(resolved("    if n is null then set n = 1\n    return n").is_err());
        // What a closure reads that comes before says nothing of where the alias begins, for its steps run later; what it sets does.
        let shown = resolved("    let f = closure()\n      return n\n    set n = 1\n    return f")
            .expect("the steps resolve");
        assert!(
            shown.contains("    set n.[[value]] = 1\n") && shown.contains("      return n.[[value]]\n"),
            "{shown}"
        );
        assert!(
            resolved("    let f = closure()\n      set n = 2\n      return n\n    set n = 1\n    return n")
                .is_err()
        );
        // Nothing reads it, or a step reads it where it has no value on some way there: behind a condition, in a loop that may never run, where a
        // jump comes from. A name with a mistake looks like both.
        assert!(resolved("    set m = 1\n    return x").is_err());
        assert!(resolved("    if x is null then set n = 1\n    return n").is_err());
        assert!(
            resolved(
                "    if x is null then\n      set n = 1\n    else if y is null then set n = 2\n    return n"
            )
            .is_err()
        );
        assert!(resolved("    for each y in x\n      set n = y\n    return n").is_err());
        assert!(
            resolved("    if x is null then jump to \"end\"\n    set n = 1\n    [end] return n").is_err()
        );
        assert!(
            resolved("    repeat\n      if x is null then break\n      set n = 1\n    return n").is_err()
        );
        assert!(resolved("    for each y in x\n      set n = y\n      perform A(n)\n    return x").is_ok());
        assert!(resolved("    if x is null then return x\n    set n = 1\n    return n").is_ok());
        assert!(resolved("    repeat\n      set n = 1\n      if x is null then break\n    return n").is_ok());
        assert!(
            resolved("    if x is null then set n = 1; jump to \"end\"\n    set n = 2\n    [end] return n")
                .is_ok()
        );
        // The step that is left out can be the one that says what it is.
        assert!(resolved("    untranscribed\n    set n = 1\n    return n").is_err());
        assert!(
            resolved(
                "    let f = closure()\n      set n = 1\n      return n\n    untranscribed\n    return f"
            )
            .is_err()
        );
        assert!(
            resolved("    if x is null then\n      set n = 1\n    else\n      set n = 2\n    return n")
                .is_ok()
        );
    }

    /// spec 020 FR1: a closure takes an alias that only a later step gives a value, or the step that makes the closure: both have one Record from
    /// the start. In Streams' tee algorithms (§4.9.1) the steps of _pullAlgorithm_ perform _pullAlgorithm_.
    #[test]
    fn a_closure_takes_what_has_no_value_yet() {
        let shown = resolved(
            "    let f = closure(n)\n      if n is 0 then return x\n      perform g.(n)\n      return f.(n - 1)\n    let g = closure(n)\n      return f.(n)\n    \
             return g.(x)",
        );
        let expected = "    set f.[[value]] = closure(n) captures (f, g, x)\n      if n is 0 then return x\n      perform g.[[value]].(n)\n      \
             return f.[[value]].(n - 1)\n    set g.[[value]] = closure(n) captures (f)\n      return f.[[value]].(n)\n    return g.[[value]].(x)\n    \
             before the first step\n      let f = Record {  }\n      let g = Record {  }\n";
        let shown = shown.expect("the steps resolve");
        assert!(shown.ends_with(expected), "{shown}");
        // Behind a condition, among other steps on a line, and in the steps of a closure.
        let shown = resolved(
            "    if x is null then let y = 1; let h = closure()\n      return h\n    let k = closure()\n      let m = closure()\n        return m\n      return m\n    \
             return k",
        );
        let shown = shown.expect("the steps resolve");
        assert!(shown.contains("set h.[[value]] = closure() captures (h)"), "{shown}");
        assert!(
            shown.contains("      set m.[[value]] = closure() captures (m)\n        return m.[[value]]"),
            "{shown}"
        );
        // One with a value is taken as it is, and what has none is refused where there would be one Record for several.
        assert!(
            !resolved("    let z = x\n    let f = closure()\n      return z\n    return f")
                .expect("it does")
                .contains("Record")
        );
        // What a loop on the line goes over is there: “For each _win_ of the ⟦same-loop windows⟧ …, perform the ⟦start an idle period algorithm⟧ for _win_
        // with the following step” (HTML §8.1.7.3).
        let shown = resolved("    for each n in x do perform F(n, closure())\n      return n\n    return x")
            .expect("the steps resolve");
        assert!(
            shown.contains("    for each n in x do perform F(n, closure() captures (n))\n      return n\n"),
            "{shown}"
        );
        for steps in [
            "    for each n in x do perform F(n, closure())\n      return z\n    let z = x\n    return z",
            "    for each n in x\n      let f = closure()\n        return z\n      let z = n\n    return x",
            "    let f = closure()\n      return z\n    let (z, y) = x\n    return f",
            "    let f = closure()\n      return z\n    for each z in x\n      perform f.()\n    return f",
        ] {
            assert!(resolved(steps).is_err(), "{steps}");
        }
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
        // what the caller of a closure does not have to give.
        for steps in [
            "    let n = Completion(x)\n    let g = closure()\n      set n = 1\n    catch e of n\n      return e",
            "    for each n in x do perform Op(closure())\n      set n = n + 1\n      return n",
            "    let g = closure(optional n)\n      let h = closure()\n        return n\n      set n = 1\n      return h\n    return g",
        ] {
            let error = resolved(steps).expect_err(steps).to_string();
            assert!(error.contains("a closure shares"), "{steps}: {error}");
        }
        // A parameter that does not have to be given has a field in its Record only when it is, and that is what is asked.
        let text = "clause a\n\n  operation Of(optional n)\n    let g = closure()\n      if n is not present then set n = 1\n      return n\n    return g\n";
        let mut clauses = crate::file::parse(text).expect("the steps read");
        let Item::Algorithm(header, lines) = &mut clauses[0].items[0] else { panic!("no algorithm") };
        super::resolve(&header.params.clone(), lines).expect("they resolve");
        let shown = crate::file::show(&clauses);
        assert!(shown.contains("if n has no field [[value]] then set n.[[value]] = 1"), "{shown}");
        assert!(
            shown.contains("if n is present then set n = Record { [[value]]: n } else set n = Record {  }"),
            "{shown}"
        );
        // Over lines the item can be shared.
        let shown = resolved(
            "    for each n in x\n      perform Op(closure())\n        set n = n + 1\n        return n",
        );
        assert!(shown.expect("they resolve").contains("set n = Record { [[value]]: n }"));
    }
}
