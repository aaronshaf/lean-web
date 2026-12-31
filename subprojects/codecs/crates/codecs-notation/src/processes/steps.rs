//! What the sentences of a process do, one after the other, as statements.

use anyhow::{Context as _, Result, bail, ensure};

use crate::columns;
use crate::processes::meaning::{asked_of_frame, between, chosen, meaning, over};
use crate::processes::signatures::{Signature, given_back};
use crate::processes::tree::{Node, What};
use crate::processes::{Reader, State, first_open};
use crate::readings::Reading;
use crate::tree::{Expr, Item, Output, Stmt};
use crate::words::phrases::REQUIRES;
use crate::words::{self, Clause, Condition, Input, Invoke, Sentence, Subject, Value};

/// The statements of a list, and where those of each item begin: by its mark.
#[derive(Default)]
pub struct Steps {
    pub all: Vec<Stmt>,
    items: Vec<(String, usize)>,
}

/// An output that is meant by its place, until all processes are known.
const NUMBERED: &str = "#";

/// Steps that are done again, until the list that they are in says what they are.
const REPEAT: &str = "steps";

/// What stands for the items of a list in what is said by hand about its head.
const ITEMS: &str = "items";

/// What stands where a paragraph was not read: a function that nobody has, which ends the run by its place.
fn open(section: &str, what: &str) -> Stmt {
    Stmt::Do(Expr::Call(format!("section {section}, {what}"), vec![]))
}

/// Whether a statement stands for what was not read.
pub fn is_open(own: &Stmt) -> bool {
    matches!(own, Stmt::Do(Expr::Call(name, all)) if all.is_empty() && name.starts_with("section "))
}

impl Reader<'_> {
    /// What several do, one after the other.
    pub fn list(&mut self, all: &[Node], steps: &mut Steps) -> Result<()> {
        let mut at = 0;
        while at < all.len() {
            let node = &all[at];
            at += 1;
            // A case that holds for what comes behind it, too.
            if let Some(Reading::Case(condition, until)) = self.by_hand(node) {
                let is_behind = |own: &Node| own.is_words() && own.number > *until;
                let end = all[at..].iter().position(is_behind).map_or(all.len(), |count| at + count);
                let mut inside = Steps::default();
                self.state(node.number, State::ByHand);
                self.list(&node.children, &mut inside)?;
                self.list(&all[at..end], &mut inside)?;
                steps.all.push(Stmt::If(condition.clone(), Box::new(Stmt::Block(inside.all)), None));
                at = end;
                continue;
            }
            self.node(node, steps)?;
        }
        Ok(())
    }

    /// What one paragraph does, with what stands under it.
    pub fn node(&mut self, node: &Node, steps: &mut Steps) -> Result<()> {
        steps.items.push((node.mark().unwrap_or_default().to_string(), steps.all.len()));
        let place = || (self.section.clone(), node.number);
        if !node.is_words() && self.by_hand(node).is_some() {
            return self.paragraph(node, &Ok(vec![]), steps);
        }
        match &node.what {
            What::Piece(Some(read)) => {
                self.pieces.insert(place());
                for item in &read.items {
                    match item {
                        Item::Step(step) => steps.all.push(step.clone()),
                        // An array whose values are those of variables is one itself.
                        Item::Table(name, _, values) if !self.spec.is_table(name) => {
                            steps.all.push(Stmt::Set(Expr::Name(name.clone()), "=".into(), values.clone()));
                        }
                        Item::Table(..) | Item::Function(_) => {}
                        Item::Value(_) if self.spec.arrays == Some((&*read.section, read.piece)) => {}
                        Item::Value(_) => bail!("{}: a value that its words do not use", read.place),
                    }
                }
                Ok(())
            }
            // One that nothing is made of: its words say what it does.
            What::Piece(None) if self.spec.leaves_out(&self.section, node.number) => Ok(()),
            What::Piece(None) => {
                steps.all.push(open(&self.section, &format!("piece {}", node.number)));
                Ok(())
            }
            What::Table(block)
                if let Some((_, count)) =
                    self.spec.choices.iter().find(|(own, _)| *own == (&*self.section, node.number)) =>
            {
                steps.all.push(columns::chosen(block, *count).with_context(|| self.section.clone())?);
                Ok(())
            }
            What::Table(_) if !self.spec.has_name_tables => {
                steps.all.push(open(&self.section, &format!("table {}", node.number)));
                Ok(())
            }
            What::Table(block) => {
                self.choices.insert(place());
                steps.all.extend(chosen(block).with_context(|| self.section.clone())?);
                Ok(())
            }
            What::Words { read, .. } => self.paragraph(node, read, steps),
        }
    }

    fn paragraph(&mut self, node: &Node, read: &Result<Vec<Sentence>>, steps: &mut Steps) -> Result<()> {
        if let Some(reading) = self.by_hand(node) {
            let state = match reading {
                Reading::Remark => State::Remark,
                Reading::Requires => State::Requires,
                Reading::Defines(..) => State::ByHand,
                Reading::Elsewhere => State::Elsewhere,
                Reading::Head => {
                    self.list(&node.children, steps)?;
                    State::ByHand
                }
                Reading::Means(..) => {
                    let mut inside = Steps::default();
                    self.list(&node.children, &mut inside)?;
                    let mut means = reading.steps(&self.sets)?;
                    let has_items = put_items(&mut means, &inside.all);
                    let is_all = has_items || inside.all.is_empty();
                    ensure!(is_all, "{} {}: what stands under it is lost", self.section, node.number);
                    steps.all.extend(means);
                    State::ByHand
                }
                Reading::Case(..) | Reading::As(..) => {
                    bail!("{} {}: this cannot be said here", self.section, node.number)
                }
            };
            self.state(node.number, state);
            return Ok(());
        }
        if self.states.contains_key(&(self.section.clone(), node.number)) {
            // An input or an output. The value of an expression is one that is given back.
            steps.all.extend(given_back(node.signs(), self.phrases).map(|own| Stmt::Return(Some(own))));
            return Ok(());
        }
        match read {
            Ok(sentences) => {
                self.state(node.number, State::Read);
                // An `Otherwise` goes into the case before it, and gives no step of its own.
                let (before, last) = (steps.all.len(), steps.all.last().cloned());
                if let Err(why) = self.sentences(sentences, &node.children, steps) {
                    self.open(node.number, &format!("{why:#}"), steps);
                }
                let is_same = steps.all.len() == before && steps.all.last() == last.as_ref();
                let from = if steps.all.len() > before { before } else { before.saturating_sub(1) };
                let is_open = || first_open(steps.all.get(from..).unwrap_or_default()).is_some();
                if node.is_head() && (is_same || is_open()) {
                    self.hollow.insert((self.section.clone(), node.number));
                }
                repeat(steps);
            }
            Err(why) => self.open(node.number, &why.to_string(), steps),
        }
        Ok(())
    }

    /// What is not read ends the run where it stands: as a function that nobody has.
    pub fn open(&mut self, number: usize, why: &str, steps: &mut Steps) {
        self.states.insert((self.section.clone(), number), State::Open(why.to_string()));
        steps.all.push(open(&self.section, &number.to_string()));
    }

    pub fn sentences(&mut self, all: &[Sentence], children: &[Node], steps: &mut Steps) -> Result<()> {
        // What stands behind `If` in one paragraph is done in the same case.
        let mut is_inside = false;
        for (at, own) in all.iter().enumerate() {
            let children = if at + 1 == all.len() { children } else { &[] };
            let is_branch = matches!(own.clause, Clause::If { .. });
            if is_inside && !is_branch {
                let mut more = Steps::default();
                self.clause(&own.clause, children, &mut more)?;
                let body = last_branch(&mut steps.all).context("no case")?;
                // What is computed here is what the sentence before speaks of.
                if own.clause.is_head() && !more.all.is_empty() {
                    more.all.append(body);
                    *body = more.all;
                } else {
                    body.append(&mut more.all);
                }
            } else {
                self.clause(&own.clause, children, steps)?;
                is_inside |= is_branch;
            }
        }
        Ok(())
    }

    /// What a clause does; what stands under it is given to the head that it ends with.
    fn clause(&mut self, own: &Clause, children: &[Node], steps: &mut Steps) -> Result<()> {
        match own {
            Clause::Nothing(_) | Clause::Remark(_) => {}
            Clause::Several(all) => {
                for (_, one) in all {
                    self.clause(one, children, steps)?;
                }
            }
            Clause::If { is_other, condition, body, .. } => {
                let is_listed = matches!(condition, Some(Condition::All(_)));
                condition.iter().for_each(|own| asked_of_frame(own, &mut self.of_frame));
                let condition = match condition {
                    Some(Condition::All(_)) => Some(self.listed(children)?),
                    Some(own) => Some(meaning(own)?),
                    None => None,
                };
                let mut inside = Steps::default();
                let back = std::mem::take(&mut self.back);
                self.clause(body, if is_listed { &[] } else { children }, &mut inside)?;
                // What is written back is so in the same cases.
                let own = Stmt::Block(std::mem::replace(&mut self.back, back));
                case(&mut self.back, *is_other, condition.clone(), own, true)?;
                case(&mut steps.all, *is_other, condition, Stmt::Block(inside.all), false)?;
            }
            Clause::While { condition, .. } => {
                let condition = meaning(condition)?;
                let mut inside = Steps::default();
                self.list(children, &mut inside)?;
                steps.all.push(Stmt::While(condition, Box::new(Stmt::Block(inside.all))));
            }
            Clause::For { ranges, body, .. } => {
                let mut inside = Steps::default();
                self.clause(body, children, &mut inside)?;
                steps.all.extend(over(ranges, inside.all));
            }
            Clause::Head { words, ranges, .. } => {
                let mut inside = Steps::default();
                if self.phrases.behind(REQUIRES, 0, |at| words.get(at).map(String::as_str)).is_some() {
                    for child in children {
                        let own = meaning(&words::condition(child.signs(), self.phrases)?)?;
                        inside.all.push(Stmt::Require(own));
                        self.state(child.number, State::Read);
                    }
                } else {
                    self.list(children, &mut inside)?;
                }
                steps.all.extend(over(ranges, inside.all));
            }
            Clause::Set { to, how, value, ranges, .. } => {
                let mark = how.first().filter(|own| own.ends_with('=')).map_or("=", |own| own);
                self.claims(to);
                let mut all = Vec::new();
                for (_, place) in &to.names {
                    let value = match value {
                        // Arrays that are zero are so in all of their places.
                        Value::Is(own @ Expr::Number(_))
                            if matches!(place, Expr::Name(_)) && speaks_of(to, &["arrays", "array"]) =>
                        {
                            Expr::Every(Box::new(own.clone()))
                        }
                        Value::Is(own) | Value::Copy(_, own) => own.clone(),
                        Value::Reference(_, own) => {
                            self.back.push(Stmt::Set(own.clone(), "=".into(), place.clone()));
                            own.clone()
                        }
                    };
                    all.push(Stmt::Set(place.clone(), mark.into(), value));
                }
                steps.all.extend(over(&to.ranges, over(ranges, all)));
            }
            Clause::Add { to, value, ranges, .. } => {
                let all = to.names.iter().map(|(_, own)| Stmt::Set(own.clone(), "+=".into(), value.clone()));
                steps.all.extend(over(&to.ranges, over(ranges, all.collect())));
            }
            Clause::Call { calls, ranges, .. } => {
                let all = calls.iter().map(|(_, own)| Stmt::Do(own.clone())).collect();
                steps.all.extend(over(ranges, all));
            }
            Clause::Exchange { a, b, .. } => {
                let other = Expr::Name("exchanged".into());
                let all = [(other.clone(), a.clone()), (a.clone(), b.clone()), (b.clone(), other)];
                steps.all.extend(all.into_iter().map(|(to, from)| Stmt::Set(to, "=".into(), from)));
            }
            Clause::Return { value, .. } => {
                steps.all.extend(self.back.iter().filter(|own| does(own)).cloned());
                steps.all.push(Stmt::Return(value.clone()));
            }
            Clause::Require { condition, .. } => steps.all.push(Stmt::Require(meaning(condition)?)),
            // The list that it is in knows the steps.
            Clause::Repeat { from, to, .. } => steps.all.push(Stmt::Do(Expr::Call(
                REPEAT.into(),
                vec![Expr::Number(from.to_string()), Expr::Number(to.to_string())],
            ))),
            Clause::Invoke(own) => {
                let step = self.invoke(own)?;
                steps.all.extend(over(&own.ranges, vec![step]));
            }
        }
        Ok(())
    }

    /// What a sentence calls a variable is one of the process, whatever has the same name.
    fn claims(&mut self, to: &Subject) {
        if speaks_of(to, &["variable", "variables", "array", "arrays"]) {
            to.names.iter().for_each(|(_, own)| self.claim(own));
        }
    }

    fn claim(&mut self, own: &Expr) {
        if let Some(name) = own.base().filter(|name| name.starts_with(|c: char| c.is_ascii_lowercase())) {
            self.own.insert(name.to_string());
        }
    }

    /// All of the conditions in a list.
    fn listed(&mut self, children: &[Node]) -> Result<Expr> {
        let mut all: Option<Expr> = None;
        for child in children {
            let own = meaning(&words::condition(child.signs(), self.phrases)?)?;
            self.state(child.number, State::Read);
            all = Some(match all {
                Some(all) => between("&&", all, own),
                None => own,
            });
        }
        all.context("no conditions")
    }

    fn invoke(&mut self, own: &Invoke) -> Result<Stmt> {
        let process = self.signatures.get(&own.section);
        let process = process.or_else(|| self.signatures.get(&format!("{}.1", own.section)));
        let process = process.with_context(|| format!("section {} is no process", own.section))?.clone();
        let inputs = self.inputs(&own.inputs, &process)?;
        let outputs = own.outputs.iter().flat_map(|own| {
            own.to.iter().map(|(_, to)| Output {
                name: Some(own.name.clone().unwrap_or(NUMBERED.into())),
                to: to.clone(),
                merged: own.how.iter().any(|word| word == "merged"),
            })
        });
        for (_, to) in own.outputs.iter().flat_map(|own| &own.to) {
            if matches!(to, Expr::Name(_)) {
                self.claim(to);
            }
        }
        Ok(Stmt::Invoke(process.name, inputs, outputs.collect()))
    }

    /// What a process is given, in its own order.
    fn inputs(&mut self, own: &[Input], process: &Signature) -> Result<Vec<Expr>> {
        // Those that are all called as the process calls them can stand in another order.
        let bare = |one: &Input| match (&one.name, &one.value) {
            (Some((name, _)), _) | (None, Expr::Name(name)) => Some(name.clone()),
            _ => None,
        };
        let given: Vec<Option<String>> = own.iter().map(bare).collect();
        let is_in_order = given.iter().zip(&process.inputs).all(|(own, name)| own.as_ref() == Some(name));
        let is_named = given.iter().all(|own| own.as_ref().is_some_and(|own| process.inputs.contains(own)));
        if own.len() == process.inputs.len() && (is_in_order || !is_named) {
            for ((one, name), own) in own.iter().zip(&process.inputs).zip(&given) {
                let is_elsewhere =
                    own.as_ref().is_some_and(|own| own != name && process.inputs.contains(own));
                let is_right = one.name.is_none() && !is_elsewhere || own.as_ref() == Some(name);
                ensure!(is_right, "input {own:?} of {} is called {name}", process.name);
            }
            return Ok(own.iter().map(|one| one.value.clone()).collect());
        }
        let mut inputs = Vec::new();
        for name in &process.inputs {
            let is_it = |one: &&Input| match &one.name {
                Some((own, _)) => own == name,
                None => one.value == Expr::Name(name.clone()),
            };
            inputs.push(match own.iter().find(is_it) {
                Some(one) => one.value.clone(),
                None => {
                    self.notes
                        .push(format!("{}: {} is given {name} by its name", self.section, process.name));
                    Expr::Name(name.clone())
                }
            });
        }
        Ok(inputs)
    }
}

fn speaks_of(own: &Subject, words: &[&str]) -> bool {
    own.names.iter().any(|(before, _)| before.iter().any(|word| words.contains(&&**word)))
}

/// Add a case, or what is done otherwise behind the last one. Where nothing is before it, `can_begin` lets it be a case of its own.
fn case(
    all: &mut Vec<Stmt>,
    is_other: bool,
    condition: Option<Expr>,
    body: Stmt,
    can_begin: bool,
) -> Result<()> {
    if !is_other {
        all.push(Stmt::If(condition.context("no condition")?, Box::new(body), None));
        return Ok(());
    }
    let is_left = has_ended(all);
    let is_always = condition.is_none();
    let own = match condition {
        Some(condition) => Stmt::If(condition, Box::new(body), None),
        None => body,
    };
    match last_else(all) {
        Some(last) => *last = Some(Box::new(own)),
        None if is_left => all.push(own),
        // Another case can stand behind this one.
        None if can_begin && is_always => all.push(Stmt::If(Expr::Number("1".into()), Box::new(own), None)),
        None => {
            ensure!(can_begin, "`Otherwise` without a case before it");
            all.push(own);
        }
    }
    Ok(())
}

/// Whether the process has ended in a case that is before: then `Otherwise` is for all that is left.
fn has_ended(all: &[Stmt]) -> bool {
    all.iter().rev().any(|own| {
        let Stmt::If(_, yes, None) = own else { return false };
        matches!(&**yes, Stmt::Block(all) if matches!(all.last(), Some(Stmt::Return(_))))
    })
}

/// Where the next `Otherwise` of the last case goes.
fn last_else(all: &mut [Stmt]) -> Option<&mut Option<Box<Stmt>>> {
    fn of(own: &mut Stmt) -> Option<&mut Option<Box<Stmt>>> {
        let Stmt::If(_, _, no) = own else { return None };
        if no.is_none() { Some(no) } else { of(no.as_mut()?) }
    }
    of(all.last_mut()?)
}

/// What is done in the last case.
fn last_branch(all: &mut [Stmt]) -> Option<&mut Vec<Stmt>> {
    fn of(own: &mut Stmt) -> Option<&mut Vec<Stmt>> {
        match own {
            Stmt::If(_, yes, no) => match no {
                Some(next) => of(next),
                None => of(yes),
            },
            Stmt::Block(all) => Some(all),
            _ => None,
        }
    }
    of(all.last_mut()?)
}

/// Whether a statement does something: a case with nothing in it does not.
pub fn does(own: &Stmt) -> bool {
    match own {
        Stmt::Block(all) => all.iter().any(does),
        Stmt::If(_, yes, no) => does(yes) || no.as_ref().is_some_and(|no| does(no)),
        _ => true,
    }
}

/// Whether a statement looks at a variable, or one in it does.
fn uses(own: &Stmt, name: &str) -> bool {
    let mut has = false;
    own.walk(&mut |step| {
        for one in step.expressions() {
            one.walk(&mut |one| has |= matches!(one, Expr::Name(own) if own == name));
        }
    });
    has
}

/// Put an array that the text writes down behind its first use, `where t is specified as:`, before that.
pub fn first_told(all: &mut Vec<Stmt>) {
    for at in 0..all.len() {
        if let Stmt::Set(Expr::Name(name), _, Expr::List(..)) = &all[at]
            && let Some(first) = all[..at].iter().position(|own| uses(own, name))
        {
            let own = all.remove(at);
            all.insert(first, own);
        }
    }
}

/// Put statements in the place of each call of a function. Gives how many there were.
fn put(one: &mut Stmt, name: &str, own: &dyn Fn(&[Expr]) -> Option<Vec<Stmt>>) -> usize {
    match one {
        Stmt::Do(Expr::Call(called, inputs)) if called == name => match own(inputs) {
            Some(own) => {
                *one = Stmt::Block(own);
                1
            }
            None => 0,
        },
        Stmt::Block(all) => all.iter_mut().map(|one| put(one, name, own)).sum(),
        Stmt::If(_, yes, no) => {
            put(yes, name, own) + no.iter_mut().map(|one| put(one, name, own)).sum::<usize>()
        }
        Stmt::While(_, body) | Stmt::DoWhile(body, _) | Stmt::For(_, _, _, body) => put(body, name, own),
        _ => 0,
    }
}

fn put_items(all: &mut [Stmt], items: &[Stmt]) -> bool {
    all.iter_mut().map(|one| put(one, ITEMS, &|_| Some(items.to_vec()))).sum::<usize>() > 0
}

/// Do steps of a list again where its last one says so.
fn repeat(steps: &mut Steps) {
    let Some(mut last) = steps.all.pop() else { return };
    let start = |own: &Expr, more: usize| {
        let Expr::Number(number) = own else { return None };
        let mark = format!("{}.", number.parse::<usize>().ok()? + more);
        steps.items.iter().find(|(own, _)| *own == mark).map(|(_, at)| *at)
    };
    let of = |inputs: &[Expr]| {
        let [from, to] = inputs else { return None };
        Some(steps.all.get(start(from, 0)?..start(to, 1)?)?.to_vec())
    };
    put(&mut last, REPEAT, &of);
    steps.all.push(last);
}

/// Give the outputs that are meant by their places their names. One that is given to several places is given to each.
pub fn name_outputs(own: &mut Stmt, outputs: &dyn Fn(&str) -> Vec<String>) {
    match own {
        Stmt::Invoke(process, _, to) => {
            let known = outputs(process);
            for (at, one) in to.iter_mut().enumerate() {
                if one.name.as_deref() == Some(NUMBERED) {
                    one.name = known.get(if known.len() == 1 { 0 } else { at }).cloned();
                }
            }
        }
        Stmt::Block(all) => all.iter_mut().for_each(|one| name_outputs(one, outputs)),
        Stmt::If(_, yes, no) => {
            name_outputs(yes, outputs);
            no.iter_mut().for_each(|one| name_outputs(one, outputs));
        }
        Stmt::While(_, body) | Stmt::DoWhile(body, _) | Stmt::For(_, _, _, body) => {
            name_outputs(body, outputs)
        }
        _ => {}
    }
}
