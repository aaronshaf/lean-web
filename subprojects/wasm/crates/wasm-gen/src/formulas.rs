//! The formulas that the document writes itself, as terms (spec 016 FR1, spec 060 FR12).
//!
//! The chapter on numerics defines its functions by equations in LaTeX, in blocks of `.. math::`:
//!
//! ```text
//! \fadd_N(\pm \infty, \mp \infty) &=& \nans_N\{\} \\
//! \truncu_{M,N}(\pm q) &=& \truncz(\pm q) & (\iff -1 < \truncz(\pm q) < 2^N) \\
//! ```
//!
//! This reads each row as an equation: a left side, a right side, and when it holds. A sign that cannot be read stops it, with its line,
//! and what was read is printed back and held to the text (`check`), so nothing of a formula is passed over.

use anyhow::{Context, Result, bail, ensure};

/// A block of `.. math::`, with the line that it starts in.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Block {
    pub line: usize,
    pub text: String,
}

/// The formulas of a page. Those in a note only explain.
pub fn blocks(page: &str) -> Vec<Block> {
    let mut out: Vec<Block> = Vec::new();
    // How far the open formula and the open note stand to the right.
    let (mut formula, mut note): (Option<usize>, Option<usize>) = (None, None);
    for (i, line) in page.lines().enumerate() {
        if line.trim().is_empty() {
            continue;
        }
        let at = line.len() - line.trim_start().len();
        formula = formula.filter(|of| at > *of);
        note = note.filter(|of| at > *of);
        let directive = line.trim_start().strip_prefix(".. ");
        if note.is_some() {
            continue;
        }
        if directive.is_some_and(|d| d.starts_with("note::")) {
            note = Some(at);
        } else if let Some(text) = directive.and_then(|d| d.strip_prefix("math::")) {
            formula = Some(at);
            out.push(Block { line: i + 1, text: text.trim().to_string() });
        } else if formula.is_some()
            && let Some(block) = out.last_mut()
        {
            block.text += &format!("\n{}", line.trim());
        }
    }
    out
}

/// A sign of LaTeX.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Sign {
    /// `\fadd`, `\\` without its name's backslash.
    Macro(String),
    Letter(char),
    Digits(String),
    Other(char),
}

fn signs(text: &str) -> Vec<Sign> {
    let cs: Vec<char> = text.chars().collect();
    let mut out = Vec::new();
    let mut i = 0;
    while i < cs.len() {
        let end = |from: usize, is: fn(char) -> bool| {
            cs[from..].iter().position(|c| !is(*c)).map_or(cs.len(), |n| from + n)
        };
        match cs[i] {
            '\\' => {
                let mut after = end(i + 1, |c| c.is_ascii_alphabetic()).max((i + 2).min(cs.len()));
                // A name can have digits in it, as in `\iq15mulrsats`, and none at its end: `\pm0` is two signs.
                let whole = end(i + 1, |c| c.is_ascii_alphanumeric());
                if whole > after && cs[whole - 1].is_ascii_alphabetic() {
                    after = whole;
                }
                out.push(Sign::Macro(cs[i + 1..after].iter().collect()));
                i = after;
                continue;
            }
            c if c.is_ascii_digit() => {
                let after = end(i, |c| c.is_ascii_digit() || c == '.');
                out.push(Sign::Digits(cs[i..after].iter().collect()));
                i = after;
                continue;
            }
            c if c.is_ascii_alphabetic() => out.push(Sign::Letter(c)),
            c if c.is_whitespace() => {}
            c => out.push(Sign::Other(c)),
        }
        i += 1;
    }
    out
}

/// What a formula says.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Term {
    Number(String),
    /// A variable or a constant, with its primes: `i`, `d'`, `infty`.
    Name(String),
    /// `t_x`
    Sub(Box<Term>, Vec<Term>),
    /// `t^x`, where `x` can be `ast` or `?`.
    Sup(Box<Term>, Box<Term>),
    /// `f(x, y)`
    Call(Box<Term>, Vec<Term>),
    /// `s[x]`, and `s[x \slice y]`
    At(Box<Term>, Vec<Term>),
    /// `\{x, y\}`, or `\{x, y ~|~ c\}`
    Set(Vec<Term>, Option<Box<Term>>),
    /// `x~y`
    Several(Vec<Term>),
    Un(String, Box<Term>),
    Bin(String, Box<Term>, Box<Term>),
    /// `|x|`
    Size(Box<Term>),
    /// `a < b \leq c`. This and what follows is how a term is written: `meaning` has the same without it.
    Chain(Box<Term>, Vec<(String, Term)>),
    /// `(x, y)`, or a group in braces.
    Brackets(char, Vec<Term>),
    /// A name in a script of its own: `\F{limit}`, `\mathbb{N}`.
    Script(String, Vec<Sign>),
}

impl Term {
    /// The term without the brackets and scripts that it is written with: `(z)` is `z`, `\F{limit}` is `limit`, and `a < b < c` is
    /// `a < b` and `b < c`.
    pub fn meaning(&self) -> Term {
        let all = |ts: &[Term]| ts.iter().map(Term::meaning).collect::<Vec<_>>();
        let one = |t: &Term| Box::new(t.meaning());
        match self {
            Term::Number(_) | Term::Name(_) => self.clone(),
            Term::Sub(t, xs) => Term::Sub(one(t), all(xs)),
            Term::Sup(t, x) => Term::Sup(one(t), one(x)),
            Term::Call(f, xs) => Term::Call(one(f), all(xs)),
            Term::At(t, xs) => Term::At(one(t), all(xs)),
            Term::Set(xs, c) => Term::Set(all(xs), c.as_ref().map(|c| one(c))),
            Term::Several(xs) => Term::Several(all(xs)),
            Term::Un(op, x) => Term::Un(op.clone(), one(x)),
            Term::Bin(op, a, b) => Term::Bin(op.clone(), one(a), one(b)),
            Term::Size(x) => Term::Size(one(x)),
            Term::Chain(first, more) => {
                let mut left = first.meaning();
                let mut parts = Vec::new();
                for (op, right) in more {
                    let right = right.meaning();
                    parts.push(Term::Bin(op.clone(), Box::new(left), Box::new(right.clone())));
                    left = right;
                }
                let and = |a, b| Term::Bin(LEVELS[JOINS][0].to_string(), Box::new(a), Box::new(b));
                parts.into_iter().reduce(and).unwrap_or(left)
            }
            Term::Brackets(_, xs) => match xs.as_slice() {
                [x] => x.meaning(),
                xs => Term::Several(all(xs)),
            },
            Term::Script(script, word) => {
                let word: String = word.iter().map(name).collect();
                Term::Name(if script.starts_with("mathb") { format!("{script} {word}") } else { word })
            }
        }
    }

    /// The signs that the term is written with, but for those that only make room.
    fn print(&self, out: &mut Vec<Sign>) {
        let list = |xs: &[Term], out: &mut Vec<Sign>| {
            for (i, x) in xs.iter().enumerate() {
                if i > 0 {
                    out.push(Sign::Other(','));
                }
                x.print(out);
            }
        };
        let within = |open: char, xs: &[Term], close: char, out: &mut Vec<Sign>| {
            out.push(Sign::Other(open));
            list(xs, out);
            out.push(Sign::Other(close));
        };
        match self {
            Term::Number(n) => out.push(Sign::Digits(n.clone())),
            Term::Name(x) => {
                let base = x.trim_end_matches('\'');
                out.push(sign(base));
                out.extend(x[base.len()..].chars().map(Sign::Other));
            }
            Term::Sub(t, xs) => {
                t.print(out);
                out.push(Sign::Other('_'));
                within('{', xs, '}', out);
            }
            Term::Sup(t, x) => {
                t.print(out);
                out.push(Sign::Other('^'));
                within('{', std::slice::from_ref(x), '}', out);
            }
            Term::Call(f, xs) => {
                f.print(out);
                match xs.as_slice() {
                    [set @ Term::Set(..)] => set.print(out),
                    xs => within('(', xs, ')', out),
                }
            }
            Term::At(t, xs) => {
                t.print(out);
                within('[', xs, ']', out);
            }
            Term::Set(xs, c) => {
                out.push(Sign::Macro("{".into()));
                list(xs, out);
                if let Some(c) = c {
                    out.push(Sign::Other('|'));
                    c.print(out);
                }
                out.push(Sign::Macro("}".into()));
            }
            Term::Several(xs) => xs.iter().for_each(|x| x.print(out)),
            Term::Un(op, x) => {
                out.push(sign(op));
                if op == ROOT {
                    within('{', std::slice::from_ref(x), '}', out);
                } else {
                    x.print(out);
                }
            }
            Term::Bin(op, of, c) if QUANTIFIERS.contains(&op.as_str()) => {
                out.push(sign(op));
                of.print(out);
                out.push(Sign::Other(','));
                c.print(out);
            }
            Term::Bin(op, a, b) => {
                a.print(out);
                out.push(sign(op));
                b.print(out);
            }
            Term::Size(x) => {
                out.push(Sign::Other('|'));
                x.print(out);
                out.push(Sign::Other('|'));
            }
            Term::Chain(first, more) => {
                first.print(out);
                for (op, x) in more {
                    out.push(sign(op));
                    x.print(out);
                }
            }
            Term::Brackets(open, xs) => within(*open, xs, if *open == '(' { ')' } else { '}' }, out),
            Term::Script(script, word) => {
                out.extend([Sign::Macro(script.clone()), Sign::Other('{')]);
                out.extend(word.iter().cloned());
                out.push(Sign::Other('}'));
            }
        }
    }
}

const ROOT: &str = "sqrt";
const QUANTIFIERS: &[&str] = &["forall", "exists"];

/// The sign that has this name (`name`).
fn sign(name: &str) -> Sign {
    if let Some(m) = name.strip_prefix('\\') {
        return Sign::Macro(m.to_string());
    }
    let mut cs = name.chars();
    match (cs.next(), cs.next()) {
        (Some(c), None) if c.is_ascii_alphabetic() => Sign::Letter(c),
        (Some(c), None) => Sign::Other(c),
        _ => Sign::Macro(name.to_string()),
    }
}

/// When an equation holds.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum When {
    Always,
    Otherwise,
    /// `\iff c` or `\where c`, with the word, or `(c)` without one.
    If(Option<String>, Term),
}

/// A row of a formula: `left = right`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Equation {
    /// What says that it does not hold in the deterministic profile: `\exprofiles{\PROFDET}`.
    pub excluded: Vec<Sign>,
    pub left: Term,
    /// `=`, or `\Leftrightarrow`.
    pub sign: Sign,
    pub right: Term,
    pub when: When,
    /// Whether a bracket opens before the condition and closes after it.
    pub brackets: (bool, bool),
}

impl Equation {
    pub fn is_excluded(&self) -> bool {
        !self.excluded.is_empty()
    }

    /// The same with the meaning of its terms.
    pub fn meaning(&self) -> Equation {
        let (left, right, when) = (self.left.meaning(), self.right.meaning(), self.when.meaning());
        Equation { left, right, when, ..self.clone() }
    }

    fn print(&self, out: &mut Vec<Sign>) {
        out.extend(self.excluded.iter().cloned());
        self.left.print(out);
        out.push(self.sign.clone());
        self.right.print(out);
        self.when.print(self.brackets, out);
    }
}

impl When {
    fn meaning(&self) -> When {
        match self {
            When::If(word, c) => When::If(word.clone(), c.meaning()),
            when => when.clone(),
        }
    }

    fn print(&self, brackets: (bool, bool), out: &mut Vec<Sign>) {
        out.extend(brackets.0.then_some(Sign::Other('(')));
        match self {
            When::Always => {}
            When::Otherwise => out.push(Sign::Macro("otherwise".into())),
            When::If(word, c) => {
                out.extend(word.clone().map(Sign::Macro));
                c.print(out);
            }
        }
        out.extend(brackets.1.then_some(Sign::Other(')')));
    }
}

/// A row of a formula.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Row {
    Equation(Box<Equation>),
    /// A condition alone, which belongs to the row before it.
    Condition(When, (bool, bool)),
    /// One without `=`, of a table.
    Other(Vec<Sign>),
}

/// The equations among the rows, each with its condition, by their meaning.
pub fn meanings(rows: Vec<Row>) -> Result<Vec<Equation>> {
    let mut out: Vec<Equation> = Vec::new();
    for row in rows {
        match row {
            Row::Equation(equation) => out.push(equation.meaning()),
            Row::Condition(when, _) => {
                let last = out.last_mut().context("a condition of nothing")?;
                ensure!(last.when == When::Always, "two conditions of one row");
                last.when = when.meaning();
            }
            Row::Other(_) => {}
        }
    }
    Ok(out)
}

/// What only makes room, or a bracket larger.
fn is_room(sign: &Sign) -> bool {
    match sign {
        Sign::Macro(m) => ROOM.contains(&m.as_str()),
        Sign::Other(c) => *c == '~',
        _ => false,
    }
}
const ROOM: &[&str] = &[",", "left", "right", "Large", "small", "displaystyle", ";", "!", "qquad", "quad"];

/// The signs without those that only make room, and with braces around whatever is below, above or in a script of its own.
fn bare(all: &[Sign]) -> Result<Vec<Sign>> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < all.len() {
        let takes = match &all[i] {
            Sign::Other('_' | '^') => true,
            Sign::Macro(m) => m == ROOT || SCRIPTS.contains(&m.as_str()),
            _ => false,
        };
        if !is_room(&all[i]) {
            out.push(all[i].clone());
        }
        i += 1;
        if takes {
            let (from, to, after) = braced(all, i)?;
            out.push(Sign::Other('{'));
            out.extend(bare(&all[from..to])?);
            out.push(Sign::Other('}'));
            i = after;
        }
    }
    Ok(out)
}

/// What stands in braces from `at` on, or the one sign that is there; and where it ends.
fn braced(all: &[Sign], at: usize) -> Result<(usize, usize, usize)> {
    if all.get(at) == Some(&Sign::Other('{')) {
        let after = group(all, at)?;
        return Ok((at + 1, after - 1, after));
    }
    ensure!(at < all.len(), "the end where a sign has to be");
    Ok((at, at + 1, at + 1))
}

/// Holds every formula of a page to what was read of it: printed again, it has the same signs, but for those that only make room and the
/// columns of the table that it is written in.
pub fn check(page: &str) -> Result<()> {
    for block in blocks(page) {
        let at = || format!("the formula in line {}", block.line);
        let read = equations(&block)?;
        let text = rows(&signs(&block.text)).with_context(at)?;
        ensure!(read.len() == text.len(), "{} has {} rows, and {} were read", at(), text.len(), read.len());
        for (i, (row, cells)) in read.iter().zip(&text).enumerate() {
            let mut printed = Vec::new();
            match row {
                Row::Equation(equation) => equation.print(&mut printed),
                Row::Condition(when, brackets) => when.print(*brackets, &mut printed),
                Row::Other(signs) => printed.extend(signs.iter().cloned()),
            }
            let text = bare(&cells.concat())?;
            let same = printed.iter().zip(&text).take_while(|(a, b)| a == b).count();
            ensure!(
                printed == text,
                "{}, row {}: after {:?} it has {:?}, and what was read {:?}",
                at(),
                i + 1,
                &text[same.saturating_sub(4)..same],
                &text[same..text.len().min(same + 4)],
                &printed[same..printed.len().min(same + 4)]
            );
        }
    }
    Ok(())
}

/// The rows of a formula, each with its cells. Those of an array inside of a cell belong to the cell.
fn rows(all: &[Sign]) -> Result<Vec<Vec<Vec<Sign>>>> {
    let mut out = vec![vec![vec![]]];
    let mut depth = 0usize;
    let mut i = 0;
    while i < all.len() {
        let is = |sign: &Sign, name: &str| matches!(sign, Sign::Macro(m) if m == name);
        if is(&all[i], "begin") || is(&all[i], "end") {
            depth = if is(&all[i], "begin") { depth + 1 } else { depth.checked_sub(1).context("an end")? };
            let is_start = is(&all[i], "begin");
            i = group(all, i + 1)?;
            // `[t]` and what the columns are like.
            if is_start {
                if all.get(i) == Some(&Sign::Other('[')) {
                    i += all[i..].iter().position(|s| *s == Sign::Other(']')).context("a bracket")? + 1;
                }
                i = group(all, i)?;
            }
            continue;
        }
        let cells = out.last_mut().context("a row")?;
        match &all[i] {
            Sign::Macro(m) if m == "\\" => {
                // `\\[1ex]`
                if all.get(i + 1) == Some(&Sign::Other('['))
                    && matches!(all.get(i + 2), Some(Sign::Digits(_)))
                {
                    i += all[i..].iter().position(|s| *s == Sign::Other(']')).context("a bracket")?;
                }
                if depth <= 1 {
                    out.push(vec![vec![]]);
                }
            }
            Sign::Other('&') if depth <= 1 => cells.push(vec![]),
            Sign::Other('&') => {}
            sign => cells.last_mut().context("a cell")?.push(sign.clone()),
        }
        i += 1;
    }
    out.retain(|cells| cells.iter().any(|cell| !cell.is_empty()));
    Ok(out)
}

/// The place after the group in braces that starts at `at`.
fn group(all: &[Sign], at: usize) -> Result<usize> {
    ensure!(all.get(at) == Some(&Sign::Other('{')), "no group");
    let mut depth = 0;
    for (i, sign) in all.iter().enumerate().skip(at) {
        match sign {
            Sign::Other('{') => depth += 1,
            Sign::Other('}') => depth -= 1,
            _ => {}
        }
        if depth == 0 {
            return Ok(i + 1);
        }
    }
    bail!("a group without an end")
}

/// The rows of a formula.
pub fn equations(block: &Block) -> Result<Vec<Row>> {
    let at = || format!("the formula in line {}", block.line);
    let mut out = Vec::new();
    for cells in rows(&signs(&block.text)).with_context(at)? {
        let context = || format!("{}, row {}", at(), out.len() + 1);
        let starts = cells.iter().find(|cell| !cell.is_empty());
        let is_condition = starts.is_some_and(|cell| match cell.as_slice() {
            [Sign::Other('('), Sign::Macro(m), ..] => ["iff", "where"].contains(&m.as_str()),
            _ => false,
        });
        out.push(if is_condition {
            let (when, brackets) = condition(&cells.concat()).with_context(context)?;
            Row::Condition(when, brackets)
        } else {
            match equation(&cells).with_context(context)? {
                Some(equation) => Row::Equation(Box::new(equation)),
                None => Row::Other(bare(&cells.concat())?),
            }
        });
    }
    Ok(out)
}

fn equation(cells: &[Vec<Sign>]) -> Result<Option<Equation>> {
    let is_equal = |s: &Sign| *s == Sign::Other('=') || matches!(s, Sign::Macro(m) if m == "Leftrightarrow");
    // The sign can be a cell of its own, or in the middle of one.
    let mut cells: Vec<Vec<Sign>> = cells.to_vec();
    let mut excluded = Vec::new();
    if let Some(first) = cells.first_mut() {
        if matches!(first.first(), Some(Sign::Macro(m)) if m == "exprofiles") {
            excluded.extend(first.drain(..group(first, 1)?));
        } else if matches!(first.first(), Some(Sign::Macro(m)) if m == "EXPROFDET") {
            excluded.push(first.remove(0));
        }
    }
    cells.retain(|cell| !cell.is_empty());
    let Some(place) = cells.iter().position(|cell| cell.len() == 1 && is_equal(&cell[0])) else {
        let whole = cells.concat();
        let mut depth = 0i32;
        let found = whole.iter().position(|s| {
            match s {
                Sign::Other('(' | '[' | '{') => depth += 1,
                Sign::Other(')' | ']' | '}') => depth -= 1,
                _ => {}
            }
            depth == 0 && is_equal(s)
        });
        let Some(found) = found else { return Ok(None) };
        let (left, right) = (term(&whole[..found])?, term(&whole[found + 1..])?);
        let sign = whole[found].clone();
        return Ok(Some(Equation {
            excluded,
            left,
            sign,
            right,
            when: When::Always,
            brackets: (false, false),
        }));
    };
    let left = term(&cells[..place].concat())?;
    let mut right = cells.get(place + 1).context("no right side")?.clone();
    let mut when: Vec<Sign> = cells[place + 2..].concat();
    // `\{\} \qquad (\iff …)`
    if let Some(gap) = right.iter().position(|s| matches!(s, Sign::Macro(m) if m == "qquad")) {
        when.splice(..0, right.split_off(gap));
    }
    let is_gap = |s: &Sign| matches!(s, Sign::Macro(m) if ["qquad", "quad"].contains(&m.as_str()));
    when.retain(|s| !is_gap(s));
    let sign = cells[place][0].clone();
    let (when, brackets) = condition(&when)?;
    Ok(Some(Equation { excluded, left, sign, right: term(&right)?, when, brackets }))
}

/// When an equation holds, and whether a bracket opens before that and closes after it.
fn condition(all: &[Sign]) -> Result<(When, (bool, bool))> {
    let word =
        |s: Option<&Sign>, names: &[&str]| matches!(s, Some(Sign::Macro(m)) if names.contains(&m.as_str()));
    // An array inside of the condition closes the bracket itself, or leaves it open.
    let (inside, brackets) = match all {
        [] => return Ok((When::Always, (false, false))),
        [Sign::Other('('), inside @ .., Sign::Other(')')] if closes(inside) => (inside, (true, true)),
        [Sign::Other('('), inside @ ..] => (inside, (true, false)),
        inside => (inside, (false, false)),
    };
    if word(inside.first(), &["otherwise"]) {
        ensure!(inside.len() == 1, "more than otherwise");
        return Ok((When::Otherwise, brackets));
    }
    if word(inside.first(), &["iff", "where"]) {
        return Ok((When::If(Some(name(&inside[0])), term(&inside[1..])?), brackets));
    }
    Ok((When::If(None, term(inside)?), brackets))
}

/// Whether every bracket in the signs has its other half.
fn closes(all: &[Sign]) -> bool {
    let mut depth = 0i32;
    for sign in all {
        match sign {
            Sign::Other('(') => depth += 1,
            Sign::Other(')') => depth -= 1,
            _ => {}
        }
        if depth < 0 {
            return false;
        }
    }
    depth == 0
}

pub fn term(all: &[Sign]) -> Result<Term> {
    let mut reader = Reader { all, at: 0 };
    let term = reader.level(0)?;
    match reader.peek() {
        None => Ok(term),
        Some(sign) => bail!("{sign:?} after a term"),
    }
}

/// The operators, the loosest first. Those of a level that compares can follow each other: `a < b < c`.
const LEVELS: &[&[&str]] = &[
    &["|", ","],
    &["wedge", "land", "vee", "veebar"],
    &["=", "neq", "<", ">", "leq", "geq", "ge", "in"],
    &["oplus", "slice"],
    &["~"],
    &["cup", "cap"],
    &["+", "-"],
    &["cdot", "/", "mod"],
];
const JOINS: usize = 1;
const COMPARES: usize = 2;
const SEQUENCE: usize = 4;
/// Where the items of a list are read.
const ITEM: usize = 1;

struct Reader<'s> {
    all: &'s [Sign],
    at: usize,
}

/// What a sign is called. A macro of one letter has its backslash, since `\S` is no variable `S`.
fn name(sign: &Sign) -> String {
    match sign {
        Sign::Macro(m) if m.len() == 1 && m.starts_with(|c: char| c.is_ascii_alphabetic()) => {
            format!("\\{m}")
        }
        Sign::Macro(m) => m.clone(),
        Sign::Letter(c) | Sign::Other(c) => c.to_string(),
        Sign::Digits(d) => d.clone(),
    }
}

impl Reader<'_> {
    fn peek(&self) -> Option<&Sign> {
        self.all.get(self.at)
    }

    /// Passes over what only makes room or a bracket larger.
    fn skip(&mut self) {
        while let Some(sign @ Sign::Macro(m)) = self.peek()
            && is_room(sign)
            && !m.ends_with("quad")
        {
            self.at += 1;
        }
    }

    fn is(&mut self, c: char) -> bool {
        self.skip();
        self.peek() == Some(&Sign::Other(c))
    }

    fn take(&mut self, c: char) -> bool {
        let found = self.is(c);
        self.at += usize::from(found);
        found
    }

    fn expect(&mut self, c: char) -> Result<()> {
        ensure!(self.take(c), "{:?} where `{c}` has to be", self.peek());
        Ok(())
    }

    fn operator(&mut self, level: usize) -> Option<String> {
        self.skip();
        let op = name(self.peek()?);
        // A letter is no operator.
        let is_sign = !matches!(self.peek(), Some(Sign::Letter(_) | Sign::Digits(_)));
        (is_sign && LEVELS[level].contains(&op.as_str())).then_some(op)
    }

    fn level(&mut self, level: usize) -> Result<Term> {
        if level == LEVELS.len() {
            return self.signed();
        }
        if level == 0 {
            // Only a set has these, which reads them itself.
            return self.level(1);
        }
        if level == SEQUENCE {
            return self.sequence();
        }
        let mut left = self.level(level + 1)?;
        let mut compared: Vec<(String, Term)> = Vec::new();
        while let Some(op) = self.operator(level) {
            self.at += 1;
            if op == "wedge" || op == "land" {
                self.spaces();
            }
            let right = self.level(level + 1)?;
            if level == COMPARES {
                compared.push((op, right));
            } else {
                left = Term::Bin(op, Box::new(left), Box::new(right));
            }
        }
        if compared.len() > 1 {
            return Ok(Term::Chain(Box::new(left), compared));
        }
        Ok(match compared.pop() {
            Some((op, right)) => Term::Bin(op, Box::new(left), Box::new(right)),
            None => left,
        })
    }

    fn spaces(&mut self) {
        while self.take('~') {}
    }

    /// Terms one after the other: with `~`, or with nothing between them.
    fn sequence(&mut self) -> Result<Term> {
        self.spaces();
        let mut out = vec![self.level(SEQUENCE + 1)?];
        loop {
            self.spaces();
            if !self.starts() {
                break;
            }
            out.push(self.level(SEQUENCE + 1)?);
        }
        Ok(if out.len() == 1 { out.remove(0) } else { Term::Several(out) })
    }

    /// Whether another term starts here.
    fn starts(&mut self) -> bool {
        self.skip();
        match self.peek() {
            None => false,
            Some(Sign::Letter(_) | Sign::Digits(_)) => true,
            Some(Sign::Other(c)) => matches!(c, '(' | '{'),
            Some(Sign::Macro(m)) => {
                let is_operator = LEVELS.iter().any(|ops| ops.contains(&m.as_str()));
                !is_operator && !["}", "qquad", "iff", "where", "otherwise"].contains(&m.as_str())
            }
        }
    }

    fn signed(&mut self) -> Result<Term> {
        self.skip();
        let op = self.peek().map(name).unwrap_or_default();
        if ["+", "-", "pm", "mp"].contains(&op.as_str()) {
            self.at += 1;
            return Ok(Term::Un(op, Box::new(self.signed()?)));
        }
        if QUANTIFIERS.contains(&op.as_str()) {
            self.at += 1;
            // `\forall x \in s,~ c`
            let of = self.level(COMPARES)?;
            self.expect(',')?;
            self.spaces();
            return Ok(Term::Bin(op, Box::new(of), Box::new(self.level(1)?)));
        }
        let first = self.atom()?;
        self.after(first)
    }

    /// The items up to the sign that closes them.
    fn items(&mut self, close: char) -> Result<Vec<Term>> {
        let mut out = Vec::new();
        self.spaces();
        while !self.take(close) {
            out.push(self.level(ITEM)?);
            self.spaces();
            if !self.take(',') {
                self.expect(close)?;
                break;
            }
            self.spaces();
        }
        Ok(out)
    }

    /// What is in braces, or a single sign.
    fn script(&mut self) -> Result<Vec<Term>> {
        if self.take('{') {
            return self.items('}');
        }
        let sign = self.peek().context("nothing below or above")?.clone();
        self.at += 1;
        Ok(vec![match sign {
            Sign::Digits(d) => Term::Number(d),
            sign => Term::Name(name(&sign)),
        }])
    }

    /// What follows a term and belongs to it.
    fn after(&mut self, mut term: Term) -> Result<Term> {
        loop {
            if self.take('_') {
                term = Term::Sub(Box::new(term), self.script()?);
            } else if self.take('^') {
                let mut above = self.script()?;
                ensure!(above.len() == 1, "several terms above one");
                term = Term::Sup(Box::new(term), Box::new(above.remove(0)));
            } else if self.is('(') && is_function(&term) {
                self.at += 1;
                term = Term::Call(Box::new(term), self.items(')')?);
            } else if matches!(self.peek(), Some(Sign::Macro(m)) if m == "{") && is_function(&term) {
                let Term::Set(items, None) = self.atom()? else { bail!("a function of a set") };
                term = Term::Call(Box::new(term), vec![Term::Set(items, None)]);
            } else if self.take('[') {
                term = Term::At(Box::new(term), self.items(']')?);
            } else if self.take('\'') {
                term = match term {
                    Term::Name(x) => Term::Name(x + "'"),
                    _ => bail!("a prime after no name"),
                };
            } else {
                return Ok(term);
            }
        }
    }

    fn atom(&mut self) -> Result<Term> {
        self.skip();
        let sign = self.peek().context("the end where a term has to be")?.clone();
        self.at += 1;
        Ok(match sign {
            Sign::Digits(d) => Term::Number(d),
            Sign::Letter(c) => Term::Name(c.to_string()),
            Sign::Other('(') => {
                let items = self.items(')')?;
                ensure!(!items.is_empty(), "empty brackets");
                Term::Brackets('(', items)
            }
            Sign::Other('{') => {
                // `{\pm}` is a sign alone, which is no term.
                if matches!(self.all.get(self.at + 1), Some(Sign::Other('}')))
                    && let Some(sign @ (Sign::Macro(_) | Sign::Other(_))) = self.peek()
                {
                    let sign = name(sign);
                    self.at += 2;
                    return Ok(Term::Brackets('{', vec![Term::Name(sign)]));
                }
                let items = self.items('}')?;
                ensure!(items.len() == 1, "a group of {} terms", items.len());
                Term::Brackets('{', items)
            }
            Sign::Other('|') => {
                let inside = self.level(COMPARES + 1)?;
                self.expect('|')?;
                Term::Size(Box::new(inside))
            }
            Sign::Macro(ref m) => match m.as_str() {
                "{" => self.set()?,
                script if SCRIPTS.contains(&script) => {
                    // What is in braces, or one sign: `\K\_`.
                    let (from, to, after) = braced(self.all, self.at)?;
                    self.at = after;
                    Term::Script(m.clone(), bare(&self.all[from..to])?)
                }
                ROOT => {
                    let mut inside = self.script()?;
                    ensure!(inside.len() == 1, "a root of several terms");
                    Term::Un(m.clone(), Box::new(inside.remove(0)))
                }
                _ => Term::Name(name(&sign)),
            },
            sign => bail!("{sign:?} where a term has to be"),
        })
    }

    fn set(&mut self) -> Result<Term> {
        let is_end = |r: &mut Self| {
            r.spaces();
            let found = matches!(r.peek(), Some(Sign::Macro(m)) if m == "}");
            r.at += usize::from(found);
            found
        };
        let mut items = Vec::new();
        while !is_end(self) {
            items.push(self.level(ITEM)?);
            self.spaces();
            if self.take('|') {
                self.spaces();
                let mut when = self.level(ITEM)?;
                // `z_1 < z_2 \wedge \forall z \in s, c`
                while self.take(',') {
                    self.spaces();
                    when = Term::Several(vec![when, self.level(ITEM)?]);
                }
                ensure!(is_end(self), "{:?} where a set has to end", self.peek());
                return Ok(Term::Set(items, Some(Box::new(when))));
            }
            if !self.take(',') {
                ensure!(is_end(self), "{:?} where a set has to end", self.peek());
                break;
            }
        }
        Ok(Term::Set(items, None))
    }
}

/// Whether a bracket after the term has its arguments: after a name of several letters, with what is below and above it.
fn is_function(term: &Term) -> bool {
    match term {
        Term::Name(x) => {
            x.trim_end_matches('\'').len() > 1 && !["infty", "epsilon", "ast"].contains(&x.as_str())
        }
        Term::Script(..) => is_function(&term.meaning()),
        Term::Sub(of, _) | Term::Sup(of, _) => is_function(of),
        _ => false,
    }
}

/// The macros that put a name in another script.
const SCRIPTS: &[&str] = &["F", "X", "K", "mathbb", "mathbf", "mbox", "text"];

#[cfg(test)]
mod tests {
    use super::*;

    /// A page with one formula of these rows.
    fn page(rows: &str) -> String {
        format!(
            "A line.\n\n.. math::\n   \\begin{{array}}{{@{{}}lcll}}\n   {rows}\n   \\end{{array}}\n\nMore.\n"
        )
    }

    fn read(rows: &str) -> Vec<Row> {
        let page = page(rows);
        check(&page).unwrap();
        let blocks = blocks(&page);
        assert_eq!(blocks.len(), 1);
        equations(&blocks[0]).unwrap()
    }

    fn equation_of(rows: &str) -> Equation {
        match read(rows).remove(0) {
            Row::Equation(e) => e.meaning(),
            row => panic!("{row:?}"),
        }
    }

    fn named(x: &str) -> Term {
        Term::Name(x.into())
    }

    /// spec 060 FR12: a row is a left side, a right side and a condition, with the profile that it is not for.
    #[test]
    fn rows_are_equations() {
        let e = equation_of(
            r"\exprofiles{\PROFDET} & \fneg_N(\pm \infty) &=& \mp \infty & (\iff -1 < N \leq 5) \\",
        );
        let of = |op: &str, x: Term| Term::Un(op.into(), Box::new(x));
        let bin = |op: &str, a: Term, b: Term| Term::Bin(op.into(), Box::new(a), Box::new(b));
        let number = |n: &str| Term::Number(n.into());
        assert!(e.is_excluded());
        assert_eq!(
            e.left,
            Term::Call(
                Box::new(Term::Sub(Box::new(named("fneg")), vec![named("N")])),
                vec![of("pm", named("infty"))]
            )
        );
        assert_eq!(e.right, of("mp", named("infty")));
        let both =
            bin("wedge", bin("<", of("-", number("1")), named("N")), bin("leq", named("N"), number("5")));
        assert_eq!(e.when, When::If(Some("iff".into()), both));
        let e = equation_of(r"\F{max}(z) &=& z & (\otherwise) \\");
        assert_eq!((e.is_excluded(), e.when), (false, When::Otherwise));
        assert_eq!(e.left, Term::Call(Box::new(named("max")), vec![named("z")]));
        // A row without a sign for it is no equation.
        assert!(matches!(read(r"\F{max}(z) & z \\")[0], Row::Other(_)));
    }

    /// spec 060 FR12: brackets bind first, then `\cdot`, `+`, sequences, comparisons and `\wedge`.
    #[test]
    fn operators_bind_as_they_are_written() {
        let right = |text: &str| equation_of(&format!(r"\f(x) &=& {text} \\")).right;
        assert_eq!(right(r"a + b \cdot c"), right(r"a + (b \cdot c)"));
        assert_ne!(right(r"a + b \cdot c"), right(r"(a + b) \cdot c"));
        assert_eq!(right(r"a - b - c"), right(r"(a - b) - c"));
        assert_eq!(right(r"0^k~1"), right(r"{0^k}~{1}"));
        assert_eq!(right(r"2^{N-1}"), right(r"2^{(N-1)}"));
        // `\S` is the sign, and `S` a variable.
        assert_ne!(right(r"\S"), right("S"));
    }

    /// spec 016 FR1, spec 060 FR12: what is read of a formula is the formula: what cannot be read stops the reader, and what would be read as something
    /// else is found when it is printed again.
    #[test]
    fn nothing_of_a_formula_is_passed_over() {
        let fails = |rows: &str| format!("{:#}", check(&page(rows)).unwrap_err());
        assert_eq!(
            fails(r"\f(x) &=& [x] \\"),
            "the formula in line 3, row 1: Other('[') where a term has to be"
        );
        assert_eq!(
            fails(r"\f(x) &=& x & (\otherwise~x) \\"),
            "the formula in line 3, row 1: more than otherwise"
        );
        assert_eq!(fails(r"\f(x) &=& (x \\"), "the formula in line 3, row 1: None where `)` has to be");
        // Every sign of the chapter counts, but for those that only make room: without one of them, or with another one in its place, the
        // formula is another one or none.
        let row = r"\exprofiles{\PROFDET} & \f_N(z_1, -q) &=& \{ +\NAN(n) ~|~ n \geq 2^{N-1} \} & (\iff \forall x \in z^\ast,~ |x| < 0.5) \\";
        let whole = read(row);
        let signs = signs(row);
        let room = |s: &Sign| {
            is_room(s) || matches!(s, Sign::Other('&')) || matches!(s, Sign::Macro(m) if m == "\\")
        };
        for i in 0..signs.len() {
            let mut fewer = signs.clone();
            if room(&fewer.remove(i)) {
                continue;
            }
            let found = rows(&fewer)
                .and_then(|rows| rows.iter().map(|cells| equation(cells)).collect::<Result<Vec<_>>>());
            let found: Vec<Row> =
                found.unwrap_or_default().into_iter().flatten().map(|e| Row::Equation(Box::new(e))).collect();
            assert_ne!(found, whole, "without {:?} at {i}", signs[i]);
        }
    }

    /// spec 060 FR12: formulas in notes are no definitions, and one in the middle of a line is none of these blocks.
    #[test]
    fn notes_have_no_formulas() {
        let text = "\n.. math:: a = b\n\n.. note::\n   For\n\n   .. math::\n      c = d\n\n* of :math:`x`:\n\n  .. math::\n     e = f\n     g = h\n";
        let found: Vec<(usize, String)> = blocks(text).into_iter().map(|b| (b.line, b.text)).collect();
        assert_eq!(found, [(2, "a = b".to_string()), (12, "\ne = f\ng = h".to_string())]);
    }
}
