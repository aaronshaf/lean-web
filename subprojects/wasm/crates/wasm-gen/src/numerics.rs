//! The functions that the source leaves to the document, as clauses in the source's own notation (spec 016 FR1, spec 060 FR12).
//!
//! The source declares `def $fneg_(N, fN(N)) : fN(N)*` and then only says `hint(builtin)`; the document has its equations
//! (`formulas`). Each becomes a clause, in the same order, so that the generator, the examples and the search for mistakes work on it
//! as on every other function:
//!
//! ```text
//! \fneg_N(\pm \infty) &=& \mp \infty        def $fneg_(N, POS INF) = NEG INF
//!                                           def $fneg_(N, NEG INF) = POS INF
//! ```
//!
//! What a term means follows from the type that the source declares: `0` is a number or a floating-point zero, and `z_1 + z_2` is
//! about the rational numbers that the two floating-point numbers are.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context, Result, bail, ensure};

use crate::formulas::{self, Equation, Term, When};

/// The page of the document with the formulas, in the specification's repository.
pub const PAGE: &str = "document/core/exec/numerics.rst";

/// The name of the file for what the page says of the functions that the source defines too.
pub const BESIDE: &str = "document/core/exec/document.numerics.spectec";

/// What the formulas do not say how to compute, and what their clauses are written with.
const HELPERS: &str = include_str!("numerics.spectec");

/// The formulas about sequences and vectors, which are written in the source's notation by hand.
const VECTORS: &str = include_str!("document.spectec");

const BUILTIN: &str = "hint(builtin)";

/// A function as the source declares it.
#[derive(Debug, Clone)]
pub struct Declared {
    pub name: String,
    pub params: Vec<String>,
    pub result: String,
}

/// The declarations in a file of the source, and those of them that it leaves to the document.
pub fn declared(text: &str) -> (BTreeMap<String, Declared>, BTreeSet<String>) {
    let (mut all, mut open) = (BTreeMap::new(), BTreeSet::new());
    for line in text.lines() {
        let Some(rest) = line.strip_prefix("def $") else { continue };
        let end = rest.find(|c: char| !c.is_alphanumeric() && c != '_').unwrap_or(rest.len());
        let (name, rest) = (rest[..end].to_string(), rest[end..].trim_start());
        if rest.starts_with(BUILTIN) {
            open.insert(name);
            continue;
        }
        let Some(after) = rest.strip_prefix('(') else { continue };
        let mut depth = 1;
        let mut params = vec![String::new()];
        let mut close = None;
        for (i, c) in after.char_indices() {
            match c {
                '(' => depth += 1,
                ')' => depth -= 1,
                _ => {}
            }
            if depth == 0 {
                close = Some(i);
                break;
            }
            match params.last_mut() {
                Some(_) if c == ',' && depth == 1 => params.push(String::new()),
                Some(last) => last.push(c),
                None => {}
            }
        }
        let Some(result) = close.and_then(|i| after[i + 1..].trim_start().strip_prefix(':')) else {
            continue;
        };
        let result = result.split("hint(").next().unwrap_or(result).trim().to_string();
        let params = params.into_iter().map(|p| p.trim().to_string()).collect();
        all.insert(name.clone(), Declared { name, params, result });
    }
    (all, open)
}

fn key(name: &str) -> String {
    name.chars().filter(char::is_ascii_alphanumeric).collect()
}

/// Whether a parameter of a function is a width.
fn is_width(param: &str) -> bool {
    param.starts_with('N') || param == "K"
}

/// What a formula's left side is about: the function's name in the document, its widths and its arguments. `\iextendMs_N` has one of its
/// widths in its name.
pub fn head(left: &Term) -> Option<(String, Vec<Term>, Vec<Term>)> {
    let Term::Call(of, args) = left else { return None };
    let (mut of, mut widths, mut sign) = (of.as_ref(), vec![], String::new());
    loop {
        match of {
            Term::Sub(f, xs) => (of, widths) = (f, xs.clone()),
            Term::Sup(f, x) => {
                let Term::Name(x) = x.as_ref() else { return None };
                (of, sign) = (f, x.clone());
            }
            Term::Name(f) => {
                let mut name = f.clone() + &sign;
                let is_inside = |i: &usize| *i > 0 && f.starts_with(|c: char| c.is_ascii_lowercase());
                if let Some(at) = name.find(|c: char| c.is_ascii_uppercase()).filter(is_inside) {
                    widths.push(Term::Name(name.remove(at).to_string()));
                }
                return Some((name, widths, args.clone()));
            }
            _ => return None,
        }
    }
}

/// The type of what a term stands for.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    Integer,
    Rational,
    Float,
    Bits,
}

pub struct Translator {
    /// By their names without anything but letters.
    functions: BTreeMap<String, Declared>,
}

/// What is known of a magnitude in a pattern.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Magnitude {
    Any,
    Infinite,
    Nan,
    Zero,
}

/// A clause, with what its arguments are.
pub struct Row {
    text: String,
    /// The sign of each argument, if it has one, and its magnitude.
    args: Vec<(Option<bool>, Magnitude)>,
    is_sure: bool,
}

impl Row {
    /// Whether everything with these arguments has this clause's.
    fn has(&self, args: &[(Option<bool>, Magnitude)]) -> bool {
        self.args.iter().zip(args).all(|((sign, magnitude), (other, what))| {
            (sign.is_none() || sign == other) && (*magnitude == Magnitude::Any || magnitude == what)
        })
    }
}

/// The equations of one function while they are translated.
struct Clause<'t> {
    of: &'t Translator,
    /// What the document's widths are called in the clause.
    widths: BTreeMap<String, String>,
    /// The variables for the magnitudes of numbers, which the document means as rational numbers.
    magnitudes: BTreeSet<String>,
    floats: BTreeSet<String>,
    args: Vec<(Option<bool>, Magnitude)>,
    rational: Vec<(usize, String)>,
    premises: Vec<String>,
    /// How many sequences of bits have a name.
    bits: usize,
    /// The width of the result.
    width: String,
}

const REAL_ROOT: &str = "sqrt";
/// What the document's variable for a condition is called.
const CONDITION: &str = "cond";
/// What the names of functions start with that are written from formulas for the comparison.
pub const DOCUMENT: &str = "document_";

impl Translator {
    pub fn new(functions: impl IntoIterator<Item = Declared>) -> Translator {
        Translator { functions: functions.into_iter().map(|d| (key(&d.name), d)).collect() }
    }

    /// The function of the source that the document calls `name`, with its sign if the document has one function for each sign.
    pub fn find(&self, name: &str) -> Option<(&Declared, Option<char>)> {
        // The source says it of a value that is true or false.
        let name = if name == "tobool" { "bool".to_string() } else { key(name) };
        if let Some(d) = self.functions.get(&name) {
            return Some((d, None));
        }
        let sign = name.chars().last().filter(|c| ['u', 's'].contains(c))?;
        let d = self.functions.get(&name[..name.len() - 1])?;
        d.params.iter().any(|p| p == "sx").then_some((d, Some(sign.to_ascii_uppercase())))
    }

    /// The clauses that an equation is, by its meaning: two if it has `\pm`. `before` are the ones before it, and gets these.
    pub fn clauses(&self, equation: &Equation, before: &mut Vec<Row>) -> Result<Vec<String>> {
        let mut out = Vec::new();
        for upper in [true, false] {
            let signed = Equation {
                left: resolve(&equation.left, upper),
                right: resolve(&equation.right, upper),
                when: match &equation.when {
                    When::If(word, c) => When::If(word.clone(), resolve(c, upper)),
                    when => when.clone(),
                },
                ..equation.clone()
            };
            // `q` is no NaN and no infinity. Where the clauses before do not have those, this one says so.
            let is_other = |row: &Row, i: usize| {
                [Magnitude::Infinite, Magnitude::Nan].into_iter().any(|other| {
                    let mut args = row.args.clone();
                    args[i].1 = other;
                    !before.iter().any(|b| b.is_sure && b.has(&args))
                })
            };
            let row = self.clause(&signed, &is_other)?;
            if !out.contains(&row.text) {
                out.push(row.text.clone());
                before.push(row);
            }
        }
        Ok(out)
    }

    /// The clause of an equation without `\pm`. `is_other` is whether an argument that is `q` can be a NaN or an infinity there.
    fn clause(&self, equation: &Equation, is_other: &dyn Fn(&Row, usize) -> bool) -> Result<Row> {
        let (name, widths, args) = head(&equation.left).context("an equation for no function")?;
        let (d, sign) = self.find(&name).with_context(|| format!("no function {name}"))?;
        let own: Vec<&String> = d.params.iter().filter(|p| is_width(p)).collect();
        ensure!(own.len() == widths.len(), "{name} has {} widths, and not {}", widths.len(), own.len());
        let mut names = BTreeMap::new();
        for (width, own) in widths.iter().zip(&own) {
            let Term::Name(width) = width else { bail!("the width {width:?}") };
            names.insert(width.clone(), own.to_string());
        }
        let mut c = Clause {
            of: self,
            width: own.iter().rfind(|w| w.starts_with('N')).map(|w| w.to_string()).unwrap_or_default(),
            widths: names,
            magnitudes: BTreeSet::new(),
            floats: BTreeSet::new(),
            args: vec![],
            rational: vec![],
            premises: vec![],
            bits: 0,
        };
        let mut args = args.iter();
        let mut shown = Vec::new();
        for p in &d.params {
            shown.push(match p.as_str() {
                "sx" => sign.context("a sign")?.to_string(),
                p if is_width(p) => p.to_string(),
                p => c.pattern(args.next().context("too few arguments")?, p)?,
            });
        }
        ensure!(args.next().is_none(), "{name} has more arguments than the source gives it");
        let right = c.result(&equation.right, &d.result)?;
        match &equation.when {
            When::Always => {}
            When::Otherwise => c.premises.push("otherwise".into()),
            When::If(_, t) => c.condition(t)?,
        }
        // What `otherwise` leaves has had its clause before.
        let is_sure = !equation.is_excluded() && c.premises.iter().all(|p| p == "otherwise");
        let mut row = Row { text: String::new(), args: c.args.clone(), is_sure };
        for (i, x) in c.rational.iter().rev() {
            if is_other(&row, *i) {
                let width = c.widths_first().context("a width")?;
                c.premises.insert(0, format!("if $rational({width}, {x})"));
                row.is_sure = false;
            }
        }
        if equation.is_excluded() {
            c.premises.insert(0, "if $ND".into());
        }
        let premises: String = c.premises.iter().map(|p| format!("\n  -- {p}")).collect();
        row.text = format!("def ${}({}) = {right}{premises}", d.name, shown.join(", "));
        Ok(row)
    }
}

/// The term where `\pm` is `+` and `\mp` is `-`, or the other way around.
fn resolve(t: &Term, upper: bool) -> Term {
    let go = |t: &Term| resolve(t, upper);
    let all = |ts: &[Term]| ts.iter().map(go).collect::<Vec<_>>();
    match t {
        Term::Number(_) | Term::Name(_) => t.clone(),
        Term::Sub(t, xs) => Term::Sub(Box::new(go(t)), all(xs)),
        Term::Sup(t, x) => Term::Sup(Box::new(go(t)), Box::new(go(x))),
        Term::Call(f, xs) => Term::Call(Box::new(go(f)), all(xs)),
        Term::At(t, xs) => Term::At(Box::new(go(t)), all(xs)),
        Term::Set(xs, c) => Term::Set(all(xs), c.as_ref().map(|c| Box::new(go(c)))),
        Term::Several(xs) => Term::Several(all(xs)),
        Term::Un(op, x) => {
            let op = match op.as_str() {
                "pm" => {
                    if upper {
                        "+"
                    } else {
                        "-"
                    }
                }
                "mp" => {
                    if upper {
                        "-"
                    } else {
                        "+"
                    }
                }
                op => op,
            };
            Term::Un(op.to_string(), Box::new(go(x)))
        }
        Term::Bin(op, a, b) => Term::Bin(op.clone(), Box::new(go(a)), Box::new(go(b))),
        Term::Size(x) => Term::Size(Box::new(go(x))),
        Term::Chain(..) | Term::Brackets(..) | Term::Script(..) => go(&t.meaning()),
    }
}

/// The document's variables for bits and for counts by names that have these types in the source: it has no `d` and `k` for them, and
/// takes the type of a variable from its name.
fn typed(x: String) -> String {
    match x.split_at(1) {
        ("d", rest) => format!("bit{rest}"),
        ("k", rest) => format!("n{rest}"),
        _ => x,
    }
}

/// A variable with its number: `z_1`.
fn variable(t: &Term) -> Option<String> {
    match t {
        Term::Name(x) if x.trim_end_matches('\'').len() == 1 => Some(x.clone()),
        Term::Sub(x, below) => match (variable(x), below.as_slice()) {
            (Some(x), [Term::Number(n)]) => Some(format!("{x}_{n}")),
            _ => None,
        },
        _ => None,
    }
}

/// The clauses of the functions that are wanted, by the page.
fn clauses(
    translator: &Translator,
    page: &str,
    is_wanted: &dyn Fn(&str) -> bool,
) -> Result<BTreeMap<String, Vec<String>>> {
    let mut clauses: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut errors = Vec::new();
    let mut before: BTreeMap<String, Vec<Row>> = BTreeMap::new();
    for block in formulas::blocks(page) {
        let at = || format!("{PAGE}, the formula in line {}", block.line);
        for equation in formulas::equations(&block).and_then(formulas::meanings).with_context(at)? {
            // The document has a function for each sign.
            let Some((d, sign)) = head(&equation.left).and_then(|(name, ..)| translator.find(&name)) else {
                continue;
            };
            if !is_wanted(&d.name) {
                continue;
            }
            let mine = clauses.entry(d.name.clone()).or_default();
            let before = before.entry(format!("{}{sign:?}", d.name)).or_default();
            match translator.clauses(&equation, before) {
                Ok(all) => {
                    for clause in all {
                        if !mine.contains(&clause) {
                            mine.push(clause);
                        }
                    }
                }
                Err(e) => errors.push(format!("\n  line {}: {}: {e:#}", block.line, d.name)),
            }
        }
    }
    ensure!(errors.is_empty(), "formulas of {PAGE} that are not understood:{}", errors.concat());
    Ok(clauses)
}

/// The functions that both the source and the page define, by the formulas of the page, as `$document_iadd_` and so on: that they are the
/// source's is proved in `Wasm.Document`. Those about sequences are none of them, which it has by hand.
pub fn beside(texts: &[(String, String)], page: &str) -> Result<String> {
    let (mut all, mut defined) = (BTreeMap::new(), BTreeSet::new());
    for (_, text) in texts {
        all.extend(declared(text).0);
        // A line with `=` is a clause.
        defined.extend(text.lines().filter(|l| l.contains(" = ")).filter_map(head_of).map(str::to_string));
    }
    let translator = Translator::new(all.values().cloned());
    let is_scalar = |d: &Declared| d.params.iter().all(|p| !p.contains(['*', 'X', '$', '_']));
    let is_wanted = |x: &str| defined.contains(x) && all.get(x).is_some_and(is_scalar);
    let mut out = format!("var {CONDITION} : bool\n");
    for (x, clauses) in clauses(&translator, page, &is_wanted)? {
        let d = &all[&x];
        out += &format!("\ndef ${DOCUMENT}{x}({}) : {}\n", d.params.join(", "), d.result);
        for clause in clauses {
            out +=
                &format!("{}\n", clause.replacen(&format!("def ${x}("), &format!("def ${DOCUMENT}{x}("), 1));
        }
    }
    Ok(out + "\n" + VECTORS)
}

/// Puts what the page says into the source, wherever that says `hint(builtin)` and the page or `numerics.spectec` defines the function.
pub fn complete(texts: &mut [(String, String)], page: &str) -> Result<()> {
    let mut helpers: Vec<(&str, &str)> = Vec::new();
    for part in HELPERS.split("\n;;; in ").skip(1) {
        helpers.push(part.split_once('\n').context("a part without text")?);
    }
    let name = |path: &str| path.rsplit('/').next().unwrap_or(path).to_string();
    let (mut all, mut open) = (BTreeMap::new(), BTreeSet::new());
    let mut defined: BTreeSet<String> = BTreeSet::new();
    let mut declared_here: BTreeSet<String> = BTreeSet::new();
    for text in texts.iter().map(|(_, text)| text.as_str()).chain(helpers.iter().map(|(_, text)| *text)) {
        let (more, builtin) = declared(text);
        all.extend(more);
        open.extend(builtin);
    }
    for (_, text) in &helpers {
        declared_here.extend(declared(text).0.into_keys());
        defined.extend(
            text.lines()
                .filter(|l| !l.contains(" : ") || l.contains(" = "))
                .filter_map(head_of)
                .map(str::to_string),
        );
    }
    formulas::check(page).with_context(|| format!("reading {PAGE}"))?;
    // The clauses of each function that has none, by the page.
    let translator = Translator::new(all.values().cloned());
    let is_wanted = |x: &str| !defined.contains(x) && (open.contains(x) || declared_here.contains(x));
    let clauses = clauses(&translator, page, &is_wanted)?;
    let mut used: BTreeSet<String> = BTreeSet::new();
    for (path, text) in texts.iter_mut() {
        let mut out = String::new();
        let mut mine = helpers.iter().find(|(file, _)| *file == name(path)).map(|(_, text)| *text);
        for line in text.lines() {
            let of = head_of(line).unwrap_or_default();
            if line.contains(BUILTIN) && open.contains(of) && line.starts_with(&format!("def ${of} ")) {
                if let Some(helpers) = mine.take() {
                    for line in helpers.lines() {
                        out += &format!("{line}\n");
                        let of = head_of(line).unwrap_or_default();
                        if !defined.contains(of)
                            && let Some(clauses) = clauses.get(of)
                            && used.insert(of.into())
                        {
                            out += &format!("{}\n", clauses.join("\n"));
                        }
                    }
                }
                if defined.contains(of) {
                    continue;
                }
                if let Some(clauses) = clauses.get(of) {
                    used.insert(of.into());
                    out += &format!("{}\n", clauses.join("\n"));
                    continue;
                }
            }
            // A function that is declared with the helpers is not declared again.
            let is_again = declared_here.contains(of) && line.contains(" : ") && !line.contains(" = ");
            if !is_again {
                out += &format!("{line}\n");
            }
        }
        ensure!(mine.is_none(), "{path} leaves nothing to the document");
        *text = out;
    }
    let left: Vec<&String> = clauses.keys().filter(|f| !used.contains(*f)).collect();
    ensure!(left.is_empty(), "clauses for nothing: {left:?}");
    Ok(())
}

/// The function that a line of the source declares or defines.
fn head_of(line: &str) -> Option<&str> {
    let rest = line.strip_prefix("def $")?;
    Some(&rest[..rest.find(|c: char| !c.is_alphanumeric() && c != '_').unwrap_or(rest.len())])
}

impl Clause<'_> {
    fn pattern(&mut self, t: &Term, typ: &str) -> Result<String> {
        if typ.starts_with("fN(") {
            return self.float_pattern(t);
        }
        self.args.push((None, Magnitude::Any));
        if typ == "bool" {
            ensure!(variable(t).as_deref() == Some("C"), "the condition {t:?}");
            return Ok(CONDITION.into());
        }
        ensure!(
            typ.starts_with("iN(") || ["s33", "nat", "int"].contains(&typ),
            "an argument of the type {typ}"
        );
        match t {
            Term::Number(n) => Ok(n.clone()),
            _ => match variable(t) {
                Some(x) => Ok(x),
                None => {
                    // A value that is written with functions: `\signed^{-1}_N(-2^{N-1})`.
                    let name = format!("i_{}", self.premises.len() + 1);
                    let value = self.term(t, Kind::Integer)?;
                    self.premises.push(format!("if {name} = {value}"));
                    Ok(name)
                }
            },
        }
    }

    fn float_pattern(&mut self, t: &Term) -> Result<String> {
        if let Some(x) = variable(t) {
            // The document writes `z`, which is a state in the source.
            let name = x.replacen('z', "f", 1);
            self.floats.insert(name.clone());
            self.args.push((None, Magnitude::Any));
            return Ok(name);
        }
        let Term::Un(sign, of) = t else { bail!("the floating-point number {t:?}") };
        let is_positive = Some(sign == "+");
        let sign = if sign == "+" { "POS" } else { "NEG" };
        if let Some(x) = variable(of) {
            let mut name = x.replacen('q', "p", 1);
            let is_rational = x.starts_with('q');
            // The same magnitude twice is two equal ones.
            if !self.magnitudes.insert(name.clone()) {
                let first = name.clone();
                name += "'";
                self.premises.push(format!("if {first} = {name}"));
                self.magnitudes.insert(name.clone());
            }
            if is_rational {
                self.rational.push((self.args.len(), name.clone()));
            }
            self.args.push((is_positive, Magnitude::Any));
            return Ok(format!("{sign} {name}"));
        }
        let magnitude = self.magnitude(of)?;
        self.args.push((
            is_positive,
            match magnitude.as_str() {
                "INF" => Magnitude::Infinite,
                "(SUBNORM 0)" => Magnitude::Zero,
                _ => Magnitude::Nan,
            },
        ));
        Ok(format!("({sign} {magnitude})"))
    }

    fn magnitude(&self, t: &Term) -> Result<String> {
        Ok(match t {
            Term::Name(x) if x == "infty" => "INF".into(),
            Term::Number(n) if n == "0" => "(SUBNORM 0)".into(),
            Term::Call(f, args) if **f == Term::Name("NAN".into()) => match args.as_slice() {
                [Term::Number(n)] => format!("(NAN {n})"),
                [Term::Name(n)] => format!("(NAN {n})"),
                [Term::Sub(f, w)] if **f == Term::Name("canon".into()) => {
                    format!("(NAN $canon_({}))", self.width(&w[0])?)
                }
                _ => bail!("the payload {args:?}"),
            },
            _ => {
                let name = variable(t).map(|x| x.replacen('q', "p", 1));
                name.filter(|x| self.magnitudes.contains(x))
                    .with_context(|| format!("the magnitude {t:?}"))?
            }
        })
    }

    fn width(&self, t: &Term) -> Result<String> {
        Ok(match t {
            Term::Number(n) => n.clone(),
            Term::Name(x) => self.widths.get(x).with_context(|| format!("the width {x}"))?.clone(),
            Term::Several(ts) => {
                let ts: Vec<String> = ts.iter().map(|t| self.width(t)).collect::<Result<_>>()?;
                format!("$({})", ts.join(" * "))
            }
            _ => bail!("the width {t:?}"),
        })
    }

    /// What the clause gives, as a value of the function's result.
    fn result(&mut self, t: &Term, typ: &str) -> Result<String> {
        if typ.starts_with("fN(") {
            return self.set_or_float(t, typ);
        }
        if let Term::Set(xs, None) = t
            && xs.is_empty()
        {
            ensure!(typ.ends_with(['?', '*']), "no result of the type {typ}");
            return Ok("eps".into());
        }
        let text = self.term(t, Kind::Integer)?;
        // Arithmetic has its own brackets in the source.
        Ok(if matches!(t, Term::Bin(..) | Term::Un(..) | Term::Sup(..)) {
            format!("$({text})")
        } else {
            text
        })
    }

    /// A floating-point number, or a set of them. A number alone is the set of it.
    fn set_or_float(&mut self, t: &Term, typ: &str) -> Result<String> {
        if let Term::Call(..) | Term::At(..) = t {
            return self.term(t, Kind::Float);
        }
        if let Term::Set(xs, None) = t
            && xs.is_empty()
        {
            return Ok("eps".into());
        }
        let z = self.float(t)?;
        // A floating-point number is the same number in another width.
        let own = typ.trim_start_matches("fN(").split(')').next().unwrap_or_default();
        if variable(t).is_some() && !typ.is_empty() && own != self.widths_first()? {
            return Ok(format!("$fsame__({}, {own}, {z})", self.widths_first()?));
        }
        Ok(z)
    }

    fn float(&mut self, t: &Term) -> Result<String> {
        if let Some(x) = variable(t) {
            let name = x.replacen('z', "f", 1);
            ensure!(self.floats.contains(&name), "the floating-point number {name}");
            return Ok(name);
        }
        match t {
            Term::Un(sign, of) if variable(of).is_some_and(|x| x.starts_with('z')) => {
                // `-z`
                ensure!(sign == "-", "the sign {sign} of a number");
                let z = self.float(of)?;
                Ok(format!("$fminus_({}, {z})", self.width))
            }
            Term::Un(sign, of) => {
                let sign = if sign == "+" { "POS" } else { "NEG" };
                Ok(format!("({sign} {})", self.magnitude(of)?))
            }
            _ => bail!("the floating-point number {t:?}"),
        }
    }

    /// A term in the source's arithmetic, without `$( )` around it.
    fn term(&mut self, t: &Term, kind: Kind) -> Result<String> {
        if let Some(x) = variable(t) {
            let float = x.replacen('z', "f", 1);
            let magnitude = x.replacen('q', "p", 1);
            return Ok(if self.floats.contains(&float) {
                if kind == Kind::Float { float } else { format!("$fval_({}, {float})", self.widths_first()?) }
            } else if x.starts_with('q') && self.magnitudes.contains(&magnitude) {
                format!("$fmag_({}, {magnitude})", self.widths_first()?)
            } else {
                match self.widths.get(&x) {
                    Some(width) => width.clone(),
                    None => typed(x),
                }
            });
        }
        Ok(match t {
            Term::Number(n) if n == "0.5" => "(1/2)".into(),
            Term::Number(n) => n.clone(),
            Term::Un(op, x) if op == "+" => self.term(x, kind)?,
            Term::Un(op, x) if op == "-" => format!("(-{})", self.term(x, kind)?),
            Term::Bin(op, a, b) => {
                let op = match op.as_str() {
                    "+" | "-" | "/" => op,
                    "cdot" => "*",
                    "mod" => "\\",
                    _ => bail!("the operator {op}"),
                };
                format!("({} {op} {})", self.term(a, kind)?, self.term(b, kind)?)
            }
            Term::Sup(a, b) if matches!(a.as_ref(), Term::Number(_)) => {
                format!("{}^({})", self.term(a, kind)?, self.term(b, kind)?)
            }
            Term::Call(f, args) => self.call(f, args)?,
            Term::At(f, among) => self.relaxed(f, among)?,
            Term::Sub(f, w) if **f == Term::Name("canon".into()) => {
                format!("$canon_({})", self.width(&w[0])?)
            }
            _ => bail!("the term {t:?}"),
        })
    }

    /// The width of the arguments: the first one.
    fn widths_first(&self) -> Result<String> {
        Ok(if self.widths.values().any(|w| w == "N") { "N".into() } else { self.width.clone() })
    }

    fn call(&mut self, f: &Term, args: &[Term]) -> Result<String> {
        let (mut of, mut widths, mut is_inverse) = (f, vec![], false);
        let name = loop {
            match of {
                Term::Sub(f, xs) => (of, widths) = (f, xs.clone()),
                Term::Sup(f, x) if matches!(x.as_ref(), Term::Un(op, n) if op == "-" && **n == Term::Number("1".into())) =>
                {
                    (of, is_inverse) = (f, true);
                }
                Term::Name(f) => break f.as_str(),
                _ => bail!("the function {f:?}"),
            }
        };
        let widths: Vec<String> = widths.iter().map(|w| self.width(w)).collect::<Result<_>>()?;
        let one = |args: &[Term]| match args {
            [x] => Ok(x.clone()),
            _ => bail!("{name} of {} terms", args.len()),
        };
        Ok(match name {
            "tobool" => {
                let c = self.comparison(&one(args)?)?;
                if c.starts_with("f") { format!("$bool({c})") } else { format!("$bool($({c}))") }
            }
            "truncz" | "trunc" => {
                let x = self.term(&one(args)?, Kind::Rational)?;
                format!("$truncz($({x}))")
            }
            "ieee" => match one(args)? {
                Term::Un(op, q) if op == REAL_ROOT => {
                    format!("$fsqrt_float_({}, {})", widths[0], self.term(&q, Kind::Rational)?)
                }
                x => format!("$float_({}, $({}))", widths[0], self.term(&x, Kind::Rational)?),
            },
            "signed" if is_inverse => {
                format!("$inv_signed_({}, $({}))", widths[0], self.term(&one(args)?, Kind::Integer)?)
            }
            "nans" => {
                let Term::Set(xs, None) = one(args)? else { bail!("the inputs {args:?}") };
                let xs: Vec<String> = xs.iter().map(|x| self.float(x)).collect::<Result<_>>()?;
                let xs = if xs.is_empty() { "eps".to_string() } else { format!("({})", xs.join(" ")) };
                format!("$nans_({}, {xs})", widths[0])
            }
            "satu" | "sats" => {
                let x = self.term(&one(args)?, Kind::Integer)?;
                format!("$sat_{}_({}, $({x}))", &name[3..], widths[0])
            }
            "ibits" if is_inverse => format!("$inv_ibits_({}, {})", widths[0], self.bits(&one(args)?)?),
            _ => {
                ensure!(!is_inverse, "the inverse of {name}");
                let (d, sign) = self.of.find(name).with_context(|| format!("the function {name}"))?;
                let widths = if widths.is_empty() { vec![self.width.clone()] } else { widths };
                let mut widths = widths.into_iter();
                let mut args = args.iter();
                let mut shown = Vec::new();
                let mut set = false;
                for p in &d.params {
                    shown.push(match p.as_str() {
                        "sx" => sign.context("a sign")?.to_string(),
                        p if is_width(p) => widths.next().context("too few widths")?,
                        p => {
                            let x = args.next().context("too few arguments")?;
                            if p.starts_with("fN(") {
                                if let Term::Call(..) = x {
                                    ensure!(!set, "two sets as arguments");
                                    set = true;
                                    let all = self.term(x, Kind::Float)?;
                                    self.premises.push(format!("if f* = {all}"));
                                    "f".into()
                                } else {
                                    self.float(x)?
                                }
                            } else {
                                format!("$({})", self.term(x, Kind::Integer)?)
                            }
                        }
                    });
                }
                ensure!(args.next().is_none(), "{name} has more arguments than the source gives it");
                let call = format!("${}({})", d.name, shown.join(", "));
                if set { format!("$concat_(fN({}), {call}*)", self.width) } else { call }
            }
        })
    }

    /// `\relaxed(R_{\F{fmin}})[ A_0, …, A_n ]`
    fn relaxed(&mut self, f: &Term, among: &[Term]) -> Result<String> {
        let Term::Call(relaxed, args) = f else { bail!("the element of {f:?}") };
        ensure!(**relaxed == Term::Name("relaxed".into()), "the element of {f:?}");
        let [Term::Sub(_, choice)] = args.as_slice() else { bail!("the choice {args:?}") };
        let [Term::Name(choice)] = choice.as_slice() else { bail!("the choice {choice:?}") };
        let is_float = choice.starts_with('f');
        let has_set = among.iter().any(|x| matches!(x, Term::Set(..)));
        let mut shown = Vec::new();
        for x in among {
            shown.push(if is_float {
                self.set_or_float(x, "")?
            } else if let Term::Set(..) = x {
                self.range(x)?
            } else if has_set {
                self.term(x, Kind::Integer)?
            } else {
                format!("$({})", self.term(x, Kind::Integer)?)
            });
        }
        let several = if is_float || has_set { "*" } else { "" };
        let typ = format!("{}N({}){several}", if is_float { "f" } else { "i" }, self.width);
        Ok(format!("$relaxed{}($R_{choice}, {typ}, {})", among.len(), shown.join(", ")))
    }

    /// `\{ i ~|~ 0 \leq i < n \}`
    fn range(&mut self, t: &Term) -> Result<String> {
        if let Term::Set(xs, Some(c)) = t
            && let [x] = xs.as_slice()
            && let Some(i) = variable(x)
            && let Term::Bin(and, a, b) = c.as_ref()
            && and == "wedge"
            && **a == Term::Bin("leq".into(), Box::new(Term::Number("0".into())), Box::new(x.clone()))
            && let Term::Bin(less, y, n) = b.as_ref()
            && less == "<"
            && **y == *x
        {
            return Ok(format!("{i}^({i}<{})", self.term(n, Kind::Integer)?));
        }
        bail!("the set {t:?}")
    }

    /// A sequence of bits.
    fn bits(&mut self, t: &Term) -> Result<String> {
        Ok(match t {
            Term::Several(ts) => ts.iter().map(|t| self.bits(t)).collect::<Result<Vec<_>>>()?.join(" ++ "),
            Term::Sup(x, below) if matches!(below.as_ref(), Term::Bin(op, ..) if op == "<") => {
                let (Term::At(of, index), Term::Bin(_, i, n)) = (x.as_ref(), below.as_ref()) else {
                    bail!("the bits {t:?}")
                };
                let ([index], Some(i)) = (index.as_slice(), variable(i)) else { bail!("the bits {t:?}") };
                let index = self.term(index, Kind::Integer)?;
                format!("(({})[{index}])^({i}<{})", self.bits(of)?, self.term(n, Kind::Integer)?)
            }
            Term::Sup(x, n) => {
                let x = self.term(x, Kind::Bits)?;
                format!("{x}^({})", self.term(n, Kind::Integer)?)
            }
            Term::Bin(op, a, b) if ["wedge", "vee", "veebar"].contains(&op.as_str()) => {
                let mut names = Vec::new();
                for x in [a, b] {
                    self.bits += 1;
                    let name = format!("bit_{}", self.bits);
                    let value = self.bits(x)?;
                    self.premises.push(format!("if {name}* = {value}"));
                    names.push(name);
                }
                let f = match op.as_str() {
                    "wedge" => "bitand",
                    "vee" => "bitor",
                    _ => "bitxor",
                };
                format!("${f}({})*", names.join(", "))
            }
            Term::Call(f, args) => match f.as_ref() {
                Term::Sub(f, w) if **f == Term::Name("ibits".into()) => {
                    let [x] = args.as_slice() else { bail!("bits of {args:?}") };
                    format!("$ibits_({}, $({}))", self.width(&w[0])?, self.term(x, Kind::Integer)?)
                }
                _ => bail!("the bits {t:?}"),
            },
            _ => self.term(t, Kind::Bits)?,
        })
    }

    /// The integer that a condition says to round to: `q \leq i < q + 1`, `q - 1 < i \leq q`, `|i - q| < 0.5`, and
    /// `|i - q| = 0.5` for an even one. That no other integer satisfies the condition is proved in `Wasm.Numbers`.
    fn rounded(&mut self, t: &Term) -> Result<bool> {
        let i = Term::Name("i".into());
        let is = |x: &Term| *x == i;
        let one = |op: &str, a: &Term| {
            Term::Bin(op.into(), Box::new(a.clone()), Box::new(Term::Number("1".into())))
        };
        let near = |t: &Term, op: &str| match t {
            Term::Bin(o, a, b) if o == op && **b == Term::Number("0.5".into()) => match a.as_ref() {
                Term::Size(x) => match x.as_ref() {
                    Term::Bin(minus, a, q) if minus == "-" && is(a) => Some(q.as_ref().clone()),
                    _ => None,
                },
                _ => None,
            },
            _ => None,
        };
        let even = Term::Several(vec![i.clone(), Term::Name("even".into())]);
        let (f, q) = if let Some(q) = near(t, "<") {
            ("nearz", q)
        } else {
            let Term::Bin(and, a, b) = t else { return Ok(false) };
            if and != "wedge" {
                return Ok(false);
            }
            match (a.as_ref(), b.as_ref()) {
                (half, x) if *x == even => ("nearz", near(half, "=").context("an even integer")?),
                (Term::Bin(o1, q, i1), Term::Bin(o2, i2, end))
                    if o1 == "leq" && o2 == "<" && is(i1) && is(i2) && **end == one("+", q) =>
                {
                    ("ceilz", q.as_ref().clone())
                }
                (Term::Bin(o1, start, i1), Term::Bin(o2, i2, q))
                    if o1 == "<" && o2 == "leq" && is(i1) && is(i2) && **start == one("-", q) =>
                {
                    ("floorz", q.as_ref().clone())
                }
                _ => return Ok(false),
            }
        };
        let q = self.term(&q, Kind::Rational)?;
        self.premises.push(format!("if i = ${f}($({q}))"));
        Ok(true)
    }

    fn condition(&mut self, t: &Term) -> Result<()> {
        if self.rounded(t)? {
            return Ok(());
        }
        if variable(t).as_deref() == Some("C") {
            self.premises.push(format!("if {CONDITION}"));
            return Ok(());
        }
        match t {
            Term::Bin(op, a, b) if op == "wedge" => {
                self.condition(a)?;
                self.condition(b)
            }
            Term::Bin(op, a, b)
                if op == "=" && matches!(a.as_ref(), Term::Sup(d, _) if **d == Term::Name("d".into())) =>
            {
                let (a, b) = (self.bits(a)?, self.bits(b)?);
                self.premises.push(format!("if {b} = {a}"));
                Ok(())
            }
            Term::Bin(op, a, b)
                if op == "="
                    && matches!(a.as_ref(), Term::Call(f, _) if matches!(f.as_ref(), Term::Sub(f, _) if **f == Term::Name("ibits".into()))) =>
            {
                let (a, b) = (self.bits(a)?, self.bits(b)?);
                self.premises.push(format!("if {a} = {b}"));
                Ok(())
            }
            t => {
                let c = self.comparison(t)?;
                self.premises.push(format!("if $({c})"));
                Ok(())
            }
        }
    }

    fn comparison(&mut self, t: &Term) -> Result<String> {
        let Term::Bin(op, a, b) = t else { bail!("the condition {t:?}") };
        let op = match op.as_str() {
            "=" | "<" | ">" => op,
            "neq" => "=/=",
            "leq" => "<=",
            "geq" | "ge" => ">=",
            _ => bail!("the comparison {op}"),
        };
        if ["=", "=/="].contains(&op)
            && let (Some(x), Some(y)) = (variable(a), variable(b))
            && x.starts_with('z')
            && y.starts_with('z')
        {
            return Ok(format!("{} {op} {}", self.float(a)?, self.float(b)?));
        }
        Ok(format!("{} {op} {}", self.term(a, Kind::Rational)?, self.term(b, Kind::Rational)?))
    }
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::Path;

    use super::*;

    const SOURCE: &str = "def $fneg_(N, fN(N)) : fN(N)*
def $fneg_ hint(builtin)
def $fmin_(N, fN(N), fN(N)) : fN(N)*
def $fmin_ hint(builtin)
def $iadd_(N, iN(N), iN(N)) : iN(N)
def $iadd_(N, i_1, i_2) = $((i_1 + i_2) \\ 2^N)
def $shift_(N, sx, iN(N)) : iN(N)
def $shift_ hint(builtin)";

    /// The clauses for the rows of a formula.
    fn clauses(rows: &str) -> Result<Vec<String>> {
        let (all, _) = declared(SOURCE);
        let translator = Translator::new(all.into_values());
        let (mut out, mut before) = (Vec::new(), Vec::new());
        for block in
            formulas::blocks(&format!(".. math::\n   \\begin{{array}}{{ll}}\n   {rows}\n   \\end{{array}}\n"))
        {
            for equation in formulas::equations(&block).and_then(formulas::meanings)? {
                out.extend(translator.clauses(&equation, &mut before)?);
            }
        }
        Ok(out)
    }

    /// spec 060 FR12: an equation with `\pm` is two clauses, one for each sign, and `\mp` is the other sign.
    #[test]
    fn each_sign_has_its_clause() {
        let found = clauses(r"\fneg_N(\pm \infty) &=& \mp \infty \\ \fneg_N(\pm q) &=& \mp q \\").unwrap();
        // A `q` is a rational number, and no NaN: the source's type has both.
        assert_eq!(
            found,
            [
                "def $fneg_(N, (POS INF)) = (NEG INF)",
                "def $fneg_(N, (NEG INF)) = (POS INF)",
                "def $fneg_(N, POS p) = (NEG p)\n  -- if $rational(N, p)",
                "def $fneg_(N, NEG p) = (POS p)\n  -- if $rational(N, p)",
            ]
        );
    }

    /// spec 060 FR12: a condition is a premise, a comparison of numbers is about their values, and a sign above a function is its argument.
    #[test]
    fn conditions_are_premises() {
        assert_eq!(
            clauses(r"\fmin_N(z_1, z_2) &=& z_1 & (\iff z_1 \leq z_2) \\ \fmin_N(z_1, z_2) &=& z_2 & (\otherwise) \\").unwrap(),
            [
                "def $fmin_(N, f_1, f_2) = f_1\n  -- if $($fval_(N, f_1) <= $fval_(N, f_2))",
                "def $fmin_(N, f_1, f_2) = f_2\n  -- otherwise",
            ]
        );
        assert_eq!(
            clauses(r"\shift^{u}_N(i) &=& \iadd_N(i, 1) \\").unwrap(),
            ["def $shift_(N, U, i) = $iadd_(N, $(i), $(1))"]
        );
        assert_eq!(
            clauses(r"\EXPROFDET \fneg_N(z) &=& z \\").unwrap(),
            ["def $fneg_(N, f) = f\n  -- if $ND"]
        );
    }

    /// spec 060 FR12: what the source has no function or no type for stops the generator.
    #[test]
    fn what_is_not_understood_is_said() {
        let fails = |rows: &str| format!("{:#}", clauses(rows).unwrap_err());
        assert_eq!(fails(r"\fneg_N(z) &=& \fcube_N(z) \\"), "the function fcube");
        assert_eq!(fails(r"\fneg_N(z) &=& y \\"), "the floating-point number y");
        assert_eq!(fails(r"\fneg_{M,N}(z) &=& z \\"), "fneg has 2 widths, and not 1");
        assert_eq!(fails(r"\fneg_N(z, z) &=& z \\"), "fneg has more arguments than the source gives it");
    }

    fn read(path: &str) -> String {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../..");
        fs::read_to_string(root.join(path)).unwrap_or_else(|e| panic!("{path}: {e}"))
    }

    /// One space between words, wherever a line ends.
    fn words(text: &str) -> String {
        text.split_whitespace().collect::<Vec<_>>().join(" ")
    }

    /// The page with the corrections, and what is quoted of it: `;;| …` in the two files for the source, and `    | …` in the comments
    /// of the two modules of Lean.
    fn page_and_quotes() -> (String, Vec<String>) {
        let mut corrections =
            crate::corrections::parse(&read("subprojects/wasm/spec-data/wasm/20261211/corrections.txt"))
                .unwrap();
        corrections.iter_mut().for_each(|c| c.places.retain(|place| PAGE.ends_with(&place.file)));
        let mut texts = vec![(PAGE.to_string(), read(&format!("external/wasm/20261211/{PAGE}")))];
        crate::corrections::apply(&mut texts, &corrections).unwrap();
        let lean =
            ["Document", "Numbers"].map(|module| read(&format!("subprojects/wasm/lean/Wasm/{module}.lean")));
        let of_lean =
            lean.iter().flat_map(|text| text.lines()).filter_map(|line| line.strip_prefix("    | "));
        // A line of Lean can start so, too.
        let of_lean = of_lean.filter(|line| line.contains('\\') && !line.contains("=>"));
        let of_source = HELPERS.lines().chain(VECTORS.lines()).filter_map(|line| line.strip_prefix(";;| "));
        let quotes = of_source.chain(of_lean).map(words).collect();
        (texts.remove(0).1, quotes)
    }

    /// spec 016 FR1, spec 060 FR12: what is quoted is what the document says, with the corrections. A formula's quote is a line of it.
    #[test]
    fn quotes_are_in_the_document() {
        let (page, quotes) = page_and_quotes();
        let page = words(&page);
        assert!(quotes.len() > 80, "{} quotes", quotes.len());
        let missing: Vec<&String> = quotes.iter().filter(|quote| !page.contains(quote.as_str())).collect();
        assert_eq!(missing, Vec::<&String>::new());
    }

    /// spec 016 FR1, spec 060 FR12: no formula of the chapter is passed over: each of its rows is made into a clause, for the function that the source leaves
    /// to the document or beside the one that it has, or the whole of it is quoted, with its rows in their order.
    #[test]
    fn every_formula_is_there() {
        let (page, quotes) = page_and_quotes();
        let mut all = BTreeMap::new();
        let (mut open, mut defined) = (BTreeSet::new(), BTreeSet::new());
        let folder = format!("external/wasm/20261211/{}", crate::source::FILES);
        for file in ["3.0-numerics.relaxed", "3.1-numerics.scalar", "3.2-numerics.vector", "6.1-text.values"]
        {
            let text = read(&format!("{folder}/{file}.spectec"));
            let (more, builtin) = declared(&text);
            all.extend(more);
            open.extend(builtin);
            defined
                .extend(text.lines().filter(|l| l.contains(" = ")).filter_map(head_of).map(str::to_string));
        }
        let by_hand: BTreeSet<&str> =
            HELPERS.lines().filter(|l| l.contains(" = ")).filter_map(head_of).collect();
        // `$fma_` is declared there, and has its clauses from the page.
        for part in HELPERS.split("\n;;; in ").skip(1) {
            let more = declared(part).0;
            open.extend(more.keys().filter(|x| !by_hand.contains(x.as_str())).cloned());
            all.extend(more);
        }
        let translator = Translator::new(all.values().cloned());
        // What becomes a clause: see `complete` and `beside`.
        let is_made = |equation: &Equation| {
            let found = head(&equation.left).and_then(|(name, ..)| translator.find(&name));
            found.is_some_and(|(d, _)| {
                let is_scalar = d.params.iter().all(|p| !p.contains(['*', 'X', '$', '_']));
                (open.contains(&d.name) || defined.contains(&d.name) && is_scalar)
                    && !by_hand.contains(d.name.as_str())
            })
        };
        let mut left = Vec::new();
        for block in formulas::blocks(&page) {
            if formulas::equations(&block).and_then(formulas::meanings).unwrap().iter().all(is_made) {
                continue;
            }
            // The rows of each function in their order, which says which clause comes first.
            let mut rows: BTreeMap<String, Vec<String>> = BTreeMap::new();
            let mut name = String::new();
            for line in block.text.lines().map(words) {
                if line.contains("\\begin{") || line.contains("\\end{") || line.len() < 10 {
                    continue;
                }
                if let Some((left, _)) = line.split_once("&=&") {
                    let left = left.rsplit('&').next().unwrap_or_default();
                    name = left.trim().split(['_', '(']).next().unwrap_or_default().to_string();
                }
                rows.entry(name.clone()).or_default().push(line);
            }
            for rows in rows.into_values() {
                let mut quoted = quotes.iter();
                let is_there = |row: &String| quoted.any(|quote| quote == row);
                left.extend(
                    rows.into_iter().skip_while(is_there).map(|row| format!("{}: {row}", block.line)),
                );
            }
        }
        assert_eq!(left, Vec::<String>::new());
    }
}
