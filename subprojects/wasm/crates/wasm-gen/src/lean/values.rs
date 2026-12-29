//! Arguments for examples: values of the source's types. At each place of an argument its type says what there is to choose from:
//! the cases, and the edges of numbers and sequences. A place offers first what no example has yet, and at the end it is known
//! what no example has.

use std::cell::RefCell;
use std::collections::BTreeMap;

use spectec::env::Env;
use spectec::il::*;
use spectec::int::Z;
use spectec::subst::Subst;

use super::types::{Types, walk};

/// How many cases deep values are.
const DEEPEST: u32 = 10;
/// How often a choice is tried that never gives an example.
const TRIES: u32 = 12;
/// The parts of a value are places of their own under a type with at most so many cases.
const FEW: usize = 4;
/// The widths of the language's numbers, and the two below them.
const WIDTHS: [i64; 7] = [0, 1, 8, 16, 32, 64, 128];
/// How many elements a sequence has: of records, of other things, and of numbers, since a vector has up to 16 lanes.
const LENGTHS: [&[usize]; 3] = [&[0, 1, 2], &[0, 1, 2, 3], &[0, 1, 2, 3, 16]];

/// The generator `xorshift64*` (Vigna 2016): the same values every time.
struct Random(u64);

impl Random {
    fn new(seed: &str) -> Random {
        let hash = seed
            .bytes()
            .fold(0xcbf2_9ce4_8422_2325u64, |h, b| (h ^ u64::from(b)).wrapping_mul(0x100_0000_01b3));
        Random(hash | 1)
    }

    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        let x = self.0.wrapping_mul(0x2545_F491_4F6C_DD1D) >> 16;
        usize::try_from(x % n as u64).unwrap_or(0)
    }

    /// Any number below 2^bits.
    fn bits(&mut self, bits: u32) -> Z {
        let digits: String =
            (0..bits.div_ceil(4)).map(|_| char::from(b"0123456789abcdef"[self.below(16)])).collect();
        Z::parse(if digits.is_empty() { "0" } else { &digits }, 16).div_rem(&power(bits)).1
    }
}

fn power(bits: u32) -> Z {
    Z::from(2).pow(bits)
}

/// Something that a place can have.
struct Choice {
    name: String,
    /// How often it was tried, and how often a side condition of its type was against it.
    tried: u32,
    refused: u32,
    /// Whether an example has it.
    used: bool,
}

impl Choice {
    /// Whether it is worth another try.
    fn is_open(&self) -> bool {
        !self.used && self.tried < TRIES && self.refused < 20 * TRIES
    }
}

pub struct Values<'a> {
    env: &'a Env,
    types: &'a Types,
    random: Random,
    /// What there is to choose from at each place that was come to.
    places: BTreeMap<String, Vec<Choice>>,
    /// The choices that the values since `clear` were made with, and whether each was taken because no example has it.
    made: Vec<(String, usize, bool)>,
    /// How many choices the argument may still get because no example has them.
    news: u32,
    /// Whether the arguments since `clear` are plain ones: small, and with nothing that is only there because no example has it. Some
    /// functions only have a result where all their arguments fit together.
    plain: bool,
    /// How many parts the value here may get: where there are none left, sequences are empty.
    left: u32,
    /// The widths among the arguments so far.
    widths: Vec<u32>,
    /// The numbers in the side condition of the case whose content is made.
    named: Vec<Z>,
    known: &'a Known,
}

/// What types without variables are, by how they are written: values are made of the same few again and again.
#[derive(Default)]
pub struct Known(RefCell<BTreeMap<String, (Typ, DefTyp)>>);

/// Where a value is, if what it can be is counted there.
type Place = Option<String>;

fn part(place: &Place, name: &str) -> Place {
    place.as_ref().map(|p| format!("{p}.{name}"))
}

fn nat(z: Z, t: &Typ) -> Exp {
    exp(NumE(Num::Nat(z)), NO_REGION, t.clone())
}

fn int(z: Z, t: &Typ) -> Exp {
    exp(NumE(Num::Int(z)), NO_REGION, t.clone())
}

fn ratio(a: i64, b: i64, t: &Typ) -> Exp {
    let whole = |z: i64| int(Z::from(z), &ph(NumT(NumTyp::Int), NO_REGION));
    let rat = |z: i64| exp(CvtE(whole(z), NumTyp::Int, NumTyp::Rat), NO_REGION, t.clone());
    exp(BinE(BinOp::Div, OpTyp::Num(NumTyp::Rat), rat(a), rat(b)), NO_REGION, t.clone())
}

impl<'a> Values<'a> {
    /// Arguments for the function `x`. The numbers that its clauses name are edges too.
    pub fn new(env: &'a Env, types: &'a Types, known: &'a Known, x: &str) -> Values<'a> {
        let random = Random::new(x);
        let mut named = Vec::new();
        for c in env.defs.get(x).iter().flat_map(|d| &d.clauses) {
            named.extend(numbers(&c.prems));
            for a in &c.args {
                if let ExpA(e) = &a.it {
                    numbers_of(e, &mut named);
                }
            }
        }
        Values {
            env,
            types,
            random,
            places: BTreeMap::new(),
            made: vec![],
            news: 0,
            plain: false,
            left: 0,
            widths: vec![],
            named,
            known,
        }
    }

    /// The type as far as it can be computed, and how it is defined.
    fn typ(&self, t: &Typ) -> Option<(Typ, DefTyp)> {
        let name = print(t);
        if let Some(known) = self.known.0.borrow().get(&name) {
            return Some(known.clone());
        }
        let r = self.types.reduce(t).ok()?;
        let dt = self.env.reduce_typdef(&r).ok()?.0;
        let free = free_typ(t);
        if free.var.is_empty() && free.typ.iter().all(|x| self.env.typs.contains_key(x)) {
            self.known.0.borrow_mut().insert(name, (r.clone(), dt.clone()));
        }
        Some((r, dt))
    }

    /// Forgets the arguments that were made.
    pub fn clear(&mut self) {
        self.made.clear();
        self.widths.clear();
        self.plain = self.random.below(4) == 0;
    }

    /// A value for the argument `i`, unless none was found.
    pub fn argument(&mut self, i: usize, t: &Typ) -> Option<Exp> {
        (self.left, self.news) = if self.plain {
            ([2, 5, 10][self.random.below(3)], 0)
        } else {
            ([0, 2, 5, 10, 30][self.random.below(5)], [1, 2, 3, 100][self.random.below(4)])
        };
        let e = self.value(t, DEEPEST, &Some(format!("argument {}", i + 1)))?;
        if is_width(t)
            && let Some(n) = self.number(&e)
        {
            self.widths.push(n);
        }
        Some(e)
    }

    /// Whether these arguments have something that no example has.
    pub fn is_new(&self) -> bool {
        self.made.iter().any(|(place, i, _)| !self.places[place][*i].used)
    }

    /// Notes that an example has these arguments.
    pub fn use_them(&mut self) {
        for (place, i, _) in &self.made {
            if let Some(choices) = self.places.get_mut(place) {
                choices[*i].used = true;
            }
        }
    }

    /// Whether something is left to try.
    pub fn has_more(&self) -> bool {
        self.places.values().flatten().any(Choice::is_open)
    }

    /// How many choices there are, and those that no example has. What the types' side conditions always refused is none.
    pub fn choices(self) -> (usize, Vec<String>) {
        let all = self.places.into_iter().flat_map(|(place, choices)| {
            let allowed = choices.into_iter().filter(|c| c.used || c.tried > 0 || c.refused == 0);
            allowed.map(move |c| (c.used, format!("{place}: {}", c.name)))
        });
        let all: Vec<(bool, String)> = all.collect();
        (all.len(), all.into_iter().filter(|(used, _)| !used).map(|(_, c)| c).collect())
    }

    /// One of the choices, and whether it is one that no example has. An argument gets only a few of those, so that the rest
    /// of it can stay small. What there is to choose from can depend on the arguments before.
    fn choose(&mut self, place: &Place, names: impl IntoIterator<Item = String>) -> (usize, bool) {
        let names: Vec<String> = names.into_iter().collect();
        let any = self.random.below(names.len());
        let Some(place) = place else { return (any, false) };
        let choices = self.places.entry(place.clone()).or_default();
        let mut mine = Vec::new();
        for name in names {
            let known = choices.iter().position(|c| c.name == name);
            mine.push(known.unwrap_or(choices.len()));
            if known.is_none() {
                choices.push(Choice { name, tried: 0, refused: 0, used: false });
            }
        }
        let next: Vec<usize> = (0..mine.len()).filter(|i| choices[mine[*i]].is_open()).collect();
        let is_new = self.news > 0 && !next.is_empty() && self.random.below(3) > 0;
        let i = if is_new { next[self.random.below(next.len())] } else { any };
        if is_new {
            self.news -= 1;
            choices[mine[i]].tried += 1;
        }
        self.made.push((place.clone(), mine[i], is_new));
        (i, is_new)
    }

    /// One of the numbers, or one that `other` gives.
    fn edge(&mut self, place: &Place, edges: Vec<(String, Z)>, other: impl FnOnce(&mut Random) -> Z) -> Z {
        self.edge_of(place, edges, Some(other))
    }

    /// One of the numbers, or one that `other` gives, if there are others.
    fn edge_of(
        &mut self,
        place: &Place,
        edges: Vec<(String, Z)>,
        other: Option<impl FnOnce(&mut Random) -> Z>,
    ) -> Z {
        let mut all: Vec<(String, Z)> = Vec::new();
        for (name, z) in edges {
            if !all.iter().any(|(_, y)| *y == z) {
                all.push((name, z));
            }
        }
        let more = other.is_some().then(|| "another".to_string());
        let (i, _) = self.choose(place, all.iter().map(|(name, _)| name.clone()).chain(more));
        match other {
            Some(other) if i == all.len() => other(&mut self.random),
            _ => all.swap_remove(i).1,
        }
    }

    fn number(&self, e: &Exp) -> Option<u32> {
        match &self.env.reduce_exp(false, e).ok()?.0.it {
            NumE(Num::Nat(n)) => n.to_u32(),
            _ => None,
        }
    }

    /// A natural number: a width, a count, or one around the powers of two that belong to the widths before it.
    fn natural(&mut self, t: &Typ, place: &Place) -> Z {
        let one = Z::from(1);
        let whole = |ns: &[i64]| ns.iter().map(|n| (n.to_string(), Z::from(*n))).collect::<Vec<_>>();
        match &t.it {
            _ if is_width(t) => self.edge(place, whole(&WIDTHS), |r| Z::from([2, 7, 33][r.below(3)])),
            VarT(x, _) if matches!(&*x.it, "M" | "n" | "m") => {
                self.edge(place, whole(&[0, 1, 2, 3, 4, 16]), |r| Z::from([5, 6, 7, 8][r.below(4)]))
            }
            _ => {
                let mut edges = whole(&[0, 1, 2]);
                edges.extend(self.named.iter().map(|n| (n.to_string(), n.clone())));
                for n in self.widths.clone() {
                    let mut around = vec![(n, "N")];
                    around.extend(n.checked_sub(1).map(|n| (n, "(N-1)")));
                    for (bits, name) in around {
                        edges.push((format!("2^{name}-1"), power(bits).sub(&one)));
                        edges.push((format!("2^{name}"), power(bits)));
                    }
                }
                self.edge(place, edges, |r| Z::from([3, 7, 8, 31, 33, 100, 255][r.below(7)]))
            }
        }
    }

    fn integer(&mut self, place: &Place) -> Z {
        let one = Z::from(1);
        let mut edges: Vec<(String, Z)> = [0, 1, -1].map(|n| (n.to_string(), Z::from(n))).into();
        for n in self.widths.clone() {
            for (bits, name) in [(n.saturating_sub(1), "(N-1)"), (n, "N")] {
                edges.push((format!("2^{name}-1"), power(bits).sub(&one)));
                edges.push((format!("2^{name}"), power(bits)));
                edges.push((format!("-2^{name}"), power(bits).neg()));
                edges.push((format!("-2^{name}-1"), power(bits).neg().sub(&one)));
            }
        }
        self.edge(place, edges, |r| Z::from([2, -2, 7, -8, 100, -126, 127, -1022, 1023][r.below(9)]))
    }

    /// A part of a value, which may get `left` parts itself.
    fn part(&mut self, left: u32, t: &Typ, depth: u32, place: &Place) -> Option<Exp> {
        let before = std::mem::replace(&mut self.left, left);
        let e = self.value(t, depth, place);
        self.left = before;
        e
    }

    /// A value of the type, at most `depth` cases deep.
    fn value(&mut self, t: &Typ, depth: u32, place: &Place) -> Option<Exp> {
        // An index is mostly one of what is there.
        let is_index = matches!(&t.it, VarT(x, _) if x.it.ends_with("idx"));
        let shown = t.clone();
        let (t, dt) = self.typ(t)?;
        // What an argument can be depends on its type, which depends on the arguments before.
        let place =
            &place.as_ref().map(|p| if p.contains(':') { p.clone() } else { format!("{p}: {}", print(&t)) });
        let made = |it: ExpK| Some(exp(it, NO_REGION, t.clone()));
        match &t.it {
            BoolT => {
                let (i, _) = self.choose(place, ["false".into(), "true".into()]);
                made(BoolE(i == 1))
            }
            NumT(NumTyp::Nat) => {
                let z = self.natural(&shown, place);
                Some(nat(z, &t))
            }
            NumT(NumTyp::Int) => {
                let z = self.integer(place);
                Some(int(z, &t))
            }
            NumT(_) => {
                let all = [(0, 1), (1, 1), (-1, 1), (1, 2), (-1, 2), (22, 7), (-22, 7), (100, 1)];
                let (i, _) = self.choose(place, all.iter().map(|(a, b)| format!("{a}/{b}")));
                Some(ratio(all[i].0, all[i].1, &t))
            }
            TextT => made(TextE(b"a".as_slice().into())),
            TupT(xts) => {
                let mut s = Subst::default();
                let mut es = Vec::new();
                for (i, (x, t)) in xts.iter().enumerate() {
                    let place = if xts.len() == 1 { place.clone() } else { part(place, &i.to_string()) };
                    let e = self.value(&s.typ(t), depth, &place)?;
                    s.add_var(x, e.clone());
                    es.push(e);
                }
                made(TupE(es))
            }
            IterT(t1, Iter::Opt) => {
                let (some, is_new) = self.choose(place, ["nothing".into(), "something".into()]);
                let some = some == 1 && (is_new || self.left > 0);
                made(OptE(if some { Some(self.value(t1, depth, &None)?) } else { None }))
            }
            IterT(t1, _) => {
                let lengths = LENGTHS[self.size(t1)];
                let (i, is_new) = self.choose(place, lengths.iter().map(|n| format!("{n} elements")));
                let n = if is_new { lengths[i] } else { lengths[i].min(self.left as usize) };
                let left = self.left.saturating_sub(n as u32) / n.max(1) as u32;
                let mut es = Vec::new();
                for _ in 0..n {
                    es.push(self.part(left, t1, depth, &None)?);
                }
                made(ListE(es))
            }
            VarT(x, args) => {
                if let Some(content) = self.own(&x.it, args, &t, depth, is_index, place) {
                    let typ = ph(TupT(vec![(id("_", NO_REGION), content.note.clone())]), NO_REGION);
                    let VariantT(tcs) = &dt.it else { return None };
                    return made(CaseE(tcs[0].op.clone(), exp(TupE(vec![content]), NO_REGION, typ), true));
                }
                match &dt.it {
                    StructT(tfs) => {
                        let depth = depth.checked_sub(1)?;
                        let mut out = Vec::new();
                        for tf in tfs {
                            let place = part(place, tf.atom.it.text());
                            // Some fields get much, so that none is always empty.
                            let left = if self.random.below(3) == 0 { self.left * 2 / 3 } else { 0 };
                            out.push((tf.atom.clone(), self.part(left, &tf.con.typ, depth, &place)?));
                        }
                        made(StrE(out, true))
                    }
                    VariantT(tcs) => {
                        let depth = depth.checked_sub(1)?;
                        let place_of_case = place.is_some();
                        let (i, _) = self.choose(place, tcs.iter().map(|tc| tc.op.text()));
                        let tc = &tcs[i];
                        let place = match tcs.len() {
                            1 => place.clone(),
                            n if n <= FEW => part(place, &tc.op.text()),
                            _ => None,
                        };
                        let case = self.made.len().checked_sub(1).filter(|_| place_of_case);
                        let mark = self.made.len();
                        let named = numbers(&tc.con.prems);
                        for _ in 0..40 {
                            let before = std::mem::replace(&mut self.named, named.clone());
                            let e = self.value(&tc.con.typ, depth, &place);
                            self.named = before;
                            if let Some(e) = e
                                && self.is_allowed(&tc.con, &e)
                            {
                                return made(CaseE(tc.op.clone(), e, true));
                            }
                            self.refuse(mark);
                        }
                        // The case has no value of this type at all, as far as was tried.
                        self.refuse(case.unwrap_or(mark));
                        None
                    }
                    // An instance of a family that is not defined has no values.
                    AliasT(t1) if eq_typ(t1, &t) => None,
                    AliasT(t1) => self.value(t1, depth, place),
                }
            }
        }
    }

    /// Which `LENGTHS` a sequence of these has.
    fn size(&self, t: &Typ) -> usize {
        let Some((t, dt)) = self.typ(t) else { return 0 };
        match &t.it {
            NumT(_) => 2,
            VarT(x, _) if matches!(&*x.it, "uN" | "sN" | "fN" | "byte" | "bit") => 2,
            VarT(..) if matches!(dt.it, StructT(_)) => 0,
            _ => 1,
        }
    }

    /// Takes back the choices from `mark` on: a side condition is against them.
    fn refuse(&mut self, mark: usize) {
        for (place, i, is_new) in self.made.drain(mark..) {
            if let Some(choices) = self.places.get_mut(&place) {
                choices[i].refused += 1;
                if is_new {
                    choices[i].tried -= 1;
                    self.news += 1;
                }
            }
        }
    }

    /// Whether the side conditions of a case hold of its content.
    fn is_allowed(&self, con: &Content, e: &Exp) -> bool {
        let mut s = Subst::default();
        // Only the parts of a tuple have names.
        if let (TupT(xts), TupE(es)) = (&con.typ.it, &e.it) {
            xts.iter().zip(es).for_each(|((x, _), e)| s.add_var(x, e.clone()));
        }
        matches!(self.env.reduce_prems(&s, &con.prems), Ok((Some(_), true)))
    }

    /// The content of a value of one of Lean's own types.
    fn own(
        &mut self,
        x: &str,
        args: &[Arg],
        t: &Typ,
        depth: u32,
        is_index: bool,
        place: &Place,
    ) -> Option<Exp> {
        let width = match args.first().map(|a| &a.it) {
            Some(ExpA(e)) => self.number(e)?,
            _ => 0,
        };
        let (n, z) = (ph(NumT(NumTyp::Nat), NO_REGION), ph(NumT(NumTyp::Int), NO_REGION));
        let whole = |ns: &[i64]| ns.iter().map(|n| (n.to_string(), Z::from(*n))).collect::<Vec<_>>();
        let one = Z::from(1);
        let half = width.checked_sub(1).map(power);
        Some(match x {
            "bit" => nat(self.edge_of(place, whole(&[0, 1]), None::<fn(&mut Random) -> Z>), &n),
            "byte" => {
                let mut edges = whole(&[0, 1, 0x7F, 0x80, 0xFF]);
                // Around the numbers that the clauses name.
                let bytes = self.named.iter().filter(|z| !z.is_zero() && **z < Z::from(0x100));
                edges.extend(bytes.flat_map(|z| [z.sub(&one), z.clone()]).map(|z| (z.to_string(), z)));
                nat(self.edge(place, edges, |r| r.bits(8)), &n)
            }
            "uN" if is_index => {
                let mut edges = whole(&[0, 1, 2]);
                edges.push(("2^N-1".into(), power(width).sub(&one)));
                nat(self.edge(place, edges, |r| r.bits(width)), &n)
            }
            "uN" => {
                let mut edges = whole(&[0]);
                if let Some(half) = &half {
                    edges.push(("1".into(), one.clone()));
                    edges.push(("2^(N-1)-1".into(), half.sub(&one)));
                    edges.push(("2^(N-1)".into(), half.clone()));
                    edges.push(("2^N-1".into(), power(width).sub(&one)));
                }
                // Below three bits these are all.
                nat(self.edge_of(place, edges, (width > 2).then_some(|r: &mut Random| r.bits(width))), &n)
            }
            "sN" => {
                let half = half?;
                let mut edges = vec![("-2^(N-1)".into(), half.neg())];
                edges.extend(whole(&[-1, 0]));
                edges.push(("2^(N-1)-1".into(), half.sub(&one)));
                let other = (width > 2).then_some(|r: &mut Random| r.bits(width).sub(&half));
                int(self.edge_of(place, edges, other), &z)
            }
            "char" => {
                let ends = [0, 0x7F, 0x80, 0x7FF, 0x800, 0xD7FF, 0xE000, 0xFFFF, 0x1_0000, 0x10_FFFF];
                let edges = ends.iter().map(|c| (format!("U+{c:04X}"), Z::from(*c))).collect();
                nat(self.edge(place, edges, |r| r.bits(15)), &n)
            }
            "list" | "name" => self.value(&self.types.own_content(t).ok()?, depth, place)?,
            _ => return None,
        })
    }
}

/// The numbers that premises name, and the ones before them.
fn numbers(prems: &[Prem]) -> Vec<Z> {
    let mut out = Vec::new();
    for p in prems {
        if let IfPr(e) | LetPr(_, _, e) = &p.it {
            numbers_of(e, &mut out);
        }
    }
    out
}

fn numbers_of(e: &Exp, out: &mut Vec<Z>) {
    walk(e, &mut |e| {
        if let NumE(Num::Nat(n)) = &e.it {
            let before = n.sub(&Z::from(1));
            out.extend([n.clone(), before].into_iter().filter(|n| !n.is_neg()));
        }
    });
}

/// Whether the type is a letter for the width of numbers.
fn is_width(t: &Typ) -> bool {
    matches!(&t.it, VarT(x, _) if matches!(&*x.it, "N" | "K"))
}

fn print(t: &Typ) -> String {
    spectec::print::typ(t)
}
