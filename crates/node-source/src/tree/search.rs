//! Makes up calls of a library that reach every line of it, by trying them on the compiled one; and compares the Lean with that, every byte after each call.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::io::{BufRead, BufReader, Write};
use std::path::Path;
use std::process::{Command, Stdio};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use anyhow::{Context, Result};

use super::runtime::{Answer, Done, Kind, Most, Op, Place, REGION, Runtime, Script, Table, Value, Written};

struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
    fn below(&mut self, n: usize) -> usize {
        if n == 0 { 0 } else { ((self.next() >> 16) % n as u64) as usize }
    }
    fn often(&mut self, percent: usize) -> bool {
        self.below(100) < percent
    }
    fn one<'a, T>(&mut self, of: &'a [T]) -> Option<&'a T> {
        of.get(self.below(of.len()))
    }
}

/// What a counted step of a script has: the type of its elements, how many, and whether it is what a call gave.
type Known = (Option<(Kind, usize)>, bool);

fn known_of(t: &Table, script: &[Op]) -> Vec<Known> {
    let mut out: Vec<Known> = Vec::new();
    for op in script {
        match op {
            Op::Bytes(b) => out.push((Some((Kind::Whole(1, false), b.len())), false)),
            Op::Array(size, n) => out.push((Some((Kind::Whole(*size, false), *n)), false)),
            Op::Structure(k, n) => out.push((Some((Kind::Structure(*k), *n)), false)),
            Op::Pointers(n) => out.push((Some((Kind::Pointer(Box::new(Kind::Void)), *n)), false)),
            Op::Set(..) => {}
            Op::Call(f, args, _) => {
                let Some((gives, params)) = &t.functions[*f].types else {
                    out.push((None, true));
                    continue;
                };
                let first = usize::from(matches!(gives, Kind::Structure(_)));
                // What a list of pointers leads to is said by the first function that gets it.
                for (a, p) in args.iter().skip(first).zip(params) {
                    if let (Value::At(at), Kind::Pointer(of)) = (a, p)
                        && !at.is_given
                        && at.steps.len() == 1
                        && let Some((Some((Kind::Pointer(old), _)), _)) = out.get_mut(at.of)
                        && **old == Kind::Void
                        && let Kind::Pointer(inner) = &**of
                    {
                        *old = inner.clone();
                    }
                }
                out.push((
                    if let Kind::Pointer(of) = gives { Some(((**of).clone(), 1)) } else { None },
                    true,
                ));
            }
        }
    }
    out
}

struct Maker<'t> {
    t: &'t Table,
    r: Random,
    script: Script,
    known: Vec<Known>,
    /// What the last run compared.
    numbers: Vec<(u64, u64, u32)>,
    texts: Vec<(Vec<u8>, Vec<u8>)>,
}

impl Maker<'_> {
    fn load(&mut self, script: Script) {
        self.known = known_of(self.t, &script);
        self.script = script;
    }

    fn push(&mut self, op: Op, known: Option<(Kind, usize)>) -> usize {
        let is_given = matches!(op, Op::Call(..));
        self.script.push(op);
        self.known.push((known, is_given));
        self.known.len() - 1
    }

    fn at(&self, of: usize, k: usize, size: usize) -> Place {
        Place { of, is_given: self.known[of].1, steps: vec![k as u32], is_loaded: false, size }
    }

    /// A place where something of a type is, in what the script has.
    fn there(&mut self, want: &Kind) -> Option<Place> {
        for _ in 0..24 {
            let n = self.known.len();
            let i =
                if self.r.often(50) { n.checked_sub(1 + self.r.below(n.min(6)))? } else { self.r.below(n) };
            let (Some((mut kind, n)), is_given) = self.known.get(i)?.clone() else { continue };
            let mut steps = vec![(self.r.below(n) * self.t.size(&kind)) as u32];
            for _ in 0..5 {
                if kind == *want || *want == Kind::Void {
                    return Some(Place {
                        of: i,
                        is_given,
                        steps,
                        is_loaded: false,
                        size: if *want == Kind::Void { 0 } else { self.t.size(want) },
                    });
                }
                kind = match kind {
                    Kind::Structure(k) => {
                        let Some((at, f)) = self.r.one(&self.t.structures[k].fields).cloned() else { break };
                        *steps.last_mut()? += at as u32;
                        f
                    }
                    Kind::Array(n, of) => {
                        *steps.last_mut()? += (self.r.below(n) * self.t.size(&of)) as u32;
                        *of
                    }
                    Kind::Pointer(of) if *of != Kind::Void => {
                        steps.push(0);
                        *of
                    }
                    _ => break,
                };
            }
        }
        None
    }

    fn number(&mut self) -> i128 {
        match self.r.below(20) {
            0..=6 => self.r.below(6) as i128,
            7..=12 => self.r.one(&self.t.numbers).copied().unwrap_or(0),
            13..=14 => self.r.one(&self.numbers).map_or(1, |n| i128::from(n.0)),
            15..=16 => (1i128 << self.r.below(64)) + self.r.below(3) as i128 - 1,
            17 => -(self.r.below(40) as i128),
            _ => {
                let bits = self.r.below(64);
                i128::from(self.r.next() >> bits)
            }
        }
    }

    fn text(&mut self) -> Vec<u8> {
        let mut out = match self.r.below(10) {
            0..=4 => self.r.one(&self.t.texts).cloned().unwrap_or_default(),
            5 => {
                let mut a = self.r.one(&self.t.texts).cloned().unwrap_or_default();
                a.extend(self.r.one(&self.t.texts).cloned().unwrap_or_default());
                a
            }
            6 => {
                let n = self.r.below(24);
                {
                    let of = b"0123456789abcdefghijklmnopqrstuvwxyzABCDEF-:/;=,. \"?";
                    (0..n).map(|_| of[self.r.below(of.len())]).collect()
                }
            }
            7 => {
                let n = self.r.below(40);
                (0..n).map(|_| self.r.next() as u8).collect()
            }
            8 => vec![0; self.r.below(64)],
            _ => {
                let mut out = vec![];
                for _ in 0..self.r.below(6) {
                    let (n, size) = (self.number() as u64, 1 << self.r.below(3));
                    out.extend(&n.to_be_bytes()[8 - size..]);
                }
                out
            }
        };
        if self.r.often(8) {
            let n = self.r.below(400);
            out.extend(std::iter::repeat_n(b'a', n));
        }
        out
    }

    fn structure(&mut self, k: usize, n: usize, depth: usize) -> usize {
        let o = self.push(Op::Structure(k, n), Some((Kind::Structure(k), n)));
        let much = [0, 30, 60, 90][self.r.below(4)];
        for i in 0..n.min(4) {
            self.fill(o, i * self.t.structures[k].size, k, much, depth);
        }
        o
    }

    fn fill(&mut self, o: usize, base: usize, k: usize, much: usize, depth: usize) {
        for (at, kind) in self.t.structures[k].fields.clone() {
            if !self.r.often(much) {
                continue;
            }
            match kind {
                Kind::Structure(i) => self.fill(o, base + at, i, much, depth + 1),
                Kind::Array(..) | Kind::Void => {}
                kind => {
                    let v = self.value(&kind, depth + 1);
                    let p = self.at(o, base + at, self.t.size(&kind));
                    self.script.push(Op::Set(p, v));
                }
            }
        }
    }

    /// Some elements one behind the other, and how many.
    fn run_of(&mut self, of: &Kind, depth: usize) -> (usize, usize) {
        match of {
            Kind::Structure(k) => {
                let n = 1 + self.r.below(4);
                (self.structure(*k, n, depth + 1), n)
            }
            Kind::Whole(size, _) if *size > 1 => {
                let n = 1 + self.r.below(8);
                (self.push(Op::Array(*size, n), Some((of.clone(), n))), n)
            }
            Kind::Whole(_, signed) => {
                let mut b = self.text();
                let n = b.len();
                if *signed || self.r.often(30) {
                    b.push(0);
                }
                let len = b.len();
                (self.push(Op::Bytes(b), Some((of.clone(), len))), n)
            }
            _ => {
                let n = 1 + self.r.below(3);
                (self.push(Op::Pointers(n), Some((of.clone(), n))), n)
            }
        }
    }

    fn pointer(&mut self, of: &Kind, depth: usize) -> Value {
        let old = match of {
            Kind::Void => 60,
            Kind::Structure(_) => 75,
            _ => 30,
        };
        if self.r.often(old)
            && let Some(p) = self.there(of)
        {
            return Value::At(p);
        }
        let of = match of {
            Kind::Void => Kind::Whole(1, false),
            Kind::Array(_, inner) => (**inner).clone(),
            k => k.clone(),
        };
        let (o, _) = match of {
            Kind::Structure(k) => (self.structure(k, 1, depth), 1),
            _ => self.run_of(&of, depth),
        };
        let size = self.t.size(&of);
        if let Kind::Pointer(_) = of
            && self.r.often(40)
        {
            let v = self.value(&of, depth + 1);
            let p = self.at(o, 0, 8);
            self.script.push(Op::Set(p, v));
        }
        Value::At(self.at(o, 0, size))
    }

    fn value(&mut self, kind: &Kind, depth: usize) -> Value {
        match kind {
            Kind::Void | Kind::Array(..) => Value::Null,
            Kind::Whole(..) => Value::Number(self.number()),
            Kind::Double => Value::Bits(
                [
                    0u64,
                    0x3FF0_0000_0000_0000,
                    0x3FE0_0000_0000_0000,
                    0xBFF0_0000_0000_0000,
                    0x4059_0000_0000_0000,
                ][self.r.below(5)],
            ),
            Kind::Single => Value::Bits([0u64, 0x3F80_0000, 0x3F00_0000, 0xBF80_0000][self.r.below(4)]),
            Kind::Given(i) => {
                let own: Vec<usize> = self
                    .t
                    .same
                    .get(i)
                    .into_iter()
                    .flatten()
                    .copied()
                    .filter(|f| self.t.codes.contains(&Some(*f)))
                    .collect();
                if self.r.often(40)
                    && let Some(f) = self.r.one(&own)
                {
                    return Value::Own(*f);
                }
                if self.t.given[*i] && self.r.often(80) { Value::Given(*i) } else { Value::Null }
            }
            Kind::Structure(_) => self.pointer(kind, depth),
            Kind::Pointer(of) => {
                if depth > 3 || self.r.often(10) {
                    Value::Null
                } else {
                    self.pointer(of, depth)
                }
            }
        }
    }

    fn call(&mut self, f: usize) {
        let Some((gives, params)) = self.t.functions[f].types.clone() else { return };
        let mut args = Vec::new();
        if let Kind::Structure(k) = gives {
            let o = self.push(Op::Structure(k, 1), Some((Kind::Structure(k), 1)));
            args.push(Value::At(self.at(o, 0, self.t.structures[k].size)));
        }
        let mut i = 0;
        while i < params.len() {
            match (&params[i], params.get(i + 1)) {
                // A place and how much stands there; or a beginning and an end.
                (Kind::Pointer(of), Some(Kind::Whole(8, false)))
                    if matches!(**of, Kind::Whole(..) | Kind::Structure(_)) && self.r.often(85) =>
                {
                    let (o, n) = self.run_of(of, 0);
                    let size = self.t.size(of);
                    args.push(Value::At(self.at(o, 0, size)));
                    args.push(Value::Number(n as i128));
                    i += 2;
                    continue;
                }
                (Kind::Pointer(a), Some(Kind::Pointer(b)))
                    if a == b && matches!(**a, Kind::Whole(1, _)) && self.r.often(40) =>
                {
                    let (o, n) = self.run_of(a, 0);
                    args.push(Value::At(self.at(o, 0, 1)));
                    args.push(Value::At(self.at(
                        o,
                        n,
                        usize::from(n < self.known[o].0.as_ref().map_or(0, |k| k.1)),
                    )));
                    i += 2;
                    continue;
                }
                (p, _) => args.push(self.value(&p.clone(), 0)),
            }
            i += 1;
        }
        let answers = self.answers();
        let gives = if let Kind::Pointer(of) = gives { Some((*of, 1)) } else { None };
        self.push(Op::Call(f, args, answers), gives);
    }

    fn answer(&mut self) -> Answer {
        let gives = match self.r.below(10) {
            0..=4 => Value::Number(0),
            5..=6 => Value::Number(self.r.below(40) as i128),
            7 => Value::Number(-1 - self.r.below(3) as i128),
            8 => self.there(&Kind::Whole(1, false)).map_or(Value::Null, Value::At),
            _ => Value::Number(self.number()),
        };
        let mut writes = Vec::new();
        // It writes what one of the functions that others can give could write.
        let places: Vec<(usize, Most)> = self
            .t
            .given_types
            .iter()
            .flatten()
            .flat_map(|(_, params)| {
                params
                    .iter()
                    .enumerate()
                    .filter_map(|(k, p)| match (p, params.get(k + 1)) {
                        (Kind::Pointer(of), Some(Kind::Whole(8, _)))
                            if matches!(**of, Kind::Whole(1, _) | Kind::Void) =>
                        {
                            Some((k, Most::Argument(k + 1)))
                        }
                        (Kind::Pointer(of), _) => match &**of {
                            Kind::Whole(n, _) => Some((k, Most::Bytes(*n))),
                            Kind::Pointer(_) => Some((k, Most::Bytes(8))),
                            _ => None,
                        },
                        _ => None,
                    })
                    .collect::<Vec<_>>()
            })
            .collect();
        if self.r.often(60)
            && let Some((at, most)) = self.r.one(&places).copied()
        {
            let mut bytes = self.text();
            if let Most::Bytes(n) = most {
                bytes = (self.number() as u64).to_le_bytes()[..n.min(8)].to_vec();
            }
            bytes.truncate(256);
            writes.push(Written { at, most, bytes });
        }
        Answer { gives, writes }
    }

    fn answers(&mut self) -> Vec<Answer> {
        let n = if self.r.often(50) { 0 } else { self.r.below(8) };
        (0..n).map(|_| self.answer()).collect()
    }

    /// Bytes of the script become others; a length that stood beside them goes with them.
    fn change_bytes(&mut self) {
        let all: Vec<usize> =
            (0..self.script.len()).filter(|i| matches!(self.script[*i], Op::Bytes(_))).collect();
        let Some(i) = self.r.one(&all).copied() else { return };
        let Op::Bytes(mut b) = self.script[i].clone() else { return };
        let old = b.len();
        for _ in 0..1 + self.r.below(3) {
            let k = self.r.below(b.len() + 1);
            match self.r.below(7) {
                0 | 1 if k < b.len() => b[k] = self.number() as u8,
                2 if k < b.len() => b[k] ^= 1 << self.r.below(8),
                3 => {
                    let more = self.text();
                    b.splice(k..k, more);
                }
                4 if k < b.len() => {
                    let n = (1 + self.r.below(4)).min(b.len() - k);
                    b.drain(k..k + n);
                }
                5 => {
                    let (n, size) = (self.number() as u64, 1 << self.r.below(4));
                    let all = n.to_be_bytes();
                    for (j, x) in all[8 - size..].iter().enumerate() {
                        if k + j < b.len() {
                            b[k + j] = *x;
                        }
                    }
                }
                _ => {
                    let more = b[k..].to_vec();
                    b.extend(more.into_iter().take(64));
                }
            }
        }
        b.truncate(4096);
        self.replace(i, b, old);
    }

    fn replace(&mut self, i: usize, b: Vec<u8>, old: usize) {
        let o = self.script[..i].iter().filter(|op| op.is_counted()).count();
        let new = b.len();
        self.script[i] = Op::Bytes(b);
        for op in &mut self.script {
            let Op::Call(_, args, _) = op else { continue };
            for k in 0..args.len() {
                let (Value::At(p), Some(Value::Number(n))) = (&args[k], args.get(k + 1)) else { continue };
                if p.of == o && !p.is_given && p.steps == [0] && (*n == old as i128 || *n + 1 == old as i128)
                {
                    let less = old as i128 - n;
                    args[k + 1] = Value::Number((new as i128 - less).max(0));
                }
            }
        }
        let script = std::mem::take(&mut self.script);
        self.load(script);
    }

    /// What was compared with something else gets that in the script: the number or the text that stood there.
    fn learn(&mut self) {
        if self.r.often(30)
            && let Some((a, b)) = self.r.one(&self.texts).cloned()
        {
            let (from, to) = if self.r.often(50) { (a, b) } else { (b, a) };
            for i in 0..self.script.len() {
                let Op::Bytes(x) = &self.script[i] else { continue };
                let n = from.len();
                if n > 0
                    && let Some(k) = x.windows(n).position(|w| w == from)
                {
                    let mut y = x.clone();
                    y[k..k + n].copy_from_slice(&to);
                    let old = y.len();
                    self.replace(i, y, old);
                    return;
                }
            }
        }
        let Some((a, b, _)) = self.r.one(&self.numbers).copied() else { return };
        let (from, to) = if self.r.often(70) { (b, a) } else { (a, b) };
        let sizes = [1usize, 2, 3, 4, 8];
        let start = self.r.below(self.script.len());
        for i in (start..self.script.len()).chain(0..start) {
            match &mut self.script[i] {
                Op::Call(_, args, answers) => {
                    for v in args.iter_mut().chain(answers.iter_mut().map(|a| &mut a.gives)) {
                        if let Value::Number(n) = v
                            && (*n as u64 == from || *n as u32 == from as u32)
                        {
                            *n = i128::from(to);
                            return;
                        }
                    }
                }
                Op::Set(_, v) => {
                    if let Value::Number(n) = v
                        && (*n as u64 == from || *n as u32 == from as u32)
                    {
                        *n = i128::from(to);
                        return;
                    }
                }
                Op::Bytes(x) => {
                    let size = sizes[self.r.below(5)];
                    if size < 8 && from >> (8 * size) != 0 {
                        continue;
                    }
                    let is_big = self.r.often(60);
                    let write = |n: u64| -> Vec<u8> {
                        if is_big {
                            n.to_be_bytes()[8 - size..].to_vec()
                        } else {
                            n.to_le_bytes()[..size].to_vec()
                        }
                    };
                    let (f, g) = (write(from), write(to));
                    let all: Vec<usize> =
                        x.windows(size).enumerate().filter(|(_, w)| **w == f[..]).map(|(k, _)| k).collect();
                    if let Some(k) = self.r.one(&all) {
                        x[*k..k + size].copy_from_slice(&g);
                        return;
                    }
                }
                _ => {}
            }
        }
    }

    /// One of the calls once more, at the end, with other bytes or numbers.
    fn again(&mut self) {
        let all: Vec<usize> =
            (0..self.script.len()).filter(|i| matches!(self.script[*i], Op::Call(..))).collect();
        let Some(i) = self.r.one(&all[all.len().saturating_sub(6)..]).copied() else { return };
        let Op::Call(f, mut args, _) = self.script[i].clone() else { return };
        let params = self.t.functions[f].types.clone().map(|t| t.1).unwrap_or_default();
        let first = args.len().saturating_sub(params.len());
        for k in 0..params.len() {
            match (&params[k], params.get(k + 1)) {
                (Kind::Pointer(of), Some(Kind::Whole(8, _)))
                    if matches!(**of, Kind::Whole(1, _)) && self.r.often(80) =>
                {
                    let b = self.text();
                    let n = b.len();
                    let o = self.push(Op::Bytes(b), Some(((**of).clone(), n)));
                    args[first + k] = Value::At(self.at(o, 0, 1));
                    args[first + k + 1] = Value::Number(n as i128);
                }
                (Kind::Whole(..), _) if self.r.often(20) && matches!(args[first + k], Value::Number(_)) => {
                    args[first + k] = Value::Number(self.number())
                }
                _ => {}
            }
        }
        let answers = self.answers();
        let gives = if let Some((Kind::Pointer(of), _)) = &self.t.functions[f].types {
            Some(((**of).clone(), 1))
        } else {
            None
        };
        self.push(Op::Call(f, args, answers), gives);
    }

    /// Bytes of another script come into those of this one.
    fn cross(&mut self, others: &[Script]) {
        let from: Vec<&Vec<u8>> = others
            .iter()
            .flatten()
            .filter_map(|op| if let Op::Bytes(b) = op { Some(b) } else { None })
            .filter(|b| b.len() > 1)
            .collect();
        let Some(new) = self.r.one(&from).map(|b| (*b).clone()) else { return };
        let all: Vec<usize> =
            (0..self.script.len()).filter(|i| matches!(self.script[*i], Op::Bytes(_))).collect();
        let Some(i) = self.r.one(&all).copied() else { return };
        let Op::Bytes(mut b) = self.script[i].clone() else { return };
        let old = b.len();
        let at = if self.r.often(60) { b.len() } else { self.r.below(b.len() + 1) };
        b.splice(at..at, new);
        b.truncate(4096);
        self.replace(i, b, old);
    }

    fn change(&mut self, others: &[Script], wanted: &[usize]) {
        match self.r.below(16) {
            12 | 13 => self.again(),
            14 | 15 => self.cross(others),
            0..=5 => {
                for _ in 0..1 + self.r.below(3) {
                    let f = if self.r.often(35) { self.r.one(wanted).copied() } else { None }
                        .unwrap_or_else(|| self.r.below(self.t.functions.len()));
                    self.call(f);
                }
            }
            6..=7 => self.change_bytes(),
            8 => {
                let all: Vec<usize> =
                    (0..self.script.len()).filter(|i| matches!(self.script[*i], Op::Call(..))).collect();
                let Some(i) = self.r.one(&all).copied() else { return };
                let (n, answers, one) = (self.number(), self.answers(), self.answer());
                let (k, j) = (self.r.below(8), self.r.below(6));
                if let Op::Call(_, args, old) = &mut self.script[i] {
                    if k < 1 {
                        *old = answers;
                    } else if k < 5 {
                        while old.len() <= j {
                            old.push(Answer { gives: Value::Number(0), writes: vec![] });
                        }
                        old[j] = one;
                    } else if let Some(v) =
                        args.iter_mut().filter(|v| matches!(v, Value::Number(_))).nth(k % 3)
                    {
                        *v = Value::Number(n);
                    }
                }
            }
            9 => {
                let kind = [
                    Kind::Whole(8, false),
                    Kind::Whole(4, false),
                    Kind::Whole(4, true),
                    Kind::Whole(1, false),
                ][self.r.below(4)]
                .clone();
                if let Some(p) = self.there(&kind) {
                    let v = self.value(&kind, 0);
                    self.script.push(Op::Set(p, v));
                }
                let f = self.r.below(self.t.functions.len());
                self.call(f);
            }
            _ => {
                let Some(other) = self.r.one(others).cloned() else { return };
                let n = self.known.len();
                let moved = |v: &mut Value| {
                    if let Value::At(p) = v {
                        p.of += n
                    }
                };
                for mut op in other {
                    match &mut op {
                        Op::Set(p, v) => {
                            p.of += n;
                            moved(v);
                        }
                        Op::Call(_, a, b) => {
                            a.iter_mut().chain(b.iter_mut().map(|b| &mut b.gives)).for_each(moved)
                        }
                        _ => {}
                    }
                    self.script.push(op);
                }
                let script = std::mem::take(&mut self.script);
                self.load(script);
            }
        }
    }
}

/// The functions of the program's places: for each, its name with the line, or nothing for one that only calls.
pub fn functions_of(program: &Path, rt: &Runtime) -> Result<Vec<Option<(String, String)>>> {
    let base = rt.base()?;
    let mut child = Command::new("addr2line")
        .args(["-f", "-e"])
        .arg(program)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    let list: String = rt.places.iter().map(|(at, _)| format!("{:x}\n", at - base)).collect();
    let mut to = child.stdin.take().context("a pipe")?;
    let writer = std::thread::spawn(move || to.write_all(list.as_bytes()));
    let text = std::io::read_to_string(child.stdout.take().context("a pipe")?)?;
    writer.join().ok().context("addr2line")??;
    child.wait()?;
    let lines: Vec<&str> = text.lines().collect();
    Ok(lines
        .chunks(2)
        .zip(&rt.traps)
        .map(|(c, is_trap)| {
            let is_own =
                |p: &str| c[0].strip_prefix(p).is_some_and(|n| n.bytes().all(|b| b.is_ascii_digit()));
            (!is_trap && !is_own("call_") && !is_own("other_"))
                .then(|| (c[0].to_string(), c[1].split(" (").next().unwrap_or(c[1]).to_string()))
        })
        .collect())
}

/// A script that is kept, with the functions that it comes into.
type Kept = (Arc<Script>, Arc<Vec<u16>>);

struct Shared {
    corpus: Vec<Kept>,
    hit: HashSet<u32>,
    runs: usize,
}

/// The file in which the search keeps what it has found.
pub const SCRIPTS: &str = "scripts.txt";

/// Looks for scripts that reach new places of the compiled library. It begins with those that it found the last time.
pub fn search(dir: &Path, seconds: u64, threads: usize, seed: u64) -> Result<Vec<String>> {
    let table = Table::read(&dir.join("table.txt"))?;
    let program = dir.join("c-calls");
    let old = std::fs::read_to_string(dir.join(SCRIPTS)).unwrap_or_default();
    let old: Vec<Script> = old
        .split("\n\n")
        .filter(|s| !s.trim().is_empty())
        .map(|s| s.lines().filter(|l| !l.is_empty()).map(Op::read).collect::<Result<_>>())
        .collect::<Result<_>>()?;
    let start = Instant::now();
    let shared = Mutex::new(Shared { corpus: vec![], hit: HashSet::new(), runs: 0 });
    let first = Runtime::start(&program, &table)?;
    let names = functions_of(&program, &first)?;
    // The place at which each function of the table begins.
    let entry: HashMap<u64, u32> =
        first.places.iter().enumerate().filter(|(_, p)| p.1).map(|(i, p)| (p.0, i as u32 + 1)).collect();
    let entries: Vec<Option<u32>> = first.calls.iter().map(|a| entry.get(a).copied()).collect();
    let own: usize = names.iter().filter(|n| n.is_some()).count();
    // The number of the function that each place is in.
    let mut number: HashMap<(&str, &str), u16> = HashMap::new();
    let mut within: Vec<Option<u16>> = Vec::new();
    for n in &names {
        let next = number.len() as u16;
        within.push(n.as_ref().map(|(f, line)| {
            *number.entry((f.as_str(), line.split(':').next().unwrap_or(""))).or_insert(next)
        }));
    }
    let functions = number.len();
    drop(first);
    std::thread::scope(|s| {
        for k in 0..threads {
            let (table, shared, program, entries, within, old) =
                (&table, &shared, &program, &entries, &within, &old);
            s.spawn(move || {
                let mut m = Maker {
                    t: table,
                    r: Random(
                        0x9E37_79B9_7F4A_7C15
                            ^ (seed.wrapping_mul(1009) + k as u64 + 1).wrapping_mul(0xD134_2543_DE82_EF95),
                    ),
                    script: vec![],
                    known: vec![],
                    numbers: vec![],
                    texts: vec![],
                };
                let Ok(mut rt) = Runtime::start(program, table) else { return };
                let mut again: Vec<Script> = old.iter().skip(k).step_by(threads).cloned().collect();
                let mut last = String::new();
                // What this thread knows of the others; it looks again after some rounds.
                let (mut corpus, mut hit, mut wanted, mut runs): (
                    Vec<Kept>,
                    HashSet<u32>,
                    Vec<usize>,
                    usize,
                ) = (vec![], HashSet::new(), vec![], 0);
                // Which scripts come into each function, and how much of each nobody has reached.
                let (mut into, mut open): (Vec<Vec<u32>>, Vec<(u16, usize)>) = (vec![], vec![]);
                while start.elapsed() < Duration::from_secs(seconds) {
                    runs += 1;
                    if runs % 64 == 1 {
                        let mut s = shared.lock().unwrap();
                        s.runs += 64;
                        let is_new = s.corpus.len() != corpus.len();
                        if is_new {
                            corpus = s.corpus.clone();
                        }
                        if s.hit.len() != hit.len() {
                            hit = s.hit.clone();
                        }
                        drop(s);
                        if is_new {
                            into = vec![vec![]; functions];
                            for (i, (_, of)) in corpus.iter().enumerate() {
                                for f in of.iter() {
                                    into[*f as usize].push(i as u32);
                                }
                            }
                            let mut left = vec![0usize; functions];
                            for (i, f) in within.iter().enumerate() {
                                if let Some(f) = f
                                    && !hit.contains(&(i as u32 + 1))
                                {
                                    left[*f as usize] += 1;
                                }
                            }
                            open = left
                                .iter()
                                .enumerate()
                                .filter(|(f, n)| **n > 0 && !into[*f].is_empty())
                                .map(|(f, n)| (f as u16, *n))
                                .collect();
                        }
                        wanted = (0..entries.len())
                            .filter(|f| {
                                table.functions[*f].types.is_some()
                                    && entries[*f].is_none_or(|e| !hit.contains(&e))
                            })
                            .collect();
                    }
                    if let Some(s) = again.pop() {
                        m.load(s);
                    } else {
                        let n = corpus.len();
                        let mut i = if m.r.often(50) {
                            n.saturating_sub(1 + m.r.below(n.min(40)))
                        } else {
                            m.r.below(n)
                        };
                        // Mostly one that comes into a function with much that nobody has reached.
                        if m.r.often(70) && !open.is_empty() {
                            let all: usize = open.iter().map(|o| o.1).sum();
                            let mut k = m.r.below(all);
                            let f = open
                                .iter()
                                .find(|o| {
                                    if k < o.1 {
                                        true
                                    } else {
                                        k -= o.1;
                                        false
                                    }
                                })
                                .map_or(0, |o| o.0 as usize);
                            let of = &into[f];
                            let j = if m.r.often(50) {
                                of.len() - 1 - m.r.below(of.len().min(8))
                            } else {
                                m.r.below(of.len())
                            };
                            i = of[j] as usize;
                        }
                        let one = if m.r.often(8) { None } else { corpus.get(i).cloned() };
                        let others: Vec<Script> =
                            corpus.get(m.r.below(n)).map(|s| (*s.0).clone()).into_iter().collect();
                        m.load(one.map(|s| (*s.0).clone()).unwrap_or_default());
                        for _ in 0..=m.r.below(3) {
                            if m.r.often(35) {
                                m.learn();
                            } else {
                                m.change(&others, &wanted);
                            }
                        }
                    }
                    if m.script.len() > 160 {
                        continue;
                    }
                    let script = m.script.clone();
                    rt.reset();
                    let (mut fresh, mut end, mut is_lost) = (vec![], 0, false);
                    (m.numbers, m.texts) = (vec![], vec![]);
                    for (i, op) in script.iter().enumerate() {
                        match rt.step(op, table) {
                            Ok(None) => {}
                            Ok(Some(d)) => {
                                if m.numbers.len() < 4000 {
                                    m.numbers.extend(
                                        d.numbers
                                            .into_iter()
                                            .filter(|n| !rt.is_address(n.0) && !rt.is_address(n.1)),
                                    );
                                    m.texts.extend(d.texts);
                                }
                                if d.why.is_some() {
                                    break;
                                }
                                if !d.fresh.is_empty() {
                                    end = i + 1;
                                    fresh.extend(d.fresh);
                                }
                            }
                            Err(_) => {
                                is_lost = true;
                                break;
                            }
                        }
                    }
                    if is_lost {
                        last = script.iter().map(Op::text).collect::<Vec<_>>().join("\n");
                        if let Ok(new) = Runtime::start(program, table) {
                            rt = new;
                            continue;
                        } else {
                            break;
                        }
                    }
                    if fresh.is_empty() {
                        continue;
                    }
                    let is_new = {
                        let s = shared.lock().unwrap();
                        fresh.iter().any(|g| within[*g as usize - 1].is_some() && !s.hit.contains(g))
                    };
                    if !is_new {
                        shared.lock().unwrap().hit.extend(fresh);
                        continue;
                    }
                    let mut kept = script;
                    kept.truncate(end);
                    // Once more, for all functions that it comes into.
                    rt.forget();
                    rt.reset();
                    let mut all: Vec<u32> = vec![];
                    for op in &kept {
                        match rt.step(op, table) {
                            Ok(Some(d)) => all.extend(d.fresh),
                            Ok(None) => {}
                            Err(_) => break,
                        }
                    }
                    let mut of: Vec<u16> = all.iter().filter_map(|g| within[*g as usize - 1]).collect();
                    of.sort_unstable();
                    of.dedup();
                    let mut s = shared.lock().unwrap();
                    s.hit.extend(all);
                    s.corpus.push((Arc::new(kept), Arc::new(of)));
                }
                if !last.is_empty() && k == 0 {
                    std::fs::write(dir.join("lost.txt"), last).ok();
                }
            });
        }
    });
    let s = shared.into_inner().unwrap();
    let text: Vec<String> =
        s.corpus.iter().map(|x| x.0.iter().map(Op::text).collect::<Vec<_>>().join("\n")).collect();
    std::fs::write(dir.join(SCRIPTS), text.join("\n\n") + "\n\n")?;
    let reached = s.hit.iter().filter(|g| names[**g as usize - 1].is_some()).count();
    let begun = entries.iter().flatten().filter(|e| s.hit.contains(e)).count();
    println!(
        "{} runs in {seconds} s, {} scripts; {reached} of {own} places are reached, {begun} of {} functions",
        s.runs,
        s.corpus.len(),
        entries.iter().flatten().count()
    );
    let missing: Vec<String> = entries
        .iter()
        .zip(&table.functions)
        .filter(|(e, _)| e.is_some_and(|e| !s.hit.contains(&e)))
        .map(|(_, f)| format!("{} ({})", f.name, f.place))
        .collect();
    if !missing.is_empty() {
        println!("not reached: {}", missing.join(", "));
    }
    Ok(text)
}

/// What the Lean has said of a byte.
#[derive(Clone, PartialEq)]
enum Byte {
    Unknown,
    Blank,
    Number(u8),
    /// One of the eight bytes of a pointer.
    Pointer(std::sync::Arc<str>, u8),
}

/// What both sides have, by the names that the Lean gives to its objects.
struct Sides<'r> {
    rt: &'r Runtime,
    table: &'r Table,
    base: HashMap<String, u64>,
    known: HashMap<String, Vec<Byte>>,
    kinds: HashMap<String, Kind>,
}

impl Sides<'_> {
    /// Whether what the Lean has is a value of C.
    fn is_same(&mut self, text: &str, c: u64) -> bool {
        if let Ok(n) = text.parse::<u64>() {
            return n == c;
        }
        if let Some(n) = text.strip_prefix('b').and_then(|n| n.parse::<u64>().ok()) {
            return n == c;
        }
        if text == "c?" {
            return true;
        }
        if let Some(i) = text.strip_prefix('c').and_then(|n| n.parse::<usize>().ok()) {
            return self.rt.calls.get(i) == Some(&c);
        }
        if let Some(i) = text.strip_prefix('g').and_then(|n| n.parse::<usize>().ok()) {
            return self.rt.given.get(i) == Some(&c);
        }
        let Some((label, k)) = text.split_once('+') else { return false };
        let Ok(k) = k.parse::<u64>() else { return false };
        if c < k {
            return false;
        }
        *self.base.entry(label.to_string()).or_insert(c - k) == c - k
    }

    /// Everything that the Lean knows against the memory of C: the first place that differs.
    fn differs(&mut self) -> Option<String> {
        // An object is found through a pointer in another one, so those whose place is known come first.
        let mut left: Vec<String> = self.known.keys().cloned().collect();
        left.sort();
        while !left.is_empty() {
            // Only a variable of a function that has ended leads to the others.
            let i = left.iter().position(|l| self.base.contains_key(l))?;
            let label = left.remove(i);
            let base = self.base[&label];
            let all = std::mem::take(self.known.get_mut(&label).unwrap());
            let wrong = self.differs_in(&label, base, &all);
            self.known.insert(label, all);
            if wrong.is_some() {
                return wrong;
            }
        }
        None
    }

    /// The types of the objects that the parts of one lead to.
    fn follow(&mut self, kind: &Kind, at: usize, all: &[Byte]) {
        match kind {
            Kind::Structure(k) => {
                for (i, f) in self.table.structures[*k].fields.clone() {
                    if !self.table.structures[*k].is_union {
                        self.follow(&f, at + i, all);
                    }
                }
            }
            Kind::Array(n, of) => {
                for i in 0..(*n).min(16) {
                    self.follow(of, at + i * self.table.size(of), all);
                }
            }
            Kind::Pointer(of) if matches!(**of, Kind::Structure(_)) => {
                if let Some(Byte::Pointer(text, 0)) = all.get(at)
                    && let Some(label) = text.strip_suffix("+0")
                {
                    self.kinds.entry(label.to_string()).or_insert_with(|| (**of).clone());
                }
            }
            _ => {}
        }
    }

    fn differs_in(&mut self, label: &str, base: u64, all: &[Byte]) -> Option<String> {
        let n = all.len();
        // A variable of a function that has ended.
        if base > REGION + (1 << 30) {
            return None;
        }
        let kind = self.kinds.get(label).cloned();
        let cover = kind.as_ref().map(|k| self.table.cover(k));
        if let Some(k) = &kind {
            let size = self.table.size(k).max(1);
            for i in 0..(n / size).min(16) {
                self.follow(k, i * size, all);
            }
        }
        let Some(memory) = self.rt.read(base, n) else {
            return Some(format!("{label}: nothing is at {base:x}"));
        };
        let room = if base >= REGION { self.rt.room_of(base) } else { None };
        if let Some(r) = room {
            if !r.is_alive {
                return Some(format!("{label}: it has ended in C"));
            }
            if r.at != base || r.size != n as u64 {
                return Some(format!(
                    "{label}: {n} bytes, C has {} at {}",
                    r.size,
                    r.at as i64 - base as i64
                ));
            }
        }
        let written = if room.is_some() { self.rt.written(base, n) } else { None };
        for i in 0..n {
            let is_written = written.as_ref().is_none_or(|w| w[i] == 2);
            match &all[i] {
                Byte::Unknown => {}
                // Between the parts of an object, or in a part of a union, C has what was there.
                Byte::Blank => {
                    if is_written
                        && cover.as_ref().is_some_and(|c| !c.is_empty() && c[i % c.len()])
                        && ![0xAA, 0xFF].contains(&memory[i])
                    {
                        return Some(format!("{label}+{i}: nobody has written it, C has {:02x}", memory[i]));
                    }
                }
                Byte::Number(x) => {
                    if *x != memory[i] || !is_written {
                        return Some(format!(
                            "{label}+{i}: {x:02x}, C has {:02x}{}",
                            memory[i],
                            if is_written { "" } else { ", never written" }
                        ));
                    }
                }
                Byte::Pointer(text, 0)
                    if i + 8 <= n && (1..8).all(|j| all[i + j] == Byte::Pointer(text.clone(), j as u8)) =>
                {
                    let c = u64::from_le_bytes(memory[i..i + 8].try_into().unwrap());
                    if !self.is_same(&text.clone(), c) {
                        return Some(format!("{label}+{i}: {text}, C has {c:x}"));
                    }
                }
                // A byte of a pointer that has lost others.
                Byte::Pointer(text, j) => {
                    let whole = i >= *j as usize
                        && (0..8).all(|m| {
                            all.get(i - *j as usize + m) == Some(&Byte::Pointer(text.clone(), m as u8))
                        });
                    let known = text
                        .split_once('+')
                        .and_then(|(l, k)| Some(self.base.get(l)? + k.parse::<u64>().ok()?));
                    if let (false, Some(p)) = (whole, known)
                        && (p >> (8 * j)) as u8 != memory[i]
                    {
                        return Some(format!("{label}+{i}: byte {j} of {text}, C has {:02x}", memory[i]));
                    }
                }
            }
        }
        None
    }

    fn learn(&mut self, line: &str) -> Option<String> {
        let w: Vec<&str> = line.split_whitespace().collect();
        let (label, rest) = w.split_first()?;
        if rest == ["gone"] {
            self.known.remove(*label);
            let base = *self.base.get(*label)?;
            return self
                .rt
                .room_of(base)
                .is_some_and(|r| r.is_alive && r.at == base)
                .then(|| format!("{label}: it hasn't ended in C"));
        }
        let of = self.known.entry(label.to_string()).or_default();
        if let ["size", n] = rest {
            *of = vec![Byte::Unknown; n.parse().ok()?];
            return None;
        }
        let k: usize = rest.first()?.parse().ok()?;
        let text = rest.get(1)?;
        let new: Vec<Byte> = match text.as_bytes()[0] {
            b'=' => super::runtime::bytes_of(&text[1..]).into_iter().map(Byte::Number).collect(),
            b'-' => vec![Byte::Blank; text[1..].parse().ok()?],
            b'*' => {
                let t: std::sync::Arc<str> = text[1..].into();
                (0..8).map(|i| Byte::Pointer(t.clone(), i)).collect()
            }
            _ => vec![Byte::Pointer((*rest.get(2)?).into(), text[1..].parse().ok()?)],
        };
        if of.len() < k + new.len() {
            of.resize(k + new.len(), Byte::Unknown);
        }
        for (i, b) in new.into_iter().enumerate() {
            of[k + i] = b;
        }
        None
    }
}

struct Lean {
    child: std::process::Child,
    to: std::process::ChildStdin,
    from: BufReader<std::process::ChildStdout>,
}

impl Lean {
    fn start(program: &Path, library: &str) -> Result<Lean> {
        let mut child = Command::new("timeout")
            .arg("120")
            .arg(program)
            .arg(library)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()?;
        let (to, from) =
            (child.stdin.take().context("a pipe")?, BufReader::new(child.stdout.take().context("a pipe")?));
        Ok(Lean { child, to, from })
    }

    /// What it says of a script: the lines of each call, or nothing when it doesn't come to the end.
    fn ask(&mut self, text: &str) -> Option<Vec<Vec<String>>> {
        self.to.write_all(text.as_bytes()).ok()?;
        self.to.flush().ok()?;
        let mut out = vec![vec![]];
        loop {
            let mut line = String::new();
            if self.from.read_line(&mut line).ok()? == 0 {
                return None;
            }
            let line = line.trim_end();
            if line == "end" {
                return Some(out);
            }
            if line.starts_with("call ") {
                out.push(vec![]);
            } else {
                out.last_mut()?.push(line.to_string());
            }
        }
    }
}

impl Drop for Lean {
    fn drop(&mut self) {
        self.child.kill().ok();
        self.child.wait().ok();
    }
}

#[derive(Default)]
struct Result_ {
    calls: usize,
    same: usize,
    scripts: usize,
    agreed: HashSet<u32>,
    differences: Vec<(String, String, usize)>,
    stops: BTreeMap<String, (usize, String)>,
    silent: usize,
}

/// Does every script in the Lean and in C, and says where they differ.
pub fn compare(
    dir: &Path,
    runner: &Path,
    library: &str,
    scripts: &[String],
    threads: usize,
    found: &Path,
) -> Result<bool> {
    let table = Table::read(&dir.join("table.txt"))?;
    let c = dir.join("c-calls");
    let codes: String =
        table.codes.iter().map(|c| c.map_or(" 999999999".to_string(), |c| format!(" {c}"))).collect();
    let of = |is_table: bool| -> String {
        table
            .variables
            .iter()
            .enumerate()
            .filter(|(_, v)| v.as_ref().is_some_and(|v| v.1 == is_table))
            .map(|(i, _)| format!(" {i}"))
            .collect()
    };
    let (tables, variables) = (of(true), of(false));
    let next = Mutex::new(0usize);
    let all = Mutex::new(Result_::default());
    std::thread::scope(|s| {
        for _ in 0..threads {
            let (table, codes, variables, next, all, c) = (&table, &codes, &variables, &next, &all, &c);
            s.spawn(move || -> Result<()> {
                let (mut rt, mut lean_) = (Runtime::start(c, table)?, Lean::start(runner, library)?);
                loop {
                    let i = {
                        let mut n = next.lock().unwrap();
                        *n += 1;
                        *n - 1
                    };
                    let Some(text) = scripts.get(i) else { return Ok(()) };
                    let Some(said) =
                        lean_.ask(&format!("codes{codes}\nvariables{variables}\n{}\n\n", text.trim()))
                    else {
                        all.lock().unwrap().silent += 1;
                        lean_ = Lean::start(runner, library)?;
                        continue;
                    };
                    let mut r = one(&mut rt, table, text, &said)?;
                    let mut a = all.lock().unwrap();
                    a.scripts += 1;
                    (a.calls, a.same) = (a.calls + r.calls, a.same + r.same);
                    a.agreed.extend(r.agreed.drain());
                    a.differences.extend(r.differences.into_iter().map(|(f, d, _)| (f, d, i)));
                    for (k, (n, of)) in r.stops {
                        let e = a.stops.entry(k).or_insert((0, format!("{of}, script {i}")));
                        e.0 += n;
                    }
                }
            });
        }
    });
    let r = all.into_inner().unwrap();
    let rt = Runtime::start(&c, &table)?;
    // The tables, once.
    let mut wrong = None;
    if let Some(said) = Lean::start(runner, library)?.ask(&format!("codes{codes}\ntables{tables}\n\n")) {
        let mut s = Sides {
            rt: &rt,
            table: &table,
            base: rt.variables.iter().enumerate().map(|(i, a)| (format!("v{i}"), *a)).collect(),
            known: HashMap::new(),
            kinds: HashMap::new(),
        };
        let n = said[0].len();
        wrong = said[0].iter().find_map(|l| s.learn(l)).or_else(|| s.differs());
        println!("{n} numbers and pointers in the tables: {}", wrong.as_deref().unwrap_or("all the same"));
    }
    let names = functions_of(&c, &rt)?;
    let own: Vec<u32> = (1..=names.len() as u32).filter(|g| names[*g as usize - 1].is_some()).collect();
    let agreed = own.iter().filter(|g| r.agreed.contains(g)).count();
    println!(
        "{} scripts, {} calls: {} the same, {} different, {} stop, {} scripts without an answer",
        r.scripts,
        r.calls,
        r.same,
        r.differences.len(),
        r.stops.values().map(|s| s.0).sum::<usize>(),
        r.silent
    );
    println!("{agreed} of {} places of the library are in calls that are the same", own.len());
    let mut by: BTreeMap<(String, String), (usize, usize)> = BTreeMap::new();
    let mut at = String::new();
    for (i, (_, is_first)) in rt.places.iter().enumerate() {
        let Some((name, line)) = &names[i] else { continue };
        if *is_first {
            at = line.rsplit_once('/').map_or(line.clone(), |(_, l)| l.to_string());
        }
        let e = by.entry((name.clone(), at.split(':').next().unwrap_or("").to_string())).or_default();
        e.0 += 1;
        e.1 += usize::from(r.agreed.contains(&(i as u32 + 1)));
    }
    let list: Vec<String> = by.iter().map(|((f, file), (n, k))| format!("{k} {n} {f} {file}")).collect();
    std::fs::write(dir.join("compared.txt"), list.join("\n") + "\n")?;
    println!(
        "{} functions: {} wholly, {} in part, {} not at all",
        by.len(),
        by.values().filter(|(n, k)| n == k).count(),
        by.values().filter(|(n, k)| *k > 0 && n != k).count(),
        by.values().filter(|(_, k)| *k == 0).count()
    );
    let mut groups: BTreeMap<String, Vec<&(String, String, usize)>> = BTreeMap::new();
    for d in &r.differences {
        groups.entry(d.0.clone()).or_default().push(d);
    }
    let mut groups: Vec<_> = groups.into_iter().collect();
    groups.sort_by_key(|(_, g)| std::cmp::Reverse(g.len()));
    for (f, g) in groups.iter().take(25) {
        println!("  {:4} {f}: script {}: {}", g.len(), g[0].2, g[0].1.chars().take(150).collect::<String>());
    }
    let mut stops: Vec<_> = r.stops.iter().collect();
    stops.sort_by_key(|(_, s)| std::cmp::Reverse(s.0));
    for (why, (n, f)) in stops.iter().take(25) {
        println!("  {n:4} stop in {f}: {why}");
    }
    // Each script that shows a difference is a case of its own, as small as it can be made.
    let mut first: BTreeMap<&str, usize> = BTreeMap::new();
    for (f, _, i) in &r.differences {
        first.entry(f).or_insert(*i);
    }
    for i in first.into_values().take(8) {
        let small = reduce(dir, runner, library, &scripts[i])?;
        std::fs::create_dir_all(found)?;
        let path = found.join(format!("{library}-{i}.txt"));
        std::fs::write(&path, small)?;
        println!("  {}", path.display());
    }
    Ok(wrong.is_none() && r.differences.is_empty() && r.silent == 0)
}

/// The smallest part of a script with which the two sides still do something else, or the Lean still stops for the same reason.
fn reduce(dir: &Path, runner: &Path, library: &str, text: &str) -> Result<String> {
    let table = Table::read(&dir.join("table.txt"))?;
    let c = dir.join("c-calls");
    let mut ops: Script = text.lines().filter(|l| !l.is_empty()).map(Op::read).collect::<Result<_>>()?;
    let codes: String =
        table.codes.iter().map(|c| c.map_or(" 999999999".to_string(), |c| format!(" {c}"))).collect();
    let variables: String = table
        .variables
        .iter()
        .enumerate()
        .filter(|(_, v)| v.as_ref().is_some_and(|v| !v.1))
        .map(|(i, _)| format!(" {i}"))
        .collect();
    let (mut rt, mut lean_) = (Runtime::start(&c, &table)?, Lean::start(runner, library)?);
    let mut ask = |ops: &[Op]| -> Result<(Option<String>, Vec<Vec<String>>)> {
        let text = ops.iter().map(Op::text).collect::<Vec<_>>().join("\n");
        let Some(said) = lean_.ask(&format!("codes{codes}\nvariables{variables}\n{text}\n\n")) else {
            lean_ = Lean::start(runner, library)?;
            return Ok((Some("no answer".to_string()), vec![]));
        };
        let r = one(&mut rt, &table, &text, &said)?;
        Ok((
            r.differences
                .first()
                .map(|d| format!("{}: differs", d.0))
                .or_else(|| r.stops.iter().next().map(|(why, (_, f))| format!("{f}: {why}"))),
            said,
        ))
    };
    let Some(want) = ask(&ops)?.0 else { return Ok(text.to_string()) };
    // Everything behind the call goes, then each step for itself; one that has a number becomes an empty object.
    while ops.len() > 1 && ask(&ops[..ops.len() - 1])?.0.as_ref() == Some(&want) {
        ops.pop();
    }
    for _ in 0..3 {
        for i in (0..ops.len().saturating_sub(1)).rev() {
            let old = ops.clone();
            if ops[i].is_counted() {
                if ops[i] == Op::Bytes(vec![]) {
                    continue;
                }
                ops[i] = Op::Bytes(vec![]);
            } else {
                ops.remove(i);
            }
            if ask(&ops)?.0.as_ref() != Some(&want) {
                ops = old;
            }
        }
    }
    Ok(ops.iter().map(Op::text).collect::<Vec<_>>().join("\n") + "\n")
}

fn one(rt: &mut Runtime, table: &Table, text: &str, said: &[Vec<String>]) -> Result<Result_> {
    let mut r = Result_::default();
    let ops: Script = text.lines().filter(|l| !l.is_empty()).map(Op::read).collect::<Result<_>>()?;
    rt.forget();
    rt.reset();
    let (mut base, mut known, mut kinds) = (HashMap::new(), HashMap::new(), HashMap::new());
    for (i, a) in rt.variables.iter().enumerate() {
        base.insert(format!("v{i}"), *a);
    }
    let (mut n, mut count) = (0, 0);
    for op in &ops {
        let done: Option<Done> = rt.step(op, table)?;
        if op.is_counted() {
            if !matches!(op, Op::Call(..)) {
                base.insert(format!("o{count}"), rt.objects[count]);
            }
            if let Op::Structure(k, _) = op {
                kinds.insert(format!("o{count}"), Kind::Structure(*k));
            }
            count += 1;
        }
        let (Some(d), Op::Call(f, _, _)) = (done, op) else { continue };
        if d.why.is_some() {
            return Ok(r);
        }
        let name = table.functions[*f].name.clone();
        n += 1;
        let Some(lines) = said.get(n) else { return Ok(r) };
        r.calls += 1;
        if let Some(why) = lines.iter().find_map(|l| l.strip_prefix("stop ")) {
            r.stops.insert(why.replace("Node.Cpp.Stop.", ""), (1, name));
            return Ok(r);
        }
        let mut s = Sides {
            rt,
            table,
            base: std::mem::take(&mut base),
            known: std::mem::take(&mut known),
            kinds: std::mem::take(&mut kinds),
        };
        let mut wrong = None;
        let mut asked = 0;
        for l in lines {
            let l = l.trim();
            if let Some(list) = l.strip_prefix("asked") {
                let own: Vec<&str> = list.split_whitespace().collect();
                let c = d.asked.get(asked).cloned().unwrap_or_default();
                asked += 1;
                if own.len() != c.len() || !own.iter().zip(&c).all(|(a, b)| s.is_same(a, *b)) {
                    wrong = Some(format!("it asks others: {list}, C {c:x?}"));
                    break;
                }
            } else if let Some(v) = l.strip_prefix("gives ") {
                if v != "-" && !s.is_same(v, d.gives) {
                    wrong = Some(format!("it gives {v}, C {}", d.gives));
                    break;
                }
            } else if let Some(w) = s.learn(l) {
                wrong = Some(w);
                break;
            }
        }
        if wrong.is_none() && asked != d.asked.len() {
            wrong = Some(format!("it asks others {asked} times, C {}", d.asked.len()));
        }
        let wrong = wrong.or_else(|| s.differs());
        (base, known, kinds) = (s.base, s.known, s.kinds);
        if let Some(w) = wrong {
            r.differences.push((name, w, 0));
            return Ok(r);
        }
        r.same += 1;
        r.agreed.extend(d.fresh);
    }
    Ok(r)
}
