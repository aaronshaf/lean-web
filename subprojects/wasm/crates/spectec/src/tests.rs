//! Small texts and what they mean. That the whole source of the core specification means what the
//! official tool says is checked by `cargo xtask gen --check`.

use std::rc::Rc;

use crate::env::{Env, Outcome};
use crate::il::*;
use crate::subst::Subst;
use crate::{elab, parse, print};

/// The internal form of `text`, without the comments that say where each part is from; or what is wrong
/// with it, and in which line.
fn read(text: &str) -> Result<String, String> {
    let mut files = Files::new();
    files.0.push("t".into());
    let defs = parse::script(1, text, &mut parse::Vars::default()).and_then(|defs| elab::script(&defs));
    match defs {
        Err(e) => Err(format!("{}: {}", e.at.left.line, e.msg)),
        Ok((defs, _)) => {
            let printed = print::Printer { files: &files }.script(&defs);
            let line = |s: &&str| !s.trim().is_empty() && !s.trim_start().starts_with(";;");
            Ok(printed.lines().filter(line).collect::<Vec<_>>().join("\n"))
        }
    }
}

fn check(text: &str, expected: &str) {
    let printed = read(text).unwrap_or_else(|e| panic!("{e}\n{text}"));
    assert_eq!(printed, expected.trim_matches('\n'), "for {text}");
}

/// spec 016 FR1: the types around a notation resolve it: `t c` is one instruction, `MUT?` a type of its
/// own, one instruction a sequence of one, and the variables of a rule are found.
#[test]
fn notation_is_resolved_by_types() {
    check(
        "
syntax t = | I32 | I64 | REF MUT? t
syntax instr = | NOP | CONST t nat | BLOCK t? instr*
syntax ft = t* -> t*
relation Ok: |- instr* : ft
rule Ok/const: |- CONST t c : eps -> t
rule Ok/seq: |- instr_1* instr_2* : t_1* -> t_3*
  -- Ok: |- instr_1* : t_1* -> t_2*
  -- Ok: |- instr_2* : t_2* -> t_3*
rule Ok/block: |- BLOCK t? instr* : eps -> t?
  -- if instr* =/= eps
",
        "
syntax MUT =
  | MUT
rec {
syntax t =
  | I32
  | I64
  | REF(`MUT?` : MUT?, t : t)
}
rec {
syntax instr =
  | NOP
  | CONST(t : t, nat : nat)
  | BLOCK(`t?` : t?, `instr*` : instr*)
}
syntax ft =
  | `%->%`(`t*` : t*, `t*` : t*)
rec {
relation Ok: `|-%:%`(instr*, ft)
  rule const{t : t, c : nat}:
    `|-%:%`([CONST_instr(t, c)], `%->%`_ft([], [t]))
  rule seq{`instr_1*` : instr*, `instr_2*` : instr*, `t_1*` : t*, `t_3*` : t*, `t_2*` : t*}:
    `|-%:%`(instr_1*{instr_1 <- `instr_1*`} ++ instr_2*{instr_2 <- `instr_2*`}, \
         `%->%`_ft(t_1*{t_1 <- `t_1*`}, t_3*{t_3 <- `t_3*`}))
    -- Ok: `|-%:%`(instr_1*{instr_1 <- `instr_1*`}, `%->%`_ft(t_1*{t_1 <- `t_1*`}, t_2*{t_2 <- `t_2*`}))
    -- Ok: `|-%:%`(instr_2*{instr_2 <- `instr_2*`}, `%->%`_ft(t_2*{t_2 <- `t_2*`}, t_3*{t_3 <- `t_3*`}))
  rule block{`t?` : t?, `instr*` : instr*}:
    `|-%:%`([BLOCK_instr(t?{t <- `t?`}, instr*{instr <- `instr*`})], `%->%`_ft([], lift(t?{t <- `t?`})))
    -- if (instr*{instr <- `instr*`} =/= [])
}
",
    );
}

/// spec 016 FR1: a type can depend on a value, a function on a type, and a coercion is written out.
#[test]
fn types_depend_on_values() {
    check(
        "
syntax n = nat
syntax t = | I32 | I64
def $size(t) : nat
def $size(I32) = 32
def $size(I64) = 64
syntax u(n)
syntax u(32) = n -- if n < $(2^32)
syntax u(64) = nat
syntax val = CONST t u($size(t))
def $first(syntax X, X*) : X?
def $first(syntax X, eps) = eps
def $first(syntax X, x x'*) = x
def $zero(val) : bool
def $zero(CONST I64 0) = true
def $zero(val) = false -- otherwise
",
        "
syntax n = nat
syntax t =
  | I32
  | I64
def $size(t : t) : nat
  def $size(I32_t) = 32
  def $size(I64_t) = 64
syntax u(n : n)
  syntax u(32) =
  | `%`(n : n,)
    -- if (n < (2 ^ 32))
  syntax u(64) = nat
syntax val =
  | CONST(t : t, u($size(t)))
def $first(syntax X, X*) : X?
  def $first{syntax X}(syntax X, []) = ?()
  def $first{syntax X, x : X, `x'*` : X*}(syntax X, [x] ++ x'*{x' <- `x'*`}) = ?(x)
def $zero(val : val) : bool
  def $zero(CONST_val(I64_t, 0)) = true
  def $zero{val : val}(val) = false
    -- otherwise
",
    );
}

/// spec 016 FR1: a definition with `+-` is two, and one that uses itself is recursive.
#[test]
fn definitions_are_ordered_and_doubled() {
    check(
        "
def $sum(nat*) : nat
def $twice(nat*) : nat
def $twice(n*) = $(2 * $sum(n*))
def $sum(eps) = 0
def $sum(n n'*) = $(n + $sum(n'*))
def $sign(int) : text
def $sign($(+- n)) = \"zero or more, then zero or less\"
var n : nat
",
        "
rec {
def $sum(nat*) : nat
  def $sum([]) = 0
  def $sum{n : nat, `n'*` : nat*}([n] ++ n'*{n' <- `n'*`}) = (n + $sum(n'*{n' <- `n'*`}))
}
def $twice(nat*) : nat
  def $twice{`n*` : nat*}(n*{n <- `n*`}) = (2 * $sum(n*{n <- `n*`}))
def $sign(int : int) : text
  def $sign{n : nat}(+ (n : nat <:> int)) = \"zero or more, then zero or less\"
  def $sign{n : nat}(- (n : nat <:> int)) = \"zero or more, then zero or less\"
",
    );
}

/// spec 016 FR1, FR2: grammars can have grammars as parameters, a range of bytes stands for each of them,
/// and a symbol that is there several times gives a sequence.
#[test]
fn grammars_are_read() {
    check(
        "
var n : nat
grammar Bbyte : nat = | 0x00 => 0 | ... | 0x02 => 2
grammar Blist(syntax X, grammar BX : X) : X* = | n:Bbyte (x:BX)^n => x^n
grammar Tword : text* = | (\"a\" | \"b\") Tword => \"a\" | eps => eps
",
        "
grammar Bbyte : nat
  prod 0x00 => 0
  prod 0x01 => 1
  prod 0x02 => 2
grammar Blist(syntax X, grammar BX : X) : X*
  prod{n : nat, `x*` : X*} {{n:Bbyte} {x:BX^n{x <- `x*`}}} => x^n{x <- `x*`}
rec {
grammar Tword : text*
  prod {({\"a\"} | {\"b\"}) {Tword}} => [\"a\"]
  prod eps => []
}
",
    );
}

/// spec 016 FR1, FR2: the size of a symbol, `||BX||`, is of the grammar that stands for `BX`, and depends on it.
#[test]
fn sizes_follow_their_grammar() {
    let name = |x: &str| ph(VarG(id(x, NO_REGION), vec![]), NO_REGION);
    let size = exp(SizeE(name("BX")), NO_REGION, nat_t(NO_REGION));
    let mut s = Subst::default();
    s.add_gram(&id("BX", NO_REGION), name("Bfunc"));
    assert!(eq_exp(&s.exp(&size), &exp(SizeE(name("Bfunc")), NO_REGION, nat_t(NO_REGION))));
    assert_eq!(free_exp(&size).gram.into_iter().collect::<Vec<_>>(), ["BX".into()]);
}

/// spec 016 FR1: a text that means nothing is refused, with the line where it does.
#[test]
fn wrong_spectec_is_refused() {
    for (text, message) in [
        ("syntax a = | A | A", "1: type error: the type contains `A` twice"),
        ("syntax a = b", "1: type error: undeclared syntax type `b`"),
        ("syntax a = nat\nsyntax a = int", "2: type error: duplicate declaration for syntax type `a`"),
        ("syntax a = ... | B", "1: type error: own type does not match type `a`"),
        ("syntax a = | A | ...", "1: type error: missing final extension to syntax type `a`"),
        ("def $f(nat) : nat\ndef $f(true) = 0", "2: type error: expression's type `bool` does not match"),
        ("def $f(nat) : nat\ndef $f(0, 1) = 0", "2: type error: too many arguments"),
        (
            "var n : nat\ndef $f(nat, nat) : nat\ndef $f(0, 0) = $f(n, 0)",
            "3: type error: definition contains indeterminate variable(s) `n`",
        ),
        ("var n : nat\ndef $f(nat) : nat*\ndef $f(n) = n*", "3: dimension error: iteration does not contain"),
        ("def $f(nat) : nat\ndef $f(0) = (", "2: syntax error"),
    ] {
        let found = read(text).expect_err(text);
        assert!(found.starts_with(message), "{found}\nfor {text}");
    }
}

fn environment(text: &str) -> Env {
    let defs = parse::script(1, text, &mut parse::Vars::default()).and_then(|defs| elab::script(&defs));
    defs.unwrap_or_else(|e| panic!("{}: {}\n{text}", e.at.left.line, e.msg)).1
}

/// The call of `$x`, a function without parameters.
fn call(x: &str) -> Exp {
    exp(CallE(id(x, NO_REGION), vec![]), NO_REGION, nat_t(NO_REGION))
}

/// What the evaluator makes of `$x`, and whether it is defined.
fn value(text: &str, x: &str, strict: bool) -> (String, bool) {
    let mut env = environment(text);
    env.strict = strict;
    let call = call(x);
    let (value, defined) = env.reduce_exp(false, &call).unwrap_or_else(|e| panic!("{}", e.msg));
    (print::exp(&value), defined)
}

/// Checks what the evaluator makes of `$x`, `$y` and so on.
fn values(text: &str, expected: &[(&str, &str)]) {
    for (x, y) in expected {
        assert_eq!(value(text, x, true), (y.to_string(), true), "${x} of\n{text}");
    }
}

/// spec 016 FR1: sequences of sequences are taken apart, and the elements of a sequence are computed one by one.
#[test]
fn sequences_are_computed() {
    values(
        "
var n : nat
syntax b = nat
def $f(nat, (b*)*) : nat*
def $f(n, eps) = n
def $f(n, (b*) (b'*)*) = b* $f(n, (b'*)*)
def $x : nat*
def $x = $f(5, (1 2) (3) (eps))
def $places(nat*, nat*) : nat*
def $places(n*, n'*) = (n*[n'])*
def $y : nat*
def $y = $places(7 8 9, 2 0)
",
        &[("x", "[1 2 3 5]"), ("y", "[9 7]")],
    );
}

/// spec 016 FR1: what is computed for each element is computed with its values. The official tool computes it with variables
/// first, and then finds that `n` and `n'` are not the same.
#[test]
fn elements_are_computed_with_their_values() {
    values(
        "
var n : nat
def $same(nat, nat) : nat
def $same(n, n) = 1
def $same(n, n') = 0
def $all(nat*, nat*) : nat*
def $all(n*, n'*) = $same(n, n')*
def $x : nat*
def $x = $all(1 2 3, 1 3 3)
",
        &[("x", "[1 0 1]")],
    );
}

/// spec 016 FR1: an optional value is taken apart, and what is computed for one is optional too.
#[test]
fn optional_values_are_computed() {
    values(
        "
var n : nat
def $next(nat?) : nat?
def $next(n?) = $(n + 1)?
def $or(nat?, nat) : nat
def $or(eps, n) = n
def $or(n, n') = n
def $x : nat?
def $x = $next(3)
def $y : nat?
def $y = $next(eps)
def $z : nat
def $z = $or(4, 5)
def $u : nat
def $u = $or(eps, 5)
",
        &[("x", "?(4)"), ("y", "?()"), ("z", "4"), ("u", "5")],
    );
}

/// spec 016 FR1: a value of a type is one of a larger type, and a case that the smaller type has not is none of its values.
#[test]
fn values_are_of_larger_types() {
    values(
        "
syntax n = nat
syntax a = | REC n | IDX n
syntax b = | REC n | IDX n | DEF n n
var tv : a
var ty : b
def $f(a, a*) : b
def $f(tv, eps) = tv
def $f(tv, tv_1 tv'*) = DEF 0 0 -- if tv = tv_1
def $f(tv, tv_1 tv'*) = $f(tv, tv'*) -- otherwise
def $small(b) : n
def $small(tv) = 1
def $small(ty) = 0
def $x : b
def $x = $f(REC 1, (IDX 0))
def $y : b
def $y = $f(REC 1, (IDX 0) (REC 1))
def $z : n
def $z = $small(DEF 1 2)
def $u : n
def $u = $small(IDX 2)
",
        &[("x", "REC_b(1)"), ("y", "DEF_b(0, 0)"), ("z", "0"), ("u", "1")],
    );
}

/// spec 016 FR1: a function that is given as an argument has its own name in a clause.
#[test]
fn functions_are_arguments() {
    values(
        "
var n : nat
def $map(def $f(nat) : nat, nat*) : nat*
def $map(def $g, eps) = eps
def $map(def $g, n n'*) = $g(n) $map($g, n'*)
def $double(nat) : nat
def $double(n) = $(2 * n)
def $x : nat*
def $x = $map($double, 1 2 3)
",
        &[("x", "[2 4 6]")],
    );
}

/// spec 016 FR1: a field is checked by its own type, and one of a record is taken, replaced and extended.
#[test]
fn records_are_computed() {
    values(
        "
syntax n = nat
syntax r = {A n, B n*}
def $x : r
def $x = {A 9, B 20 30}
def $y : n
def $y = $x.B[1]
def $z : r
def $z = $x[.B[0] = 5][.A = 1]
def $u : r
def $u = $x[.B =++ 40]
",
        &[("x", "{A 9, B [20 30]}"), ("y", "30"), ("z", "{A 1, B [5 30]}"), ("u", "{A 9, B [20 30 40]}")],
    );
}

/// spec 016 FR1: the condition of a field is about its parts, and a record that does not satisfy it is no value.
#[test]
fn fields_have_conditions() {
    let text = "syntax n = nat\nsyntax r = {A n -- if n < 5, B n}";
    let defs = parse::script(1, text, &mut parse::Vars::default()).and_then(|defs| elab::script(&defs));
    let (defs, env) = defs.unwrap_or_else(|e| panic!("{}", e.msg));
    let (TypD(r, _, insts), n) = (&defs[1].it, nat_t(NO_REGION)) else { panic!("a type") };
    let StructT(fields) = &insts[0].typ.it else { panic!("a record") };
    let number = |k: i64| exp(NumE(Num::Nat(k.into())), NO_REGION, n.clone());
    let checked = |k: i64| {
        // Neither the official tool nor the reader finds a type for the value of such a field in a text.
        let a = exp(TupE(vec![number(k)]), NO_REGION, fields[0].con.typ.clone());
        let parts = vec![(fields[0].atom.clone(), a), (fields[1].atom.clone(), number(3))];
        let record = exp(StrE(parts, false), NO_REGION, ph(VarT(r.clone(), vec![]), NO_REGION));
        let (value, _) = env.reduce_exp(false, &record).unwrap_or_else(|e| panic!("{}", e.msg));
        matches!(value.it, StrE(_, true))
    };
    assert_eq!([4, 5].map(checked), [true, false]);
}

/// spec 016 FR1: where it is open whether a clause applies, the strict evaluator goes no further; the official tool's takes a
/// later one. A sequence that is too long is left as it is.
#[test]
fn open_clauses_stop_the_strict_evaluator() {
    let text = "
syntax n = nat
def $unknown(n) : n
def $f(n) : n
def $f(n) = 1 -- if $unknown(n) = 0
def $f(n) = 2
def $x : n
def $x = $f(3)
def $y : n*
def $y = 0^5000
";
    assert_eq!(value(text, "x", false), ("2".into(), true));
    assert_eq!(value(text, "x", true), ("$f(3)".into(), true));
    assert_eq!(value(text, "y", true), ("0^5000{}".into(), true));
}

/// spec 016 FR1: a premise that is undefined leads to the next clause, as one that does not hold. The trace tells the two apart, and
/// what fails inside of a call that the premise makes is not taken for it.
#[test]
fn the_evaluator_passes_undefined_premises() {
    let text = "
syntax n = nat
def $minus(n, n) : n
def $minus(n_1, n_2) = 100 -- if n_1 = 10
def $minus(n_1, n_2) = $(n_1 - n_2) -- otherwise
def $f(n) : n
def $f(n) = 1 -- if $minus(n, 5) > 2
def $f(n) = 2 -- otherwise
def $a : n
def $a = $f(9)
def $b : n
def $b = $f(6)
def $c : n
def $c = $f(3)
";
    values(text, &[("a", "1"), ("b", "2"), ("c", "2")]);
    let clauses = |x: &str| {
        let mut env = environment(text);
        env.strict = true;
        env.trace = Some(Rc::default());
        env.reduce_exp(false, &call(x)).unwrap_or_else(|e| panic!("{}", e.msg));
        let all = env.trace.map(|t| t.outcomes.take()).unwrap_or_default();
        all.into_iter().filter(|(f, ..)| &**f == "f").map(|(_, i, what)| (i, what)).collect::<Vec<_>>()
    };
    assert_eq!(clauses("a"), [(0, Outcome::Taken)]);
    assert_eq!(clauses("b"), [(0, Outcome::False), (1, Outcome::Taken)]);
    assert_eq!(clauses("c"), [(0, Outcome::Undefined), (1, Outcome::Taken)]);
}
