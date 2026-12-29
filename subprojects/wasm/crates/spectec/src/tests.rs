//! Small texts and what they mean. That the whole source of the core specification means what the
//! official tool says is checked by `cargo xtask gen --check`.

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
