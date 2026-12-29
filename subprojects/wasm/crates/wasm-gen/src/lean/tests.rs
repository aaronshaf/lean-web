//! Small texts, and what they are in Lean. That the whole language compiles, and that its functions compute what the source's own
//! evaluator does, is checked by building `Wasm.Gen`.

use super::Generated;
use crate::source::Source;

fn generate(text: &str) -> Generated {
    let source = Source::of(&[("1-test.spectec".to_string(), text.to_string())]);
    let source = source.unwrap_or_else(|e| panic!("{e}\n{text}"));
    super::generate(&source).unwrap_or_else(|e| panic!("{e:#}\n{text}"))
}

/// Checks that `text` is in Lean with each of these parts in it.
fn check(text: &str, parts: &[&str]) {
    let generated = generate(text);
    assert_eq!(generated.errors, Vec::<String>::new(), "{text}");
    let lean: String = generated.modules.into_iter().map(|(_, text)| text).collect();
    for part in parts {
        assert!(lean.contains(part.trim_matches('\n')), "{part}\nis not in\n{lean}");
    }
}

/// spec 016 FR1: a side condition is a part of the value that it is about; a family has a type for each argument.
#[test]
fn types_keep_their_side_conditions() {
    check(
        "
syntax t = | I32 | I64
syntax n = nat
syntax w(t)
syntax w(I32) = n -- if n < 10
syntax w(I64) = nat
",
        &[
            "
structure W.Only : Type where
  mk ::
  n : Nat
  h : W.Only.mk_ok n
",
            "
abbrev W.Only.mk_ok (n : Nat) : Prop :=
  n < 10
",
            "
@[reducible] def W : T → Type
  | T.I32 => W.Only
  | T.I64 => Nat
",
        ],
    );
}

/// spec 016 FR1: a clause applies where the ones before it do not, and where something is undefined there is no result: a place
/// that a sequence has not, a difference below 0, a quotient that is no number.
#[test]
fn functions_are_defined_where_their_clauses_are() {
    check(
        "
syntax n = nat
def $f(n, n*) : n
def $f(n, n_1 n'*) = n_1 -- if n < n_1
def $f(n, n_1 n'*) = $f(n, n'*) -- otherwise
def $place(n*, n) : n
def $place(n_1*, n) = n_1*[n]
def $half(n) : n
def $half(n) = $(n/2)
def $minus(n, n) : n
def $minus(n_1, n_2) = $(n_1 - n_2)
def $sum(n*) : n
def $sum(eps) = 0
def $sum(n_1 n*) = $(n_1 + $sum(n*))
",
        &[
            "
def Spec.f : Nat → List Nat → Option Nat
  | n, n_1 :: n's =>
    if n < n_1 then some n_1
    else Spec.f n n's
  | _, _ => none
",
            "
def Spec.place (n_1s : List Nat) (n : Nat) : Option Nat :=
  n_1s[n]?
",
            "
  if 2 ∣ n then some (n / 2)
  else none
",
            "
  if n_2 ≤ n_1 then some (n_1 - n_2)
  else none
",
            "
def Spec.sum : List Nat → Nat
  | [] => 0
  | n_1 :: ns => n_1 + Spec.sum ns
",
        ],
    );
}

/// spec 016 FR1: a function whose clauses do not say how to find the result is a relation between arguments and result.
#[test]
fn functions_that_only_say_what_holds_are_relations() {
    check(
        "
syntax n = nat
def $root(n) : n
def $root(n) = n' -- if n = $(n' * n')
",
        &["
inductive Spec.root : Nat → Nat → Prop where
  | clause_1 {n n' : Nat} :
      n = n' * n' →
      Spec.root n n'
"],
    );
}

/// spec 016 FR1: a rule is a constructor with its premises; one for each part of sequences needs them to be of one length; and
/// `otherwise` says that no rule before applies.
#[test]
fn rules_are_constructors() {
    check(
        "
syntax n = nat
syntax instr = | NOP | CONST n | IF instr* ELSE instr*
relation Less: |- n* : n*
rule Less: |- n_1* : n_2* -- (if n_1 < n_2)*
relation Step: instr* ~> instr*
rule Step/if: (CONST n) (IF instr_1* ELSE instr_2*) ~> instr_1* -- if n =/= 0
rule Step/else: (CONST n) (IF instr_1* ELSE instr_2*) ~> instr_2* -- otherwise
",
        &[
            "
inductive Spec.Less : List Nat → List Nat → Prop where
  | mk {n_1s n_2s : List Nat} :
      n_1s.length = n_2s.length →
      (∀ n_1 n_2, (n_1, n_2) ∈ List.zip n_1s n_2s → n_1 < n_2) →
      Spec.Less n_1s n_2s
",
            "
inductive Spec.Step.before_else_ : List Instr → Prop where
  | if_ {n : Nat} {instr_1s instr_2s : List Instr} :
      n ≠ 0 →
      Spec.Step.before_else_ [Instr.CONST n, Instr.IF_ELSE instr_1s instr_2s]
",
            "
  | else_ {n : Nat} {instr_1s instr_2s : List Instr} :
      ¬ Spec.Step.before_else_ [Instr.CONST n, Instr.IF_ELSE instr_1s instr_2s] →
      Spec.Step [Instr.CONST n, Instr.IF_ELSE instr_1s instr_2s] instr_2s
",
        ],
    );
}

/// spec 016 FR1, FR2: a production of the binary format says which bytes stand for which value.
#[test]
fn grammars_are_relations_of_bytes_and_values() {
    check(
        "
syntax N = nat
syntax n = nat
syntax el = nat
syntax byte = 0x00 | ... | 0xFF
syntax uN(N) = 0 | ... | $nat$(2^N-1)
grammar Bbyte : byte = 0x00 | ... | 0xFF
grammar BuN(N) : uN(N) =
  | n:Bbyte => n -- if $(n < 2^7) -- if $(n < 2^N)
  | n:Bbyte m:BuN(($(N-7))) => $(2^7 * m + (n - 2^7)) -- if $(n >= 2^7) -- if $(N > 7)
grammar Blist(grammar BX : el) : el* =
  | n:BuN(32) (el:BX)^n => el^n
",
        &[
            "
inductive Spec.Bbyte : List Byte → Byte → Prop where
  | mk {v : Byte} :
      Spec.Bbyte [v] v
",
            "
      7 ≤ N →
      Spec.Bbyte bs n →
      Spec.BuN (N - 7) bs_1 m →
      n.toNat ≥ 2 ^ 7 →
      N > 7 →
      Int.toNat? (((2 ^ 7 * m.toNat : Nat) : Int) + ((n.toNat : Int) - ((2 ^ 7 : Nat) : Int))) = some n_1 →
      uN.mk? N n_1 = some c →
      Spec.BuN N (bs ++ bs_1) c
",
            "
inductive Spec.Blist (BX : List Byte → El → Prop) : List Byte → List El → Prop where
  | mk {n : uN 32} {els : List El} {bs : List Byte} {bs_1s : List (List Byte)} :
      Spec.BuN 32 bs n →
      els.length = n.toNat →
      els.length = bs_1s.length →
      (∀ el bs_1, (el, bs_1) ∈ List.zip els bs_1s → BX bs_1 el) →
      Spec.Blist BX (bs ++ bs_1s.flatten) els
",
        ],
    );
}

/// spec 016 FR1: examples have the results of the source's evaluator, also where there is none.
#[test]
fn examples_have_the_evaluators_results() {
    let generated = generate("syntax n = nat\ndef $minus(n, n) : n\ndef $minus(n_1, n_2) = $(n_1 - n_2)");
    let (_, text) = generated.modules.last().unwrap();
    let mut results = [0, 0];
    for line in text.lines().filter_map(|l| l.strip_prefix("example : Spec.minus ")) {
        let words: Vec<&str> = line.split(' ').collect();
        let (a, b): (i32, i32) = (words[0].parse().unwrap(), words[1].parse().unwrap());
        let right = if a < b { "none".to_string() } else { format!("some {}", a - b) };
        assert!(line.contains(&format!("= {right} :=")), "{line}");
        results[usize::from(a < b)] += 1;
    }
    assert!(results[0] >= 5 && results[1] >= 2, "{text}");
    assert_eq!(generated.examples.not_seen, vec![]);
}

/// The arguments and the result of each example of a function.
fn examples(text: &str, function: &str) -> Vec<(String, String)> {
    let generated = generate(text);
    assert_eq!(generated.examples.not_seen, vec![], "{text}");
    let start = format!("example : Spec.{function} ");
    let lines = generated.modules.iter().flat_map(|(_, text)| text.lines());
    let calls = lines.filter_map(|l| l.strip_prefix(start.as_str())?.strip_suffix(" := by compute"));
    calls.filter_map(|l| l.split_once(" = ")).map(|(a, r)| (a.to_string(), r.to_string())).collect()
}

/// spec 016 FR1: a premise can define what the result is made of, with an equation or with a relation that says what it is.
#[test]
fn examples_compute_what_premises_define() {
    let source = "
syntax n = nat
relation Next: |- n : n
rule Next: |- n : n' -- if n' = $(n + 1)
def $twice(n) : n
def $twice(n) = $(2 * n') -- if n' = $(n + 1)
def $after(n) : n
def $after(n) = n'' -- Next: |- n : n' -- if n'' = $(n' + 1)
";
    let next = |f: fn(u32) -> u32| move |(a, r): &(String, String)| r.parse() == Ok(f(a.parse().unwrap()));
    let (twice, after) = (examples(source, "twice"), examples(source, "after"));
    assert!(twice.len() >= 3 && twice.iter().all(next(|n| 2 * (n + 1))), "{twice:?}");
    assert!(after.len() >= 3 && after.iter().all(next(|n| n + 2)), "{after:?}");
}

/// spec 016 FR1: a type that is one of Lean's own has to be defined as that is.
#[test]
fn own_types_are_what_the_source_says() {
    let source = |text: &str| Source::of(&[("1-test.spectec".into(), text.into())]).unwrap();
    assert!(super::generate(&source("syntax byte = 0x00 | ... | 0xFF")).is_ok());
    assert!(super::generate(&source("syntax byte = 0x00 | ... | 0x7F")).is_err());
}

/// spec 016 FR1: where a premise is undefined the next clause is tried, as where it does not hold. The function is written so; its
/// clauses are there one by one, with the theorem that the first one that applies gives the result; and examples show both.
#[test]
fn undefined_premises_lead_to_the_next_clause() {
    let source = "
syntax n = nat
def $minus(n, n) : n
def $minus(n_1, n_2) = $(n_1 - n_2)
def $f(n) : n
def $f(n) = 1 -- if $minus(n, 5) > 2
def $f(n) = 2 -- otherwise
def $g(n) : n
def $g(n) = $f(n)
";
    check(
        source,
        &[
            "
def Spec.f (n : Nat) : Option Nat :=
  if ∃ n_1 ∈ Spec.minus n 5, n_1 > 2 then some 1
  else some 2
",
            "
def Spec.f_tried (n : Nat) : List (Tried Nat) :=
  [
    (match Spec.minus n 5 with | some n_1 => if n_1 > 2 then .taken (some 1) else .no | none => .undefined),
    .taken (some 2)]
",
            "
theorem Spec.f_eq_first (n : Nat) : Spec.f n = firstTaken (Spec.f_tried n) := by
  tried Spec.f Spec.f_tried
",
            "
def Spec.withUndefinedPremises : List (String × List String) :=
  [(\"f\", [\"g\"])]
",
        ],
    );
    let found = examples(source, "f");
    let right = |n: u32| if n > 7 { "some 1" } else { "some 2" };
    assert!(found.iter().all(|(n, r)| r == right(n.parse().unwrap())), "{found:?}");
    // `examples` checks that each thing that can become of a clause is in one: that 5 is more than n is, and that it is not.
    assert!(found.iter().any(|(n, _)| n.parse::<u32>().unwrap() < 5), "{found:?}");
}

/// spec 016 FR1: an `or` with an undefined side is undefined, so a rule with one needs both.
#[test]
fn both_sides_of_an_or_are_defined() {
    check(
        "
syntax n = nat
def $minus(n, n) : n
def $minus(n_1, n_2) = $(n_1 - n_2)
relation R: |- n : n
rule R: |- n_1 : n_2 -- if $minus(n_1, 1) = 0 \\/ $minus(n_2, 1) = 0
",
        &["
  | mk {n_1 n_2 n n_3 : Nat} :
      Spec.minus n_1 1 = some n →
      Spec.minus n_2 1 = some n_3 →
      n = 0 ∨ n_3 = 0 →
      Spec.R n_1 n_2
"],
    );
}

/// spec 016 FR1: a function without an example that has a result stops the generator.
#[test]
fn a_function_has_an_example_with_a_result() {
    let found = generate("syntax n = nat\ndef $f(n) : n\ndef $f(n) = $(n - (n + 1))").errors;
    assert!(found.contains(&"$f has no example with a result".to_string()), "{found:?}");
}

/// spec 016 FR1: a function whose examples would let a single mistake in one of its clauses pass stops the generator.
#[test]
fn a_mistake_that_no_example_finds_is_said() {
    let errors = |text: &str| generate(text).errors.join("\n");
    assert_eq!(errors("syntax n = nat\ndef $f(n, n) : n\ndef $f(n, m) = $(2 * n + m)"), "");
    // The order of the two makes no difference.
    let same = errors(
        "syntax n = nat\ndef $f(n, n) : n\ndef $f(n, m) = $g(n, m)\ndef $g(n, n) : n\ndef $g(n, m) = $(n + m)",
    );
    assert_eq!(
        same,
        "clause 1 of f: no example finds 1 mistakes, and not 0:\n    the other order in $g(n, m)"
    );
}
