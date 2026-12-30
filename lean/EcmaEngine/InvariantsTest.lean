import Ecma.Invariants

/-!
# The rules of §6.1.7.3 refuse what breaks them

`Ecma.Invariants` has each invariant of the essential internal methods as a rule about a call and those before it. Here is a history of an ordinary object
that keeps all of them, and for each rule one that breaks this rule and no other.
-/

namespace EcmaEngine.InvariantsTest

open Ecma.Invariants

/-- Keys and values are numbers here, and *undefined* is 0. -/
abbrev Call := Observation Nat Nat

/-- The rules that a history breaks, by their places in `rules`. -/
def broken (history : List Call) : List Nat :=
  go (rules (K := Nat) (V := Nat) 0) 0
where
  go : List (Rule Nat Nat) → Nat → List Nat
    | [], _ => []
    | r :: rs, i => if keeps r history then go rs (i + 1) else i :: go rs (i + 1)

/-- An ordinary object gets another prototype and a property, which changes, goes and comes back for good. Then the object cannot be extended any more. -/
def ordinary : List Call := [.isExtensible true, .getPrototypeOf (some 5), .setPrototypeOf (some 6) true, .getPrototypeOf (some 6), .getOwnProperty 1 none,
  .defineOwnProperty 1 { value := some 7, writable := some true, configurable := some true } true, .getOwnProperty 1 (some (.data 7 true false true)), .set 1 8 true,
  .getOwnProperty 1 (some (.data 8 true false true)), .delete 1 true, .getOwnProperty 1 none, .hasProperty 1 false, .defineOwnProperty 1 { value := some 9 } true,
  .getOwnProperty 1 (some (.data 9 false false false)), .get 1 9, .set 1 8 false, .defineOwnProperty 1 { value := some 9 } true,
  .defineOwnProperty 1 { value := some 8 } false, .delete 1 false, .hasProperty 1 true, .preventExtensions true, .isExtensible false, .setPrototypeOf (some 6) true,
  .setPrototypeOf (some 5) false, .getPrototypeOf (some 6), .getOwnProperty 2 none, .defineOwnProperty 2 {} false, .getOwnProperty 2 none, .ownPropertyKeys [1]]

/-- A property that is there for good, and one that cannot be written either. -/
def fixed : Call := .getOwnProperty 1 (some (.data 7 true true false))
def constant : Call := .getOwnProperty 1 (some (.data 7 false true false))

/-- Histories that break one rule each, in the order of `rules`. -/
def wrong : List (List Call) := [
  [.preventExtensions true, .getPrototypeOf (some 5), .getPrototypeOf (some 6)],
  [.preventExtensions true, .getPrototypeOf (some 5), .setPrototypeOf (some 6) true],
  [.isExtensible false, .isExtensible true],
  [.preventExtensions true, .isExtensible true],
  [constant, .getOwnProperty 1 (some (.data 8 false true false))],
  [fixed, .getOwnProperty 1 (some (.data 7 true false false))],
  [constant, fixed],
  [.preventExtensions true, .getOwnProperty 1 none, .getOwnProperty 1 (some (.data 7 true true true))],
  [constant, .defineOwnProperty 1 { value := some 8 } true],
  [.preventExtensions true, .getOwnProperty 1 none, .defineOwnProperty 1 { value := some 8 } true],
  [fixed, .hasProperty 1 false],
  [constant, .get 1 8],
  [.getOwnProperty 1 (some (.accessor 0 5 true false)), .get 1 8],
  [constant, .set 1 8 true],
  [.getOwnProperty 1 (some (.accessor 5 0 true false)), .set 1 8 true],
  [fixed, .delete 1 true],
  [.ownPropertyKeys [1, 2, 1]],
  [fixed, .ownPropertyKeys [2]],
  [.preventExtensions true, .getOwnProperty 1 none, .ownPropertyKeys [1]]]

/-- spec 010 FR12, spec 005 FR13 (§6.1.7.3): each of the 19 rules refuses a history that no other rule refuses, and an ordinary object keeps all. A property that is there for good is not
deleted either: that breaks the rule about its attributes. -/
theorem every_rule_is_needed : broken ordinary = [] ∧ wrong.map broken = (List.range 19).map ([·]) ∧ (rules (K := Nat) (V := Nat) 0).length = 19 ∧
    broken [fixed, .getOwnProperty 1 none] = [5] := by
  decide +kernel

end EcmaEngine.InvariantsTest
