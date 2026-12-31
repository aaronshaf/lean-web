import Crypto.Test.Asn1

/-!
# Types without a value

Modules drawn at random, for the question whether a type has a value: `isEmptyType` against a search for one.
-/

namespace Crypto.Test.Asn1

open Crypto.Asn1 Crypto.Ber

/-- What draws numbers, for modules that nobody has written (Knuth's multiplier with 64 bits). -/
abbrev Draw := StateM Nat

def draw (n : Nat) : Draw Nat := modifyGet fun s =>
  let s := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
  (s / 2 ^ 33 % n, s)

/-- A set of values of whole numbers (`kind` 0), octets (1), an enumeration that can get more (2) or bits with names (3), over the numbers from 0 to 6, in which `B` is a type. -/
def drawSet (kind : Nat) : (depth : Nat) → Draw String
  | 0 => do
    let (n, m, i) := (← draw 7, ← draw 7, ← draw 7)
    if kind = 0 then return [s!"{n}", s!"{n}..MAX", s!"MIN..{n}", s!"{n}<..{m + 3}", "INCLUDES B", s!"{n}..{n + m % 3}", s!"{n} | {m}"][i]!
    else if kind = 2 then return ["a", "b", "c", "INCLUDES B"][i % 4]!
    else return [s!"SIZE ({n})", s!"SIZE ({n}..MAX)", s!"SIZE ({n} | {m})", "INCLUDES B", s!"SIZE ({n}..{n + m % 3})", s!"SIZE ({n}..{n + 2}, ..., {m})", s!"SIZE ({m})"][i]!
  | depth + 1 => do
    let (a, b) := (← drawSet kind depth, ← drawSet kind depth)
    return [s!"({a}) | ({b})", s!"({a}) ^ ({b})", s!"({a}) EXCEPT ({b})", s!"ALL EXCEPT ({a})", a, a][← draw 6]!

def drawConstraint (kind : Nat) : Draw String := do
  let (root, more) := (← drawSet kind (← draw 3), ← drawSet kind (← draw 2))
  return [s!"({root}, ...)", s!"({root}, ..., {more})", s!"({root})", s!"({root})"][← draw 4]!

/-- Types with one or two constraints, `X` and `Y`, and what both have in common, `Z`. -/
def drawModule (kind : Nat) : Draw String := do
  let of := ["INTEGER", "OCTET STRING", "E", "BIT STRING { x(0), y(2) }"][kind]!
  let some_ : Draw String := do if (← draw 2) = 0 then drawConstraint kind else return s!"{← drawConstraint kind} {← drawConstraint kind}"
  let b := (← drawConstraint kind).replace "INCLUDES B" (["1..3", "SIZE (1..3)", "a", "SIZE (1..3)"][kind]!)
  return s!"E ::= ENUMERATED \{ a, b, ..., c } B ::= {of} {b} X ::= {of} {← some_} Y ::= {of} {← some_} Z ::= X (INCLUDES Y)"

/-- spec 063 FR8: whether a type has a value is what trying all values says, in modules that a program writes: for `X`, whose last constraint can let more in than its root, and for
what `X` and `Y` have in common (X.680, 49.7 and C.6.2). -/
def empty_types_have_no_value : Bool :=
  let values (kind : Nat) : List Val := match kind with
    | 0 => (List.range 18).map fun (n : Nat) => .integer (Int.ofNat n - 3)
    | 1 => (List.range 14).map fun n => .octets ⟨Array.replicate n 0⟩
    | 2 => .unknown (.integer 9) :: ["a", "b", "c"].map .enumerated
    | _ => [[], [true], [false, false, true], [true, false, true]].map .bits
  (List.range 200).all fun i =>
    let kind := i % 4
    (specOf [withIn ((drawModule kind).run' (7 + 1000003 * i))]).any fun spec => ["X", "Z"].all fun name => match spec.type? "M" name with
      | .ok own =>
        let hasOne := (values kind).any fun value => belongs spec spec.fuel [] own value matches .ok true
        isEmptyType spec own != hasOne && (values kind).all fun value => (belongs spec spec.fuel [] own value).isOk
      | .error _ => false

#guard empty_types_have_no_value

end Crypto.Test.Asn1
