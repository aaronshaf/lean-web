import Ecma.Utf16

/-!
# The order of Strings in a language

String.prototype.localeCompare (§22.1.3.12) compares two Strings by "an implementation-defined locale-sensitive" order. The
engines ask ICU, whose order for English is the root collation of Unicode's CLDR: first the characters without their case, then
the length, then case, small letters first. Here is that order for ASCII text. For other text it is not known: the whole
collation is a table of its own, and comes with ECMA-402.
-/

namespace EcmaEngine.Unicode

open Ecma

/-- The ASCII characters that take part in a comparison, in their order: white space, punctuation, symbols, digits, letters. The
control characters that are not here are passed over. -/
def asciiOrder : List Nat :=
  [9, 10, 11, 12, 13] ++ u%" _-,;:!?.'\"()[]{}@*/\\&#%`^+<=>|~$0123456789abcdefghijklmnopqrstuvwxyz".units

/-- The place of a character in the order, and whether it is a capital letter. -/
def asciiWeight (c : Nat) : Option (Nat × Nat) :=
  let capital := Nat.ble 65 c && Nat.ble c 90
  (asciiOrder.idxOf? (match capital with
    | true => c + 32
    | false => c)).map fun i => (i, match capital with
      | true => 1
      | false => 0)

/-- Lexicographic order: -1, 0 or 1. -/
def lexicographic : List Nat → List Nat → Int
  | [], [] => 0
  | [], _ :: _ => -1
  | _ :: _, [] => 1
  | a :: as, b :: bs => match Nat.blt a b, Nat.blt b a with
    | true, _ => -1
    | false, true => 1
    | false, false => lexicographic as bs

/-- How two Strings with these code units compare: -1, 0 or 1, as V8 answers. `none` when one has other characters. -/
def compareAscii (s t : List Nat) : Option Int :=
  match s.mapM asciiWeight, t.mapM asciiWeight with
  | some s, some t => match lexicographic (s.map (·.1)) (t.map (·.1)) with
    | 0 => some (lexicographic (s.map (·.2)) (t.map (·.2)))
    | d => some d
  | _, _ => none

/-- spec 012 FR4: case counts last, a prefix comes first, punctuation comes before digits and letters. -/
theorem compareAscii_as_icu :
    compareAscii (u%"a").units (u%"B").units = some (-1) ∧ compareAscii (u%"a").units (u%"A").units = some (-1) ∧ compareAscii (u%"Ab").units (u%"aa").units = some 1 ∧
    compareAscii (u%"re").units (u%"RED").units = some (-1) ∧ compareAscii (u%"a-b").units (u%"ab").units = some (-1) ∧ compareAscii (u%"$1").units (u%"10").units = some (-1) ∧
    compareAscii (u%"").units (u%"").units = some 0 ∧ compareAscii (u%"a").units (u%"é").units = none := by
  decide +kernel

end EcmaEngine.Unicode
