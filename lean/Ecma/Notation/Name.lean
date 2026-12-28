/-!
# Names

Names of the specification that are only ever compared: fields and internal slots (`[[Value]]`),
enums (`~normal~`), intrinsics (`%Array.prototype%`), algorithms, nonterminals, the kinds and
methods of records.

A name is one natural number: its ASCII bytes in base 256, the first byte the most significant. The
kernel compares two names in one step (spec 011 FR14), a name keeps its number when other names are
added (spec 010 FR4), and its text can be read back, so no name table is needed.
-/

namespace Ecma

/-- A name of the specification, packed into one number. Written `n%"Value"`. -/
abbrev Name := Nat

/-- The number of the name `s`. For the elaborator and for tools; the machine only compares names. -/
def Name.ofString (s : String) : Name :=
  s.foldl (fun n c => n * 256 + c.toNat % 256) 0

/-- The bytes of a name, first byte first. -/
def Name.bytes (n : Name) : List Nat :=
  go n n []
where
  /-- `fuel` bounds the number of bytes; a number has at most as many bytes as its value. -/
  go : Nat → Nat → List Nat → List Nat
    | 0, _, acc => acc
    | fuel + 1, n, acc => if n = 0 then acc else go fuel (n / 256) (n % 256 :: acc)

/-- The text of a name, for printing. -/
def Name.toString (n : Name) : String :=
  String.ofList (n.bytes.map Char.ofNat)

/-- `n%"Value"` is the name `Value`, as a numeral. -/
syntax:max (name := nameLit) "n%" noWs str : term

macro_rules
  | `(n%$s:str) => return Lean.Syntax.mkNumLit (ToString.toString (Name.ofString s.getString))

/-- spec 010 FR4: names are natural numbers, and their text can be read back. -/
example : n%"Value" = 0x56616C7565 := rfl
/-- spec 010 FR4: names are natural numbers, and their text can be read back. -/
example : Name.toString n%"Value" = "Value" := by decide

end Ecma
