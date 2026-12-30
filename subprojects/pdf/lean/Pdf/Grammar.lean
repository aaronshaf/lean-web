/-!
# The notation of the grammars (ISO/IEC 14977)

ISO 32000-2 has the syntax of its numbers as grammars in files of their own (7.3.3, 7.3.10). `Pdf.Gen.Grammars` has them as terms of this
type, and `Grammar.Is` says which bytes each one means.
-/

namespace Pdf

inductive Grammar where
  /-- One character from the first to the last: `"1 - 9"`, `"+"`. -/
  | one (first last : Char)
  /-- `a, b` -/
  | both (a b : Grammar)
  /-- `a | b` -/
  | either (a b : Grammar)
  /-- `[a]` -/
  | optional (a : Grammar)
  /-- `{a}`: any number of them, and none too. -/
  | many (a : Grammar)
  /-- `{a}-`: at least one. -/
  | several (a : Grammar)
deriving Repr, Inhabited, DecidableEq

namespace Grammar

/-- `DecimalDigit`: a digit of an integer (7.3.3). -/
def digit : Grammar := .one '0' '9'

/-- The texts of a grammar. -/
def Is : Grammar → List UInt8 → Prop
  | .one first last, text => ∃ c, text = [c] ∧ first.toNat ≤ c.toNat ∧ c.toNat ≤ last.toNat
  | .both a b, text => ∃ first rest, text = first ++ rest ∧ a.Is first ∧ b.Is rest
  | .either a b, text => a.Is text ∨ b.Is text
  | .optional a, text => text = [] ∨ a.Is text
  | .many a, text => ∃ parts : List (List UInt8), text = parts.flatten ∧ ∀ part ∈ parts, a.Is part
  | .several a, text => ∃ parts : List (List UInt8), parts ≠ [] ∧ text = parts.flatten ∧ ∀ part ∈ parts, a.Is part

end Grammar

end Pdf
