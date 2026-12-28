import EcmaEngine.Gen.Unicode.Identifiers

/-!
# Code points in identifiers and white space

The three questions the lexical grammar asks of the Unicode Character Database (§5.1.5.10, §12.2, §12.7;
spec 012 FR6).
-/

namespace EcmaEngine.Unicode

/-- `true` for the ASCII letters. Bit `cp` of the number is set for each of them. -/
def isAsciiLetter (cp : Nat) : Bool := Nat.testBit 0x7fffffe07fffffe0000000000000000 cp

/-- `true` for the ASCII letters, the digits and `_`. -/
def isAsciiWord (cp : Nat) : Bool := Nat.testBit 0x7fffffe87fffffe03ff000000000000 cp

/-- "any Unicode code point with the Unicode property “ID_Start”" (§12.7). -/
def idStart (cp : Nat) : Bool :=
  match Nat.blt cp 128 with
  | true => isAsciiLetter cp
  | false => Gen.Unicode.idStart.contains cp

/-- "any Unicode code point with the Unicode property “ID_Continue”" (§12.7). -/
def idContinue (cp : Nat) : Bool :=
  match Nat.blt cp 128 with
  | true => isAsciiWord cp
  | false => Gen.Unicode.idContinue.contains cp

/-- "any code point in general category “Space_Separator”" (§12.2, `<USP>`). -/
def spaceSeparator (cp : Nat) : Bool := Gen.Unicode.spaceSeparator.contains cp

/-- spec 012 FR6: the tables are search trees, so a lookup finds what is in them. -/
theorem tables_ordered : Gen.Unicode.idStart.ordered 0 0x10FFFF = true ∧
    Gen.Unicode.idContinue.ordered 0 0x10FFFF = true ∧
    Gen.Unicode.spaceSeparator.ordered 0 0x10FFFF = true := by
  decide +kernel

/-- spec 012 FR6: the shortcuts for ASCII say what the database says. -/
theorem idStart_eq (cp : Nat) : idStart cp = Gen.Unicode.idStart.contains cp := by
  have h : ∀ n < 128, isAsciiLetter n = Gen.Unicode.idStart.contains n := by decide +kernel
  unfold idStart
  split
  · next hlt => exact h cp (by simpa [Nat.blt_eq] using hlt)
  · rfl

/-- spec 012 FR6: the shortcuts for ASCII say what the database says. -/
theorem idContinue_eq (cp : Nat) : idContinue cp = Gen.Unicode.idContinue.contains cp := by
  have h : ∀ n < 128, isAsciiWord n = Gen.Unicode.idContinue.contains n := by decide +kernel
  unfold idContinue
  split
  · next hlt => exact h cp (by simpa [Nat.blt_eq] using hlt)
  · rfl

example : idStart 0x61 = true ∧ idStart 0x30 = false ∧ idStart 0x24 = false := by decide
example : idContinue 0x30 = true ∧ idContinue 0x5F = true ∧ idContinue 0x2D = false := by decide
example : idStart 0x1D49C = true ∧ idStart 0x200C = false ∧ idContinue 0x200C = true := by decide
example : spaceSeparator 0x20 = true ∧ spaceSeparator 0x3000 = true ∧ spaceSeparator 0x9 = false := by
  decide

end EcmaEngine.Unicode
