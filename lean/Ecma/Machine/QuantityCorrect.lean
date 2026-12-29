import Ecma.Machine.Eval

/-!
# A Number beside a mathematical value is the value that it has

What `isSameByValue`, `compareByValue` and `operands` do, for every Number of every model (spec 011 FR16). Two Numbers with each other, and values
that are no Numbers, are as in ECMA-262's own algorithms.
-/

namespace Ecma.Machine

open Notation

variable {M : Model}

/-- spec 011 FR16 (§5.2.6): "The extended mathematical value of _x_ is the mathematical value of _x_ for finite values, and is +∞ and -∞ for *+∞*𝔽 and
*-∞*𝔽 respectively; it is not defined for *NaN*", and "the mathematical value of *+0*𝔽 and *-0*𝔽 is the mathematical value 0". -/
theorem extendedValue_eq (x : M.Number) : extendedValue x = match M.numView x with
    | .nan => none
    | .posInf => some .posInf
    | .negInf => some .negInf
    | .negZero => some (.int 0)
    | .real q => some (.ofRat q) := by
  unfold extendedValue
  rw [M.laws.numMath_eq]
  cases M.numView x <;> rfl

/-- What a way to say that two values are the same has to say of a Number and a mathematical value: whether that is the value of the Number. -/
def ByValue (same : Value M → Value M → Bool) : Prop :=
  ∀ (x : M.Number) (b : Math), (same (.num x) (.math b) = true ↔ extendedValue x = some b) ∧ (same (.math b) (.num x) = true ↔ extendedValue x = some b)

/-- spec 011 FR16: a Number is a mathematical value when that is the value that it has. -/
theorem isSameByValue_is : ByValue (M := M) isSameByValue := by
  intro x b
  simp only [isSameByValue]
  cases extendedValue x with
  | none => simp
  | some a => simp [Math.same_iff]

/-- spec 011 FR16: a comparison with a mathematical value is one of the value that the Number has. *NaN* has none, and is less than nothing, greater
than nothing and equal to nothing. -/
theorem compareByValue_math (op : Compare) (x : M.Number) (b : Math) :
    (compareByValue op (.num x) (.math b) = match extendedValue x with
      | some a => compareValues (M := M) op (.math a) (.math b)
      | none => .ok (op == .ne)) ∧
    (compareByValue op (.math b) (.num x) = match extendedValue x with
      | some a => compareValues (M := M) op (.math b) (.math a)
      | none => .ok (op == .ne)) := by
  constructor <;> simp only [compareByValue, isMathematical] <;> cases extendedValue x <;> rfl

/-- spec 011 FR16: for finite values these are the comparisons of rational numbers. -/
theorem compareByValue_lt {x : M.Number} {a b : Math} {p q : Rat} (hx : extendedValue x = some a) (ha : a.rat? = some p) (hb : b.rat? = some q) :
    compareByValue (M := M) .lt (.num x) (.math b) = .ok (decide (p < q)) := by
  rw [(compareByValue_math .lt x b).1, hx]
  have h : compareValues (M := M) .lt (.math a) (.math b) = .ok (a.lt b) := by
    simp only [compareValues]
  exact h.trans (congrArg _ (Bool.eq_iff_iff.mpr ((Math.lt_iff ha hb).trans decide_eq_true_iff.symm)))

/-- spec 011 FR16: two Numbers with each other are as in ECMA-262: "When applied to Numbers, the operators refer to the relevant operations within
IEEE 754-2019" (§5.2.6). -/
theorem two_numbers_are_as_before (x y : M.Number) :
    isSameByValue (M := M) (.num x) (.num y) = isSame (.num x) (.num y) ∧
    (∀ op, compareByValue (M := M) op (.num x) (.num y) = compareValues op (.num x) (.num y)) ∧
    ∀ p, isOfMathematicalValues p = false → operands (M := M) p [.num x, .num y] = [.num x, .num y] := by
  refine ⟨rfl, fun _ => rfl, fun p hp => ?_⟩
  simp only [operands, hp, List.any, isMathematical, Bool.or_false, Bool.and_false]

/-- spec 011 FR16: an operator with a mathematical value among its operands has the values of all of them. -/
theorem operands_with_a_mathematical_value {p : Prim} (hp : isArithmetic p = true) (x : M.Number) (b : Math) :
    operands (M := M) p [.num x, .math b] = [asQuantity (.num x), .math b] ∧
      operands (M := M) p [.math b, .num x] = [.math b, asQuantity (.num x)] := by
  constructor <;> simp [operands, hp, isMathematical, asQuantity]

end Ecma.Machine
