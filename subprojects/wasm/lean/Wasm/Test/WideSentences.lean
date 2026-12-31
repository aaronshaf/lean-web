import Wasm.Integers
import Wasm.Test.Examples
import Wasm.Test.Runs

/-!
# What the overview of wide arithmetic says in words

The proposal's formulas are in the core's source (`proposals.txt`), and its overview says what they are about: a number of 128 bits in two halves, the low one first. These are its sentences, held to the
functions for all numbers (spec 016 FR1, FR4).
-/

namespace Wasm.Sentences

open Integers

/-- The number of 128 bits whose halves these are, the low one first. -/
def joined (low high : BitVec 64) : BitVec 128 := high ++ low

theorem joined_or (low high : BitVec 64) : low.setWidth 128 ||| high.setWidth 128 <<< 64 = joined low high := by
  apply BitVec.eq_of_getLsbD_eq
  intro i small
  simp only [joined, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append]
  by_cases h : i < 64
  · simp [h, small]
  · simp [h, small, BitVec.getLsbD_of_ge low i (by omega), show i - 64 < 128 by omega]

/-- The two halves of a number, and nothing else, make it. -/
theorem halves (v : BitVec 128) : joined (v.setWidth 64) ((v >>> 64).setWidth 64) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i small
  simp only [joined, BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  by_cases h : i < 64
  · simp [h]
  · simp [h, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]

theorem joined_toNat (low high : BitVec 64) : (joined low high).toNat = high.toNat * 2 ^ 64 + low.toNat := by
  rw [joined, BitVec.toNat_append, Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt low.isLt]

theorem sixty_four : uN.mk? 128 (Spec.sizenn .I64) = some (BitVec.ofNat 128 64) := rfl

/-- The steps of the function, for every width: the kernel must not count to 128 to see them. -/
theorem iconcat_steps (N : Nat) (low high : BitVec 64) : Spec.iconcat_ .I64 N low high = (Spec.extend__ 64 N .U low).bind fun i => (Spec.extend__ 64 N .U high).bind fun j =>
    (uN.mk? N 64).bind fun c => (Spec.ishl_ N j c).bind fun k => Spec.ior_ N i k := rfl

theorem iconcat (low high : BitVec 64) : Spec.iconcat_ .I64 128 low high = some (joined low high) := by
  rw [iconcat_steps, (extend__ (N := 64) (by decide) (by decide) low).1, (extend__ (N := 64) (by decide) (by decide) high).1, show uN.mk? 128 64 = some (BitVec.ofNat 128 64) from rfl,
    Option.bind_some, Option.bind_some, Option.bind_some, ishl_ (N := 128) (by decide), Option.bind_some, ior_, show (BitVec.ofNat 128 64).toNat % 128 = 64 from rfl, joined_or]

theorem isplit (v : BitVec 128) : Spec.isplit_ .I64 128 v = some (v.setWidth 64, (v >>> 64).setWidth 64) := by
  have unfolded : Spec.isplit_ .I64 128 v = (uN.mk? 128 (Spec.sizenn .I64)).bind fun c => (Spec.ishr_ 128 .U v c).bind fun i =>
      some (Spec.wrap__ 128 64 v, Spec.wrap__ 128 64 i) := rfl
  rw [unfolded, sixty_four, Option.bind_some, ishr_u (N := 128) (by decide), Option.bind_some, wrap__, wrap__, show (BitVec.ofNat 128 64).toNat % 128 = 64 from rfl]

theorem sum (N : Nat) (a b : iN N) : Spec.iadd_ N a b = a + b := by
  apply BitVec.eq_of_toNat_eq; simp [Spec.iadd_, BitVec.toNat_add]

theorem product (N : Nat) (a b : iN N) : Spec.imul_ N a b = a * b := by
  apply BitVec.eq_of_toNat_eq; simp [Spec.imul_, BitVec.toNat_mul]

theorem difference (N : Nat) (a b : iN N) : Spec.isub_ N a b = some (a - b) := by
  have ha := a.isLt; have hb := b.isLt
  have whole : ((2 ^ N + a.toNat : Nat) : Int) - (b.toNat : Int) = ((2 ^ N + a.toNat - b.toNat : Nat) : Int) := by omega
  have value : Int.toNat? (Int.tmod (((2 ^ N + a.toNat : Nat) : Int) - (b.toNat : Int)) ((2 ^ N : Nat) : Int)) = some ((2 ^ N + a.toNat - b.toNat) % 2 ^ N) := by
    rw [whole, ← Int.ofNat_tmod]; rfl
  simp only [Spec.isub_, value, Option.bind_eq_bind, Option.bind_some]
  exact uN.mk?_eq_some.mpr (by rw [BitVec.toNat_sub]; congr 1; omega)

/-- The steps of the two operators on halves, with the one on whole numbers in between. -/
theorem wideop (op : Wideop_ .I64) (a_low a_high b_low b_high : BitVec 64) : Spec.wideop__ .I64 op a_low a_high b_low b_high =
    (Spec.wideop_ .I64 128 op (joined a_low a_high) (joined b_low b_high)).bind (Spec.isplit_ .I64 128) := by
  have steps : ∀ (f : BitVec 64 → BitVec 64 → Option (BitVec 128)) (g : BitVec 128 → BitVec 128 → Option (BitVec 128)) (h : BitVec 128 → Option (BitVec 64 × BitVec 64)),
      f a_low a_high = some (joined a_low a_high) → f b_low b_high = some (joined b_low b_high) →
      ((f a_low a_high).bind fun i => (f b_low b_high).bind fun j => (g i j).bind fun k => h k) = (g (joined a_low a_high) (joined b_low b_high)).bind h := by
    intro f g h one two; rw [one, two]; rfl
  exact steps (Spec.iconcat_ .I64 128) (Spec.wideop_ .I64 128 op) (Spec.isplit_ .I64 128) (iconcat ..) (iconcat ..)

/-- spec 016 FR4: the four operands are the low and the high 64 bits of the left side and of the right side, the results are those of the sum, and "the semantics of add/sub are the same as their 64-bit
equivalents except that they work at the level of 128-bits instead of 64-bits". -/
theorem wide_addition (a_low a_high b_low b_high : BitVec 64) : ∃ low high : BitVec 64, Spec.wideop__ .I64 (.ADD128 rfl) a_low a_high b_low b_high = some (low, high) ∧
    joined low high = joined a_low a_high + joined b_low b_high := by
  have whole : Spec.wideop_ .I64 128 (.ADD128 rfl) (joined a_low a_high) (joined b_low b_high) = some (Spec.iadd_ 128 (joined a_low a_high) (joined b_low b_high)) := rfl
  refine ⟨_, _, ?_, halves _⟩
  rw [wideop, whole, sum, Option.bind_some, isplit]

/-- spec 016 FR4: and those of the difference. -/
theorem wide_subtraction (a_low a_high b_low b_high : BitVec 64) : ∃ low high : BitVec 64, Spec.wideop__ .I64 (.SUB128 rfl) a_low a_high b_low b_high = some (low, high) ∧
    joined low high = joined a_low a_high - joined b_low b_high := by
  have whole : Spec.wideop_ .I64 128 (.SUB128 rfl) (joined a_low a_high) (joined b_low b_high) = Spec.isub_ 128 (joined a_low a_high) (joined b_low b_high) := rfl
  refine ⟨_, _, ?_, halves _⟩
  rw [wideop, whole, difference, Option.bind_some, isplit]

theorem extwideop (sx : Sx) (a b : BitVec 64) : Spec.extwideop__ .I64 (.MUL_WIDE sx rfl) a b =
    (Spec.extend__ 64 128 sx a).bind fun i => (Spec.extend__ 64 128 sx b).bind fun j => Spec.isplit_ .I64 128 (Spec.imul_ 128 i j) := rfl

theorem small_product {x y : Int} (hx : -2 ^ 63 ≤ x ∧ x < 2 ^ 63) (hy : -2 ^ 63 ≤ y ∧ y < 2 ^ 63) : (x * y).natAbs ≤ 2 ^ 126 := by
  rw [Int.natAbs_mul, show (2 : Nat) ^ 126 = 2 ^ 63 * 2 ^ 63 from rfl]
  exact Nat.mul_le_mul (by omega) (by omega)

/-- spec 016 FR4: "The i64.mul_wide_{s,u} instructions perform a multiplication of two 64-bit operands and return the 128-bit result as two i64 values": the whole product, of the numbers with their signs
or without. -/
theorem wide_multiplication (a b : BitVec 64) :
    (∃ low high : BitVec 64, Spec.extwideop__ .I64 (.MUL_WIDE .S rfl) a b = some (low, high) ∧ (joined low high).toInt = a.toInt * b.toInt) ∧
    ∃ low high : BitVec 64, Spec.extwideop__ .I64 (.MUL_WIDE .U rfl) a b = some (low, high) ∧ (joined low high).toNat = a.toNat * b.toNat := by
  constructor
  · refine ⟨_, _, by rw [extwideop, (extend__ (N := 64) (by decide) (by decide) a).2, (extend__ (N := 64) (by decide) (by decide) b).2, Option.bind_some, Option.bind_some, product, isplit], ?_⟩
    rw [halves, BitVec.toInt_mul, BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_signExtend_of_le (by decide)]
    have := small_product ⟨a.le_toInt, a.toInt_lt⟩ ⟨b.le_toInt, b.toInt_lt⟩
    generalize a.toInt * b.toInt = p at this
    exact Int.bmod_eq_of_le (by omega) (by omega)
  · refine ⟨_, _, by rw [extwideop, (extend__ (N := 64) (by decide) (by decide) a).1, (extend__ (N := 64) (by decide) (by decide) b).1, Option.bind_some, Option.bind_some, product, isplit], ?_⟩
    rw [halves, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    have ha := a.isLt; have hb := b.isLt
    have := Nat.mul_lt_mul_of_lt_of_lt ha hb
    generalize a.toNat = x at *; generalize b.toNat = y at *
    rw [Nat.mod_eq_of_lt (show x < 2 ^ 128 by omega), Nat.mod_eq_of_lt (show y < 2 ^ 128 by omega)]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_eq this rfl)

/-- spec 016 FR4: the example of the overview: with "constant 0 upper bits", "the overflow flag, the second result, is guaranteed to be either 0 or 1 depending on whether overflow occurred". -/
theorem overflow_flag (a b : BitVec 64) : ∃ low high : BitVec 64, Spec.wideop__ .I64 (.ADD128 rfl) a (0#64) b (0#64) = some (low, high) ∧ low = a + b ∧
    high = if 2 ^ 64 ≤ a.toNat + b.toNat then 1#64 else 0#64 := by
  obtain ⟨low, high, e, whole⟩ := wide_addition a (0#64) b (0#64)
  have ha := a.isLt; have hb := b.isLt; have hl := low.isLt; have hh := high.isLt
  have numbers := congrArg BitVec.toNat whole
  rw [BitVec.toNat_add, joined_toNat, joined_toNat, joined_toNat, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_mul, Nat.zero_add, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at numbers
  refine ⟨low, high, e, BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add]; omega), BitVec.eq_of_toNat_eq ?_⟩
  split <;> simp only [BitVec.toNat_ofNat] <;> omega

/-- spec 016 FR4: the overview's module, with an addition that overflows and one that does not. -/
def overflowing_add : Bool :=
  let called (a b : BitVec 64) : Option (List Val) := do
    let m ← (Text.parse Examples.overflowingAdd { wideArithmetic := true }).toOption
    let (i, c) ← (Machine.instantiate .deterministic {} m []).toOption
    let .done s _ := Machine.run .deterministic Machine.first 100 c | none
    let .done _ (.values vs) := Machine.run .deterministic Machine.first 100 (← Machine.callExport s i "f" [.CONST .I64 a, .CONST .I64 b]) | none
    some vs
  called 7 8 = some [.CONST .I64 (15 : BitVec 64), .CONST .I64 (0 : BitVec 64)] ∧ called (BitVec.ofNat 64 (2 ^ 64 - 1)) 2 = some [.CONST .I64 (1 : BitVec 64), .CONST .I64 (1 : BitVec 64)]

#guard overflowing_add

end Wasm.Sentences
