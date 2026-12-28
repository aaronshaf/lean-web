import EcmaEngine.BigIntCorrect
import EcmaEngine.Binary64.Decimal

/-!
# Decimal numbers with any exponent

A mathematical value that is rational is written out, or kept as a factor and a power of 10 (`Ecma.RealTerm.decimal`, spec 011 FR8).
These theorems say what the primitives give that a decimal number goes through, from its digits to its Number (§7.1.4.1.2, §7.1.4.1.3,
§12.9.3.2): the same for both, for every number and every exponent, in the words of the text. Each of them answers; only a sum with more
digits than a String can have stops the run.

After each statement come implementations that it refuses (spec 005 FR13).
-/

namespace EcmaEngine.DecimalCorrect

open Ecma Ecma.Machine Ecma.Machine.Prim EcmaEngine.Binary64
open EcmaEngine.BigIntCorrect (Primitive givesUp)

variable {M : Model}

/-- The rational number that a mathematical value is. A factor is not 0: that would be a second way to keep 0, which no primitive
makes. -/
def valueOf? : Value M → Option Rat
  | .math a => a.rat?
  | .real (.decimal q e) => if q = 0 then none else some (q * 10 ^ e)
  | _ => none

/-- For these arguments `f` gives the mathematical value `r`. -/
def Answers (f : Primitive M) (args : List (Value M)) (r : Rat) : Prop :=
  ∀ (E : Env M) (σ : M.Store), ∃ v, f E args σ = .ok v σ ∧ valueOf? v = some r

theorem valueOf?_scaledTen (q : Rat) (e : Int) : valueOf? (scaledTen q e : Value M) = some (q * 10 ^ e) := by
  unfold scaledTen
  split
  · next h => rw [of_decide_eq_true h, Rat.zero_mul]; rfl
  · next h => exact ite_eq_right (of_decide_eq_false h)

theorem kept {q x : Rat} {e : Int} (h : valueOf? (.real (.decimal q e) : Value M) = some x) : q ≠ 0 ∧ q * 10 ^ e = x := by
  have h : (if q = 0 then none else some (q * 10 ^ e)) = some x := h
  split at h
  · cases h
  · next h0 => exact ⟨h0, Option.some.inj h⟩

/-- What gives a mathematical value gives the one that the theorems of `Math` say. -/
theorem defined_answers {x : Option Math} {r : Rat} (h : x.bind Math.rat? = some r) (σ : M.Store) :
    ∃ v, (defined x σ : Res M (Value M)) = .ok v σ ∧ valueOf? v = some r := by
  cases x with
  | none => cases h
  | some x => exact ⟨.math x, rfl, h⟩

/-! ## Powers of 10, products and sums (§5.2.6) -/

/-- "10 ^ _e_", for every integer _e_. -/
def PowersOfTen (f : Primitive M) : Prop := ∀ e : Int, Answers f [.math (.int 10), .math (.int e)] (10 ^ e)

/-- spec 012 FR4, spec 011 FR2, FR8 (§7.1.4.1.2): every power of 10 is there, however large its exponent is. -/
theorem powers_of_ten (hb : 4 * writtenTens ≤ 2 * M.limits.bigIntBits) : PowersOfTen (run (M := M) .pow) := by
  intro e E σ
  suffices h : ∃ v, Prim.pow E [.math (.int 10), .math (.int e)] σ = .ok v σ ∧ valueOf? v = some (10 ^ e) from h
  unfold Prim.pow
  simp only [show Math.same (.int 10) (.int 10) = true from rfl, Bool.true_and]
  cases hw : Nat.blt writtenTens e.natAbs with
  | true => exact ⟨_, rfl, by rw [valueOf?_scaledTen, Rat.one_mul]⟩
  | false =>
    have hw : e.natAbs ≤ writtenTens := by rw [← Bool.not_eq_true, Nat.blt_eq] at hw; omega
    have hble : Nat.ble (powerBits (.int 10) e) (2 * M.limits.bigIntBits) = true := by
      rw [Nat.ble_eq, show powerBits (.int 10) e = 4 * e.natAbs from rfl]; omega
    simp only [hble]
    exact defined_answers (Math.rat?_pow (x := .int 10) (p := 10) rfl (.inl (by decide))) σ

/-- "_a_ × _b_". -/
def Products (f : Primitive M) : Prop :=
  ∀ (a b : Value M) (p q : Rat), valueOf? a = some p → valueOf? b = some q → Answers f [a, b] (p * q)

/-- spec 012 FR4, spec 011 FR2, FR8 (§7.1.4.1.2): the product of any two rational numbers. -/
theorem products : Products (run (M := M) .mul) := by
  intro a b p q ha hb E σ
  suffices h : ∃ v, Prim.mul E [a, b] σ = .ok v σ ∧ valueOf? v = some (p * q) from h
  cases a with
  | math a => cases b with
    | math b => exact defined_answers (Math.rat?_mul (x := a) (y := b) ha hb) σ
    | real y => cases y with
      | decimal r e =>
        have ha : a.rat? = some p := ha
        simp only [Prim.mul, ha]
        exact ⟨_, rfl, by rw [valueOf?_scaledTen, ← (kept hb).2, Rat.mul_assoc]⟩
      | _ => cases hb
    | _ => cases hb
  | real x => cases x with
    | decimal r e => cases b with
      | math b =>
        have hb : b.rat? = some q := hb
        simp only [Prim.mul, hb]
        exact ⟨_, rfl, by rw [valueOf?_scaledTen, ← (kept ha).2, Rat.mul_assoc, Rat.mul_comm]⟩
      | real y => cases y with
        | decimal s d =>
          refine ⟨_, rfl, ?_⟩
          rw [valueOf?_scaledTen, ← (kept ha).2, ← (kept hb).2, ten_add]
          congr 1
          grind
        | _ => cases hb
      | _ => cases hb
    | _ => cases ha
  | _ => cases ha

/-- Whether a value is written out. -/
def IsWritten (v : Value M) : Prop := ∃ a, v = .math a

/-- How many digits a value has at least, on one side of the point, that are not written out. -/
def digitsKept : Value M → Nat
  | .real (.decimal _ e) => e.natAbs
  | _ => 0

/-- "_a_ + _b_", where one of them is written out: the text adds the digits behind a point to those in front of it, or the first digit to
the others. All digits of the sum are written out, so there is a limit, that of a String. -/
def Sums (f : Primitive M) : Prop :=
  ∀ (a b : Value M) (p q : Rat), valueOf? a = some p → valueOf? b = some q → IsWritten a ∨ IsWritten b →
    if digitsKept a + digitsKept b ≤ M.limits.stringLength then Answers f [a, b] (p + q)
    else ∀ (E : Env M) (σ : M.Store), f E [a, b] σ = .fail (.limit n%"String length") σ

theorem addDecimal_spec (p q : Rat) (e : Int) (σ : M.Store) :
    if e.natAbs ≤ M.limits.stringLength then ∃ v, addDecimal p q e σ = .ok v σ ∧ valueOf? v = some (p + q * 10 ^ e)
    else addDecimal p q e σ = .fail (.limit n%"String length") σ := by
  unfold addDecimal
  split
  · next h =>
    rw [Nat.ble_eq_true_of_le h]
    cases e with
    | ofNat e => exact ⟨_, rfl, Math.rat?_ofRat _⟩
    | negSucc n =>
      refine ⟨_, rfl, ?_⟩
      rw [valueOf?_scaledTen, Rat.add_mul, Rat.mul_assoc]
      congr 2
      have hp : (10 : Rat) ^ (n + 1) = 10 ^ ((n + 1 : Nat) : Int) := (Rat.zpow_natCast _ _).symm
      rw [hp, ← ten_add, show ((n + 1 : Nat) : Int) + Int.negSucc n = 0 by omega, Rat.zpow_zero, Rat.mul_one]
  · next h =>
    rw [show Nat.ble e.natAbs M.limits.stringLength = false by rw [← Bool.not_eq_true, Nat.ble_eq]; exact h]

/-- spec 012 FR4, spec 011 FR2, FR8 (§7.1.4.1.2, §12.9.3.2): the sum of two rational numbers, one of them written out. The limit is that of
Strings, so a number can have as many digits as a program can write. -/
theorem sums : Sums (run (M := M) .add) := by
  intro a b p q ha hb hw
  cases a with
  | math a => cases b with
    | math b => exact ite_eq_left (Nat.zero_le _) ▸ fun E σ => defined_answers (Math.rat?_add (x := a) (y := b) ha hb) σ
    | real y => cases y with
      | decimal r e =>
        have ha : a.rat? = some p := ha
        have hs : ∀ (E : Env M) (σ : M.Store), run .add E [.math a, .real (.decimal r e)] σ = addDecimal p r e σ := fun E σ => by
          suffices h : Prim.add E [.math a, .real (.decimal r e)] σ = addDecimal p r e σ from h
          simp only [Prim.add, ha]
        show if 0 + e.natAbs ≤ _ then _ else _
        rw [Nat.zero_add, ← (kept hb).2]
        split
        · next h => exact fun E σ => by have := addDecimal_spec p r e σ; simp only [h, ite_true] at this; rw [hs]; exact this
        · next h => exact fun E σ => by have := addDecimal_spec p r e σ; simp only [h, ite_false] at this; rw [hs]; exact this
      | _ => cases hb
    | _ => cases hb
  | real x => cases x with
    | decimal r e => cases b with
      | math b =>
        have hb : b.rat? = some q := hb
        have hs : ∀ (E : Env M) (σ : M.Store), run .add E [.real (.decimal r e), .math b] σ = addDecimal q r e σ := fun E σ => by
          suffices h : Prim.add E [.real (.decimal r e), .math b] σ = addDecimal q r e σ from h
          simp only [Prim.add, hb]
        show if e.natAbs + 0 ≤ _ then _ else _
        rw [Nat.add_zero, ← (kept ha).2, Rat.add_comm]
        split
        · next h => exact fun E σ => by have := addDecimal_spec q r e σ; simp only [h, ite_true] at this; rw [hs]; exact this
        · next h => exact fun E σ => by have := addDecimal_spec q r e σ; simp only [h, ite_false] at this; rw [hs]; exact this
      | _ => rcases hw with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    | _ => cases ha
  | _ => cases ha

/-- spec 011 FR8: in every profile the powers of 10 that are written out fit into the largest number that arithmetic writes out. -/
theorem profiles_write_out_powers : ∀ p ∈ Profile.all, 4 * writtenTens ≤ 2 * p.2.limits.bigIntBits := by decide

/-- `pow` as it was: every power is written out, or has too many bits. -/
def powWrittenOut : Primitive M := fun _ args σ =>
  match args with
  | [.math a, .math (.int e)] => match Nat.ble (powerBits a e) (2 * M.limits.bigIntBits) with
    | true => defined (a.pow e) σ
    | false => largePower a e σ
  | _ => badArgs σ

/-- `mul` as it was: a product with what is not written out was not computed. -/
def mulWrittenOut : Primitive M := fun _ args σ =>
  match args with
  | [.math a, .math b] => defined (a.mul b) σ
  | args => realArith .mul args σ

/-- `add` with the limit of BigInts, which is far below that of Strings in two profiles. -/
def addAsBigInt : Primitive M := fun E args σ =>
  match args with
  | [_, .real (.decimal _ e)] => match Nat.ble (powerBits (.int 10) e) (2 * M.limits.bigIntBits) with
    | true => run .add E args σ
    | false => .fail (.limit n%"digits of a number") σ
  | args => run .add E args σ

/-- spec 005 FR13, spec 012 FR4: these statements refuse the primitives that there were before, and ones that never answer. -/
theorem not_arithmetic : ¬ PowersOfTen (powWrittenOut (M := M)) ∧ ¬ PowersOfTen (givesUp (M := M)) ∧
    ¬ Products (mulWrittenOut (M := M)) ∧ ¬ Products (givesUp (M := M)) ∧
    ¬ Sums (addAsBigInt (M := EcmaEngine.model .spidermonkey)) ∧ ¬ Sums (givesUp (M := M)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨v, hv, _⟩ := h (M.limits.bigIntBits + 1 : Nat) PrimResult.env M.empty
    have : Nat.ble (powerBits (.int 10) ((M.limits.bigIntBits + 1 : Nat) : Int)) (2 * M.limits.bigIntBits) = false := by
      rw [← Bool.not_eq_true, Nat.ble_eq, show powerBits (.int 10) ((M.limits.bigIntBits + 1 : Nat) : Int) = 4 * (M.limits.bigIntBits + 1) from rfl]
      omega
    unfold powWrittenOut at hv
    simp only [this] at hv
    cases hv
  · obtain ⟨v, hv, _⟩ := h 0 PrimResult.env M.empty
    cases hv
  · obtain ⟨v, hv, hx⟩ := h (.math (.int 1)) (.real (.decimal 1 1)) 1 (1 * 10 ^ (1 : Int)) rfl rfl PrimResult.env M.empty
    cases hv
    cases hx
  · obtain ⟨v, hv, _⟩ := h (.math (.int 1)) (.math (.int 1)) 1 1 rfl rfl PrimResult.env M.empty
    cases hv
  · have := h (.math (.int 0)) (.real (.decimal 1 (-530000))) 0 (1 * 10 ^ (-530000 : Int)) rfl rfl (.inl ⟨_, rfl⟩)
    have hs : digitsKept (.math (.int 0) : Value (EcmaEngine.model .spidermonkey)) + digitsKept (.real (.decimal 1 (-530000)) :
        Value (EcmaEngine.model .spidermonkey)) ≤ (EcmaEngine.model .spidermonkey).limits.stringLength := by decide
    simp only [hs, ite_true] at this
    obtain ⟨v, hv, _⟩ := this PrimResult.env (EcmaEngine.model .spidermonkey).empty
    have hf : Nat.ble (powerBits (.int 10) (-530000)) (2 * (EcmaEngine.model .spidermonkey).limits.bigIntBits) = false := by decide
    unfold addAsBigInt at hv
    simp only [hf] at hv
    cases hv
  · have := h (.math (.int 0)) (.math (.int 0)) 0 0 rfl rfl (.inl ⟨_, rfl⟩)
    have hs : digitsKept (.math (.int 0) : Value M) + digitsKept (.math (.int 0) : Value M) ≤ M.limits.stringLength := Nat.zero_le _
    simp only [hs, ite_true] at this
    obtain ⟨v, hv, _⟩ := this PrimResult.env M.empty
    cases hv

/-! ## The digits (§7.1.4.1.3)

"A digit is significant if it is not zero or there is a non-zero digit to its left and there is a non-zero digit to its right": the first
one of `x` stands at 10 ^ (`p` - 1) when 10 ^ (`p` - 1) ≤ |`x`| < 10 ^ `p`. -/

/-- "the decimal representation of _x_ has _count_ or fewer significant digits": it is an integer of at most that many digits, and a
power of 10. -/
def HasAtMost (count : Nat) (x : Rat) : Prop := ∃ (m : Int) (d : Int), x = m * 10 ^ d ∧ m.natAbs < 10 ^ count

/-- `y` is "the mathematical value denoted by the result of replacing each significant digit in the decimal representation of _x_ after
the 20th with a 0 digit" for `up` = 0, and for 1 that "and then incrementing it at the 20th position (with carrying as necessary)": `d` is
the place of the 20th digit, `n` what the first 20 digits spell. -/
def Rounded (up : Nat) (x y : Rat) : Prop :=
  if x = 0 then y = 0 else ∃ (n : Nat) (d : Int), 10 ^ 19 ≤ n ∧ n < 10 ^ 20 ∧ (n : Rat) * 10 ^ d ≤ x.abs ∧ x.abs < (n + 1 : Nat) * 10 ^ d ∧
    y = (if x < 0 then -((n + up : Nat) : Rat) else ((n + up : Nat) : Rat)) * 10 ^ d

/-- What the predicate has to answer. -/
def Decides (count : Nat) (f : Env M → M.Store → List (Value M) → Except Fault Bool) : Prop :=
  ∀ (E : Env M) (σ : M.Store) (v : Value M) (x : Rat), valueOf? v = some x →
    ∃ b, f E σ [v, .math (.int count)] = .ok b ∧ (b = true ↔ HasAtMost count x)

/-- What a primitive has to give. -/
def Rounds (up : Nat) (f : Primitive M) : Prop :=
  ∀ (v : Value M) (x : Rat), valueOf? v = some x → ∃ y, Answers f [v] y ∧ Rounded up x y

/-! ### The first digits of a number -/

theorem ten_nat (n : Nat) : ((10 ^ n : Nat) : Rat) = 10 ^ (n : Int) := (pw_nat (b := 10) n).symm

/-- The first `count` digits, as `leadingDigits` finds them: what they spell, where the last one stands, and whether that is all. -/
theorem first_digits {q : Rat} (h : q ≠ 0) {count : Nat} (hc : 1 ≤ count) : ∃ (n : Nat) (d : Int), leadingDigits count q.num.natAbs q.den = (n, d, decide (q.abs = n * 10 ^ d)) ∧
    10 ^ (count - 1) ≤ n ∧ n < 10 ^ count ∧ (n : Rat) * 10 ^ d ≤ q.abs ∧ q.abs < (n + 1 : Nat) * 10 ^ d := by
  have hs := leadingDigits_spec (count := count) (N := q.num.natAbs) (Rat.den_pos q)
  simp only [← abs_eq_div] at hs
  obtain ⟨p1, p2⟩ := place_spec h
  generalize hd : scale 10 q.num.natAbs q.den - Int.ofNat count = d at hs
  have hd' : place q = d + count := by rw [← hd]; show _ = scale 10 q.num.natAbs q.den - (count : Int) + count; unfold place; omega
  rw [hd'] at p1 p2
  have t0 := ten_pos d
  have t1 : (10 : Rat) ^ (-d) * 10 ^ d = 1 := by rw [← ten_add, show -d + d = 0 by omega, Rat.zpow_zero]
  have back : q.abs * 10 ^ (-d) * 10 ^ d = q.abs := by rw [Rat.mul_assoc, t1, Rat.mul_one]
  have x0 : 0 ≤ q.abs * 10 ^ (-d) := Rat.mul_nonneg Rat.abs_nonneg (Rat.le_of_lt (ten_pos _))
  generalize hx : q.abs * 10 ^ (-d) = x at hs back x0
  have hf0 : 0 ≤ x.floor := Rat.le_floor_iff.2 x0
  have hfn : ((x.floor.toNat : Nat) : Int) = x.floor := Int.toNat_of_nonneg hf0
  have hfr : ((x.floor.toNat : Nat) : Rat) = (x.floor : Rat) := by rw [← hfn]; rfl
  have f1 : ((x.floor.toNat : Nat) : Rat) ≤ x := by rw [hfr]; exact Rat.floor_le x
  have f2 : x < ((x.floor.toNat + 1 : Nat) : Rat) := by
    have := Rat.lt_floor_add_one x
    rwa [← hfn] at this
  have cancel : ∀ {a b : Rat}, a * 10 ^ d ≤ b * 10 ^ d → a ≤ b := fun h => Rat.le_of_mul_le_mul_right h t0
  refine ⟨x.floor.toNat, d, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs]
    congr 2
    refine decide_eq_decide.2 ⟨fun h => ?_, fun h => ?_⟩
    · rw [← back]; exact congrArg (· * 10 ^ d) h
    · rw [← back] at h
      exact Rat.le_antisymm (cancel (h ▸ Rat.le_refl)) (cancel (h ▸ Rat.le_refl))
  · have : ((10 ^ (count - 1) : Nat) : Rat) ≤ x := by
      refine cancel ?_
      rw [back, ten_nat, ← ten_add]
      rwa [show ((count - 1 : Nat) : Int) + d = d + count - 1 by omega]
    have : ((10 ^ (count - 1) : Nat) : Int) ≤ x.floor := Rat.le_floor_iff.2 (by exact this)
    omega
  · have : x < ((10 ^ count : Nat) : Rat) := by
      refine Rat.lt_of_mul_lt_mul_right (c := 10 ^ d) ?_ (Rat.le_of_lt t0)
      rw [back, ten_nat, ← ten_add]
      rwa [show (count : Int) + d = d + count by omega]
    have : ((x.floor.toNat : Nat) : Rat) < ((10 ^ count : Nat) : Rat) := Std.lt_of_le_of_lt f1 this
    exact Rat.natCast_lt_natCast.1 this
  · conv => rhs; rw [← back]
    exact Rat.mul_le_mul_of_nonneg_right f1 (Rat.le_of_lt t0)
  · conv => lhs; rw [← back]
    exact Rat.mul_lt_mul_of_pos_right f2 t0

/-- Whether `count` digits are enough is whether nothing is left over after them. -/
theorem hasAtMost_iff {q : Rat} {count n : Nat} {d : Int} (n1 : 10 ^ (count - 1) ≤ n) (n2 : n < 10 ^ count) (hc : 1 ≤ count)
    (h1 : (n : Rat) * 10 ^ d ≤ q.abs) (h2 : q.abs < (n + 1 : Nat) * 10 ^ d) : q.abs = n * 10 ^ d ↔ HasAtMost count q := by
  constructor
  · intro he
    rcases abs_cases q with ⟨_, ha⟩ | ⟨_, ha⟩
    · exact ⟨n, d, by rw [← ha, he]; rfl, by simpa using n2⟩
    · refine ⟨-n, d, ?_, by simpa using n2⟩
      rw [ha] at he
      rw [Rat.intCast_neg]
      show q = -(n : Rat) * 10 ^ d
      rw [Rat.neg_mul, ← he]; grind
  · rintro ⟨m, k, hx, hm⟩
    have hq : q.abs = (m.natAbs : Rat) * 10 ^ k := by
      rw [hx, abs_mul_ten]
      congr 1
      rcases abs_cases (m : Rat) with ⟨h0, ha⟩ | ⟨h0, ha⟩ <;> rw [ha]
      · have := Rat.intCast_nonneg.1 h0
        exact congrArg _ (Int.natAbs_of_nonneg this).symm
      · have : m ≤ 0 := by exact_mod_cast h0
        rw [← Rat.intCast_neg]
        exact congrArg _ (Int.ofNat_natAbs_of_nonpos this).symm
    have k0 := ten_pos k
    -- `q` is at least 10 ^ (count - 1) * 10 ^ d and below 10 ^ count * 10 ^ k, so `k` is at least `d`
    have hk : d ≤ k := by
      refine Int.not_lt.1 fun hlt => ?_
      have a1 : (10 : Rat) ^ ((count - 1 : Nat) + d) ≤ q.abs := by
        rw [ten_add, ← ten_nat]
        exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 n1) (Rat.le_of_lt (ten_pos d))) h1
      have a2 : q.abs < 10 ^ ((count : Int) + k) := by
        rw [ten_add, ← ten_nat, hq]
        exact Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.2 hm) k0
      have := lt_of_pw_lt (b := 10) (by decide) (Std.lt_of_le_of_lt a1 a2)
      omega
    obtain ⟨j, rfl⟩ : ∃ j : Nat, k = d + j := ⟨(k - d).toNat, by omega⟩
    have d0 := ten_pos d
    have hq : q.abs = ((m.natAbs * 10 ^ j : Nat) : Rat) * 10 ^ d := by
      rw [hq, ten_add, Rat.natCast_mul, ten_nat, Rat.mul_assoc, Rat.mul_comm (10 ^ d)]
    rw [hq] at h1 h2 ⊢
    have e1 := Rat.natCast_le_natCast.1 (Rat.le_of_mul_le_mul_right h1 d0)
    have e2 := Rat.natCast_lt_natCast.1 (Rat.lt_of_mul_lt_mul_right h2 (Rat.le_of_lt d0))
    rw [show m.natAbs * 10 ^ j = n by omega]

theorem hasAtMost_mul_ten (count : Nat) (q : Rat) (e : Int) : HasAtMost count (q * 10 ^ e) ↔ HasAtMost count q := by
  constructor
  · rintro ⟨m, d, h, hm⟩
    refine ⟨m, d - e, ?_, hm⟩
    have := congrArg (· * (10 : Rat) ^ (-e)) h
    simp only [Rat.mul_assoc, ← ten_add, show e + -e = 0 by omega, Rat.zpow_zero, Rat.mul_one] at this
    rw [this, show d + -e = d - e by omega]
  · rintro ⟨m, d, h, hm⟩
    exact ⟨m, d + e, by rw [h, ten_add, Rat.mul_assoc], hm⟩

/-- `Math.hasAtMostDigits` answers for every rational number, and says what the text asks. -/
theorem hasAtMostDigits_spec {a : Math} {q : Rat} (ha : a.rat? = some q) {count : Nat} (hc : 1 ≤ count) :
    ∃ b, a.hasAtMostDigits count = some b ∧ (b = true ↔ HasAtMost count q) := by
  rw [← Math.ofRat_of_rat? ha]
  unfold Math.hasAtMostDigits
  rw [fraction?_ofRat]
  by_cases h : q = 0
  · rw [h]
    exact ⟨true, rfl, fun _ => ⟨0, 0, by rw [Rat.intCast_zero, Rat.zero_mul], Nat.pow_pos (by decide)⟩, fun _ => rfl⟩
  · obtain ⟨n, d, hd, n1, n2, h1, h2⟩ := first_digits h hc
    obtain ⟨m, hm⟩ := natAbs_num_ne h
    rw [hm] at hd ⊢
    simp only [hd]
    exact ⟨_, rfl, by rw [decide_eq_true_iff]; exact hasAtMost_iff n1 n2 hc h1 h2⟩

/-- spec 012 FR4, spec 011 FR2, FR8 (§7.1.4.1.3, step 1): "the decimal representation of _n_ has 20 or fewer significant digits", for every
rational number. -/
theorem digits_decided {count : Nat} (hc : 1 ≤ count) : Decides (M := M) count fun E σ args => predicate E σ .hasAtMostDigits args := by
  intro E σ v x hv
  cases v with
  | math a =>
    obtain ⟨b, hb, hx⟩ := hasAtMostDigits_spec (a := a) hv hc
    exact ⟨b, by show (match a.hasAtMostDigits count with | some b => _ | none => _) = _; rw [hb], hx⟩
  | real y => cases y with
    | decimal q e =>
      obtain ⟨b, hb, hx⟩ := hasAtMostDigits_spec (Math.rat?_ofRat q) hc
      refine ⟨b, by show (match (Math.ofRat q).hasAtMostDigits count with | some b => _ | none => _) = _; rw [hb], ?_⟩
      rw [hx, ← (kept hv).2, hasAtMost_mul_ten]
    | _ => cases hv
  | _ => cases hv

/-- `Math.round20` answers for every rational number, and gives what the text describes. -/
theorem round20_spec {a : Math} {q : Rat} (ha : a.rat? = some q) (up : Nat) : ∃ b y, a.round20 up = some b ∧ b.rat? = some y ∧ Rounded up q y := by
  rw [← Math.ofRat_of_rat? ha]
  unfold Math.round20
  rw [fraction?_ofRat]
  unfold Rounded
  by_cases h : q = 0
  · rw [h]
    exact ⟨.int 0, 0, rfl, rfl, by rw [ite_eq_left rfl]⟩
  · obtain ⟨n, d, hd, n1, n2, h1, h2⟩ := first_digits h (count := 20) (by decide)
    obtain ⟨m, hm⟩ := natAbs_num_ne h
    rw [hm] at hd ⊢
    simp only [hd]
    refine ⟨_, _, rfl, rat?_decimalValue _ _ _, ?_⟩
    rw [ite_eq_right h]
    refine ⟨n, d, n1, n2, h1, h2, ?_⟩
    by_cases hq : q < 0 <;> simp [hq]

theorem rounded_mul_ten {up : Nat} {q y : Rat} (e : Int) (h : Rounded up q y) : Rounded up (q * 10 ^ e) (y * 10 ^ e) := by
  have e0 := ten_pos e
  unfold Rounded at h ⊢
  by_cases hq : q = 0
  · rw [ite_eq_left hq] at h
    rw [hq, h, Rat.zero_mul, ite_eq_left rfl]
  · rw [ite_eq_right hq] at h
    rw [ite_eq_right (mul_ten_ne hq e)]
    obtain ⟨n, d, n1, n2, h1, h2, hy⟩ := h
    have hs : q * 10 ^ e < 0 ↔ q < 0 := by
      have := Rat.mul_lt_mul_right (a := q) (b := 0) e0
      rwa [Rat.zero_mul] at this
    refine ⟨n, d + e, n1, n2, ?_, ?_, ?_⟩
    · rw [abs_mul_ten, ten_add, ← Rat.mul_assoc]; exact Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt e0)
    · rw [abs_mul_ten, ten_add, ← Rat.mul_assoc]; exact Rat.mul_lt_mul_of_pos_right h2 e0
    · rw [hy, ten_add, ← Rat.mul_assoc]
      by_cases hq : q < 0
      · rw [ite_eq_left hq, ite_eq_left (hs.2 hq)]
      · rw [ite_eq_right hq, ite_eq_right (fun h => hq (hs.1 h))]

theorem roundDecimal_spec {q x : Rat} {e : Int} (up : Nat) (hv : valueOf? (.real (.decimal q e) : Value M) = some x) :
    ∃ y, (∀ σ : M.Store, ∃ v, roundDecimal up q e σ = .ok v σ ∧ valueOf? v = some y) ∧ Rounded up x y := by
  obtain ⟨b, y, hb, hy, h⟩ := round20_spec (Math.rat?_ofRat q) up
  refine ⟨y * 10 ^ e, fun σ => ⟨scaledTen y e, ?_, valueOf?_scaledTen y e⟩, (kept hv).2 ▸ rounded_mul_ten e h⟩
  unfold roundDecimal
  simp only [hb, Option.bind_some, hy]
  rfl

/-- spec 012 FR4, spec 011 FR2, FR8 (§7.1.4.1.3, steps 2 and 3): "option1" and "option2", for every rational number. -/
theorem digits_rounded : Rounds 0 (run (M := M) .roundDownDigits) ∧ Rounds 1 (run (M := M) .roundUpDigits) := by
  constructor <;> intro v x hv <;> cases v with
  | math a =>
    first
    | obtain ⟨b, y, hb, hy, h⟩ := round20_spec (a := a) hv 0
      exact ⟨y, fun E σ => ⟨.math b, by show defined (a.round20 0) σ = _; rw [hb]; rfl, hy⟩, h⟩
    | obtain ⟨b, y, hb, hy, h⟩ := round20_spec (a := a) hv 1
      exact ⟨y, fun E σ => ⟨.math b, by show defined (a.round20 1) σ = _; rw [hb]; rfl, hy⟩, h⟩
  | real r => cases r with
    | decimal q e => first
      | obtain ⟨y, hy, h⟩ := roundDecimal_spec 0 hv
        exact ⟨y, fun _ σ => hy σ, h⟩
      | obtain ⟨y, hy, h⟩ := roundDecimal_spec 1 hv
        exact ⟨y, fun _ σ => hy σ, h⟩
    | _ => cases hv
  | _ => cases hv

/-! ## The Number (§6.1.6.1, §7.1.4.1.3) -/

/-- "𝔽(_x_)", for every rational number. -/
def GivesNumbers (f : Primitive M) : Prop := ∀ (v : Value M) (x : Rat), valueOf? v = some x →
  ∀ (E : Env M) (σ : M.Store), ∃ n, f E [v] σ = .ok (.num n) σ ∧ NumberValueFor x (M.numView n)

/-- spec 012 FR1, FR4, spec 011 FR2, FR8 (§6.1.6.1): the Number of a rational number is "the Number value for" it, however large or small
that is. -/
theorem gives_numbers : GivesNumbers (run (M := M) .toNumber) := by
  intro v x hv E σ
  cases v with
  | math a => exact ⟨M.numOf a, rfl, M.laws.numView_of a x hv⟩
  | real y => cases y with
    | decimal q e => exact ⟨numOfDecimal q e, rfl, (kept hv).2 ▸ numOfDecimal_spec M (kept hv).1 e⟩
    | _ => cases hv
  | _ => cases hv

/-- "an implementation-defined choice of either _option1_ or _option2_" (§7.1.4.1.3, step 4), for the _n_ that they come from: one of the
two, and the one whose Number is that of _n_ if there is one. -/
def Chooses (f : Primitive M) : Prop := ∀ (a b n : Value M) (p q x : Rat), valueOf? a = some p → valueOf? b = some q → valueOf? n = some x →
  ∀ (E : Env M) (σ : M.Store), ∃ v, f E [a, b, n] σ = .ok v σ ∧ (v = a ∨ v = b) ∧
    ∀ w, NumberValueFor x w → NumberValueFor p w ∨ NumberValueFor q w → ∃ y, valueOf? v = some y ∧ NumberValueFor y w

theorem finite?_spec {v : Value M} {x : Rat} (hv : valueOf? v = some x) : ∃ n, finite? v = some n ∧ NumberValueFor x (M.numView n) := by
  cases v with
  | math a => exact ⟨M.numOf a, rfl, M.laws.numView_of a x hv⟩
  | real y => cases y with
    | decimal q e => exact ⟨numOfDecimal q e, rfl, (kept hv).2 ▸ numOfDecimal_spec M (kept hv).1 e⟩
    | _ => cases hv
  | _ => cases hv

/-- spec 012 FR4, FR8 (§7.1.4.1.3, step 4): every profile takes the option that has the Number of the exact value. -/
theorem chooses : Chooses (run (M := M) .implementationChoice) := by
  intro a b n p q x ha hb hn E σ
  obtain ⟨na, h1, h2⟩ := finite?_spec ha
  obtain ⟨nn, h3, h4⟩ := finite?_spec hn
  suffices h : ∃ v, Prim.implementationChoice E [a, b, n] σ = .ok v σ ∧ (v = a ∨ v = b) ∧
    ∀ w, NumberValueFor x w → NumberValueFor p w ∨ NumberValueFor q w → ∃ y, valueOf? v = some y ∧ NumberValueFor y w from h
  unfold Prim.implementationChoice
  simp only [h1, h3]
  cases h5 : M.numIs na nn with
  | true =>
    have h5 := (M.laws.numIs_iff _ _).1 h5
    exact ⟨a, rfl, .inl rfl, fun w hw _ => ⟨p, ha, numberValueFor_unique hw h4 ▸ h5 ▸ h2⟩⟩
  | false =>
    refine ⟨b, rfl, .inr rfl, fun w hw h => ⟨q, hb, h.resolve_left fun hp => ?_⟩⟩
    have : M.numView na = M.numView nn := (numberValueFor_unique h2 hp).trans (numberValueFor_unique h4 hw).symm
    rw [(M.laws.numIs_iff _ _).2 this] at h5
    cases h5

/-! ## What these statements refuse -/

/-- The model of the runs. -/
abbrev R : Model := EcmaEngine.model .v8

/-- `roundDownDigits` as it was: of what is written out only. -/
def roundWrittenOut (up : Nat) : Primitive M := fun _ args σ =>
  match args with
  | [.math a] => defined (a.round20 up) σ
  | _ => badArgs σ

/-- Rounding that cuts off after 19 digits. -/
def roundTooEarly : Primitive M := fun _ args σ =>
  match args with
  | [.math (.int n)] => .ok (.math (.int (n / 10 ^ 2 * 10 ^ 2))) σ
  | _ => badArgs σ

/-- 𝔽 of what is written out only, as it was. -/
def numberOfWrittenOut : Primitive M := fun _ args σ =>
  match args with
  | [.math a] => .ok (.num (M.numOf a)) σ
  | _ => badArgs σ

/-- 𝔽 that takes every number with 309 digits for an infinity: `numOfDecimal` with 309 instead of 310. -/
def infiniteTooEarly : Primitive M := fun E args σ =>
  match args with
  | [.real (.decimal q e)] => if 309 ≤ place q + e ∧ 0 < q then .ok (.num (M.numOf .posInf)) σ else run .toNumber E args σ
  | args => run .toNumber E args σ

/-- 𝔽 that takes every number whose first digit is the 323rd behind the point for 0: `numOfDecimal` with -322 instead of -324. -/
def zeroTooEarly : Primitive M := fun E args σ =>
  match args with
  | [.real (.decimal q e)] => if place q + e ≤ -322 then .ok (.num (M.numOf (.int 0))) σ else run .toNumber E args σ
  | args => run .toNumber E args σ

theorem number_of {x : Rat} {f : Primitive R} (h : GivesNumbers f) {q : Rat} {e : Int} (hq : q ≠ 0) (hx : q * 10 ^ e = x) {n : R.Number}
    (hf : f PrimResult.env [.real (.decimal q e)] R.empty = .ok (.num n) R.empty) : R.numView n = R.numView (R.numOf (.ofRat x)) := by
  obtain ⟨m, hm, hn⟩ := h (.real (.decimal q e)) x (by show (if q = 0 then none else _) = _; rw [ite_eq_right hq, hx]) PrimResult.env R.empty
  rw [hf] at hm
  cases hm
  exact numberValueFor_unique hn (R.laws.numView_of _ _ (Math.rat?_ofRat x))

/-- spec 005 FR13, spec 012 FR1, FR4: `GivesNumbers` refuses the primitive that there was, one that never answers, and ones that take a
number of one digit less for an infinity or for 0. -/
theorem not_gives_numbers : ¬ GivesNumbers (numberOfWrittenOut (M := M)) ∧ ¬ GivesNumbers (givesUp (M := M)) ∧
    ¬ GivesNumbers (infiniteTooEarly (M := R)) ∧ ¬ GivesNumbers (zeroTooEarly (M := R)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨n, hn, _⟩ := h (.real (.decimal 1 1)) (1 * 10 ^ (1 : Int)) rfl PrimResult.env M.empty
    cases hn
  · obtain ⟨n, hn, _⟩ := h (.math (.int 0)) 0 rfl PrimResult.env M.empty
    cases hn
  · have := number_of h (q := 1) (e := 308) (n := R.numOf .posInf) (by decide) rfl (ite_eq_left (by decide +kernel))
    exact absurd this (by decide +kernel)
  · have := number_of h (q := 5) (e := -323) (n := R.numOf (.int 0)) (by decide) rfl (ite_eq_left (by decide +kernel))
    exact absurd this (by decide +kernel)

/-- `#hasAtMostDigits` that counts one digit less. -/
def oneDigitLess (count : Nat) (E : Env M) (σ : M.Store) (args : List (Value M)) : Except Fault Bool :=
  match args with
  | [v, _] => predicate E σ .hasAtMostDigits [v, .math (.int (count - 1 : Nat))]
  | args => predicate E σ .hasAtMostDigits args

/-- spec 005 FR13, spec 012 FR4: `Decides` refuses a predicate that counts one digit less, one that says yes to everything, and one that
never answers. -/
theorem not_digits_decided : ¬ Decides (M := R) 20 (oneDigitLess 20) ∧ ¬ Decides (M := R) 20 (fun _ _ _ => .ok true) ∧
    ¬ Decides (M := R) 20 (fun _ _ _ => badTest) := by
  have right := digits_decided (M := R) (count := 20) (by decide)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨b, hb, hx⟩ := h PrimResult.env R.empty (.math (.int (10 ^ 19 + 1))) ((10 ^ 19 + 1 : Int) : Rat) rfl
    have : b = false := by
      have h0 : oneDigitLess 20 PrimResult.env R.empty [.math (.int (10 ^ 19 + 1)), .math (.int (20 : Nat))] = .ok false := by
        show (match Math.hasAtMostDigits (.int (10 ^ 19 + 1)) 19 with | some b => Except.ok b | none => badTest) = _
        rw [show Math.hasAtMostDigits (.int (10 ^ 19 + 1)) 19 = some false by decide +kernel]
      rw [h0] at hb
      exact (Except.ok.inj hb).symm
    rw [this] at hx
    exact Bool.noConfusion (hx.2 ⟨10 ^ 19 + 1, 0, by decide +kernel, by decide⟩)
  · obtain ⟨b, hb, hx⟩ := h PrimResult.env R.empty (.math (.int (10 ^ 20 + 1))) ((10 ^ 20 + 1 : Int) : Rat) rfl
    obtain ⟨c, hc, hy⟩ := right PrimResult.env R.empty (.math (.int (10 ^ 20 + 1))) ((10 ^ 20 + 1 : Int) : Rat) rfl
    cases hb
    have h0 : predicate (M := R) PrimResult.env R.empty .hasAtMostDigits [.math (.int (10 ^ 20 + 1)), .math (.int (20 : Nat))] =
        .ok false := by
      show (match Math.hasAtMostDigits (.int (10 ^ 20 + 1)) 20 with | some b => Except.ok b | none => badTest) = _
      rw [show Math.hasAtMostDigits (.int (10 ^ 20 + 1)) 20 = some false by decide +kernel]
    cases h0.symm.trans hc
    exact Bool.noConfusion (hy.2 (hx.1 rfl))
  · obtain ⟨b, hb, _⟩ := h PrimResult.env R.empty (.math (.int 0)) 0 rfl
    cases hb

theorem rounded_unique {up : Nat} {x y : Rat} {n : Nat} {d : Int} (h : Rounded up x y) (hx : 0 < x) (n1 : 10 ^ 19 ≤ n) (n2 : n < 10 ^ 20)
    (h1 : (n : Rat) * 10 ^ d ≤ x) (h2 : x < (n + 1 : Nat) * 10 ^ d) : y = ((n + up : Nat) : Rat) * 10 ^ d := by
  have h0 : x ≠ 0 := Rat.ne_of_gt hx
  have hn : ¬ x < 0 := Rat.not_lt.2 (Rat.le_of_lt hx)
  unfold Rounded at h
  rw [ite_eq_right h0] at h
  obtain ⟨m, k, m1, m2, a1, a2, hy⟩ := h
  rw [Rat.abs_of_nonneg (Rat.le_of_lt hx)] at a1 a2
  rw [ite_eq_right hn] at hy
  have low : ∀ {n : Nat} {d : Int}, 10 ^ 19 ≤ n → (n : Rat) * 10 ^ d ≤ x → (10 : Rat) ^ ((19 : Int) + d) ≤ x := fun h h' => by
    rw [ten_add, show (10 : Rat) ^ (19 : Int) = ((10 ^ 19 : Nat) : Rat) from (ten_nat 19).symm]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 h) (Rat.le_of_lt (ten_pos _))) h'
  have high : ∀ {n : Nat} {d : Int}, n < 10 ^ 20 → x < (n + 1 : Nat) * 10 ^ d → x < (10 : Rat) ^ ((20 : Int) + d) := fun h h' => by
    rw [ten_add, show (10 : Rat) ^ (20 : Int) = ((10 ^ 20 : Nat) : Rat) from (ten_nat 20).symm]
    exact Std.lt_of_lt_of_le h' (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 h) (Rat.le_of_lt (ten_pos _)))
  have b1 := lt_of_pw_lt (b := 10) (by decide) (Std.lt_of_le_of_lt (low m1 a1) (high n2 h2))
  have b2 := lt_of_pw_lt (b := 10) (by decide) (Std.lt_of_le_of_lt (low n1 h1) (high m2 a2))
  obtain rfl : k = d := by omega
  have k0 := ten_pos k
  have c1 := Rat.natCast_lt_natCast.1 (Rat.lt_of_mul_lt_mul_right (Std.lt_of_le_of_lt a1 h2) (Rat.le_of_lt k0))
  have c2 := Rat.natCast_lt_natCast.1 (Rat.lt_of_mul_lt_mul_right (Std.lt_of_le_of_lt h1 a2) (Rat.le_of_lt k0))
  obtain rfl : m = n := by omega
  exact hy

/-- spec 005 FR13, spec 012 FR4: `Rounds` refuses the primitive that there was, one that never answers, one that cuts off a digit too
early, and the other of the two options. -/
theorem not_digits_rounded : ¬ Rounds 0 (roundWrittenOut (M := M) 0) ∧ ¬ Rounds 0 (givesUp (M := M)) ∧ ¬ Rounds 0 (roundTooEarly (M := M)) ∧
    ¬ Rounds 1 (run (M := M) .roundDownDigits) := by
  have value : ∀ {up : Nat} {f : Primitive M}, Rounds up f → ∃ v, f PrimResult.env [.math (.int (10 ^ 20 + 57))] M.empty = .ok v M.empty ∧
      valueOf? v = some (((10 ^ 19 + 5 + up : Nat) : Rat) * 10 ^ (1 : Int)) := fun h => by
    obtain ⟨y, hy, h⟩ := h (.math (.int (10 ^ 20 + 57))) ((10 ^ 20 + 57 : Int) : Rat) rfl
    rw [← rounded_unique h (by decide +kernel) (n := 10 ^ 19 + 5) (d := 1) (by decide) (by decide) (by decide +kernel) (by decide +kernel)]
    exact hy PrimResult.env M.empty
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨y, hy, _⟩ := h (.real (.decimal 1 1)) (1 * 10 ^ (1 : Int)) rfl
    obtain ⟨v, hv, _⟩ := hy PrimResult.env M.empty
    cases hv
  · obtain ⟨v, hv, _⟩ := value h
    cases hv
  · obtain ⟨v, hv, hy⟩ := value h
    cases hv
    exact absurd (Option.some.inj hy) (by decide +kernel)
  · obtain ⟨v, hv, hy⟩ := value h
    obtain ⟨w, hw, hz⟩ := value (digits_rounded (M := M)).1
    rw [hv] at hw
    cases hw
    rw [hy] at hz
    exact absurd (Option.some.inj hz) (by decide +kernel)

/-- spec 005 FR13, spec 012 FR4: `Chooses` refuses a choice that is always the first option, and one that never answers. -/
theorem not_chooses : ¬ Chooses (M := R) (fun _ args σ => match args with | a :: _ => .ok a σ | _ => badArgs σ) ∧ ¬ Chooses (givesUp (M := R)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨v, hv, _, hw⟩ := h (.math (.int 0)) (.math (.int 1)) (.math (.int 1)) 0 1 1 rfl rfl rfl PrimResult.env R.empty
    cases hv
    have n1 := R.laws.numView_of (.int 1) 1 rfl
    obtain ⟨y, hy, h0⟩ := hw _ n1 (.inr n1)
    cases hy
    exact absurd (numberValueFor_unique h0 (R.laws.numView_of (.int 0) _ rfl)) (by decide +kernel)
  · obtain ⟨v, hv, _⟩ := h (.math (.int 0)) (.math (.int 0)) (.math (.int 0)) 0 0 0 rfl rfl rfl PrimResult.env R.empty
    cases hv

end EcmaEngine.DecimalCorrect
