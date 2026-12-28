import Ecma.Machine.Prim.Contexts
import Ecma.Machine.Prim.Numbers
import EcmaEngine.Binary64.DigitsCorrect

/-!
# The Number and the digits of a factor and a power of 10

The MV of `1e1000000000` is a power of 10 that no step writes out: `Ecma.RealTerm.decimal` keeps the factor and the exponent
(spec 011 FR8). The power moves the digits of the factor and changes none of them, and where the first digit is says whether the
number is beyond all Numbers. `EcmaEngine.DecimalCorrect` has what follows for the primitives.
-/

namespace EcmaEngine.Binary64

open Ecma Ecma.Machine Ecma.Machine.Prim

set_option exponentiation.threshold 2100

/-! ## Beyond all Numbers, and nearer to 0 than to any other -/

theorem magnitude_le {A : Nat} (h : Magnitude A) : A ≤ 2 ^ 2098 := by
  rcases h with ⟨m, e, hc, rfl⟩ | rfl
  · exact Nat.le_of_lt (finite_lt hc)
  · exact Nat.le_refl _

theorem candidate_le {r : Rat} (h : Candidate r) : r ≤ 2 ^ 1024 ∧ -2 ^ 1024 ≤ r := by
  obtain ⟨neg, A, hA, rfl⟩ := candidate_iff.1 h
  have hle : ofUnits false A ≤ 2 ^ 1024 := by
    rw [two_pow_1024]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.2 (Int.ofNat_le.2 (magnitude_le hA))) (Rat.le_of_lt unit_pos)
  have h0 : 0 ≤ ofUnits false A := Rat.mul_nonneg (Rat.intCast_nonneg.2 (Int.natCast_nonneg A)) (Rat.le_of_lt unit_pos)
  cases neg with
  | false => exact ⟨hle, by grind⟩
  | true => rw [ofUnits_true]; exact ⟨by grind, by grind⟩

/-- A candidate that is not 0 is at least as far from it as the smallest positive Number. -/
theorem unit_le_candidate {r : Rat} (h : Candidate r) (h0 : r ≠ 0) : unit ≤ r ∨ r ≤ -unit := by
  obtain ⟨neg, A, _, rfl⟩ := candidate_iff.1 h
  have hA : 1 ≤ A := by
    rcases Nat.eq_zero_or_pos A with rfl | h
    · exact absurd (ofUnits_zero neg) h0
    · exact h
  have hle : unit ≤ ofUnits false A := by
    have h1 : ((1 : Nat) : Rat) ≤ (A : Rat) := Rat.natCast_le_natCast.2 hA
    have := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt unit_pos)
    rw [show ((1 : Nat) : Rat) * unit = unit from Rat.one_mul unit] at this
    exact this
  cases neg with
  | false => exact .inl hle
  | true => rw [ofUnits_true]; exact .inr (by grind)

theorem numberValueFor_large {x : Rat} (h : 2 ^ 1024 ≤ x) : NumberValueFor x .posInf := by
  refine ⟨2 ^ 1024, ⟨.inr (.inl rfl), fun r hr => ?_, fun r hr hne heq => ?_⟩, (ite_eq_left rfl).symm⟩
  all_goals
    have h1 := (candidate_le hr).1
    have a1 := abs_cases (x - 2 ^ 1024)
    have a2 := abs_cases (x - r)
    grind

theorem numberValueFor_large_neg {x : Rat} (h : x ≤ -2 ^ 1024) : NumberValueFor x .negInf := by
  refine ⟨-2 ^ 1024, ⟨.inr (.inr rfl), fun r hr => ?_, fun r hr hne heq => ?_⟩, ?_⟩
  · have h1 := (candidate_le hr).2
    have a1 := abs_cases (x - -2 ^ 1024)
    have a2 := abs_cases (x - r)
    grind
  · have h1 := (candidate_le hr).2
    have a1 := abs_cases (x - -2 ^ 1024)
    have a2 := abs_cases (x - r)
    grind
  · rw [ite_eq_right two_pow_ne_neg.symm, ite_eq_left rfl]

theorem numberValueFor_small {x : Rat} (h : 2 * x < unit) (h' : -unit < 2 * x) :
    NumberValueFor x (if x < 0 then .negZero else .real 0) := by
  have ne : (0 : Rat) ≠ 2 ^ 1024 ∧ (0 : Rat) ≠ -2 ^ 1024 := by decide
  refine ⟨0, ⟨.inl (.inl rfl), fun r hr => ?_, fun r hr hne heq => ?_⟩, ?_⟩
  · by_cases h0 : r = 0
    · rw [h0]; exact Rat.le_refl
    · have h1 := unit_le_candidate hr h0
      have a1 := abs_cases (x - 0)
      have a2 := abs_cases (x - r)
      grind
  · have h1 := unit_le_candidate hr hne
    have a1 := abs_cases (x - 0)
    have a2 := abs_cases (x - r)
    grind
  · rw [ite_eq_right ne.1, ite_eq_right ne.2]
    simp only [true_and]

/-! ## Where the first digit is -/

theorem ten_pos (e : Int) : (0 : Rat) < 10 ^ e := pw_pos (b := 10) (by decide) e

theorem ten_add (d e : Int) : (10 : Rat) ^ (d + e) = 10 ^ d * 10 ^ e := pw_add (b := 10) (by decide) d e

theorem ten_le {d e : Int} (h : d ≤ e) : (10 : Rat) ^ d ≤ 10 ^ e := pw_le (b := 10) (by decide) h

theorem abs_eq_div (q : Rat) : q.abs = (q.num.natAbs : Rat) * (q.den : Rat)⁻¹ := by
  have h : q = (q.num : Rat) * (q.den : Rat)⁻¹ := by
    conv => lhs; rw [← Rat.mkRat_self q, Rat.mkRat_eq_div, Rat.div_def]
  have hd : (0 : Rat) < (q.den : Rat)⁻¹ := Rat.inv_pos.2 (Rat.natCast_pos.2 (Rat.den_pos q))
  have hn : ((q.num.natAbs : Int) : Rat) = (q.num.natAbs : Rat) := rfl
  rcases abs_cases q with ⟨h0, ha⟩ | ⟨h0, ha⟩
  · have : 0 ≤ q.num := Rat.num_nonneg.2 h0
    rw [Int.natAbs_of_nonneg this] at hn
    rw [ha, ← hn]
    exact h
  · have : q.num ≤ 0 := by
      refine Int.not_lt.1 fun hlt => ?_
      have h1 := Rat.mul_pos (Rat.intCast_pos.2 hlt) hd
      rw [← h] at h1
      exact absurd h1 (Rat.not_lt.2 h0)
    rw [Int.ofNat_natAbs_of_nonpos this, Rat.intCast_neg] at hn
    rw [ha, ← hn, Rat.neg_mul]
    exact congrArg _ h

/-- `place` says between which powers of 10 a number is, whose sign does not matter. -/
theorem place_spec {q : Rat} (h : q ≠ 0) : (10 : Rat) ^ (place q - 1) ≤ q.abs ∧ q.abs < 10 ^ place q := by
  rw [abs_eq_div]
  have hn : q.num ≠ 0 := fun h' => h (Rat.num_eq_zero.1 h')
  exact scale_spec (b := 10) (by decide) (by omega) (Rat.den_pos q)

/-- Only one number says where the first digit is. -/
theorem place_unique {q : Rat} {n : Int} (h : (10 : Rat) ^ (n - 1) ≤ q.abs) (h' : q.abs < 10 ^ n) : place q = n := by
  have h0 : q ≠ 0 := fun h0 => by
    rw [h0, Rat.abs_zero] at h
    exact absurd (ten_pos (n - 1)) (Rat.not_lt.2 h)
  obtain ⟨h1, h2⟩ := place_spec h0
  have a := lt_of_pw_lt (b := 10) (by decide) (Std.lt_of_le_of_lt h1 h')
  have b := lt_of_pw_lt (b := 10) (by decide) (Std.lt_of_le_of_lt h h2)
  omega

theorem abs_mul_ten (q : Rat) (e : Int) : (q * 10 ^ e).abs = q.abs * 10 ^ e := by
  have h := ten_pos e
  rcases abs_cases q with ⟨h0, ha⟩ | ⟨h0, ha⟩ <;> rw [ha]
  · exact Rat.abs_of_nonneg (Rat.mul_nonneg h0 (Rat.le_of_lt h))
  · rw [Rat.abs_of_nonpos, Rat.neg_mul]
    have := Rat.mul_nonneg (show 0 ≤ -q by grind) (Rat.le_of_lt h)
    rw [Rat.neg_mul] at this; grind

/-- A power of 10 moves the first digit. -/
theorem place_mul_ten {q : Rat} (h : q ≠ 0) (e : Int) : place (q * 10 ^ e) = place q + e := by
  obtain ⟨h1, h2⟩ := place_spec h
  refine place_unique ?_ ?_ <;> rw [abs_mul_ten]
  · rw [show place q + e - 1 = place q - 1 + e by omega, ten_add]
    exact Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (ten_pos e))
  · rw [ten_add]
    exact (Rat.mul_lt_mul_right (ten_pos e)).2 h2

theorem mul_ten_ne {q : Rat} (h : q ≠ 0) (e : Int) : q * 10 ^ e ≠ 0 := fun h' => by
  rcases Rat.mul_eq_zero.1 h' with h' | h'
  · exact h h'
  · exact Rat.ne_of_gt (ten_pos e) h'

/-! ## The Number -/

theorem two_pow_le_ten : (2 : Rat) ^ 1024 ≤ 10 ^ (309 : Int) := by decide +kernel

theorem ten_lt_unit : 2 * (10 : Rat) ^ (-324 : Int) < unit := by decide +kernel

/-- spec 012 FR1, spec 011 FR8 (§6.1.6.1, §7.1.4.1.3): what `numOfDecimal` answers is "the Number value for" `q` × 10 ^ `e`, whatever
the exponent is. -/
theorem numOfDecimal_spec (M : Model) {q : Rat} (h : q ≠ 0) (e : Int) :
    NumberValueFor (q * 10 ^ e) (M.numView (numOfDecimal q e)) := by
  have hne := mul_ten_ne h e
  obtain ⟨h1, h2⟩ := place_spec hne
  rw [place_mul_ten h] at h1 h2
  have hs : q * 10 ^ e < 0 ↔ q < 0 := by
    have := Rat.mul_lt_mul_right (a := q) (b := 0) (ten_pos e)
    rwa [Rat.zero_mul] at this
  have ha := abs_cases (q * 10 ^ e)
  unfold numOfDecimal
  split
  · next hp hq =>
    have hp : 310 ≤ place q + e := of_decide_eq_true hp
    have hq : ¬q < 0 := of_decide_eq_false hq
    have := ten_le (show (309 : Int) ≤ place q + e - 1 by omega)
    have := two_pow_le_ten
    rw [M.laws.numView_of_inf.1]
    exact numberValueFor_large (by grind)
  · next hp hq =>
    have hp : 310 ≤ place q + e := of_decide_eq_true hp
    have hq : q < 0 := of_decide_eq_true hq
    have := ten_le (show (309 : Int) ≤ place q + e - 1 by omega)
    have := two_pow_le_ten
    rw [M.laws.numView_of_inf.2]
    exact numberValueFor_large_neg (by grind)
  · next _ hp hq =>
    have hp : place q + e ≤ -324 := of_decide_eq_true hp
    have hq : ¬q < 0 := of_decide_eq_false hq
    have := ten_le hp
    have := ten_lt_unit
    have h0 := M.laws.numView_of (.int 0) 0 rfl
    rw [numberValueFor_unique h0 numberValueFor_zero]
    have := numberValueFor_small (x := q * 10 ^ e) (by grind) (by grind)
    rwa [ite_eq_right (by rw [hs]; exact hq)] at this
  · next _ hp hq =>
    have hp : place q + e ≤ -324 := of_decide_eq_true hp
    have hq : q < 0 := of_decide_eq_true hq
    have := ten_le hp
    have := ten_lt_unit
    rw [M.laws.numView_negZero]
    have := numberValueFor_small (x := q * 10 ^ e) (by grind) (by grind)
    rwa [ite_eq_left (hs.2 hq)] at this
  · exact M.laws.numView_of _ _ (Math.rat?_ofRat _)

/-- So it is the Number that the model makes of the number that is written out. -/
theorem numOfDecimal_eq (M : Model) {q : Rat} (h : q ≠ 0) (e : Int) :
    M.numView (numOfDecimal q e) = M.numView (M.numOf (.ofRat (q * 10 ^ e))) :=
  numberValueFor_unique (numOfDecimal_spec M h e) (M.laws.numView_of _ _ (Math.rat?_ofRat _))

/-! ## The digits -/

theorem floor_frac {A B : Nat} (hB : 0 < B) : ((A : Rat) * (B : Rat)⁻¹).floor = ((A / B : Nat) : Int) := by
  have hB' : (0 : Rat) < (B : Rat) := Rat.natCast_pos.2 hB
  have e : (A : Rat) * (B : Rat)⁻¹ * (B : Rat) = A := by
    rw [Rat.mul_assoc, Rat.inv_mul_cancel _ (Rat.ne_of_gt hB'), Rat.mul_one]
  have hle : ∀ x : Int, x ≤ ((A : Rat) * (B : Rat)⁻¹).floor ↔ x * B ≤ A := fun x => by
    rw [Rat.le_floor_iff, ← Rat.intCast_le_intCast (a := x * B), Rat.intCast_mul]
    show _ ↔ (x : Rat) * (B : Rat) ≤ (A : Rat)
    conv => rhs; rw [← e]
    exact ⟨fun h => Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hB'), fun h => Rat.le_of_mul_le_mul_right h hB'⟩
  have h1 := Nat.div_mul_le_self A B
  have h2 := Nat.lt_div_mul_add (a := A) hB
  refine Int.le_antisymm (Int.le_of_lt_add_one (Int.lt_of_not_ge fun hx => ?_)) ((hle _).2 (by exact_mod_cast h1))
  have hx := (hle _).1 hx
  have : ((A / B + 1) * B : Nat) ≤ A := by exact_mod_cast hx
  rw [Nat.succ_mul] at this
  omega

theorem frac_eq_floor {A B : Nat} (hB : 0 < B) : Nat.beq (Nat.mod A B) 0 = decide ((A : Rat) * (B : Rat)⁻¹ = ((A / B : Nat) : Rat)) := by
  have hB' : (0 : Rat) < (B : Rat) := Rat.natCast_pos.2 hB
  rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_iff]
  have hmod := Nat.div_add_mod A B
  constructor
  · intro h
    have h : A % B = 0 := h
    have h : A = A / B * B := by rw [Nat.mul_comm]; omega
    conv => lhs; rw [h]
    rw [Rat.natCast_mul, Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt hB'), Rat.mul_one]
  · intro h
    have h : (A : Rat) = ((A / B * B : Nat) : Rat) := by
      rw [Rat.natCast_mul, ← h, Rat.mul_assoc, Rat.inv_mul_cancel _ (Rat.ne_of_gt hB'), Rat.mul_one]
    have h := Rat.natCast_inj.1 h
    rw [Nat.mul_comm] at h
    show A % B = 0
    omega

/-- The first `count` digits of a positive number: they are the integer below it when the point is moved behind them. -/
theorem leadingDigits_spec {count N D : Nat} (hD : 0 < D) :
    let d := scale 10 N D - Int.ofNat count
    let x := (N : Rat) * (D : Rat)⁻¹ * 10 ^ (-d)
    leadingDigits count N D = (x.floor.toNat, d, decide (x = (x.floor.toNat : Rat))) := by
  intro d x
  have key : ∀ {A B : Nat}, 0 < B → x = (A : Rat) * (B : Rat)⁻¹ →
      (Nat.div A B, d, Nat.beq (Nat.mod A B) 0) = (x.floor.toNat, d, decide (x = (x.floor.toNat : Rat))) := by
    intro A B hB hx
    rw [frac_eq_floor hB, hx, floor_frac hB]
    rfl
  unfold leadingDigits
  show (match d with | .ofNat e => _ | .negSucc e => _) = _
  have hx : x = (N : Rat) * (D : Rat)⁻¹ * 10 ^ (-d) := rfl
  generalize d = d at *
  cases d with
  | ofNat e =>
    refine key (Nat.mul_pos hD (Nat.pow_pos (by decide))) ?_
    rw [hx, show (10 : Rat) ^ (-Int.ofNat e) = ((10 ^ e : Nat) : Rat)⁻¹ by
      rw [show Int.ofNat e = (e : Int) from rfl, Rat.zpow_neg]; exact congrArg _ (pw_nat (b := 10) e)]
    rw [Rat.natCast_mul, Rat.inv_mul_rev, Rat.mul_assoc, Rat.mul_comm (D : Rat)⁻¹]
  | negSucc e =>
    refine key hD ?_
    rw [hx, show (10 : Rat) ^ (-Int.negSucc e) = ((10 ^ (e + 1) : Nat) : Rat) from pw_nat (b := 10) (e + 1)]
    rw [Rat.natCast_mul]
    grind

theorem fraction?_ofRat (q : Rat) : (Math.ofRat q).fraction? = some (decide (q < 0), q.num.natAbs, q.den) := by
  have hs : Math.intLt q.num 0 = decide (q < 0) := by
    rw [Math.intLt_eq]
    refine decide_eq_decide.2 ?_
    rw [← Int.not_le, ← Rat.not_le, Rat.num_nonneg]
  unfold Math.ofRat
  split
  · next h => simp only [Math.fraction?, hs, h]
  · simp only [Math.fraction?, hs]

/-- The digits of `q` × 10 ^ `e` are those of `q`, with the last one at another place. -/
theorem leadingDigits_mul_ten {q : Rat} (h : q ≠ 0) (e : Int) (count : Nat) :
    let p := q * 10 ^ e
    let (n, d, exact) := leadingDigits count q.num.natAbs q.den
    leadingDigits count p.num.natAbs p.den = (n, d + e, exact) := by
  intro p
  rw [leadingDigits_spec (Rat.den_pos q), leadingDigits_spec (Rat.den_pos p), ← abs_eq_div, ← abs_eq_div]
  have hp : scale 10 p.num.natAbs p.den = scale 10 q.num.natAbs q.den + e := place_mul_ten h e
  have hx : p.abs * 10 ^ (-(scale 10 p.num.natAbs p.den - Int.ofNat count)) =
      q.abs * 10 ^ (-(scale 10 q.num.natAbs q.den - Int.ofNat count)) := by
    rw [abs_mul_ten, hp, Rat.mul_assoc, ← ten_add]
    congr 2; omega
  simp only [hx, Prod.mk.injEq, true_and, and_true]
  omega

theorem natAbs_num_ne {q : Rat} (h : q ≠ 0) : ∃ n, q.num.natAbs = n + 1 := by
  have : q.num ≠ 0 := fun h' => h (Rat.num_eq_zero.1 h')
  exact ⟨q.num.natAbs - 1, by omega⟩

/-- spec 011 FR8 (§7.1.4.1.3, step 1): "the decimal representation of _n_ has 20 or fewer significant digits" is the same question for
`q` × 10 ^ `e` and for `q`. -/
theorem hasAtMostDigits_mul_ten {q : Rat} (h : q ≠ 0) (e : Int) (count : Nat) :
    (Math.ofRat (q * 10 ^ e)).hasAtMostDigits count = (Math.ofRat q).hasAtMostDigits count := by
  have hd := leadingDigits_mul_ten h e count
  obtain ⟨n, hn⟩ := natAbs_num_ne h
  obtain ⟨m, hm⟩ := natAbs_num_ne (mul_ten_ne h e)
  simp only [Math.hasAtMostDigits, fraction?_ofRat] at hd ⊢
  rw [hn, hm] at hd ⊢
  simp only [hd]

theorem rat?_decimalValue (neg : Bool) (n : Nat) (e : Int) :
    (decimalValue neg n e).rat? = some ((if neg then -(n : Rat) else n) * 10 ^ e) := by
  cases e with
  | ofNat e =>
    have hp : (10 : Rat) ^ Int.ofNat e = ((10 ^ e : Nat) : Rat) := pw_nat (b := 10) e
    cases neg with
    | true =>
      show some ((-(Int.ofNat (n * 10 ^ e)) : Int) : Rat) = some (-(n : Rat) * 10 ^ Int.ofNat e)
      rw [hp, Rat.intCast_neg, Rat.neg_mul, ← Rat.natCast_mul]
      rfl
    | false =>
      show some ((Int.ofNat (n * 10 ^ e) : Int) : Rat) = some ((n : Rat) * 10 ^ Int.ofNat e)
      rw [hp, ← Rat.natCast_mul]
      rfl
  | negSucc e =>
    have hp : (10 : Rat) ^ Int.negSucc e = ((10 ^ (e + 1) : Nat) : Rat)⁻¹ := by
      rw [show Int.negSucc e = -((e + 1 : Nat) : Int) from rfl, Rat.zpow_neg]
      exact congrArg _ (pw_nat (b := 10) (e + 1))
    cases neg with
    | true =>
      show (Math.ofRat (mkRat (-(Int.ofNat n)) (10 ^ (e + 1)))).rat? = some (-(n : Rat) * 10 ^ Int.negSucc e)
      rw [Math.rat?_ofRat, Rat.mkRat_eq_div, Rat.div_def, hp, Rat.intCast_neg]
      rfl
    | false =>
      show (Math.ofRat (mkRat (Int.ofNat n) (10 ^ (e + 1)))).rat? = some ((n : Rat) * 10 ^ Int.negSucc e)
      rw [Math.rat?_ofRat, Rat.mkRat_eq_div, Rat.div_def, hp]
      rfl

/-- spec 011 FR8 (§7.1.4.1.3, steps 2 and 3): so it is for "the result of replacing each significant digit in the decimal
representation of _n_ after the 20th with a 0 digit", and for incrementing it at the 20th. -/
theorem round20_mul_ten {q : Rat} (h : q ≠ 0) (e : Int) (up : Nat) :
    ((Math.ofRat (q * 10 ^ e)).round20 up).bind Math.rat? = (((Math.ofRat q).round20 up).bind Math.rat?).map (· * 10 ^ e) := by
  have hd := leadingDigits_mul_ten h e 20
  have hs : decide (q * 10 ^ e < 0) = decide (q < 0) := by
    have := Rat.mul_lt_mul_right (a := q) (b := 0) (ten_pos e)
    rw [Rat.zero_mul] at this
    exact decide_eq_decide.2 this
  obtain ⟨n, hn⟩ := natAbs_num_ne h
  obtain ⟨m, hm⟩ := natAbs_num_ne (mul_ten_ne h e)
  simp only [Math.round20, fraction?_ofRat] at hd ⊢
  rw [hn, hm] at hd ⊢
  simp only [hd, hs, Option.bind_some, rat?_decimalValue, Option.map_some, ten_add, Rat.mul_assoc]

end EcmaEngine.Binary64
