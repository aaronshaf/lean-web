import Wasm.Gen.Clauses
import Wasm.Nans

/-!
# When a premise is undefined

The official texts of SpecTec disagree about a function whose clause has a premise that is undefined, such as `i < 2^(N-1)` for
N = 0. The official tool's evaluator goes on to the next clause, and the generated functions do as it does (`firstTaken`). The formal
semantics of SpecTec makes the whole call undefined (`firstStrict`): `docs/spec-issues/spectec-undefined-premise.md`.

In 28 functions such a premise comes before another clause. Eleven are about integers. Four of them, `$signed_`, `$inv_signed_`, `$idiv_` and
`$irelaxed_swizzle_lane_`, are the same with either reading. The others, `$sat_s_`, `$iabs_`, `$imin_`, `$imax_`,
`$irelaxed_q15mulr_`, `$aligned` and `$tearing`, are the same for every width but 0, and nothing in the language gives them that width: the first is only used
where the result is undefined there anyway, the last two for the width of an access, and the others only on the lanes of a vector. `$is_shared` is about
memories, and undefined for one that is not there: nothing has a result for that one with either reading.

The other 16 are about floating-point numbers, for which the premises compute what number one is. An infinity and a NaN are none, but those
have clauses of their own before. Of these functions 13 are the same with either reading for every number of every width, `$trunc__` and
`$relaxed_trunc__` where the width of the integers is not 0, and `$fround_` for the two widths that there are; `$ieee_`, which uses it, is
undefined for every other one. So no module can tell which reading is meant.
-/

namespace Wasm

/-- spec 016 FR1: the functions that this is about: a new version of the specification that adds one stops the build here. -/
theorem functions_with_undefined_premises : Spec.withUndefinedPremises.map (·.1) =
    ["aligned", "demote__", "fceil_", "fexp_", "ffloor_", "fmax_", "fmin_", "fnearest_", "fpmax_", "fpmin_", "fround_", "fsqrt_near_", "ftrunc_", "iabs_",
      "idiv_", "imax_", "imin_", "inv_fmagbits_", "inv_signed_", "irelaxed_q15mulr_", "irelaxed_swizzle_lane_", "is_shared", "promote__", "relaxed_trunc__",
      "sat_s_", "signed_", "tearing", "trunc__"] := rfl

/-- spec 016 FR1: and all that uses those for which the width matters, which the last part of this module is about. -/
theorem uses_that_matter : Spec.withUndefinedPremises.filter (·.1 ∈ ["aligned", "iabs_", "imax_", "imin_", "sat_s_", "fround_", "irelaxed_q15mulr_",
      "relaxed_trunc__", "trunc__"]) =
    [("aligned", ["Step", "Step_pure", "Step_read", "Step_shared"]),
      ("fround_", ["ieee_"]), ("iabs_", ["vunop_"]), ("imax_", ["vbinop_"]), ("imin_", ["vbinop_"]), ("irelaxed_q15mulr_", ["vbinop_"]), ("relaxed_trunc__", ["lcvtop__"]),
      ("sat_s_", ["iadd_sat_", "iq15mulr_sat_", "isub_sat_", "narrow__", "trunc_sat__"]), ("trunc__", ["cvtop__", "relaxed_trunc__"])] := by
  decide +kernel

/-! ## The four that are the same with either reading -/

theorem signed_strict (N i : Nat) : firstStrict (Spec.signed__tried N i) = Spec.signed_ N i := by
  unfold Spec.signed__tried Spec.signed_
  by_cases h : 1 ≤ N <;> simp only [h, true_and, false_and, ite_true, ite_false, firstStrict]
  by_cases a : i < 2 ^ (N - 1) <;> simp only [a, ite_true, ite_false, firstStrict]
  by_cases b : 2 ^ (N - 1) ≤ i <;> by_cases c : i < 2 ^ N <;> simp [b, c, firstStrict]

/-- A number of N bits has a signed value whenever N is not 0. -/
theorem signed_isSome {N : Nat} (h : 1 ≤ N) (i : iN N) : ∃ n, Spec.signed_ N i.toNat = some n := by
  have := i.isLt
  unfold Spec.signed_
  by_cases low : i.toNat < 2 ^ (N - 1)
  · exact ⟨_, ite_eq_left ⟨h, low⟩⟩
  · exact ⟨_, (ite_eq_right (by simp [low])).trans (ite_eq_left ⟨h, by omega, this⟩)⟩

theorem signed_none {N : Nat} (h : ¬1 ≤ N) (i : Nat) : Spec.signed_ N i = none := by unfold Spec.signed_; simp [h]

theorem inv_signed_strict (N : Nat) (i : Int) : firstStrict (Spec.inv_signed__tried N i) = Spec.inv_signed_ N i := by
  unfold Spec.inv_signed__tried Spec.inv_signed_
  generalize ((2 ^ (N - 1) : Nat) : Int) = half
  by_cases h : 1 ≤ N <;> by_cases a : 0 ≤ i <;> by_cases b : i < half <;> by_cases c : -half ≤ i <;> by_cases d : i < 0 <;>
    simp only [h, a, b, c, d, true_and, false_and, and_false, ite_true, ite_false, firstStrict]

theorem idiv_strict (N : Nat) (sx : Sx) (i_1 i_2 : iN N) : firstStrict (Spec.idiv__tried N sx i_1 i_2) = Spec.idiv_ N sx i_1 i_2 := by
  cases sx with
  | U => unfold Spec.idiv__tried Spec.idiv_; by_cases z : i_2.toNat = 0 <;> simp [z, firstStrict]
  | S =>
    unfold Spec.idiv__tried Spec.idiv_
    by_cases z : i_2.toNat = 0
    · simp [z, firstStrict]
    by_cases h : 1 ≤ N
    · obtain ⟨n, hn⟩ := signed_isSome h i_1
      obtain ⟨m, hm⟩ := signed_isSome h i_2
      by_cases m0 : m = 0
      · simp [z, hn, hm, m0, firstStrict]
      · by_cases q : (n : Rat) / (m : Rat) = ((2 ^ (N - 1) : Nat) : Rat) <;>
          simp [z, hn, hm, m0, h, q, firstStrict, -Rat.natCast_pow]
    · simp [z, signed_none h, firstStrict]

theorem irelaxed_swizzle_lane_strict (P : Choices) (N : Nat) (cs : List (iN N)) (i : iN N) :
    firstStrict (Spec.irelaxed_swizzle_lane__tried P N cs i) = Spec.irelaxed_swizzle_lane_ P N cs i := by
  unfold Spec.irelaxed_swizzle_lane__tried Spec.irelaxed_swizzle_lane_
  by_cases l : i.toNat < cs.length
  · simp [l, firstStrict]
  by_cases h : 1 ≤ N
  · obtain ⟨n, hn⟩ := signed_isSome h i
    by_cases neg : n < 0 <;> simp [l, hn, neg, firstStrict]
  · -- The only number of 0 bits is 0, so there is no lane at all.
    have : N = 0 := by omega
    subst this
    have : i.toNat = 0 := by have := i.isLt; omega
    have : cs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp [signed_none (N := 0) (by omega), firstStrict]

/-! ## The four that differ at the width 0 -/

theorem sat_s_strict {N : Nat} (h : 1 ≤ N) (i : Int) : firstStrict (Spec.sat_s__tried N i) = some (Spec.sat_s_ N i) := by
  unfold Spec.sat_s__tried Spec.sat_s_
  simp only [h, true_and, ite_true]
  split
  · rfl
  · split <;> rfl

theorem iabs_strict {N : Nat} (h : 1 ≤ N) (i : iN N) : firstStrict (Spec.iabs__tried N i) = Spec.iabs_ N i := by
  obtain ⟨n, hn⟩ := signed_isSome h i
  unfold Spec.iabs__tried Spec.iabs_
  by_cases c : n ≥ 0 <;> simp only [hn, c, ite_true, ite_false, firstStrict] <;> simp [c]

theorem imin_strict {N : Nat} (h : 1 ≤ N) (sx : Sx) (i_1 i_2 : iN N) :
    firstStrict (Spec.imin__tried N sx i_1 i_2) = Spec.imin_ N sx i_1 i_2 := by
  obtain ⟨n, hn⟩ := signed_isSome h i_1
  obtain ⟨m, hm⟩ := signed_isSome h i_2
  cases sx with
  | U =>
    unfold Spec.imin__tried Spec.imin_
    by_cases a : i_1.toNat ≤ i_2.toNat
    · simp [a, firstStrict]
    · simp [a, Nat.lt_of_not_le a, firstStrict]
  | S =>
    unfold Spec.imin__tried Spec.imin_
    by_cases c : n ≤ m <;> simp only [hn, hm, c, ite_true, ite_false, firstStrict] <;> simp [c]

theorem imax_strict {N : Nat} (h : 1 ≤ N) (sx : Sx) (i_1 i_2 : iN N) :
    firstStrict (Spec.imax__tried N sx i_1 i_2) = Spec.imax_ N sx i_1 i_2 := by
  obtain ⟨n, hn⟩ := signed_isSome h i_1
  obtain ⟨m, hm⟩ := signed_isSome h i_2
  cases sx with
  | U =>
    unfold Spec.imax__tried Spec.imax_
    by_cases a : i_1.toNat ≥ i_2.toNat
    · simp only [a, ite_true, firstStrict]
    · have b : i_1.toNat < i_2.toNat := by omega
      simp only [a, b, ite_true, ite_false, firstStrict]
  | S =>
    unfold Spec.imax__tried Spec.imax_
    by_cases c : n ≥ m <;> simp only [hn, hm, c, ite_true, ite_false, firstStrict] <;> simp [c]

/-- spec 016 FR1: at the width 0 these four differ, which is why a reading had to be chosen (DEC-7). -/
theorem readings_differ_at_zero :
    firstStrict (Spec.sat_s__tried 0 5) = none ∧ Spec.sat_s_ 0 5 = 5 ∧
      firstStrict (Spec.iabs__tried 0 0) = none ∧ Spec.iabs_ 0 0 = some 0 ∧
      firstStrict (Spec.imin__tried 0 .S 0 0) = none ∧ Spec.imin_ 0 .S 0 0 = some 0 ∧
      firstStrict (Spec.imax__tried 0 .S 0 0) = none ∧ Spec.imax_ 0 .S 0 0 = some 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## Floating-point numbers -/

section Floats

open Numbers

variable {N : Nat} {P : Choices}

/-- A width that has a significand is one of floating-point numbers. -/
theorem width_of_digits {M : Nat} (h : Spec.M N = some M) : ∃ M E B, Width N M E B := by
  unfold Spec.M Spec.signif at h
  split at h
  · exact ⟨_, _, _, width_32⟩
  · exact ⟨_, _, _, width_64⟩
  · cases h

/-- A number that is no infinity and no NaN has a value, whatever the width is: there are none of another width. -/
theorem norm_value {m : Nat} {exp : Int} (ok : FNMag.NORM_ok N m exp) : ∃ q, Spec.fmag_ N (.NORM m exp ok) = some q := by
  obtain ⟨M, h, _⟩ := ok
  obtain ⟨M, E, B, w⟩ := width_of_digits h
  exact ⟨_, by rw [fmag_eq w]; rfl⟩

theorem subnorm_value {m : Nat} (ok : FNMag.SUBNORM_ok N m) : ∃ q, Spec.fmag_ N (.SUBNORM m ok) = some q := by
  obtain ⟨M, h, _⟩ := ok
  obtain ⟨M, E, B, w⟩ := width_of_digits h
  exact ⟨_, by rw [fmag_eq w]; rfl⟩

theorem nan_canon {n : Nat} (ok : FNMag.NAN_ok N n) : ∃ c, Spec.canon_ N = some c := by
  obtain ⟨_, M, h, _⟩ := ok
  obtain ⟨M, E, B, w⟩ := width_of_digits h
  exact ⟨_, Nans.canon_eq w⟩

/-- What is known of a number of any width: it has a value, or is an infinity, or a NaN of a width that has a canonical one. -/
theorem number_cases (z : fN N) : (∃ q, Spec.fval_ N z = some q) ∨ (z = .POS .INF ∨ z = .NEG .INF) ∨ Nans.IsNan z ∧ ∃ c, Spec.canon_ N = some c := by
  rcases z with (⟨m, exp, ok⟩ | ⟨m, ok⟩ | _ | ⟨n, ok⟩) | (⟨m, exp, ok⟩ | ⟨m, ok⟩ | _ | ⟨n, ok⟩)
  · exact .inl (norm_value ok)
  · exact .inl (subnorm_value ok)
  · exact .inr (.inl (.inl rfl))
  · exact .inr (.inr ⟨trivial, nan_canon ok⟩)
  · obtain ⟨q, h⟩ := norm_value ok; exact .inl ⟨-q, by rw [Spec.fval_, h]; rfl⟩
  · obtain ⟨q, h⟩ := subnorm_value ok; exact .inl ⟨-q, by rw [Spec.fval_, h]; rfl⟩
  · exact .inr (.inl (.inr rfl))
  · exact .inr (.inr ⟨trivial, nan_canon ok⟩)

/-- Where no premise is undefined, both readings are the same. -/
theorem same_reading {α : Type} : ∀ {all : List (Tried α)}, (∀ t ∈ all, t ≠ .undefined) → firstStrict all = firstTaken all
  | [], _ => rfl
  | .taken _ :: _, _ => rfl
  | .no :: rest, h => same_reading (all := rest) fun t ht => h t (by simp [ht])
  | .undefined :: _, h => absurd rfl (h .undefined (by simp))

set_option hygiene false in
/-- For a function of one number: each case with what is known of it. -/
macro "each_number " f:ident t:ident z:ident : tactic => `(tactic| (
  rw [$f:ident]
  refine same_reading ?_
  rcases $z:ident with (⟨m, exp, ok⟩ | ⟨_ | m, ok⟩ | _ | ⟨n, ok⟩) | (⟨m, exp, ok⟩ | ⟨_ | m, ok⟩ | _ | ⟨n, ok⟩)
  case POS.INF | NEG.INF => simp [$t:ident]
  case POS.SUBNORM.zero | NEG.SUBNORM.zero =>
    obtain ⟨q, hq⟩ := subnorm_value ok
    simp only [$t:ident, hq]
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    first
    | (subst ht; simp; done)
    | (rcases ht with rfl | rfl <;> (repeat' split) <;> simp)
  case POS.NAN | NEG.NAN =>
    obtain ⟨c, hc⟩ := nan_canon ok
    simp only [$t:ident, hc]
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> (repeat' split) <;> simp
  case POS.NORM | NEG.NORM =>
    obtain ⟨q, hq⟩ := norm_value ok
    simp only [$t:ident, hq]
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> (repeat' split) <;> simp
  case POS.SUBNORM.succ | NEG.SUBNORM.succ =>
    obtain ⟨q, hq⟩ := subnorm_value ok
    simp only [$t:ident, hq]
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> (repeat' split) <;> simp))

theorem fceil_strict (z : fN N) : firstStrict (Spec.fceil__tried P N z) = Spec.fceil_ P N z := by
  each_number Spec.fceil__eq_first Spec.fceil__tried z

theorem ffloor_strict (z : fN N) : firstStrict (Spec.ffloor__tried P N z) = Spec.ffloor_ P N z := by
  each_number Spec.ffloor__eq_first Spec.ffloor__tried z

theorem ftrunc_strict (z : fN N) : firstStrict (Spec.ftrunc__tried P N z) = Spec.ftrunc_ P N z := by
  each_number Spec.ftrunc__eq_first Spec.ftrunc__tried z

theorem fnearest_strict (z : fN N) : firstStrict (Spec.fnearest__tried P N z) = Spec.fnearest_ P N z := by
  each_number Spec.fnearest__eq_first Spec.fnearest__tried z

theorem promote_strict {N' : Nat} (z : fN N) : firstStrict (Spec.promote___tried P N N' z) = Spec.promote__ P N N' z := by
  each_number Spec.promote___eq_first Spec.promote___tried z

theorem demote_strict {N' : Nat} (z : fN N) : firstStrict (Spec.demote___tried P N N' z) = Spec.demote__ P N N' z := by
  each_number Spec.demote___eq_first Spec.demote___tried z

/-- A number that is no infinity and no NaN has a value. -/
theorem has_value {z : fN N} (a : z ≠ .POS .INF) (b : z ≠ .NEG .INF) (c : ∀ n ok, z ≠ .POS (.NAN n ok)) (d : ∀ n ok, z ≠ .NEG (.NAN n ok)) :
    ∃ q, Spec.fval_ N z = some q := by
  rcases number_cases z with h | (h | h) | ⟨h, _⟩
  · exact h
  · exact absurd h a
  · exact absurd h b
  · rcases z with (_ | _ | _ | _) | (_ | _ | _ | _) <;> simp [Nans.IsNan] at h
    · exact absurd rfl (c _ _)
    · exact absurd rfl (d _ _)

theorem fmin_strict (z_1 z_2 : fN N) : firstStrict (Spec.fmin__tried P N z_1 z_2) = Spec.fmin_ P N z_1 z_2 := by
  rw [Spec.fmin__eq_first]
  refine same_reading ?_
  unfold Spec.fmin__tried
  split <;> intro t ht <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  case h_11 =>
    obtain ⟨q1, h1⟩ := has_value (N := N) (z := z_1) (by simp_all) (by simp_all) (by simp_all) (by simp_all)
    obtain ⟨q2, h2⟩ := has_value (N := N) (z := z_2) (by simp_all) (by simp_all) (by simp_all) (by simp_all)
    simp only [h1, h2] at ht
    rcases ht with rfl | rfl <;> split <;> simp
  all_goals (first | subst ht | rcases ht with rfl | rfl) <;> (repeat' split) <;> simp

theorem fmax_strict (z_1 z_2 : fN N) : firstStrict (Spec.fmax__tried P N z_1 z_2) = Spec.fmax_ P N z_1 z_2 := by
  rw [Spec.fmax__eq_first]
  refine same_reading ?_
  unfold Spec.fmax__tried
  split <;> intro t ht <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  case h_11 =>
    obtain ⟨q1, h1⟩ := has_value (N := N) (z := z_1) (by simp_all) (by simp_all) (by simp_all) (by simp_all)
    obtain ⟨q2, h2⟩ := has_value (N := N) (z := z_2) (by simp_all) (by simp_all) (by simp_all) (by simp_all)
    simp only [h1, h2] at ht
    rcases ht with rfl | rfl <;> split <;> simp
  all_goals (first | subst ht | rcases ht with rfl | rfl) <;> (repeat' split) <;> simp

/-- Whether one number is below another one always has an answer. -/
theorem flt_some (z_1 z_2 : fN N) : ∃ u, Spec.flt_ N z_1 z_2 = some u := by
  unfold Spec.flt_
  split
  case h_11 =>
    obtain ⟨q1, h1⟩ := has_value (N := N) (z := z_1) (by simp_all) (by simp_all) (by simp_all) (by simp_all)
    obtain ⟨q2, h2⟩ := has_value (N := N) (z := z_2) (by simp_all) (by simp_all) (by simp_all) (by simp_all)
    simp only [h1, h2, Option.bind_eq_bind, Option.bind_some]
    split <;> exact ⟨_, rfl⟩
  all_goals (repeat' split) <;> exact ⟨_, rfl⟩

theorem fpmin_strict (z_1 z_2 : fN N) : firstStrict (Spec.fpmin__tried N z_1 z_2) = Spec.fpmin_ N z_1 z_2 := by
  obtain ⟨u, h⟩ := flt_some z_2 z_1
  rw [Spec.fpmin__eq_first]
  refine same_reading ?_
  simp only [Spec.fpmin__tried, h, List.mem_cons, List.not_mem_nil, or_false]
  rintro t (rfl | rfl) <;> (repeat' split) <;> simp

theorem fpmax_strict (z_1 z_2 : fN N) : firstStrict (Spec.fpmax__tried N z_1 z_2) = Spec.fpmax_ N z_1 z_2 := by
  obtain ⟨u, h⟩ := flt_some z_1 z_2
  rw [Spec.fpmax__eq_first]
  refine same_reading ?_
  simp only [Spec.fpmax__tried, h, List.mem_cons, List.not_mem_nil, or_false]
  rintro t (rfl | rfl) <;> (repeat' split) <;> simp

/-- A width has floating-point numbers, or no number of digits, no exponents and no bias. -/
theorem width_or_none (N : Nat) : (∃ M E B, Width N M E B) ∨ Spec.M N = none ∧ Spec.E N = none ∧ Spec.fbias N = none := by
  by_cases h : N = 32
  · subst h; exact .inl ⟨_, _, _, width_32⟩
  by_cases h' : N = 64
  · subst h'; exact .inl ⟨_, _, _, width_64⟩
  have e : Spec.E N = none := by unfold Spec.E Spec.expon; split <;> simp_all
  refine .inr ⟨by unfold Spec.M Spec.signif; split <;> simp_all, e, by unfold Spec.fbias; rw [e]; rfl⟩

theorem fexp_strict (q : Rat) : firstStrict (Spec.fexp__tried N q) = Spec.fexp_ N q := by
  rcases width_or_none N with ⟨M, E, B, w⟩ | ⟨_, _, none⟩
  case inr => unfold Spec.fexp__tried Spec.fexp_; by_cases h : q > 0 <;> simp only [h, none] <;> (repeat' split) <;> simp_all [firstStrict]
  rw [Spec.fexp__eq_first]
  refine same_reading ?_
  unfold Spec.fexp__tried
  by_cases h : q > 0
  · obtain ⟨i, hi⟩ : ∃ i, Spec.log2z q = some i := by unfold Spec.log2z; rw [ite_eq_left h]; exact ⟨_, rfl⟩
    simp only [hi, w.bias, List.mem_cons, List.not_mem_nil, or_false]
    rintro t (rfl | rfl) <;> (repeat' split) <;> simp
  · simp [h]

theorem fround_strict {M E B : Nat} (w : Width N M E B) (n : Nat) (exp : Int) : firstStrict (Spec.fround__tried N n exp) = Spec.fround_ N n exp := by
  rw [Spec.fround__eq_first]
  refine same_reading ?_
  simp only [Spec.fround__tried, w.digits, w.bias, List.mem_cons, List.not_mem_nil, or_false]
  rintro t (rfl | rfl | rfl | rfl) <;> (repeat' split) <;> simp

/-- spec 016 FR1: `$ieee_`, the only one that uses `$fround_`, has no result for a width without floating-point numbers. -/
theorem no_other_width_rounds (h : ∀ M E B, ¬Width N M E B) (q : Rat) : Spec.ieee_ N q = none := by
  rcases width_or_none N with ⟨M, E, B, w⟩ | ⟨m, _, b⟩
  · exact absurd w (h M E B)
  · have no : ¬FNMag.SUBNORM_ok N 0 := by rintro ⟨M, hM, _⟩; rw [m] at hM; cases hM
    unfold Spec.ieee_
    split
    · first | rfl | rw [dite_eq_right no]
    · unfold Spec.fexp_; rw [m, b]; simp

theorem inv_fmagbits_strict (n m : Nat) : firstStrict (Spec.inv_fmagbits__tried N n m) = Spec.inv_fmagbits_ N n m := by
  rcases width_or_none N with ⟨M, E, B, w⟩ | ⟨_, e, b⟩
  case inr => unfold Spec.inv_fmagbits__tried Spec.inv_fmagbits_; simp only [e, b]; by_cases h : n = 0 <;> simp [h, firstStrict]
  rw [Spec.inv_fmagbits__eq_first]
  refine same_reading ?_
  simp only [Spec.inv_fmagbits__tried, w.exponents, List.mem_cons, List.not_mem_nil, or_false]
  rintro t (rfl | rfl | rfl | rfl) <;> (repeat' split) <;> simp

theorem fsqrt_near_strict (q : Rat) (i : Int) (n : Nat) : firstStrict (Spec.fsqrt_near__tried N q i n) = Spec.fsqrt_near_ N q i n := by
  rw [Spec.fsqrt_near__eq_first]
  refine same_reading ?_
  simp only [Spec.fsqrt_near__tried, pow2_eq, List.mem_cons, List.not_mem_nil, or_false]
  rintro t (rfl | rfl) <;> (repeat' split) <;> simp

/-- To a width that is not 0. -/
theorem trunc_strict {N' : Nat} (h : 1 ≤ N') (sx : Sx) (z : fN N) : firstStrict (Spec.trunc___tried N N' sx z) = Spec.trunc__ N N' sx z := by
  cases sx <;> each_number Spec.trunc___eq_first Spec.trunc___tried z

/-- And in the relaxed one, for which a NaN and an infinity are no rational numbers. -/
theorem relaxed_trunc_strict {N' : Nat} (h : 1 ≤ N') (sx : Sx) (z : fN N) :
    firstStrict (Spec.relaxed_trunc___tried P N N' sx z) = Spec.relaxed_trunc__ P N N' sx z := by
  rw [Spec.relaxed_trunc___eq_first]
  refine same_reading ?_
  have big {p : FNMag N} : Spec.rational N p = true → ∃ q, Spec.fmag_ N p = some q := by
    intro r
    cases p with
    | NORM _ _ ok => exact norm_value ok
    | SUBNORM _ ok => exact subnorm_value ok
    | INF => cases r
    | NAN _ _ => cases r
  cases sx <;> cases z <;> (
    rename_i p
    simp only [Spec.relaxed_trunc___tried, List.mem_cons, List.not_mem_nil, or_false]
    by_cases r : Spec.rational N p = true
    · obtain ⟨q, hq⟩ := big r
      simp only [hq, r, h, ite_true]
      rintro t (rfl | rfl) <;> (repeat' split) <;> simp
    · simp only [r]
      rintro t (rfl | rfl) <;> simp)

/-- Of numbers of 2 bits or more: the document uses it for 16. -/
theorem irelaxed_q15mulr_strict (h : 1 ≤ N) (sx : Sx) (i_1 i_2 : iN N) :
    firstStrict (Spec.irelaxed_q15mulr__tried P N sx i_1 i_2) = Spec.irelaxed_q15mulr_ P N sx i_1 i_2 := by
  rw [Spec.irelaxed_q15mulr__eq_first]
  refine same_reading ?_
  have : ∃ n, Spec.inv_signed_ N (-((2 ^ (N - 1) : Nat) : Int)) = some n := by
    have half := Nat.two_pow_pos (N - 1)
    have whole : 2 ^ N = 2 ^ (N - 1) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
    refine ⟨2 ^ (N - 1), ?_⟩
    unfold Spec.inv_signed_
    rw [ite_eq_right (by omega), ite_eq_left (by omega), whole]
    rw [show -((2 ^ (N - 1) : Nat) : Int) + ((2 ^ (N - 1) * 2 : Nat) : Int) = ((2 ^ (N - 1) : Nat) : Int) by omega]
    rfl
  obtain ⟨n, hn⟩ := this
  cases sx with
  | U => simp [Spec.irelaxed_q15mulr__tried]
  | S =>
    simp only [Spec.irelaxed_q15mulr__tried, hn, List.mem_cons, List.not_mem_nil, or_false]
    rintro t (rfl | rfl) <;> (repeat' split) <;> simp_all

end Floats

/-! ## Where the language uses them -/

/-- spec 016 FR1: no lane has the width 0. -/
theorem lanes_have_a_width (lt : LaneType) : 1 ≤ Spec.lsizenn lt := by cases lt <;> decide

/-- spec 016 FR1: `$iabs_` is only used on the lanes of a vector, where both readings give the same. -/
theorem abs_of_vectors (sh : Shape) (v : Vec_ .V128) :
    Spec.ivunop_ (fun N i => firstStrict (Spec.iabs__tried N i)) sh v = Spec.ivunop_ Spec.iabs_ sh v := by
  unfold Spec.ivunop_
  split <;> simp only [iabs_strict (lanes_have_a_width _)]

/-- An operator on the lanes of two vectors only depends on what it does for the widths of lanes. -/
theorem ivbinopsx_congr {f g : (N : Nat) → Sx → iN N → iN N → Option (iN N)}
    (same : ∀ (lt : LaneType) (sx : Sx) (a b : iN (Spec.lsizenn lt)), f (Spec.lsizenn lt) sx a b = g (Spec.lsizenn lt) sx a b)
    (sh : Shape) (sx : Sx) (v_1 v_2 : Vec_ .V128) : Spec.ivbinopsx_ f sh sx v_1 v_2 = Spec.ivbinopsx_ g sh sx v_1 v_2 := by
  have same (lt : LaneType) (sx : Sx) : f (Spec.lsizenn lt) sx = g (Spec.lsizenn lt) sx := funext fun a => funext fun b => same lt sx a b
  unfold Spec.ivbinopsx_
  split <;> simp only [same]

/-- spec 016 FR1: and so are `$imin_` and `$imax_`. -/
theorem min_and_max_of_vectors (sh : Shape) (sx : Sx) (v_1 v_2 : Vec_ .V128) :
    Spec.ivbinopsx_ (fun N sx i_1 i_2 => firstStrict (Spec.imin__tried N sx i_1 i_2)) sh sx v_1 v_2 =
        Spec.ivbinopsx_ Spec.imin_ sh sx v_1 v_2 ∧
      Spec.ivbinopsx_ (fun N sx i_1 i_2 => firstStrict (Spec.imax__tried N sx i_1 i_2)) sh sx v_1 v_2 =
        Spec.ivbinopsx_ Spec.imax_ sh sx v_1 v_2 :=
  ⟨ivbinopsx_congr (fun lt => imin_strict (lanes_have_a_width lt)) sh sx v_1 v_2,
    ivbinopsx_congr (fun lt => imax_strict (lanes_have_a_width lt)) sh sx v_1 v_2⟩

/-- spec 016 FR1: all five functions that use `$sat_s_` make a number without a sign of what it gives, which is undefined at the width 0:
so what they compute with it is the same. -/
theorem saturated (N : Nat) (i : Int) : (firstStrict (Spec.sat_s__tried N i)).bind (Spec.inv_signed_ N) = Spec.inv_signed_ N (Spec.sat_s_ N i) := by
  by_cases h : 1 ≤ N
  · rw [sat_s_strict h]; rfl
  · have none (j : Int) : Spec.inv_signed_ N j = none := by unfold Spec.inv_signed_; simp [h]
    rw [none]
    cases firstStrict (Spec.sat_s__tried N i) <;> simp [none]

/-- spec 016 FR1: and this is how each of them uses it. -/
theorem uses_of_sat_s (N N' : Nat) (i_1 i_2 : iN N) (z : fN N) (h : ¬Nans.IsNan z) (h' : z ≠ .POS .INF ∧ z ≠ .NEG .INF) :
    Spec.iadd_sat_ N .S i_1 i_2 = (do uN.mk? N (← Spec.inv_signed_ N (Spec.sat_s_ N ((← Spec.signed_ N i_1.toNat) + (← Spec.signed_ N i_2.toNat))))) ∧
      Spec.isub_sat_ N .S i_1 i_2 = (do uN.mk? N (← Spec.inv_signed_ N (Spec.sat_s_ N ((← Spec.signed_ N i_1.toNat) - (← Spec.signed_ N i_2.toNat))))) ∧
      Spec.narrow__ N N' .S i_1 = (do uN.mk? N' (← Spec.inv_signed_ N' (Spec.sat_s_ N' (← Spec.signed_ N i_1.toNat)))) ∧
      Spec.iq15mulr_sat_ N .S i_1 i_2 = (do
        let i ← Spec.inv_signed_ (2 * N) ((← Spec.signed_ N i_1.toNat) * (← Spec.signed_ N i_2.toNat) + ((2 ^ 14 : Nat) : Int))
        let j ← Spec.ishr_ (2 * N) .S (← uN.mk? (2 * N) i) (← uN.mk? (2 * N) 15)
        uN.mk? N (← Spec.inv_signed_ N (Spec.sat_s_ N (← Spec.signed_ (2 * N) j.toNat)))) ∧
      Spec.trunc_sat__ N N' .S z = (do
        let i ← uN.mk? N' (← Spec.inv_signed_ N' (Spec.sat_s_ N' (Spec.truncz (← Spec.fval_ N z))))
        some (some i)) := by
  refine ⟨rfl, rfl, rfl, by simp [Spec.iq15mulr_sat_], ?_⟩
  rcases z with (_ | _ | _ | _) | (_ | _ | _ | _) <;> first | rfl | exact absurd trivial h | exact absurd rfl h'.1 | exact absurd rfl h'.2

/-- spec 016 FR1: `$irelaxed_q15mulr_`, `$trunc__` and `$relaxed_trunc__` get the widths of lanes and of numbers. -/
theorem numbers_have_a_width (nt : NumType) : 1 ≤ Spec.size nt := by cases nt <;> decide

/-- spec 016 FR7: whether an address is aligned has one answer for every width but 0, and an atomic instruction has none of that width. -/
theorem aligned_strict {N : Nat} (h : N ≠ 0) (i : Nat) : firstStrict (Spec.aligned_tried i N) = some (Spec.aligned i N) := by
  unfold Spec.aligned_tried Spec.aligned
  by_cases a : 8 * i % N = 0 <;> simp [h, a, firstStrict]

/-- spec 016 FR7: so has whether an access can tear. -/
theorem tearing_strict {N : Nat} (h : N ≠ 0) (nt : NumType) (i : Nat) : firstStrict (Spec.tearing_tried nt N i) = some (Spec.tearing nt N i) := by
  unfold Spec.tearing_tried Spec.tearing
  cases nt <;> by_cases a : 8 * i % N = 0 <;> by_cases b : N ≤ 32 <;> simp [h, a, b, firstStrict]

/-- spec 016 FR7: a memory that is not there is not a shared one here, and nothing can be read from it or written to it in either reading. -/
theorem no_memory (z : State) (x : MemIdx) (h : (do (Spec.sof z).MEMS[← (Spec.fof z).MODULE.MEMS[x.toNat]?]?) = none) :
    Spec.is_shared z x = some false ∧ Spec.mem z x = none ∧ Spec.sharedmem z x = none ∧ ∀ i j bs, Spec.with_mem z x i j bs = none := by
  have not : Spec.is_shared z x = some false := by
    unfold Spec.is_shared
    refine ite_eq_right ?_
    rintro ⟨a, ha, mi, hm, _⟩
    simp only [Option.mem_def] at ha hm
    simp [ha, hm] at h
  refine ⟨not, ?_, ?_, fun i j bs => ?_⟩
  · simpa [Spec.mem, not] using h
  · simp [Spec.sharedmem, not]
  · cases e : (Spec.fof z).MODULE.MEMS[x.toNat]? with
    | none => simp [Spec.with_mem, not, e]
    | some a => simp only [e, Option.bind_eq_bind, Option.bind_some] at h; simp [Spec.with_mem, not, e, h]

theorem accesses_have_a_width (nt : NumType) (op : Option (StoreOp nt)) (n : Nat) (h : Spec.atomicsize nt op = some n) : n ≠ 0 := by
  have width (sz : Sz) : sz.i ≠ 0 := by have := sz.h; simp only [Sz.mk_ok] at this; omega
  cases op with
  | none => obtain rfl := Option.some.inj h; exact Nat.ne_of_gt (numbers_have_a_width nt)
  | some op => cases nt <;> cases op <;> obtain rfl := Option.some.inj h <;> exact width _

end Wasm
