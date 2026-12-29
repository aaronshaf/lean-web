import Wasm.Gen.Clauses

/-!
# When a premise is undefined

The official texts of SpecTec disagree about a function whose clause has a premise that is undefined, such as `i < 2^(N-1)` for
N = 0. The official tool's evaluator goes on to the next clause, and the generated functions do as it does (`firstTaken`). The formal
semantics of SpecTec makes the whole call undefined (`firstStrict`): `docs/spec-issues/spectec-undefined-premise.md`.

In eight functions such a premise comes before another clause. Four of them, `$signed_`, `$inv_signed_`, `$idiv_` and
`$irelaxed_swizzle_lane_`, are the same with either reading. The other four, `$sat_s_`, `$iabs_`, `$imin_` and `$imax_`, are the same for
every width but 0, and nothing in the language gives them that width: the first is only used in saturating addition and
subtraction, which are undefined there anyway, and the others only on the lanes of a vector. So no module can tell which reading is
meant.
-/

namespace Wasm

/-- spec 016 FR1: the functions that this is about: a new version of the specification that adds one stops the build here. -/
theorem functions_with_undefined_premises : Spec.withUndefinedPremises.map (·.1) =
    ["iabs_", "idiv_", "imax_", "imin_", "inv_signed_", "irelaxed_swizzle_lane_", "sat_s_", "signed_"] := rfl

/-- spec 016 FR1: and all that uses the four for which the reading matters, which the last part of this module is about. -/
theorem uses_that_matter : Spec.withUndefinedPremises.filter (·.1 ∈ ["iabs_", "imax_", "imin_", "sat_s_"]) =
    [("iabs_", ["vunop_"]), ("imax_", ["vbinop_"]), ("imin_", ["vbinop_"]), ("sat_s_", ["iadd_sat_", "isub_sat_"])] := by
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

/-- spec 016 FR1: `$sat_s_` is only used on the sum and the difference of two signed numbers, which the width 0 has none of. -/
theorem saturating_sums (N : Nat) (i_1 i_2 : iN N) :
    (do let n ← Spec.signed_ N i_1.toNat
        let m ← Spec.signed_ N i_2.toNat
        let k ← firstStrict (Spec.sat_s__tried N (n + m))
        uN.mk? N (← Spec.inv_signed_ N k)) = Spec.iadd_sat_ N .S i_1 i_2 ∧
      (do let n ← Spec.signed_ N i_1.toNat
          let m ← Spec.signed_ N i_2.toNat
          let k ← firstStrict (Spec.sat_s__tried N (n - m))
          uN.mk? N (← Spec.inv_signed_ N k)) = Spec.isub_sat_ N .S i_1 i_2 := by
  unfold Spec.iadd_sat_ Spec.isub_sat_
  by_cases h : 1 ≤ N
  · simp [sat_s_strict h]
  · simp [signed_none h]

end Wasm
