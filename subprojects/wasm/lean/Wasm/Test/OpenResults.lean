import Wasm.Test.RelaxedSentences
import Wasm.Test.Runs

/-!
# What the machine does where an operator has several results

The source gives all results of an operator as a list. Where that has every number of a type, the machine must not make it for a run that takes another one.
-/

namespace Wasm.Test.OpenResults

open Machine Runs

variable {N N' : Nat} {P : Choices}

/-- spec 016 FR3, FR16: the relaxed truncation of the machine is the source's, for every number and every choice. -/
theorem relaxedTrunc_eq (h : 1 ≤ N') (sx : Sx) (z : fN N) : relaxedTrunc P N N' sx z = Spec.relaxed_trunc__ P N N' sx z := by
  -- With the first choice it is what it is in the deterministic profile.
  have first {X : Type} (R : Relaxed2) (hR : ¬(P.ND = true ∧ R.i ≠ 0)) (a b : X) : Spec.relaxed2 P R a b = some a := by
    by_cases nd : P.ND = true
    · have zero : R.i = 0 := Classical.byContradiction fun n => hR ⟨nd, n⟩
      simp [Spec.relaxed2, nd, zero]
    · simp [Spec.relaxed2, nd]
  have det {X : Type} (R : Relaxed2) (a b : X) : Spec.relaxed2 { P with ND := false } R a b = some a := by simp [Spec.relaxed2]
  have sat := Sentences.relaxed_trunc_is_sat (P := { P with ND := false }) (by simp) h sx z
  cases sx <;>
  · simp only [relaxedTrunc]
    split
    · rfl
    · next c => rw [← sat]; cases z <;> simp only [Spec.relaxed_trunc__, first _ c, det]

/-- spec 016 FR3, FR16: and so is what the machine makes of a lane, for every conversion. -/
theorem convertLane_eq (sh_1 sh_2 : Shape) (op : VCvtOp sh_1 sh_2) (c : Lane_ (Spec.lanetype sh_1)) : convertLane P sh_1 sh_2 op c = Spec.lcvtop__ P sh_1 sh_2 op c := by
  obtain ⟨lt_1, M_1, h_1⟩ := sh_1
  obtain ⟨lt_2, M_2, h_2⟩ := sh_2
  cases lt_1 <;> cases lt_2 <;> first
    | rfl
    | (cases op <;> first
        | rfl
        | exact relaxedTrunc_eq (N' := Spec.lsizenn2 .I32) (by decide) _ _
        | exact relaxedTrunc_eq (N' := Spec.lsizenn2 .I64) (by decide) _ _)

/-- spec 016 FR3, FR11: a relaxed truncation of a NaN and of numbers out of range has a result, that of `trunc_sat` in the deterministic profile. -/
def truncations_out_of_range_have_a_result : Bool :=
  let lanes (instruction vector : String) : List Came := [0, 1, 2, 3].map fun i => body s!"(result i32) (i32x4.extract_lane {i} ({instruction} (v128.const {vector})))"
  lanes "i32x4.relaxed_trunc_f32x4_s" "f32x4 nan inf -inf 5e9" = [i32s [0], i32s [0x7FFFFFFF], i32s [0x80000000], i32s [0x7FFFFFFF]] ∧
  lanes "i32x4.relaxed_trunc_f32x4_u" "f32x4 nan:0x1 -1 3e9 5e9" = [i32s [0], i32s [0], i32s [3000000000], i32s [0xFFFFFFFF]] ∧
  lanes "i32x4.relaxed_trunc_f64x2_s_zero" "f64x2 -3e9 -nan" = [i32s [0x80000000], i32s [0], i32s [0], i32s [0]] ∧
  lanes "i32x4.relaxed_trunc_f64x2_u_zero" "f64x2 inf 7.9" = [i32s [0xFFFFFFFF], i32s [7], i32s [0], i32s [0]]

#guard truncations_out_of_range_have_a_result

end Wasm.Test.OpenResults
