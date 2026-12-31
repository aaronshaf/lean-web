import Wasm.Gen.DocumentNumerics

/-!
What the examples of the generated functions choose where the specification leaves something open. Do not edit.
-/

namespace Wasm

/-- The choices 1 of the examples. -/
def Choices.example_1 : Choices where
  ND := false
  R_fmadd := Relaxed2.mk 0 (by decide +kernel)
  R_fmax := Relaxed4.mk 0 (by decide +kernel)
  R_fmin := Relaxed4.mk 0 (by decide +kernel)
  R_idot := Relaxed2.mk 0 (by decide +kernel)
  R_idot_add := Relaxed2.mk 0 (by decide +kernel)
  R_iq15mulr := Relaxed2.mk 0 (by decide +kernel)
  R_laneselect := Relaxed2.mk 0 (by decide +kernel)
  R_swizzle := Relaxed2.mk 0 (by decide +kernel)
  R_trunc_s := Relaxed2.mk 0 (by decide +kernel)
  R_trunc_u := Relaxed2.mk 0 (by decide +kernel)
  dots := ()

/-- The choices 2 of the examples. -/
def Choices.example_2 : Choices where
  ND := true
  R_fmadd := Relaxed2.mk 0 (by decide +kernel)
  R_fmax := Relaxed4.mk 0 (by decide +kernel)
  R_fmin := Relaxed4.mk 0 (by decide +kernel)
  R_idot := Relaxed2.mk 0 (by decide +kernel)
  R_idot_add := Relaxed2.mk 0 (by decide +kernel)
  R_iq15mulr := Relaxed2.mk 0 (by decide +kernel)
  R_laneselect := Relaxed2.mk 0 (by decide +kernel)
  R_swizzle := Relaxed2.mk 0 (by decide +kernel)
  R_trunc_s := Relaxed2.mk 0 (by decide +kernel)
  R_trunc_u := Relaxed2.mk 0 (by decide +kernel)
  dots := ()

/-- The choices 3 of the examples. -/
def Choices.example_3 : Choices where
  ND := true
  R_fmadd := Relaxed2.mk 1 (by decide +kernel)
  R_fmax := Relaxed4.mk 1 (by decide +kernel)
  R_fmin := Relaxed4.mk 1 (by decide +kernel)
  R_idot := Relaxed2.mk 1 (by decide +kernel)
  R_idot_add := Relaxed2.mk 1 (by decide +kernel)
  R_iq15mulr := Relaxed2.mk 1 (by decide +kernel)
  R_laneselect := Relaxed2.mk 1 (by decide +kernel)
  R_swizzle := Relaxed2.mk 1 (by decide +kernel)
  R_trunc_s := Relaxed2.mk 1 (by decide +kernel)
  R_trunc_u := Relaxed2.mk 1 (by decide +kernel)
  dots := ()

/-- The choices 4 of the examples. -/
def Choices.example_4 : Choices where
  ND := true
  R_fmadd := Relaxed2.mk 0 (by decide +kernel)
  R_fmax := Relaxed4.mk 2 (by decide +kernel)
  R_fmin := Relaxed4.mk 2 (by decide +kernel)
  R_idot := Relaxed2.mk 0 (by decide +kernel)
  R_idot_add := Relaxed2.mk 0 (by decide +kernel)
  R_iq15mulr := Relaxed2.mk 0 (by decide +kernel)
  R_laneselect := Relaxed2.mk 0 (by decide +kernel)
  R_swizzle := Relaxed2.mk 0 (by decide +kernel)
  R_trunc_s := Relaxed2.mk 0 (by decide +kernel)
  R_trunc_u := Relaxed2.mk 0 (by decide +kernel)
  dots := ()

/-- The choices 5 of the examples. -/
def Choices.example_5 : Choices where
  ND := true
  R_fmadd := Relaxed2.mk 1 (by decide +kernel)
  R_fmax := Relaxed4.mk 3 (by decide +kernel)
  R_fmin := Relaxed4.mk 3 (by decide +kernel)
  R_idot := Relaxed2.mk 1 (by decide +kernel)
  R_idot_add := Relaxed2.mk 1 (by decide +kernel)
  R_iq15mulr := Relaxed2.mk 1 (by decide +kernel)
  R_laneselect := Relaxed2.mk 1 (by decide +kernel)
  R_swizzle := Relaxed2.mk 1 (by decide +kernel)
  R_trunc_s := Relaxed2.mk 1 (by decide +kernel)
  R_trunc_u := Relaxed2.mk 1 (by decide +kernel)
  dots := ()

end Wasm
