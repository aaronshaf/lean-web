import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vternop_ Choices.example_1 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VTernOp.Fnn.RELAXED_MADD (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 0) (BitVec.ofNat 128 0) = some [BitVec.ofNat 128 169808876501059712777343542120893382656] := by compute
example : Spec.vunop_ Choices.example_3 (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VUnOp.Jnn.NEG (BitVec.ofNat 128 0) = some [BitVec.ofNat 128 0] := by compute
example : Spec.vunop_ Choices.example_5 (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VUnOp.Fnn.ABS (BitVec.ofNat 128 340282366920938463463374607431768211455) = some [BitVec.ofNat 128 170141183460469231722463931679029329919] := by compute
example : Spec.vunop_ Choices.example_4 (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VUnOp.Fnn.SQRT (BitVec.ofNat 128 1) = some [BitVec.ofNat 128 2188749418902061056] := by compute
example : Spec.vunop_ Choices.example_1 (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VUnOp.Fnn.ABS (BitVec.ofNat 128 183125533700710845536748647745811566864) = some [BitVec.ofNat 128 12984350240241613805061344029927461136] := by compute

end Wasm
