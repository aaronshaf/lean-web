import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vunop_ Choices.example_2 (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VUnOp.Jnn.NEG (BitVec.ofNat 128 0) = some [BitVec.ofNat 128 0] := by compute
example : Spec.vunop_ Choices.example_2 (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) VUnOp.Jnn.NEG (BitVec.ofNat 128 1) = some [BitVec.ofNat 128 65535] := by compute
example : Spec.vunop_ Choices.example_1 (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (VUnOp.Jnn.POPCNT (by decide +kernel)) (BitVec.ofNat 128 0) = some [BitVec.ofNat 128 0] := by compute
example : Spec.vunop_ Choices.example_5 (Shape.X LaneType.I64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VUnOp.Jnn.ABS (BitVec.ofNat 128 170141183460469231731687303715884105728) = some [BitVec.ofNat 128 170141183460469231731687303715884105728] := by compute
example : Spec.vunop_ Choices.example_5 (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) VUnOp.Jnn.ABS (BitVec.ofNat 128 170141183460469231731687303715884105727) = some [BitVec.ofNat 128 168817168123491315528873315506820546817] := by compute
example : Spec.vunop_ Choices.example_2 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VUnOp.Fnn.TRUNC (BitVec.ofNat 128 170141183460469231731687303715884105728) = some [BitVec.ofNat 128 170141183460469231731687303715884105728] := by compute

end Wasm
