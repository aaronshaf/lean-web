import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vunop_ Choices.example_5 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VUnOp.Fnn.NEG (BitVec.ofNat 128 170141183460469231731687303715884105728) = some [BitVec.ofNat 128 39614081266355540835774234624] := by compute
example : Spec.vunop_ Choices.example_3 (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VUnOp.Fnn.CEIL (BitVec.ofNat 128 170141183460469231731687303715884105728) = some [BitVec.ofNat 128 170141183460469231731687303715884105728] := by compute
example : Spec.vunop_ Choices.example_2 (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VUnOp.Fnn.FLOOR (BitVec.ofNat 128 1) = some [BitVec.ofNat 128 0] := by compute
example : Spec.vunop_ Choices.example_4 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VUnOp.Fnn.NEG (BitVec.ofNat 128 24381447924095883697940111110578153653) = some [BitVec.ofNat 128 194522631424179196677536211588526942389] := by compute
example : Spec.vunop_ Choices.example_1 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VUnOp.Fnn.CEIL (BitVec.ofNat 128 78773045023582005087440041419436883905) = some [BitVec.ofNat 128 84405977771956239200482824170784849920] := by compute

end Wasm
