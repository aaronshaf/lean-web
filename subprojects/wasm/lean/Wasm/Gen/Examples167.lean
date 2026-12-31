import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vunop_ Choices.example_2 (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VUnOp.Fnn.SQRT (BitVec.ofNat 128 1) = some [BitVec.ofNat 128 2188749418902061056] := by compute
example : Spec.vunop_ Choices.example_3 (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VUnOp.Fnn.NEAREST (BitVec.ofNat 128 1) = some [BitVec.ofNat 128 0] := by compute
example : Spec.vunop_ Choices.example_4 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VUnOp.Fnn.NEAREST (BitVec.ofNat 128 196031284321817425269232545528485512035) = some [BitVec.ofNat 128 170141183494374364095051120672022463360] := by compute
example : Spec.vunop_ Choices.example_2 (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VUnOp.Fnn.FLOOR (BitVec.ofNat 128 92566670524704955637486986597445082913) = some [BitVec.ofNat 128 92566670524704955635293411434595090432] := by compute

end Wasm
