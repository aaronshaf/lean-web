import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vbinop_ Choices.example_1 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.RELAXED_MAX (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 0) = some [BitVec.ofNat 128 169808876501059712777343542120893382656] := by compute
example : Spec.vbinop_ Choices.example_3 (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VBinOp.Jnn.ADD (BitVec.ofNat 128 317190978304002186544028788228342253106) (BitVec.ofNat 128 1) = some [BitVec.ofNat 128 317190978304002186544028788228342253107] := by compute
example : Spec.vbinop_ Choices.example_4 (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (VBinOp.Jnn.ADD_SAT Sx.U (by decide +kernel)) (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 260731887122277827213379759480907563809) = some [BitVec.ofNat 128 340277874995031386482466963244559434529] := by compute

end Wasm
