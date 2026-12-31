import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vbinop_ Choices.example_5 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.MUL (BitVec.ofNat 128 40793725098672262786383361569981641559) (BitVec.ofNat 128 214168538547338198838330351896726167435) = some [BitVec.ofNat 128 170711945084311973626559993751328001865] := by compute
example : Spec.vbinop_ Choices.example_3 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.SUB (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 0) = some [BitVec.ofNat 128 170141183460469231731687303715884105728] := by compute
example : Spec.vbinop_ Choices.example_2 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.DIV (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 1) = some [BitVec.ofNat 128 169808876501059712777343542118750093312, BitVec.ofNat 128 339950059961528944509030845834634199040, BitVec.ofNat 128 169808876540673794034475710915522068480, BitVec.ofNat 128 339950060001143025766163014631406174208, BitVec.ofNat 128 169808876501059712786566914155604869120, BitVec.ofNat 128 339950059961528944518254217871488974848, BitVec.ofNat 128 169808876540673794043699082952376844288, BitVec.ofNat 128 339950060001143025775386386668260950016] := by compute

end Wasm
