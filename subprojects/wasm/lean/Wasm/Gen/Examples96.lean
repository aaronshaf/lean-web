import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vbinop_ Choices.example_3 (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (VBinOp.Jnn.MIN Sx.S (by decide +kernel)) (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 1) = some [BitVec.ofNat 128 1329227995784915872903807060280344575] := by compute
example : Spec.vbinop_ Choices.example_4 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.MUL (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 1) = some [BitVec.ofNat 128 170141183460469231731687303715884105728] := by compute
example : Spec.vbinop_ Choices.example_3 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.PMIN (BitVec.ofNat 128 0) (BitVec.ofNat 128 21174590255993527056493223459571793409) = some [BitVec.ofNat 128 78628652324810157916129230337] := by compute
example : Spec.vbinop_ Choices.example_3 (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (VBinOp.Jnn.MUL (by decide +kernel)) (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 1) = some [BitVec.ofNat 128 65535] := by compute

end Wasm
