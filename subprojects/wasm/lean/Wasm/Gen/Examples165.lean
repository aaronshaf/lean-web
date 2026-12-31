import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vunop_ Choices.example_3 (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VUnOp.Fnn.TRUNC (BitVec.ofNat 128 150074079929007622813356198101007142895) = some [BitVec.ofNat 128 150074079929007622809740987746905751552] := by compute
example : Spec.vunop_ Choices.example_3 (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VUnOp.Fnn.ABS (BitVec.ofNat 128 170141183460469231731687303715884105728) = some [BitVec.ofNat 128 0] := by compute
example : Spec.vunop_ Choices.example_1 (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VUnOp.Fnn.NEG (BitVec.ofNat 128 0) = some [BitVec.ofNat 128 170141183460469231740910675752738881536] := by compute
example : Spec.vunop_ Choices.example_4 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VUnOp.Fnn.SQRT (BitVec.ofNat 128 123741892829307703892483195317424096719) = some [BitVec.ofNat 128 104038807622930743621678717807550791680, BitVec.ofNat 128 104038807622930743630902089844405567488, BitVec.ofNat 128 104038807622930743621678717809698275328, BitVec.ofNat 128 104038807622930743630902089846553051136] := by compute

end Wasm
