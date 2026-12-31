import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vunop_ Choices.example_4 (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VUnOp.Fnn.FLOOR (BitVec.ofNat 128 115747202208389320587813853764898280323) = some [BitVec.ofNat 128 115747202208389320587813853764898280323] := by compute
example : Spec.vunop_ Choices.example_2 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VUnOp.Fnn.ABS (BitVec.ofNat 128 170141183460469231731687303715884105727) = some [BitVec.ofNat 128 170141183420855150465331762880109871103] := by compute
example : Spec.vunpack (StorageType.REF none HeapType.I31) = none := by compute
example : Spec.vunpack StorageType.V128 = some VecType.V128 := by compute
example : Spec.vunpack StorageType.I16 = none := by compute
example : Spec.vunpack StorageType.I8 = none := by compute
example : Spec.vunpack StorageType.F64 = none := by compute
example : Spec.vunpack StorageType.F32 = none := by compute
example : Spec.vunpack StorageType.I64 = none := by compute
example : Spec.vunpack StorageType.I32 = none := by compute
example : Spec.vunpack StorageType.BOT = none := by compute
example : Spec.vvbinop_ VecType.V128 VVBinOp.OR (BitVec.ofNat 128 1) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some [BitVec.ofNat 128 170141183460469231731687303715884105727] := by compute
example : Spec.vvbinop_ VecType.V128 VVBinOp.AND (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 319399493616149418969995504254297504659) = some [BitVec.ofNat 128 170141183460469231731687303715884105728] := by compute
example : Spec.vvbinop_ VecType.V128 VVBinOp.AND (BitVec.ofNat 128 0) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some [BitVec.ofNat 128 0] := by compute
example : Spec.vvbinop_ VecType.V128 VVBinOp.XOR (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 340282366920938463463374607431768211455) = some [BitVec.ofNat 128 170141183460469231731687303715884105728] := by compute
example : Spec.vvbinop_ VecType.V128 VVBinOp.OR (BitVec.ofNat 128 3743722065592187236743528847484975374) (BitVec.ofNat 128 1) = some [BitVec.ofNat 128 3743722065592187236743528847484975375] := by compute

end Wasm
