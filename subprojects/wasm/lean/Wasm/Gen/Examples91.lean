import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vbinop_ Choices.example_1 (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (VBinOp.Jnn.MAX Sx.U (by decide +kernel)) (BitVec.ofNat 128 1) (BitVec.ofNat 128 255566149182846495914810421830046280635) = some [BitVec.ofNat 128 255566149182846495914810421830046280635] := by compute
example : Spec.vbinop_ Choices.example_1 (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) VBinOp.Jnn.SUB (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some [BitVec.ofNat 128 170141183460469231731687303715884105728] := by compute
example : Spec.vbinop_ Choices.example_2 (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (VBinOp.Jnn.AVGR_U (by decide +kernel)) (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 340282366920938463463374607431768211455) = some [BitVec.ofNat 128 255878995517999805369027768529574723712] := by compute
example : Spec.vbinop_ Choices.example_5 (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (VBinOp.Jnn.AVGR_U (by decide +kernel)) (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 1) = some [BitVec.ofNat 128 170143779648513184874767057851898691584] := by compute

end Wasm
