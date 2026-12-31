import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vbinop_ Choices.example_1 (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (VBinOp.Jnn.SUB_SAT Sx.S (by decide +kernel)) (BitVec.ofNat 128 1) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some [BitVec.ofNat 128 168811955464684315858783496655603761153] := by compute
example : Spec.vbinop_ Choices.example_1 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.SUB (BitVec.ofNat 128 1) (BitVec.ofNat 128 340282366920938463463374607431768211455) = some [BitVec.ofNat 128 169808876501059712777343542120893382656] := by compute
example : Spec.vbinop_ Choices.example_3 (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.ADD (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some [BitVec.ofNat 128 170141183460469231731687303715884105728] := by compute
example : Spec.vbinop_ Choices.example_4 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.RELAXED_MIN (BitVec.ofNat 128 179542062388642627136179465030842633247) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some [BitVec.ofNat 128 179542062388642627136179465030842633247] := by compute

end Wasm
