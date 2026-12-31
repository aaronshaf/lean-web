import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vbinop_ Choices.example_1 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.PMAX (BitVec.ofNat 128 0) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some [BitVec.ofNat 128 0] := by compute
example : Spec.vbinop_ Choices.example_1 (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.DIV (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 1) = some [BitVec.ofNat 128 169808876501059712777343542120893382656] := by compute
example : Spec.vbinop_ Choices.example_2 (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.MUL (BitVec.ofNat 128 295092907126664967766199673364571057260) (BitVec.ofNat 128 303527043521482819173900155319129880727) = some [BitVec.ofNat 128 170058106710732674505728166423984267718] := by compute

end Wasm
