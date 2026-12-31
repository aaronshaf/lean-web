import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vbinop_ Choices.example_1 (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VBinOp.Fnn.MAX (BitVec.ofNat 128 180394835585259850635933697141734690939) (BitVec.ofNat 128 1) = some [BitVec.ofNat 128 1] := by compute
example : Spec.vbinop_ Choices.example_4 (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (VBinOp.Jnn.MAX Sx.U (by decide +kernel)) (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 30888175318163876449890036203873762828) = some [BitVec.ofNat 128 170145577064067953447077947753556737548] := by compute
example : Spec.vbinop_ Choices.example_3 (Shape.X LaneType.I64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VBinOp.Jnn.ADD (BitVec.ofNat 128 1) (BitVec.ofNat 128 316975756856545869913877152597239140115) = some [BitVec.ofNat 128 316975756856545869913877152597239140116] := by compute

end Wasm
