import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vrelop_ (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (VRelOp.Jnn.GE Sx.U (by decide +kernel)) (BitVec.ofNat 128 1) (BitVec.ofNat 128 1) = some (BitVec.ofNat 128 340282366920938463463374607431768211455) := by compute
example : Spec.vrelop_ (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VRelOp.Fnn.LT (BitVec.ofNat 128 90349463627685161721183389238023393581) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 128 18446744073709551615) := by compute
example : Spec.vrelop_ (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VRelOp.Fnn.GE (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 1) = some (BitVec.ofNat 128 0) := by compute
example : Spec.vrelop_ (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) VRelOp.Jnn.EQ (BitVec.ofNat 128 1) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 128 1329227995784915872903807060280344320) := by compute

end Wasm
