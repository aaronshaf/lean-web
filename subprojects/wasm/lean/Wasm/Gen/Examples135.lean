import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vrelop_ (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VRelOp.Fnn.NE (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 128 340282366920938463463374607431768211455) := by compute
example : Spec.vrelop_ (Shape.X LaneType.I64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) (VRelOp.Jnn.LT Sx.S (by decide +kernel)) (BitVec.ofNat 128 0) (BitVec.ofNat 128 1) = some (BitVec.ofNat 128 18446744073709551615) := by compute
example : Spec.vrelop_ (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VRelOp.Jnn.EQ (BitVec.ofNat 128 262816058511950865376180804119347675574) (BitVec.ofNat 128 340282366920938463463374607431768211455) = some (BitVec.ofNat 128 0) := by compute
example : Spec.vrelop_ (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (VRelOp.Jnn.GT Sx.U (by decide +kernel)) (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 340282366920938463463374607431768211455) = some (BitVec.ofNat 128 0) := by compute

end Wasm
