import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vrelop_ (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VRelOp.Fnn.NE (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 128 340282366920938463463374607431768211455) := by compute
example : Spec.vrelop_ (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VRelOp.Fnn.LE (BitVec.ofNat 128 72600743480868052772876811887497302560) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 128 79228162514264337593543950335) := by compute
example : Spec.vrelop_ (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VRelOp.Fnn.LT (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 128 0) := by compute
example : Spec.vrelop_ (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VRelOp.Fnn.EQ (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 1) = some (BitVec.ofNat 128 0) := by compute

end Wasm
