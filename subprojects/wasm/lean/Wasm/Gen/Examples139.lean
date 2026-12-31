import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vrelop_ (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) VRelOp.Jnn.NE (BitVec.ofNat 128 0) (BitVec.ofNat 128 1) = some (BitVec.ofNat 128 255) := by compute
example : Spec.vrelop_ (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (VRelOp.Jnn.LT Sx.U (by decide +kernel)) (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 73613332345760029068913137821856243607) = some (BitVec.ofNat 128 79228162514264337593543950335) := by compute
example : Spec.vrelop_ (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) VRelOp.Jnn.EQ (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 0) = some (BitVec.ofNat 128 0) := by compute
example : Spec.vrelop_ (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (VRelOp.Jnn.LT Sx.U (by decide +kernel)) (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 183022653151629739980181766438986754316) = some (BitVec.ofNat 128 340282366920938463463374607431768211455) := by compute

end Wasm
