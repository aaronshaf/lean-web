import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vrelop_ (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VRelOp.Fnn.GE (BitVec.ofNat 128 166381896494399185639501727712330978032) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 128 0) := by compute
example : Spec.vrelop_ (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VRelOp.Fnn.GT (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 64994841971266771874409225017395916108) = some (BitVec.ofNat 128 79228162495817593524129366015) := by compute
example : Spec.vshiftop_ (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (VShiftOp.Jnn.SHR Sx.U) (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 32 2030559110) = some (BitVec.ofNat 128 2658455991569831745807614120560689152) := by compute
example : Spec.vshiftop_ (IShape.mk (Shape.X LaneType.I64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) VShiftOp.Jnn.SHL (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 32 2147483647) = some (BitVec.ofNat 128 170141183460469231740910675752738881536) := by compute

end Wasm
