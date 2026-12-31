import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vnarrowop__ (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) Sx.S (BitVec.ofNat 128 1) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 128 170141183460469231731687303715884105729) := by compute
example : Spec.vnarrowop__ (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) Sx.S (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 170141183460469231731687303715884105727) = none := by compute
example : Spec.vnarrowop__ (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) Sx.S (BitVec.ofNat 128 146542047804066371214525494865858352632) (BitVec.ofNat 128 1) = some (BitVec.ofNat 128 27669975375223422975) := by compute
example : Spec.vrelop_ (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (VRelOp.Jnn.LE Sx.S (by decide +kernel)) (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 0) = some (BitVec.ofNat 128 340282366920938463463374607431768211455) := by compute
example : Spec.vrelop_ (Shape.X LaneType.I64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) VRelOp.Jnn.NE (BitVec.ofNat 128 0) (BitVec.ofNat 128 340282366920938463463374607431768211455) = some (BitVec.ofNat 128 340282366920938463463374607431768211455) := by compute

end Wasm
