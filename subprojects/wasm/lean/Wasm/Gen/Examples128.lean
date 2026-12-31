import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vnarrowop__ (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) Sx.S (BitVec.ofNat 128 0) (BitVec.ofNat 128 317315035674829543590654709941074212322) = none := by compute
example : Spec.vnarrowop__ (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) Sx.U (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 170141183460469231731687303715884105728) = none := by compute
example : Spec.vnarrowop__ (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.I64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) Sx.U (BitVec.ofNat 128 9712470888457580602904086528167189813) (BitVec.ofNat 128 0) = none := by compute
example : Spec.vnarrowop__ (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) Sx.U (BitVec.ofNat 128 174940931143340794144888425530773859286) (BitVec.ofNat 128 170141183460469231731687303715884105727) = none := by compute
example : Spec.vnarrowop__ (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) Sx.U (BitVec.ofNat 128 1) (BitVec.ofNat 128 0) = none := by compute
example : Spec.vnarrowop__ (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) Sx.U (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 1) = some (BitVec.ofNat 128 18446744073709551616) := by compute

end Wasm
