import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vshufflop_ (BShape.mk (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) [BitVec.ofNat 8 31, BitVec.ofNat 8 0, BitVec.ofNat 8 16, BitVec.ofNat 8 15, BitVec.ofNat 8 1, BitVec.ofNat 8 30, BitVec.ofNat 8 2, BitVec.ofNat 8 29, BitVec.ofNat 8 3, BitVec.ofNat 8 28, BitVec.ofNat 8 4, BitVec.ofNat 8 27, BitVec.ofNat 8 5, BitVec.ofNat 8 26, BitVec.ofNat 8 6, BitVec.ofNat 8 0] (BitVec.ofNat 128 62713477665213787714649462444633760032) (BitVec.ofNat 128 84064528138684436402547477028587843888) = some (BitVec.ofNat 128 42733782475244077108466716852549066815) := by compute
example : Spec.vshufflop_ (BShape.mk (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) [BitVec.ofNat 8 2, BitVec.ofNat 8 95] (BitVec.ofNat 128 0) (BitVec.ofNat 128 170141183460469231731687303715884105727) = none := by compute
example : Spec.vshufflop_ (BShape.mk (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) [] (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 170141183460469231731687303715884105728) = none := by compute
example : Spec.vshufflop_ (BShape.mk (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) [] (BitVec.ofNat 128 332058995840959028369673155422870259374) (BitVec.ofNat 128 94785351313018381567475417139680400091) = none := by compute
example : Spec.vshufflop_ (BShape.mk (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) [BitVec.ofNat 8 255] (BitVec.ofNat 128 1) (BitVec.ofNat 128 340282366920938463463374607431768211455) = none := by compute

end Wasm
