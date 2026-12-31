import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.ivshufflop_ (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) [] (BitVec.ofNat 128 300887429468713190600977707440892094552) (BitVec.ofNat 128 177258992477046608916981499723717748612) = none := by compute
example : Spec.ivshufflop_ (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) [BitVec.ofNat 8 21, BitVec.ofNat 8 1] (BitVec.ofNat 128 0) (BitVec.ofNat 128 0) = none := by compute
example : Spec.ivshufflop_ (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) [BitVec.ofNat 8 0, BitVec.ofNat 8 2] (BitVec.ofNat 128 27252978301215853058976536769464859261) (BitVec.ofNat 128 1) = none := by compute
example : Spec.ivshufflop_ (Shape.X LaneType.I64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) [BitVec.ofNat 8 2, BitVec.ofNat 8 0] (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 128 18446744073709551615) := by compute
example : Spec.ixor_ 128 (BitVec.ofNat 128 1) (BitVec.ofNat 128 0) = some (BitVec.ofNat 128 1) := by compute
example : Spec.ixor_ 1 (BitVec.ofNat 1 0) (BitVec.ofNat 1 0) = some (BitVec.ofNat 1 0) := by compute
example : Spec.ixor_ 0 (BitVec.ofNat 0 0) (BitVec.ofNat 0 0) = some (BitVec.ofNat 0 0) := by compute
example : Spec.ixor_ 8 (BitVec.ofNat 8 127) (BitVec.ofNat 8 0) = some (BitVec.ofNat 8 127) := by compute
example : Spec.ixor_ 64 (BitVec.ofNat 64 9223372036854775807) (BitVec.ofNat 64 1) = some (BitVec.ofNat 64 9223372036854775806) := by compute
example : Spec.ixor_ 16 (BitVec.ofNat 16 1) (BitVec.ofNat 16 32767) = some (BitVec.ofNat 16 32766) := by compute
example : Spec.ixor_ 64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 14846084804450164369) = some (BitVec.ofNat 64 14846084804450164368) := by compute
example : Spec.ixor_ 1 (BitVec.ofNat 1 1) (BitVec.ofNat 1 0) = some (BitVec.ofNat 1 1) := by compute

end Wasm
