import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.wideop__ NumType.I64 (Wideop_.Inn.ADD128 (by decide +kernel)) (BitVec.ofNat 64 1) (BitVec.ofNat 64 0) (BitVec.ofNat 64 9223372036854775808) (BitVec.ofNat 64 0) = some (BitVec.ofNat 64 9223372036854775809, BitVec.ofNat 64 0) := by compute
example : Spec.wideop__ NumType.I64 (Wideop_.Inn.SUB128 (by decide +kernel)) (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 9223372036854775808) (BitVec.ofNat 64 9223372036854775807) (BitVec.ofNat 64 17343989370049330372) = some (BitVec.ofNat 64 9223372036854775808, BitVec.ofNat 64 10326126740514997052) := by compute
example : Spec.wideop__ NumType.I64 (Wideop_.Inn.ADD128 (by decide +kernel)) (BitVec.ofNat 64 0) (BitVec.ofNat 64 310479958766571511) (BitVec.ofNat 64 1) (BitVec.ofNat 64 9223372036854775808) = some (BitVec.ofNat 64 1, BitVec.ofNat 64 9533851995621347319) := by compute

end Wasm
