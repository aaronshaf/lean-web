import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.wideop__ NumType.I64 (Wideop_.Inn.ADD128 (by decide +kernel)) (BitVec.ofNat 64 9223372036854775808) (BitVec.ofNat 64 1) (BitVec.ofNat 64 1) (BitVec.ofNat 64 18446744073709551615) = some (BitVec.ofNat 64 9223372036854775809, BitVec.ofNat 64 0) := by compute
example : Spec.wideop__ NumType.I64 (Wideop_.Inn.SUB128 (by decide +kernel)) (BitVec.ofNat 64 2991386560972099569) (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 6214865573535180430) (BitVec.ofNat 64 1) = some (BitVec.ofNat 64 15223265061146470755, BitVec.ofNat 64 18446744073709551613) := by compute
example : Spec.wideop__ NumType.I64 (Wideop_.Inn.SUB128 (by decide +kernel)) (BitVec.ofNat 64 9223372036854775807) (BitVec.ofNat 64 9223372036854775807) (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 18446744073709551615) = some (BitVec.ofNat 64 9223372036854775808, BitVec.ofNat 64 9223372036854775807) := by compute

end Wasm
