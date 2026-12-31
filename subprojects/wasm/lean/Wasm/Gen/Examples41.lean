import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.ibitselect_ 128 (BitVec.ofNat 128 1) (BitVec.ofNat 128 192263277680591614754095786754993526775) (BitVec.ofNat 128 302624913085715990474873351951590410035) = some (BitVec.ofNat 128 21291323865262372097297980032664408261) := by compute
example : Spec.ibitselect_ 8 (BitVec.ofNat 8 255) (BitVec.ofNat 8 127) (BitVec.ofNat 8 255) = some (BitVec.ofNat 8 255) := by compute
example : Spec.ibitselect_ 64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 9223372036854775807) = some (BitVec.ofNat 64 9223372036854775809) := by compute
example : Spec.ibitselect_ 32 (BitVec.ofNat 32 2704670749) (BitVec.ofNat 32 2147483647) (BitVec.ofNat 32 26122176) = some (BitVec.ofNat 32 2138531903) := by compute
example : Spec.ibitselect_ 128 (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 128 340282366920938463463374607431768211455) := by compute
example : Spec.ibitselect_ 64 (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 0) (BitVec.ofNat 64 9223372036854775807) = some (BitVec.ofNat 64 9223372036854775807) := by compute

end Wasm
