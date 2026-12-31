import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.ibitselect_ 64 (BitVec.ofNat 64 6526114747607000097) (BitVec.ofNat 64 9223372036854775807) (BitVec.ofNat 64 9223372036854775807) = some (BitVec.ofNat 64 6526114747607000097) := by compute
example : Spec.ibitselect_ 2 (BitVec.ofNat 2 1) (BitVec.ofNat 2 2) (BitVec.ofNat 2 0) = some (BitVec.ofNat 2 2) := by compute
example : Spec.ibitselect_ 7 (BitVec.ofNat 7 115) (BitVec.ofNat 7 63) (BitVec.ofNat 7 1) = some (BitVec.ofNat 7 63) := by compute
example : Spec.ibitselect_ 64 (BitVec.ofNat 64 9223372036854775808) (BitVec.ofNat 64 9223372036854775808) (BitVec.ofNat 64 1) = some (BitVec.ofNat 64 9223372036854775808) := by compute
example : Spec.ibitselect_ 7 (BitVec.ofNat 7 95) (BitVec.ofNat 7 0) (BitVec.ofNat 7 63) = some (BitVec.ofNat 7 31) := by compute
example : Spec.ibitselect_ 32 (BitVec.ofNat 32 1) (BitVec.ofNat 32 2147483648) (BitVec.ofNat 32 0) = some (BitVec.ofNat 32 2147483648) := by compute
example : Spec.ibitselect_ 64 (BitVec.ofNat 64 9223372036854775807) (BitVec.ofNat 64 0) (BitVec.ofNat 64 6815945229223531050) = some (BitVec.ofNat 64 6815945229223531050) := by compute
example : Spec.ibitselect_ 7 (BitVec.ofNat 7 63) (BitVec.ofNat 7 127) (BitVec.ofNat 7 127) = some (BitVec.ofNat 7 63) := by compute
example : Spec.ibitselect_ 33 (BitVec.ofNat 33 1) (BitVec.ofNat 33 4916837879) (BitVec.ofNat 33 4294967295) = some (BitVec.ofNat 33 4294967297) := by compute
example : Spec.ibitselect_ 7 (BitVec.ofNat 7 1) (BitVec.ofNat 7 64) (BitVec.ofNat 7 72) = some (BitVec.ofNat 7 0) := by compute
example : Spec.ibitselect_ 7 (BitVec.ofNat 7 0) (BitVec.ofNat 7 1) (BitVec.ofNat 7 0) = some (BitVec.ofNat 7 1) := by compute
example : Spec.ibitselect_ 64 (BitVec.ofNat 64 9223372036854775808) (BitVec.ofNat 64 18264876792259255335) (BitVec.ofNat 64 1) = some (BitVec.ofNat 64 18264876792259255334) := by compute
example : Spec.ibitselect_ 33 (BitVec.ofNat 33 4294967296) (BitVec.ofNat 33 1) (BitVec.ofNat 33 1) = some (BitVec.ofNat 33 0) := by compute
example : Spec.ibitselect_ 33 (BitVec.ofNat 33 4294967296) (BitVec.ofNat 33 4294967295) (BitVec.ofNat 33 8589934591) = some (BitVec.ofNat 33 4294967296) := by compute
example : Spec.ibitselect_ 33 (BitVec.ofNat 33 4294967295) (BitVec.ofNat 33 135646690) (BitVec.ofNat 33 8321063599) = some (BitVec.ofNat 33 4026392559) := by compute
example : Spec.ibitselect_ 7 (BitVec.ofNat 7 0) (BitVec.ofNat 7 63) (BitVec.ofNat 7 64) = some (BitVec.ofNat 7 63) := by compute
example : Spec.ibitselect_ 7 (BitVec.ofNat 7 64) (BitVec.ofNat 7 64) (BitVec.ofNat 7 127) = some (BitVec.ofNat 7 64) := by compute

end Wasm
