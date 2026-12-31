import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.iq15mulr_sat_ 128 Sx.S (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 1) = some (BitVec.ofNat 128 340277174624079928635746076935438991360) := by compute
example : Spec.iq15mulr_sat_ 33 Sx.S (BitVec.ofNat 33 8589934591) (BitVec.ofNat 33 4294967296) = some (BitVec.ofNat 33 131072) := by compute
example : Spec.iq15mulr_sat_ 1 Sx.S (BitVec.ofNat 1 0) (BitVec.ofNat 1 0) = none := by compute
example : Spec.iq15mulr_sat_ 32 Sx.S (BitVec.ofNat 32 2147483648) (BitVec.ofNat 32 2147483648) = some (BitVec.ofNat 32 2147483647) := by compute
example : Spec.iq15mulr_sat_ 64 Sx.U (BitVec.ofNat 64 1) (BitVec.ofNat 64 9223372036854775808) = none := by compute
example : Spec.iq15mulr_sat_ 16 Sx.S (BitVec.ofNat 16 32768) (BitVec.ofNat 16 32768) = some (BitVec.ofNat 16 32767) := by compute
example : Spec.iq15mulr_sat_ 128 Sx.S (BitVec.ofNat 128 330604978292315705091242619319256779719) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 128 170141183460469231731687303715884105727) := by compute
example : Spec.iq15mulr_sat_ 64 Sx.S (BitVec.ofNat 64 11792754227532819532) (BitVec.ofNat 64 18446744073709551615) = some (BitVec.ofNat 64 203063654973655) := by compute
example : Spec.iq15mulr_sat_ 1 Sx.U (BitVec.ofNat 1 1) (BitVec.ofNat 1 0) = none := by compute
example : Spec.iq15mulr_sat_ 16 Sx.S (BitVec.ofNat 16 32767) (BitVec.ofNat 16 1813) = some (BitVec.ofNat 16 1813) := by compute
example : Spec.iq15mulr_sat_ 8 Sx.U (BitVec.ofNat 8 0) (BitVec.ofNat 8 128) = none := by compute
example : Spec.iq15mulr_sat_ 16 Sx.S (BitVec.ofNat 16 0) (BitVec.ofNat 16 32767) = some (BitVec.ofNat 16 0) := by compute
example : Spec.iq15mulr_sat_ 128 Sx.U (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 340282366920938463463374607431768211455) = none := by compute
example : Spec.iq15mulr_sat_ 64 Sx.S (BitVec.ofNat 64 0) (BitVec.ofNat 64 0) = some (BitVec.ofNat 64 0) := by compute
example : Spec.iq15mulr_sat_ 16 Sx.U (BitVec.ofNat 16 65535) (BitVec.ofNat 16 1) = none := by compute
example : Spec.iq15mulr_sat_ 32 Sx.S (BitVec.ofNat 32 2147483647) (BitVec.ofNat 32 2147483647) = some (BitVec.ofNat 32 2147483647) := by compute
example : Spec.iq15mulr_sat_ 64 Sx.S (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 1) = some (BitVec.ofNat 64 0) := by compute
example : Spec.iq15mulr_sat_ 7 Sx.S (BitVec.ofNat 7 127) (BitVec.ofNat 7 1) = none := by compute
example : Spec.iq15mulr_sat_ 7 Sx.S (BitVec.ofNat 7 64) (BitVec.ofNat 7 36) = none := by compute
example : Spec.iq15mulr_sat_ 7 Sx.S (BitVec.ofNat 7 1) (BitVec.ofNat 7 78) = none := by compute
example : Spec.iq15mulr_sat_ 2 Sx.S (BitVec.ofNat 2 0) (BitVec.ofNat 2 3) = none := by compute
example : Spec.iq15mulr_sat_ 8 Sx.U (BitVec.ofNat 8 16) (BitVec.ofNat 8 0) = none := by compute
example : Spec.iq15mulr_sat_ 128 Sx.S (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 146840120598084487044944748813627562704) = some (BitVec.ofNat 128 340277885716086226998315862780009983076) := by compute
example : Spec.iq15mulr_sat_ 128 Sx.S (BitVec.ofNat 128 1) (BitVec.ofNat 128 0) = some (BitVec.ofNat 128 0) := by compute
example : Spec.iq15mulr_sat_ 7 Sx.U (BitVec.ofNat 7 1) (BitVec.ofNat 7 64) = none := by compute
example : Spec.iq15mulr_sat_ 2 Sx.U (BitVec.ofNat 2 2) (BitVec.ofNat 2 3) = none := by compute

end Wasm
