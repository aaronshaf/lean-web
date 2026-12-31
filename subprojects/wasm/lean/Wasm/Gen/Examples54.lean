import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.ior_ 7 (BitVec.ofNat 7 0) (BitVec.ofNat 7 1) = some (BitVec.ofNat 7 1) := by compute
example : Spec.ior_ 33 (BitVec.ofNat 33 1) (BitVec.ofNat 33 4294967295) = some (BitVec.ofNat 33 4294967295) := by compute
example : Spec.ior_ 7 (BitVec.ofNat 7 26) (BitVec.ofNat 7 64) = some (BitVec.ofNat 7 90) := by compute
example : Spec.ipopcnt_ 128 (BitVec.ofNat 128 0) = some (BitVec.ofNat 128 0) := by compute
example : Spec.ipopcnt_ 32 (BitVec.ofNat 32 2147483648) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ipopcnt_ 64 (BitVec.ofNat 64 9223372036854775808) = some (BitVec.ofNat 64 1) := by compute
example : Spec.ipopcnt_ 33 (BitVec.ofNat 33 4294967296) = some (BitVec.ofNat 33 1) := by compute
example : Spec.ipopcnt_ 32 (BitVec.ofNat 32 149560958) = some (BitVec.ofNat 32 16) := by compute
example : Spec.ipopcnt_ 0 (BitVec.ofNat 0 0) = some (BitVec.ofNat 0 0) := by compute
example : Spec.ipopcnt_ 16 (BitVec.ofNat 16 65535) = some (BitVec.ofNat 16 16) := by compute
example : Spec.ipopcnt_ 1 (BitVec.ofNat 1 1) = some (BitVec.ofNat 1 1) := by compute
example : Spec.ipopcnt_ 128 (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 128 127) := by compute
example : Spec.ipopcnt_ 8 (BitVec.ofNat 8 1) = some (BitVec.ofNat 8 1) := by compute
example : Spec.ipopcnt_ 64 (BitVec.ofNat 64 9223372036854775807) = some (BitVec.ofNat 64 63) := by compute
example : Spec.ipopcnt_ 128 (BitVec.ofNat 128 288511806150171944641318789103957409858) = some (BitVec.ofNat 128 53) := by compute
example : Spec.ipopcnt_ 16 (BitVec.ofNat 16 5489) = some (BitVec.ofNat 16 7) := by compute
example : Spec.ipopcnt_ 32 (BitVec.ofNat 32 2147483647) = some (BitVec.ofNat 32 31) := by compute
example : Spec.ipopcnt_ 33 (BitVec.ofNat 33 4294967295) = some (BitVec.ofNat 33 32) := by compute
example : Spec.ipopcnt_ 128 (BitVec.ofNat 128 1) = some (BitVec.ofNat 128 1) := by compute
example : Spec.ipopcnt_ 32 (BitVec.ofNat 32 4294967295) = some (BitVec.ofNat 32 32) := by compute
example : Spec.ipopcnt_ 16 (BitVec.ofNat 16 0) = some (BitVec.ofNat 16 0) := by compute
example : Spec.ipopcnt_ 16 (BitVec.ofNat 16 32768) = some (BitVec.ofNat 16 1) := by compute
example : Spec.ipopcnt_ 1 (BitVec.ofNat 1 0) = some (BitVec.ofNat 1 0) := by compute
example : Spec.ipopcnt_ 7 (BitVec.ofNat 7 64) = some (BitVec.ofNat 7 1) := by compute
example : Spec.ipopcnt_ 64 (BitVec.ofNat 64 0) = some (BitVec.ofNat 64 0) := by compute
example : Spec.ipopcnt_ 8 (BitVec.ofNat 8 0) = some (BitVec.ofNat 8 0) := by compute
example : Spec.ipopcnt_ 16 (BitVec.ofNat 16 1) = some (BitVec.ofNat 16 1) := by compute
example : Spec.ipopcnt_ 128 (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 128 1) := by compute
example : Spec.ipopcnt_ 32 (BitVec.ofNat 32 0) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ipopcnt_ 64 (BitVec.ofNat 64 18446744073709551615) = some (BitVec.ofNat 64 64) := by compute
example : Spec.ipopcnt_ 128 (BitVec.ofNat 128 340282366920938463463374607431768211455) = some (BitVec.ofNat 128 128) := by compute
example : Spec.ipopcnt_ 32 (BitVec.ofNat 32 1) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ipopcnt_ 7 (BitVec.ofNat 7 1) = some (BitVec.ofNat 7 1) := by compute
example : Spec.ipopcnt_ 64 (BitVec.ofNat 64 2589283026338815299) = some (BitVec.ofNat 64 40) := by compute
example : Spec.ipopcnt_ 8 (BitVec.ofNat 8 127) = some (BitVec.ofNat 8 7) := by compute
example : Spec.ipopcnt_ 16 (BitVec.ofNat 16 32767) = some (BitVec.ofNat 16 15) := by compute
example : Spec.ipopcnt_ 2 (BitVec.ofNat 2 1) = some (BitVec.ofNat 2 1) := by compute
example : Spec.ipopcnt_ 64 (BitVec.ofNat 64 1) = some (BitVec.ofNat 64 1) := by compute
example : Spec.ipopcnt_ 7 (BitVec.ofNat 7 127) = some (BitVec.ofNat 7 7) := by compute
example : Spec.ipopcnt_ 33 (BitVec.ofNat 33 1) = some (BitVec.ofNat 33 1) := by compute
example : Spec.ipopcnt_ 8 (BitVec.ofNat 8 106) = some (BitVec.ofNat 8 4) := by compute
example : Spec.ipopcnt_ 33 (BitVec.ofNat 33 8589934591) = some (BitVec.ofNat 33 33) := by compute
example : Spec.ipopcnt_ 33 (BitVec.ofNat 33 0) = some (BitVec.ofNat 33 0) := by compute
example : Spec.ipopcnt_ 2 (BitVec.ofNat 2 0) = some (BitVec.ofNat 2 0) := by compute
example : Spec.ipopcnt_ 8 (BitVec.ofNat 8 255) = some (BitVec.ofNat 8 8) := by compute
example : Spec.ipopcnt_ 2 (BitVec.ofNat 2 3) = some (BitVec.ofNat 2 2) := by compute
example : Spec.ipopcnt_ 33 (BitVec.ofNat 33 621022197) = some (BitVec.ofNat 33 13) := by compute
example : Spec.ipopcnt_ 7 (BitVec.ofNat 7 18) = some (BitVec.ofNat 7 2) := by compute
example : Spec.ipopcnt_ 8 (BitVec.ofNat 8 128) = some (BitVec.ofNat 8 1) := by compute
example : Spec.ipopcnt_ 7 (BitVec.ofNat 7 0) = some (BitVec.ofNat 7 0) := by compute
example : Spec.ipopcnt_ 7 (BitVec.ofNat 7 63) = some (BitVec.ofNat 7 6) := by compute
example : Spec.ipopcnt_ 2 (BitVec.ofNat 2 2) = some (BitVec.ofNat 2 1) := by compute
example : Spec.iq15mulr_sat_ 16 Sx.S (BitVec.ofNat 16 3) (BitVec.ofNat 16 5461) = some (BitVec.ofNat 16 0) := by compute
example : Spec.iq15mulr_sat_ 16 Sx.S (BitVec.ofNat 16 128) (BitVec.ofNat 16 128) = some (BitVec.ofNat 16 1) := by compute
example : Spec.iq15mulr_sat_ 8 Sx.U (BitVec.ofNat 8 1) (BitVec.ofNat 8 255) = none := by compute
example : Spec.iq15mulr_sat_ 0 Sx.S (BitVec.ofNat 0 0) (BitVec.ofNat 0 0) = none := by compute

end Wasm
