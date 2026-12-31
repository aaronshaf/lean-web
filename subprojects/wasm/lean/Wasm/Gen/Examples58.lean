import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.iq15mulr_sat_ 32 Sx.S (BitVec.ofNat 32 0) (BitVec.ofNat 32 2096307137) = some (BitVec.ofNat 32 0) := by compute
example : Spec.iq15mulr_sat_ 16 Sx.U (BitVec.ofNat 16 1) (BitVec.ofNat 16 65535) = none := by compute
example : Spec.iq15mulr_sat_ 16 Sx.S (BitVec.ofNat 16 8138) (BitVec.ofNat 16 0) = some (BitVec.ofNat 16 0) := by compute
example : Spec.iq15mulr_sat_ 8 Sx.U (BitVec.ofNat 8 128) (BitVec.ofNat 8 49) = none := by compute
example : Spec.iq15mulr_sat_ 64 Sx.S (BitVec.ofNat 64 9223372036854775808) (BitVec.ofNat 64 9223372036854775808) = some (BitVec.ofNat 64 9223372036854775807) := by compute
example : Spec.iq15mulr_sat_ 128 Sx.U (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 170141183460469231731687303715884105727) = none := by compute
example : Spec.iq15mulr_sat_ 16 Sx.S (BitVec.ofNat 16 32768) (BitVec.ofNat 16 1) = some (BitVec.ofNat 16 65535) := by compute
example : Spec.iq15mulr_sat_ 128 Sx.U (BitVec.ofNat 128 0) (BitVec.ofNat 128 170141183460469231731687303715884105727) = none := by compute
example : Spec.iq15mulr_sat_ 2 Sx.U (BitVec.ofNat 2 3) (BitVec.ofNat 2 2) = none := by compute
example : Spec.iq15mulr_sat_ 8 Sx.S (BitVec.ofNat 8 127) (BitVec.ofNat 8 128) = some (BitVec.ofNat 8 0) := by compute
example : Spec.iq15mulr_sat_ 64 Sx.U (BitVec.ofNat 64 9223372036854775807) (BitVec.ofNat 64 9223372036854775807) = none := by compute
example : Spec.iq15mulr_sat_ 1 Sx.S (BitVec.ofNat 1 0) (BitVec.ofNat 1 1) = none := by compute
example : Spec.iq15mulr_sat_ 2 Sx.U (BitVec.ofNat 2 1) (BitVec.ofNat 2 0) = none := by compute
example : Spec.iq15mulr_sat_ 64 Sx.U (BitVec.ofNat 64 0) (BitVec.ofNat 64 6262355065166276004) = none := by compute
example : Spec.iq15mulr_sat_ 7 Sx.U (BitVec.ofNat 7 0) (BitVec.ofNat 7 63) = none := by compute
example : Spec.iq15mulr_sat_ 32 Sx.U (BitVec.ofNat 32 2147483648) (BitVec.ofNat 32 0) = none := by compute
example : Spec.iq15mulr_sat_ 32 Sx.S (BitVec.ofNat 32 2147483647) (BitVec.ofNat 32 1) = some (BitVec.ofNat 32 65536) := by compute
example : Spec.iq15mulr_sat_ 32 Sx.S (BitVec.ofNat 32 1) (BitVec.ofNat 32 2401131542) = some (BitVec.ofNat 32 4294909501) := by compute
example : Spec.iq15mulr_sat_ 32 Sx.U (BitVec.ofNat 32 1489198208) (BitVec.ofNat 32 153034570) = none := by compute
example : Spec.iq15mulr_sat_ 33 Sx.S (BitVec.ofNat 33 4294967296) (BitVec.ofNat 33 8589934591) = some (BitVec.ofNat 33 131072) := by compute
example : Spec.iq15mulr_sat_ 7 Sx.S (BitVec.ofNat 7 63) (BitVec.ofNat 7 127) = none := by compute
example : Spec.iq15mulr_sat_ 32 Sx.U (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 2147483648) = none := by compute
example : Spec.iq15mulr_sat_ 32 Sx.U (BitVec.ofNat 32 1) (BitVec.ofNat 32 4294967295) = none := by compute
example : Spec.iq15mulr_sat_ 7 Sx.S (BitVec.ofNat 7 91) (BitVec.ofNat 7 0) = none := by compute
example : Spec.iq15mulr_sat_ 33 Sx.U (BitVec.ofNat 33 4294967295) (BitVec.ofNat 33 0) = none := by compute
example : Spec.iq15mulr_sat_ 32 Sx.S (BitVec.ofNat 32 2147483648) (BitVec.ofNat 32 2147483647) = some (BitVec.ofNat 32 2147483648) := by compute
example : Spec.iq15mulr_sat_ 8 Sx.S (BitVec.ofNat 8 255) (BitVec.ofNat 8 128) = some (BitVec.ofNat 8 0) := by compute
example : Spec.iq15mulr_sat_ 8 Sx.U (BitVec.ofNat 8 127) (BitVec.ofNat 8 1) = none := by compute
example : Spec.iq15mulr_sat_ 8 Sx.U (BitVec.ofNat 8 127) (BitVec.ofNat 8 127) = none := by compute
example : Spec.iq15mulr_sat_ 2 Sx.S (BitVec.ofNat 2 1) (BitVec.ofNat 2 1) = none := by compute
example : Spec.iq15mulr_sat_ 33 Sx.S (BitVec.ofNat 33 1) (BitVec.ofNat 33 3662861538) = some (BitVec.ofNat 33 111782) := by compute
example : Spec.iq15mulr_sat_ 33 Sx.S (BitVec.ofNat 33 0) (BitVec.ofNat 33 4294967295) = some (BitVec.ofNat 33 0) := by compute
example : Spec.iq15mulr_sat_ 33 Sx.S (BitVec.ofNat 33 4764962598) (BitVec.ofNat 33 1) = some (BitVec.ofNat 33 8589817863) := by compute
example : Spec.irelaxed_laneselect_ Choices.example_4 0 (BitVec.ofNat 0 0) (BitVec.ofNat 0 0) (BitVec.ofNat 0 0) = none := by compute
example : Spec.irelaxed_laneselect_ Choices.example_5 8 (BitVec.ofNat 8 53) (BitVec.ofNat 8 128) (BitVec.ofNat 8 0) = some [BitVec.ofNat 8 128] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_4 1 (BitVec.ofNat 1 1) (BitVec.ofNat 1 1) (BitVec.ofNat 1 0) = some [BitVec.ofNat 1 1] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_3 32 (BitVec.ofNat 32 2147483647) (BitVec.ofNat 32 1) (BitVec.ofNat 32 0) = some [BitVec.ofNat 32 1] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_3 64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 1) (BitVec.ofNat 64 18446744073709551615) = some [BitVec.ofNat 64 0] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_2 0 (BitVec.ofNat 0 0) (BitVec.ofNat 0 0) (BitVec.ofNat 0 0) = none := by compute
example : Spec.irelaxed_laneselect_ Choices.example_1 7 (BitVec.ofNat 7 79) (BitVec.ofNat 7 38) (BitVec.ofNat 7 127) = some [BitVec.ofNat 7 79] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_2 7 (BitVec.ofNat 7 0) (BitVec.ofNat 7 1) (BitVec.ofNat 7 0) = some [BitVec.ofNat 7 1] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_3 16 (BitVec.ofNat 16 0) (BitVec.ofNat 16 21645) (BitVec.ofNat 16 26507) = some [BitVec.ofNat 16 21645] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_3 128 (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 340282366920938463463374607431768211455) = some [BitVec.ofNat 128 170141183460469231731687303715884105727] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_4 1 (BitVec.ofNat 1 0) (BitVec.ofNat 1 0) (BitVec.ofNat 1 1) = some [BitVec.ofNat 1 0] := by compute

end Wasm
