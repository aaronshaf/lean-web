import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.irelaxed_laneselect_ Choices.example_2 32 (BitVec.ofNat 32 0) (BitVec.ofNat 32 915893052) (BitVec.ofNat 32 727170818) = some [BitVec.ofNat 32 343949372] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_4 33 (BitVec.ofNat 33 8589934591) (BitVec.ofNat 33 4294967295) (BitVec.ofNat 33 0) = some [BitVec.ofNat 33 4294967295] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_4 2 (BitVec.ofNat 2 1) (BitVec.ofNat 2 0) (BitVec.ofNat 2 1) = some [BitVec.ofNat 2 1] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_1 33 (BitVec.ofNat 33 4294967295) (BitVec.ofNat 33 0) (BitVec.ofNat 33 4294967295) = some [BitVec.ofNat 33 4294967295] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_2 33 (BitVec.ofNat 33 1) (BitVec.ofNat 33 1) (BitVec.ofNat 33 4294967296) = some [BitVec.ofNat 33 1] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_3 7 (BitVec.ofNat 7 87) (BitVec.ofNat 7 63) (BitVec.ofNat 7 1) = some [BitVec.ofNat 7 63] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_3 7 (BitVec.ofNat 7 1) (BitVec.ofNat 7 0) (BitVec.ofNat 7 63) = some [BitVec.ofNat 7 0] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_1 2 (BitVec.ofNat 2 3) (BitVec.ofNat 2 1) (BitVec.ofNat 2 1) = some [BitVec.ofNat 2 1] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_1 33 (BitVec.ofNat 33 0) (BitVec.ofNat 33 8589934591) (BitVec.ofNat 33 8589934591) = some [BitVec.ofNat 33 0] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_3 33 (BitVec.ofNat 33 4294967296) (BitVec.ofNat 33 8589934591) (BitVec.ofNat 33 1) = some [BitVec.ofNat 33 8589934591] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_4 7 (BitVec.ofNat 7 64) (BitVec.ofNat 7 127) (BitVec.ofNat 7 124) = some [BitVec.ofNat 7 67] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_3 2 (BitVec.ofNat 2 0) (BitVec.ofNat 2 2) (BitVec.ofNat 2 0) = some [BitVec.ofNat 2 2] := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_1 128 Sx.S (BitVec.ofNat 128 153851157407590845905363255052891863439) (BitVec.ofNat 128 1) = some [BitVec.ofNat 128 4695164715807826107951759492580928] := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_2 8 Sx.S (BitVec.ofNat 8 182) (BitVec.ofNat 8 129) = some [BitVec.ofNat 8 0] := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_3 8 Sx.U (BitVec.ofNat 8 1) (BitVec.ofNat 8 127) = none := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_1 64 Sx.U (BitVec.ofNat 64 1) (BitVec.ofNat 64 1) = none := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_4 16 Sx.S (BitVec.ofNat 16 32768) (BitVec.ofNat 16 1) = some [BitVec.ofNat 16 65535] := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_1 16 Sx.U (BitVec.ofNat 16 0) (BitVec.ofNat 16 61236) = none := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_2 64 Sx.U (BitVec.ofNat 64 9223372036854775808) (BitVec.ofNat 64 0) = none := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_5 0 Sx.U (BitVec.ofNat 0 0) (BitVec.ofNat 0 0) = none := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_4 32 Sx.S (BitVec.ofNat 32 2147483648) (BitVec.ofNat 32 2147483648) = some [BitVec.ofNat 32 2147483647] := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_3 7 Sx.U (BitVec.ofNat 7 64) (BitVec.ofNat 7 127) = none := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_3 7 Sx.U (BitVec.ofNat 7 64) (BitVec.ofNat 7 63) = none := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_5 1 Sx.S (BitVec.ofNat 1 0) (BitVec.ofNat 1 1) = none := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_1 0 Sx.S (BitVec.ofNat 0 0) (BitVec.ofNat 0 0) = none := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_2 128 Sx.U (BitVec.ofNat 128 0) (BitVec.ofNat 128 122320557640057729491844058279807208750) = none := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_4 16 Sx.U (BitVec.ofNat 16 65535) (BitVec.ofNat 16 32768) = none := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_3 8 Sx.U (BitVec.ofNat 8 255) (BitVec.ofNat 8 128) = none := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_2 128 Sx.S (BitVec.ofNat 128 1) (BitVec.ofNat 128 340282366920938463463374607431768211455) = some [BitVec.ofNat 128 0] := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_2 64 Sx.U (BitVec.ofNat 64 9223372036854775807) (BitVec.ofNat 64 18446744073709551615) = none := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_5 8 Sx.U (BitVec.ofNat 8 129) (BitVec.ofNat 8 1) = none := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_1 7 Sx.S (BitVec.ofNat 7 127) (BitVec.ofNat 7 64) = none := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_2 32 Sx.U (BitVec.ofNat 32 2147483647) (BitVec.ofNat 32 0) = none := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_5 128 Sx.S (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some [BitVec.ofNat 128 5192296858534827628530496329220096] := by compute

end Wasm
