import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.irelaxed_laneselect_ Choices.example_4 64 (BitVec.ofNat 64 9223372036854775807) (BitVec.ofNat 64 9223372036854775807) (BitVec.ofNat 64 9223372036854775807) = some [BitVec.ofNat 64 9223372036854775807] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_3 128 (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some [BitVec.ofNat 128 170141183460469231731687303715884105727] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_2 8 (BitVec.ofNat 8 255) (BitVec.ofNat 8 88) (BitVec.ofNat 8 131) = some [BitVec.ofNat 8 219] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_5 8 (BitVec.ofNat 8 0) (BitVec.ofNat 8 255) (BitVec.ofNat 8 255) = some [BitVec.ofNat 8 0] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_5 128 (BitVec.ofNat 128 123780460990889942196336767549703679096) (BitVec.ofNat 128 1) (BitVec.ofNat 128 0) = some [BitVec.ofNat 128 1] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_3 16 (BitVec.ofNat 16 65535) (BitVec.ofNat 16 32768) (BitVec.ofNat 16 32768) = some [BitVec.ofNat 16 65535] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_5 7 (BitVec.ofNat 7 1) (BitVec.ofNat 7 1) (BitVec.ofNat 7 127) = some [BitVec.ofNat 7 1] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_5 7 (BitVec.ofNat 7 63) (BitVec.ofNat 7 64) (BitVec.ofNat 7 64) = some [BitVec.ofNat 7 63] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_4 2 (BitVec.ofNat 2 2) (BitVec.ofNat 2 1) (BitVec.ofNat 2 2) = some [BitVec.ofNat 2 3] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_4 2 (BitVec.ofNat 2 1) (BitVec.ofNat 2 1) (BitVec.ofNat 2 3) = some [BitVec.ofNat 2 1] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_5 64 (BitVec.ofNat 64 5003821377368473725) (BitVec.ofNat 64 0) (BitVec.ofNat 64 9223372036854775807) = some [BitVec.ofNat 64 0] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_3 2 (BitVec.ofNat 2 0) (BitVec.ofNat 2 3) (BitVec.ofNat 2 0) = some [BitVec.ofNat 2 3] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_1 33 (BitVec.ofNat 33 8104986458) (BitVec.ofNat 33 6879279699) (BitVec.ofNat 33 8589934591) = some [BitVec.ofNat 33 8104986458] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_3 32 (BitVec.ofNat 32 0) (BitVec.ofNat 32 2147483647) (BitVec.ofNat 32 3463615398) = some [BitVec.ofNat 32 0] := by compute

end Wasm
