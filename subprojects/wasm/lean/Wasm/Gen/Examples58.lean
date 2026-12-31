import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.irelaxed_laneselect_ Choices.example_3 16 (BitVec.ofNat 16 32767) (BitVec.ofNat 16 65535) (BitVec.ofNat 16 54171) = some [BitVec.ofNat 16 32767] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_4 32 (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 2147483647) = some [BitVec.ofNat 32 4294967295] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_4 128 (BitVec.ofNat 128 0) (BitVec.ofNat 128 30235340836357061822932784820254977416) (BitVec.ofNat 128 187809732127954958734126590925784708764) = some [BitVec.ofNat 128 24866097366849933365157019903110187264] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_4 33 (BitVec.ofNat 33 0) (BitVec.ofNat 33 4294967296) (BitVec.ofNat 33 3357527734) = some [BitVec.ofNat 33 4294967296] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_3 16 (BitVec.ofNat 16 32767) (BitVec.ofNat 16 32768) (BitVec.ofNat 16 65535) = some [BitVec.ofNat 16 32767] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_1 64 (BitVec.ofNat 64 9223372036854775808) (BitVec.ofNat 64 9223372036854775808) (BitVec.ofNat 64 18446744073709551615) = some [BitVec.ofNat 64 9223372036854775808] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_2 8 (BitVec.ofNat 8 1) (BitVec.ofNat 8 1) (BitVec.ofNat 8 1) = some [BitVec.ofNat 8 1] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_2 64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 9223372036854775808) = some [BitVec.ofNat 64 9223372036854775807] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_3 8 (BitVec.ofNat 8 127) (BitVec.ofNat 8 255) (BitVec.ofNat 8 255) = some [BitVec.ofNat 8 127] := by compute

end Wasm
