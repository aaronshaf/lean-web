import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.irelaxed_laneselect_ Choices.example_1 7 (BitVec.ofNat 7 0) (BitVec.ofNat 7 127) (BitVec.ofNat 7 53) = some [BitVec.ofNat 7 74] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_1 64 (BitVec.ofNat 64 3115765347977711869) (BitVec.ofNat 64 9223372036854775808) (BitVec.ofNat 64 9223372036854775807) = some [BitVec.ofNat 64 12339137384832487677] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_1 16 (BitVec.ofNat 16 1) (BitVec.ofNat 16 1) (BitVec.ofNat 16 65535) = some [BitVec.ofNat 16 1] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_3 16 (BitVec.ofNat 16 10646) (BitVec.ofNat 16 0) (BitVec.ofNat 16 32767) = some [BitVec.ofNat 16 0] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_4 32 (BitVec.ofNat 32 1) (BitVec.ofNat 32 0) (BitVec.ofNat 32 915914737) = some [BitVec.ofNat 32 1] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_4 7 (BitVec.ofNat 7 127) (BitVec.ofNat 7 20) (BitVec.ofNat 7 69) = some [BitVec.ofNat 7 85] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_5 128 (BitVec.ofNat 128 0) (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 0) = some [BitVec.ofNat 128 340282366920938463463374607431768211455] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_3 16 (BitVec.ofNat 16 0) (BitVec.ofNat 16 1) (BitVec.ofNat 16 1) = some [BitVec.ofNat 16 1] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_5 8 (BitVec.ofNat 8 128) (BitVec.ofNat 8 0) (BitVec.ofNat 8 128) = some [BitVec.ofNat 8 128] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_3 32 (BitVec.ofNat 32 2147483648) (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 2147483648) = some [BitVec.ofNat 32 2147483648] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_3 64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 1) (BitVec.ofNat 64 1) = some [BitVec.ofNat 64 1] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_5 32 (BitVec.ofNat 32 0) (BitVec.ofNat 32 1) (BitVec.ofNat 32 4294967295) = some [BitVec.ofNat 32 0] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_5 64 (BitVec.ofNat 64 9223372036854775807) (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 0) = some [BitVec.ofNat 64 18446744073709551615] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_4 64 (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 14543561807742316437) (BitVec.ofNat 64 5668450145170179173) = some [BitVec.ofNat 64 14987836073486020597] := by compute

end Wasm
