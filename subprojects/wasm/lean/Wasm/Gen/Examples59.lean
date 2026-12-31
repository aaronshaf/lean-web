import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.irelaxed_laneselect_ Choices.example_5 128 (BitVec.ofNat 128 1) (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some [BitVec.ofNat 128 170141183460469231731687303715884105728] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_4 16 (BitVec.ofNat 16 32768) (BitVec.ofNat 16 32767) (BitVec.ofNat 16 0) = some [BitVec.ofNat 16 32767] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_5 32 (BitVec.ofNat 32 3378321817) (BitVec.ofNat 32 2147483648) (BitVec.ofNat 32 1) = some [BitVec.ofNat 32 2147483648] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_1 8 (BitVec.ofNat 8 127) (BitVec.ofNat 8 127) (BitVec.ofNat 8 127) = some [BitVec.ofNat 8 127] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_4 128 (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 0) (BitVec.ofNat 128 1) = some [BitVec.ofNat 128 1] := by compute
example : Spec.irelaxed_laneselect_ Choices.example_4 128 (BitVec.ofNat 128 96567612954247218014610116804714018227) (BitVec.ofNat 128 176719371162590384932468247419062049295) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some [BitVec.ofNat 128 6578187702121153200780943703177943567] := by compute

end Wasm
