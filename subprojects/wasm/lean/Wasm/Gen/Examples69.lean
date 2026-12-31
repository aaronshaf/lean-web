import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.ishl_ 64 (BitVec.ofNat 64 16208237753771838167) (BitVec.ofNat 64 15281818910119747413) = some (BitVec.ofNat 64 5446704254446206976) := by compute
example : Spec.ishl_ 16 (BitVec.ofNat 16 65535) (BitVec.ofNat 16 32767) = some (BitVec.ofNat 16 32768) := by compute
example : Spec.ishl_ 128 (BitVec.ofNat 128 36408353777899910860463899975477474144) (BitVec.ofNat 128 1) = some (BitVec.ofNat 128 72816707555799821720927799950954948288) := by compute
example : Spec.ishl_ 128 (BitVec.ofNat 128 1) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 128 170141183460469231731687303715884105728) := by compute
example : Spec.ishl_ 128 (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 128 340282366920938463463374607431768211455) := by compute
example : Spec.ishl_ 128 (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 0) = some (BitVec.ofNat 128 170141183460469231731687303715884105727) := by compute
example : Spec.ishl_ 8 (BitVec.ofNat 8 1) (BitVec.ofNat 8 1) = some (BitVec.ofNat 8 2) := by compute
example : Spec.ishl_ 128 (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 128 0) := by compute
example : Spec.ishl_ 64 (BitVec.ofNat 64 10754462385661972153) (BitVec.ofNat 64 9223372036854775808) = some (BitVec.ofNat 64 10754462385661972153) := by compute
example : Spec.ishl_ 2 (BitVec.ofNat 2 3) (BitVec.ofNat 2 1) = some (BitVec.ofNat 2 2) := by compute
example : Spec.ishl_ 64 (BitVec.ofNat 64 2736086996878820011) (BitVec.ofNat 64 0) = some (BitVec.ofNat 64 2736086996878820011) := by compute
example : Spec.ishl_ 33 (BitVec.ofNat 33 7048423978) (BitVec.ofNat 33 0) = some (BitVec.ofNat 33 7048423978) := by compute
example : Spec.ishl_ 64 (BitVec.ofNat 64 14604084427502761412) (BitVec.ofNat 64 9223372036854775807) = some (BitVec.ofNat 64 0) := by compute
example : Spec.ishl_ 2 (BitVec.ofNat 2 0) (BitVec.ofNat 2 3) = some (BitVec.ofNat 2 0) := by compute
example : Spec.ishl_ 16 (BitVec.ofNat 16 39706) (BitVec.ofNat 16 65535) = some (BitVec.ofNat 16 0) := by compute
example : Spec.ishl_ 32 (BitVec.ofNat 32 0) (BitVec.ofNat 32 0) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ishl_ 16 (BitVec.ofNat 16 32768) (BitVec.ofNat 16 1) = some (BitVec.ofNat 16 0) := by compute
example : Spec.ishl_ 32 (BitVec.ofNat 32 2147483648) (BitVec.ofNat 32 2147483648) = some (BitVec.ofNat 32 2147483648) := by compute
example : Spec.ishl_ 7 (BitVec.ofNat 7 11) (BitVec.ofNat 7 74) = some (BitVec.ofNat 7 48) := by compute
example : Spec.ishl_ 64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 1) = some (BitVec.ofNat 64 2) := by compute
example : Spec.ishl_ 64 (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 1) = some (BitVec.ofNat 64 18446744073709551614) := by compute
example : Spec.ishl_ 64 (BitVec.ofNat 64 9223372036854775807) (BitVec.ofNat 64 0) = some (BitVec.ofNat 64 9223372036854775807) := by compute
example : Spec.ishl_ 7 (BitVec.ofNat 7 127) (BitVec.ofNat 7 63) = some (BitVec.ofNat 7 127) := by compute
example : Spec.ishl_ 33 (BitVec.ofNat 33 4294967295) (BitVec.ofNat 33 8589934591) = some (BitVec.ofNat 33 8589934464) := by compute
example : Spec.ishl_ 33 (BitVec.ofNat 33 8589934591) (BitVec.ofNat 33 7487461179) = some (BitVec.ofNat 33 8589934591) := by compute
example : Spec.ishl_ 16 (BitVec.ofNat 16 32767) (BitVec.ofNat 16 32768) = some (BitVec.ofNat 16 32767) := by compute
example : Spec.ishl_ 7 (BitVec.ofNat 7 0) (BitVec.ofNat 7 1) = some (BitVec.ofNat 7 0) := by compute
example : Spec.ishl_ 7 (BitVec.ofNat 7 1) (BitVec.ofNat 7 64) = some (BitVec.ofNat 7 2) := by compute
example : Spec.ishl_ 16 (BitVec.ofNat 16 0) (BitVec.ofNat 16 0) = some (BitVec.ofNat 16 0) := by compute
example : Spec.ishl_ 33 (BitVec.ofNat 33 4294967296) (BitVec.ofNat 33 4294967295) = some (BitVec.ofNat 33 0) := by compute
example : Spec.ishl_ 33 (BitVec.ofNat 33 1) (BitVec.ofNat 33 4294967296) = some (BitVec.ofNat 33 16) := by compute
example : Spec.ishr_ 32 Sx.S (BitVec.ofNat 32 2147483648) (BitVec.ofNat 32 1) = some (BitVec.ofNat 32 3221225472) := by compute
example : Spec.ishr_ 128 Sx.U (BitVec.ofNat 128 114882098219531860177772189795245360478) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 128 0) := by compute
example : Spec.ishr_ 2 Sx.U (BitVec.ofNat 2 2) (BitVec.ofNat 2 2) = some (BitVec.ofNat 2 2) := by compute
example : Spec.ishr_ 16 Sx.S (BitVec.ofNat 16 0) (BitVec.ofNat 16 32767) = some (BitVec.ofNat 16 0) := by compute
example : Spec.ishr_ 1 Sx.U (BitVec.ofNat 1 0) (BitVec.ofNat 1 1) = some (BitVec.ofNat 1 0) := by compute
example : Spec.ishr_ 16 Sx.U (BitVec.ofNat 16 1) (BitVec.ofNat 16 0) = some (BitVec.ofNat 16 1) := by compute
example : Spec.ishr_ 0 Sx.S (BitVec.ofNat 0 0) (BitVec.ofNat 0 0) = none := by compute
example : Spec.ishr_ 8 Sx.S (BitVec.ofNat 8 1) (BitVec.ofNat 8 0) = some (BitVec.ofNat 8 1) := by compute
example : Spec.ishr_ 16 Sx.S (BitVec.ofNat 16 0) (BitVec.ofNat 16 8265) = some (BitVec.ofNat 16 0) := by compute

end Wasm
