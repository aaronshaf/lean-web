import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.ixor_ 33 (BitVec.ofNat 33 1479804839) (BitVec.ofNat 33 1) = some (BitVec.ofNat 33 1479804838) := by compute
example : Spec.ixor_ 8 (BitVec.ofNat 8 1) (BitVec.ofNat 8 128) = some (BitVec.ofNat 8 129) := by compute
example : Spec.ixor_ 32 (BitVec.ofNat 32 3213375953) (BitVec.ofNat 32 2147483648) = some (BitVec.ofNat 32 1065892305) := by compute
example : Spec.ixor_ 8 (BitVec.ofNat 8 136) (BitVec.ofNat 8 127) = some (BitVec.ofNat 8 247) := by compute
example : Spec.ixor_ 8 (BitVec.ofNat 8 1) (BitVec.ofNat 8 255) = some (BitVec.ofNat 8 254) := by compute
example : Spec.ixor_ 32 (BitVec.ofNat 32 0) (BitVec.ofNat 32 0) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ixor_ 8 (BitVec.ofNat 8 255) (BitVec.ofNat 8 244) = some (BitVec.ofNat 8 11) := by compute
example : Spec.ixor_ 32 (BitVec.ofNat 32 2147483647) (BitVec.ofNat 32 1) = some (BitVec.ofNat 32 2147483646) := by compute
example : Spec.ixor_ 32 (BitVec.ofNat 32 2147483648) (BitVec.ofNat 32 2147483647) = some (BitVec.ofNat 32 4294967295) := by compute
example : Spec.ixor_ 7 (BitVec.ofNat 7 127) (BitVec.ofNat 7 63) = some (BitVec.ofNat 7 64) := by compute
example : Spec.ixor_ 64 (BitVec.ofNat 64 9223372036854775808) (BitVec.ofNat 64 18446744073709551615) = some (BitVec.ofNat 64 9223372036854775807) := by compute
example : Spec.ixor_ 32 (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 489582992) = some (BitVec.ofNat 32 3805384303) := by compute
example : Spec.ixor_ 128 (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 179795397046172200698811667503674684778) = some (BitVec.ofNat 128 330628153335235494496250243643977632405) := by compute
example : Spec.ixor_ 16 (BitVec.ofNat 16 0) (BitVec.ofNat 16 1) = some (BitVec.ofNat 16 1) := by compute
example : Spec.ixor_ 33 (BitVec.ofNat 33 0) (BitVec.ofNat 33 4294967295) = some (BitVec.ofNat 33 4294967295) := by compute
example : Spec.ixor_ 64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 9223372036854775808) = some (BitVec.ofNat 64 9223372036854775808) := by compute
example : Spec.ixor_ 32 (BitVec.ofNat 32 1) (BitVec.ofNat 32 0) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ixor_ 2 (BitVec.ofNat 2 1) (BitVec.ofNat 2 2) = some (BitVec.ofNat 2 3) := by compute
example : Spec.ixor_ 16 (BitVec.ofNat 16 32767) (BitVec.ofNat 16 65535) = some (BitVec.ofNat 16 32768) := by compute
example : Spec.ixor_ 2 (BitVec.ofNat 2 1) (BitVec.ofNat 2 3) = some (BitVec.ofNat 2 2) := by compute
example : Spec.ixor_ 8 (BitVec.ofNat 8 255) (BitVec.ofNat 8 1) = some (BitVec.ofNat 8 254) := by compute
example : Spec.ixor_ 128 (BitVec.ofNat 128 37724959378055235335709925693755806081) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 128 207866142838524467067397229409639911809) := by compute
example : Spec.ixor_ 128 (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 1) = some (BitVec.ofNat 128 170141183460469231731687303715884105726) := by compute
example : Spec.ixor_ 128 (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 128 170141183460469231731687303715884105728) := by compute
example : Spec.ixor_ 16 (BitVec.ofNat 16 59572) (BitVec.ofNat 16 56328) = some (BitVec.ofNat 16 13500) := by compute
example : Spec.ixor_ 16 (BitVec.ofNat 16 65535) (BitVec.ofNat 16 0) = some (BitVec.ofNat 16 65535) := by compute
example : Spec.ixor_ 8 (BitVec.ofNat 8 128) (BitVec.ofNat 8 154) = some (BitVec.ofNat 8 26) := by compute
example : Spec.ixor_ 64 (BitVec.ofNat 64 12289197153424363596) (BitVec.ofNat 64 0) = some (BitVec.ofNat 64 12289197153424363596) := by compute
example : Spec.ixor_ 64 (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 2274663036511102504) = some (BitVec.ofNat 64 16172081037198449111) := by compute
example : Spec.ixor_ 2 (BitVec.ofNat 2 0) (BitVec.ofNat 2 1) = some (BitVec.ofNat 2 1) := by compute
example : Spec.ixor_ 7 (BitVec.ofNat 7 1) (BitVec.ofNat 7 1) = some (BitVec.ofNat 7 0) := by compute
example : Spec.ixor_ 2 (BitVec.ofNat 2 2) (BitVec.ofNat 2 0) = some (BitVec.ofNat 2 2) := by compute

end Wasm
