import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.ine_ 8 (BitVec.ofNat 8 1) (BitVec.ofNat 8 0) = BitVec.ofNat 32 1 := by compute
example : Spec.ine_ 2 (BitVec.ofNat 2 2) (BitVec.ofNat 2 0) = BitVec.ofNat 32 1 := by compute
example : Spec.ine_ 16 (BitVec.ofNat 16 1) (BitVec.ofNat 16 65535) = BitVec.ofNat 32 1 := by compute
example : Spec.ine_ 7 (BitVec.ofNat 7 1) (BitVec.ofNat 7 1) = BitVec.ofNat 32 0 := by compute
example : Spec.ine_ 2 (BitVec.ofNat 2 1) (BitVec.ofNat 2 3) = BitVec.ofNat 32 1 := by compute
example : Spec.ine_ 7 (BitVec.ofNat 7 0) (BitVec.ofNat 7 0) = BitVec.ofNat 32 0 := by compute
example : Spec.ine_ 128 (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 170141183460469231731687303715884105727) = BitVec.ofNat 32 1 := by compute
example : Spec.ine_ 8 (BitVec.ofNat 8 1) (BitVec.ofNat 8 127) = BitVec.ofNat 32 1 := by compute
example : Spec.ine_ 33 (BitVec.ofNat 33 2833402115) (BitVec.ofNat 33 0) = BitVec.ofNat 32 1 := by compute
example : Spec.ine_ 8 (BitVec.ofNat 8 0) (BitVec.ofNat 8 0) = BitVec.ofNat 32 0 := by compute
example : Spec.ine_ 128 (BitVec.ofNat 128 1) (BitVec.ofNat 128 1) = BitVec.ofNat 32 0 := by compute
example : Spec.ine_ 8 (BitVec.ofNat 8 255) (BitVec.ofNat 8 255) = BitVec.ofNat 32 0 := by compute
example : Spec.ine_ 32 (BitVec.ofNat 32 2147483647) (BitVec.ofNat 32 2147483647) = BitVec.ofNat 32 0 := by compute
example : Spec.ine_ 32 (BitVec.ofNat 32 0) (BitVec.ofNat 32 2147483648) = BitVec.ofNat 32 1 := by compute
example : Spec.ine_ 7 (BitVec.ofNat 7 127) (BitVec.ofNat 7 64) = BitVec.ofNat 32 1 := by compute
example : Spec.ine_ 128 (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 170141183460469231731687303715884105728) = BitVec.ofNat 32 1 := by compute
example : Spec.ine_ 8 (BitVec.ofNat 8 128) (BitVec.ofNat 8 1) = BitVec.ofNat 32 1 := by compute
example : Spec.ine_ 33 (BitVec.ofNat 33 4294967296) (BitVec.ofNat 33 1) = BitVec.ofNat 32 1 := by compute
example : Spec.ine_ 2 (BitVec.ofNat 2 1) (BitVec.ofNat 2 1) = BitVec.ofNat 32 0 := by compute
example : Spec.ine_ 2 (BitVec.ofNat 2 3) (BitVec.ofNat 2 3) = BitVec.ofNat 32 0 := by compute
example : Spec.ine_ 33 (BitVec.ofNat 33 0) (BitVec.ofNat 33 4294967296) = BitVec.ofNat 32 1 := by compute
example : Spec.ine_ 33 (BitVec.ofNat 33 1597298860) (BitVec.ofNat 33 4297611899) = BitVec.ofNat 32 1 := by compute
example : Spec.ine_ 33 (BitVec.ofNat 33 1) (BitVec.ofNat 33 8589934591) = BitVec.ofNat 32 1 := by compute
example : Spec.ine_ 33 (BitVec.ofNat 33 4294967295) (BitVec.ofNat 33 6018693738) = BitVec.ofNat 32 1 := by compute
example : Spec.ineg_ 32 (BitVec.ofNat 32 2147483648) = some (BitVec.ofNat 32 2147483648) := by compute
example : Spec.ineg_ 16 (BitVec.ofNat 16 0) = some (BitVec.ofNat 16 0) := by compute
example : Spec.ineg_ 8 (BitVec.ofNat 8 24) = some (BitVec.ofNat 8 232) := by compute
example : Spec.ineg_ 0 (BitVec.ofNat 0 0) = some (BitVec.ofNat 0 0) := by compute
example : Spec.ineg_ 1 (BitVec.ofNat 1 0) = some (BitVec.ofNat 1 0) := by compute
example : Spec.ineg_ 8 (BitVec.ofNat 8 128) = some (BitVec.ofNat 8 128) := by compute
example : Spec.ineg_ 64 (BitVec.ofNat 64 9223372036854775808) = some (BitVec.ofNat 64 9223372036854775808) := by compute
example : Spec.ineg_ 2 (BitVec.ofNat 2 3) = some (BitVec.ofNat 2 1) := by compute
example : Spec.ineg_ 128 (BitVec.ofNat 128 1) = some (BitVec.ofNat 128 340282366920938463463374607431768211455) := by compute
example : Spec.ineg_ 32 (BitVec.ofNat 32 4294692134) = some (BitVec.ofNat 32 275162) := by compute
example : Spec.ineg_ 7 (BitVec.ofNat 7 1) = some (BitVec.ofNat 7 127) := by compute
example : Spec.ineg_ 128 (BitVec.ofNat 128 340282366920938463463374607431768211455) = some (BitVec.ofNat 128 1) := by compute
example : Spec.ineg_ 128 (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 128 170141183460469231731687303715884105728) := by compute
example : Spec.ineg_ 32 (BitVec.ofNat 32 0) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ineg_ 128 (BitVec.ofNat 128 0) = some (BitVec.ofNat 128 0) := by compute
example : Spec.ineg_ 8 (BitVec.ofNat 8 255) = some (BitVec.ofNat 8 1) := by compute
example : Spec.ineg_ 64 (BitVec.ofNat 64 0) = some (BitVec.ofNat 64 0) := by compute
example : Spec.ineg_ 16 (BitVec.ofNat 16 1) = some (BitVec.ofNat 16 65535) := by compute
example : Spec.ineg_ 33 (BitVec.ofNat 33 4294967295) = some (BitVec.ofNat 33 4294967297) := by compute
example : Spec.ineg_ 33 (BitVec.ofNat 33 0) = some (BitVec.ofNat 33 0) := by compute
example : Spec.ineg_ 64 (BitVec.ofNat 64 3919421157060377036) = some (BitVec.ofNat 64 14527322916649174580) := by compute
example : Spec.ineg_ 64 (BitVec.ofNat 64 9223372036854775807) = some (BitVec.ofNat 64 9223372036854775809) := by compute
example : Spec.ineg_ 7 (BitVec.ofNat 7 127) = some (BitVec.ofNat 7 1) := by compute
example : Spec.ineg_ 1 (BitVec.ofNat 1 1) = some (BitVec.ofNat 1 1) := by compute
example : Spec.ineg_ 32 (BitVec.ofNat 32 1) = some (BitVec.ofNat 32 4294967295) := by compute
example : Spec.ineg_ 8 (BitVec.ofNat 8 0) = some (BitVec.ofNat 8 0) := by compute
example : Spec.ineg_ 16 (BitVec.ofNat 16 17963) = some (BitVec.ofNat 16 47573) := by compute
example : Spec.ineg_ 7 (BitVec.ofNat 7 0) = some (BitVec.ofNat 7 0) := by compute
example : Spec.ineg_ 32 (BitVec.ofNat 32 2147483647) = some (BitVec.ofNat 32 2147483649) := by compute
example : Spec.ineg_ 128 (BitVec.ofNat 128 238405255363637965774709105758341696405) = some (BitVec.ofNat 128 101877111557300497688665501673426515051) := by compute
example : Spec.ineg_ 2 (BitVec.ofNat 2 0) = some (BitVec.ofNat 2 0) := by compute
example : Spec.ineg_ 16 (BitVec.ofNat 16 32767) = some (BitVec.ofNat 16 32769) := by compute
example : Spec.ineg_ 16 (BitVec.ofNat 16 65535) = some (BitVec.ofNat 16 1) := by compute
example : Spec.ineg_ 2 (BitVec.ofNat 2 1) = some (BitVec.ofNat 2 3) := by compute
example : Spec.ineg_ 64 (BitVec.ofNat 64 18446744073709551615) = some (BitVec.ofNat 64 1) := by compute
example : Spec.ineg_ 32 (BitVec.ofNat 32 4294967295) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ineg_ 33 (BitVec.ofNat 33 4294967296) = some (BitVec.ofNat 33 4294967296) := by compute
example : Spec.ineg_ 2 (BitVec.ofNat 2 2) = some (BitVec.ofNat 2 2) := by compute
example : Spec.ineg_ 64 (BitVec.ofNat 64 1) = some (BitVec.ofNat 64 18446744073709551615) := by compute
example : Spec.ineg_ 16 (BitVec.ofNat 16 32768) = some (BitVec.ofNat 16 32768) := by compute
example : Spec.ineg_ 128 (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 128 170141183460469231731687303715884105729) := by compute
example : Spec.ineg_ 8 (BitVec.ofNat 8 127) = some (BitVec.ofNat 8 129) := by compute
example : Spec.ineg_ 8 (BitVec.ofNat 8 1) = some (BitVec.ofNat 8 255) := by compute
example : Spec.ineg_ 7 (BitVec.ofNat 7 64) = some (BitVec.ofNat 7 64) := by compute
example : Spec.ineg_ 7 (BitVec.ofNat 7 63) = some (BitVec.ofNat 7 65) := by compute
example : Spec.ineg_ 7 (BitVec.ofNat 7 13) = some (BitVec.ofNat 7 115) := by compute
example : Spec.ineg_ 33 (BitVec.ofNat 33 7209097299) = some (BitVec.ofNat 33 1380837293) := by compute
example : Spec.ineg_ 33 (BitVec.ofNat 33 1) = some (BitVec.ofNat 33 8589934591) := by compute
example : Spec.ineg_ 33 (BitVec.ofNat 33 8589934591) = some (BitVec.ofNat 33 1) := by compute
example : Spec.inez_ 1 (BitVec.ofNat 1 1) = BitVec.ofNat 32 1 := by compute
example : Spec.inez_ 128 (BitVec.ofNat 128 47032684701564785058614816563593575800) = BitVec.ofNat 32 1 := by compute
example : Spec.inez_ 32 (BitVec.ofNat 32 1) = BitVec.ofNat 32 1 := by compute
example : Spec.inez_ 32 (BitVec.ofNat 32 2147483647) = BitVec.ofNat 32 1 := by compute
example : Spec.inez_ 33 (BitVec.ofNat 33 4339684681) = BitVec.ofNat 32 1 := by compute
example : Spec.inez_ 16 (BitVec.ofNat 16 32767) = BitVec.ofNat 32 1 := by compute
example : Spec.inez_ 32 (BitVec.ofNat 32 4294967295) = BitVec.ofNat 32 1 := by compute
example : Spec.inez_ 16 (BitVec.ofNat 16 65535) = BitVec.ofNat 32 1 := by compute
example : Spec.inez_ 1 (BitVec.ofNat 1 0) = BitVec.ofNat 32 0 := by compute
example : Spec.inez_ 64 (BitVec.ofNat 64 1) = BitVec.ofNat 32 1 := by compute
example : Spec.inez_ 8 (BitVec.ofNat 8 1) = BitVec.ofNat 32 1 := by compute
example : Spec.inez_ 16 (BitVec.ofNat 16 24854) = BitVec.ofNat 32 1 := by compute
example : Spec.inez_ 8 (BitVec.ofNat 8 127) = BitVec.ofNat 32 1 := by compute
example : Spec.inez_ 0 (BitVec.ofNat 0 0) = BitVec.ofNat 32 0 := by compute
example : Spec.inez_ 64 (BitVec.ofNat 64 18446744073709551615) = BitVec.ofNat 32 1 := by compute
example : Spec.inez_ 64 (BitVec.ofNat 64 9223372036854775808) = BitVec.ofNat 32 1 := by compute
example : Spec.inez_ 2 (BitVec.ofNat 2 0) = BitVec.ofNat 32 0 := by compute
example : Spec.inez_ 2 (BitVec.ofNat 2 1) = BitVec.ofNat 32 1 := by compute
example : Spec.inez_ 7 (BitVec.ofNat 7 64) = BitVec.ofNat 32 1 := by compute
example : Spec.inez_ 32 (BitVec.ofNat 32 0) = BitVec.ofNat 32 0 := by compute
example : Spec.inez_ 8 (BitVec.ofNat 8 128) = BitVec.ofNat 32 1 := by compute
example : Spec.inez_ 8 (BitVec.ofNat 8 101) = BitVec.ofNat 32 1 := by compute
example : Spec.inez_ 16 (BitVec.ofNat 16 32768) = BitVec.ofNat 32 1 := by compute
example : Spec.inez_ 7 (BitVec.ofNat 7 9) = BitVec.ofNat 32 1 := by compute
example : Spec.inez_ 7 (BitVec.ofNat 7 1) = BitVec.ofNat 32 1 := by compute
example : Spec.inez_ 64 (BitVec.ofNat 64 6681527043826814587) = BitVec.ofNat 32 1 := by compute
example : Spec.inez_ 33 (BitVec.ofNat 33 8589934591) = BitVec.ofNat 32 1 := by compute
example : Spec.inez_ 16 (BitVec.ofNat 16 1) = BitVec.ofNat 32 1 := by compute
example : Spec.inez_ 8 (BitVec.ofNat 8 255) = BitVec.ofNat 32 1 := by compute
example : Spec.inez_ 32 (BitVec.ofNat 32 2147483648) = BitVec.ofNat 32 1 := by compute
example : Spec.inez_ 128 (BitVec.ofNat 128 170141183460469231731687303715884105727) = BitVec.ofNat 32 1 := by compute
example : Spec.inez_ 128 (BitVec.ofNat 128 0) = BitVec.ofNat 32 0 := by compute
example : Spec.inez_ 128 (BitVec.ofNat 128 170141183460469231731687303715884105728) = BitVec.ofNat 32 1 := by compute
example : Spec.inez_ 32 (BitVec.ofNat 32 2326656455) = BitVec.ofNat 32 1 := by compute
example : Spec.inez_ 33 (BitVec.ofNat 33 4294967295) = BitVec.ofNat 32 1 := by compute
example : Spec.inez_ 64 (BitVec.ofNat 64 9223372036854775807) = BitVec.ofNat 32 1 := by compute
example : Spec.inez_ 16 (BitVec.ofNat 16 0) = BitVec.ofNat 32 0 := by compute
example : Spec.inez_ 64 (BitVec.ofNat 64 0) = BitVec.ofNat 32 0 := by compute
example : Spec.inez_ 128 (BitVec.ofNat 128 1) = BitVec.ofNat 32 1 := by compute
example : Spec.inez_ 33 (BitVec.ofNat 33 1) = BitVec.ofNat 32 1 := by compute
example : Spec.inez_ 8 (BitVec.ofNat 8 0) = BitVec.ofNat 32 0 := by compute
example : Spec.inez_ 128 (BitVec.ofNat 128 340282366920938463463374607431768211455) = BitVec.ofNat 32 1 := by compute
example : Spec.inez_ 7 (BitVec.ofNat 7 63) = BitVec.ofNat 32 1 := by compute
example : Spec.inez_ 7 (BitVec.ofNat 7 127) = BitVec.ofNat 32 1 := by compute
example : Spec.inez_ 33 (BitVec.ofNat 33 4294967296) = BitVec.ofNat 32 1 := by compute
example : Spec.inez_ 2 (BitVec.ofNat 2 3) = BitVec.ofNat 32 1 := by compute
example : Spec.inez_ 2 (BitVec.ofNat 2 2) = BitVec.ofNat 32 1 := by compute
example : Spec.inez_ 33 (BitVec.ofNat 33 0) = BitVec.ofNat 32 0 := by compute
example : Spec.inez_ 7 (BitVec.ofNat 7 0) = BitVec.ofNat 32 0 := by compute
example : Spec.inot_ 1 (BitVec.ofNat 1 1) = some (BitVec.ofNat 1 0) := by compute
example : Spec.inot_ 16 (BitVec.ofNat 16 32767) = some (BitVec.ofNat 16 32768) := by compute
example : Spec.inot_ 0 (BitVec.ofNat 0 0) = some (BitVec.ofNat 0 0) := by compute
example : Spec.inot_ 8 (BitVec.ofNat 8 128) = some (BitVec.ofNat 8 127) := by compute
example : Spec.inot_ 128 (BitVec.ofNat 128 1) = some (BitVec.ofNat 128 340282366920938463463374607431768211454) := by compute
example : Spec.inot_ 33 (BitVec.ofNat 33 5011401103) = some (BitVec.ofNat 33 3578533488) := by compute
example : Spec.inot_ 32 (BitVec.ofNat 32 4294967295) = some (BitVec.ofNat 32 0) := by compute
example : Spec.inot_ 16 (BitVec.ofNat 16 58223) = some (BitVec.ofNat 16 7312) := by compute
example : Spec.inot_ 64 (BitVec.ofNat 64 18446744073709551615) = some (BitVec.ofNat 64 0) := by compute
example : Spec.inot_ 8 (BitVec.ofNat 8 3) = some (BitVec.ofNat 8 252) := by compute
example : Spec.inot_ 64 (BitVec.ofNat 64 9223372036854775808) = some (BitVec.ofNat 64 9223372036854775807) := by compute
example : Spec.inot_ 1 (BitVec.ofNat 1 0) = some (BitVec.ofNat 1 1) := by compute
example : Spec.inot_ 16 (BitVec.ofNat 16 32768) = some (BitVec.ofNat 16 32767) := by compute
example : Spec.inot_ 128 (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 128 170141183460469231731687303715884105727) := by compute
example : Spec.inot_ 64 (BitVec.ofNat 64 6647956836738766639) = some (BitVec.ofNat 64 11798787236970784976) := by compute
example : Spec.inot_ 8 (BitVec.ofNat 8 1) = some (BitVec.ofNat 8 254) := by compute
example : Spec.inot_ 16 (BitVec.ofNat 16 0) = some (BitVec.ofNat 16 65535) := by compute
example : Spec.inot_ 7 (BitVec.ofNat 7 0) = some (BitVec.ofNat 7 127) := by compute
example : Spec.inot_ 8 (BitVec.ofNat 8 127) = some (BitVec.ofNat 8 128) := by compute
example : Spec.inot_ 2 (BitVec.ofNat 2 2) = some (BitVec.ofNat 2 1) := by compute
example : Spec.inot_ 8 (BitVec.ofNat 8 0) = some (BitVec.ofNat 8 255) := by compute
example : Spec.inot_ 128 (BitVec.ofNat 128 340282366920938463463374607431768211455) = some (BitVec.ofNat 128 0) := by compute
example : Spec.inot_ 16 (BitVec.ofNat 16 65535) = some (BitVec.ofNat 16 0) := by compute
example : Spec.inot_ 8 (BitVec.ofNat 8 255) = some (BitVec.ofNat 8 0) := by compute
example : Spec.inot_ 64 (BitVec.ofNat 64 9223372036854775807) = some (BitVec.ofNat 64 9223372036854775808) := by compute
example : Spec.inot_ 64 (BitVec.ofNat 64 0) = some (BitVec.ofNat 64 18446744073709551615) := by compute
example : Spec.inot_ 128 (BitVec.ofNat 128 150779178424174761750718726513890126263) = some (BitVec.ofNat 128 189503188496763701712655880917878085192) := by compute
example : Spec.inot_ 64 (BitVec.ofNat 64 1) = some (BitVec.ofNat 64 18446744073709551614) := by compute
example : Spec.inot_ 32 (BitVec.ofNat 32 1480126624) = some (BitVec.ofNat 32 2814840671) := by compute
example : Spec.inot_ 2 (BitVec.ofNat 2 0) = some (BitVec.ofNat 2 3) := by compute
example : Spec.inot_ 16 (BitVec.ofNat 16 1) = some (BitVec.ofNat 16 65534) := by compute

end Wasm
