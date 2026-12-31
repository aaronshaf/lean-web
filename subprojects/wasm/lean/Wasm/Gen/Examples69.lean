import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.ishr_ 33 Sx.U (BitVec.ofNat 33 8589934591) (BitVec.ofNat 33 0) = some (BitVec.ofNat 33 8589934591) := by compute
example : Spec.ishr_ 33 Sx.S (BitVec.ofNat 33 4294967296) (BitVec.ofNat 33 7050896498) = some (BitVec.ofNat 33 8573157376) := by compute
example : Spec.ishr_ 33 Sx.U (BitVec.ofNat 33 8589934591) (BitVec.ofNat 33 8589934591) = some (BitVec.ofNat 33 67108863) := by compute
example : Spec.ishr_ 7 Sx.S (BitVec.ofNat 7 0) (BitVec.ofNat 7 63) = some (BitVec.ofNat 7 0) := by compute
example : Spec.ishr_ 33 Sx.U (BitVec.ofNat 33 0) (BitVec.ofNat 33 4294967296) = some (BitVec.ofNat 33 0) := by compute
example : Spec.ishr_ 33 Sx.S (BitVec.ofNat 33 166159147) (BitVec.ofNat 33 4294967295) = some (BitVec.ofNat 33 20769893) := by compute
example : Spec.ishr_ 7 Sx.U (BitVec.ofNat 7 63) (BitVec.ofNat 7 127) = some (BitVec.ofNat 7 31) := by compute
example : Spec.ishr_ 33 Sx.U (BitVec.ofNat 33 4294967296) (BitVec.ofNat 33 1) = some (BitVec.ofNat 33 2147483648) := by compute
example : Spec.ishr_ 7 Sx.S (BitVec.ofNat 7 1) (BitVec.ofNat 7 127) = some (BitVec.ofNat 7 0) := by compute
example : Spec.ishr_ 7 Sx.U (BitVec.ofNat 7 64) (BitVec.ofNat 7 0) = some (BitVec.ofNat 7 64) := by compute
example : Spec.ishr_ 7 Sx.S (BitVec.ofNat 7 63) (BitVec.ofNat 7 64) = some (BitVec.ofNat 7 31) := by compute
example : Spec.ishr_ 7 Sx.U (BitVec.ofNat 7 64) (BitVec.ofNat 7 1) = some (BitVec.ofNat 7 32) := by compute
example : Spec.isize AddrType.I32 = 32 := by compute
example : Spec.isize AddrType.I64 = 64 := by compute
example : Spec.isub_ 1 (BitVec.ofNat 1 1) (BitVec.ofNat 1 1) = some (BitVec.ofNat 1 0) := by compute
example : Spec.isub_ 8 (BitVec.ofNat 8 255) (BitVec.ofNat 8 1) = some (BitVec.ofNat 8 254) := by compute
example : Spec.isub_ 64 (BitVec.ofNat 64 9223372036854775808) (BitVec.ofNat 64 1) = some (BitVec.ofNat 64 9223372036854775807) := by compute
example : Spec.isub_ 16 (BitVec.ofNat 16 1) (BitVec.ofNat 16 32767) = some (BitVec.ofNat 16 32770) := by compute
example : Spec.isub_ 32 (BitVec.ofNat 32 1) (BitVec.ofNat 32 0) = some (BitVec.ofNat 32 1) := by compute
example : Spec.isub_ 7 (BitVec.ofNat 7 64) (BitVec.ofNat 7 127) = some (BitVec.ofNat 7 65) := by compute
example : Spec.isub_ 128 (BitVec.ofNat 128 1) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 128 170141183460469231731687303715884105730) := by compute
example : Spec.isub_ 0 (BitVec.ofNat 0 0) (BitVec.ofNat 0 0) = some (BitVec.ofNat 0 0) := by compute
example : Spec.isub_ 64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 11736788286046508770) = some (BitVec.ofNat 64 6709955787663042846) := by compute
example : Spec.isub_ 1 (BitVec.ofNat 1 0) (BitVec.ofNat 1 1) = some (BitVec.ofNat 1 1) := by compute
example : Spec.isub_ 16 (BitVec.ofNat 16 32767) (BitVec.ofNat 16 38107) = some (BitVec.ofNat 16 60196) := by compute
example : Spec.isub_ 16 (BitVec.ofNat 16 0) (BitVec.ofNat 16 65535) = some (BitVec.ofNat 16 1) := by compute
example : Spec.isub_ 32 (BitVec.ofNat 32 2147483647) (BitVec.ofNat 32 0) = some (BitVec.ofNat 32 2147483647) := by compute
example : Spec.isub_ 7 (BitVec.ofNat 7 0) (BitVec.ofNat 7 76) = some (BitVec.ofNat 7 52) := by compute
example : Spec.isub_ 32 (BitVec.ofNat 32 0) (BitVec.ofNat 32 2147483647) = some (BitVec.ofNat 32 2147483649) := by compute
example : Spec.isub_ 128 (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 128 0) := by compute
example : Spec.isub_ 32 (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 4125887412) = some (BitVec.ofNat 32 169079883) := by compute
example : Spec.isub_ 8 (BitVec.ofNat 8 0) (BitVec.ofNat 8 133) = some (BitVec.ofNat 8 123) := by compute
example : Spec.isub_ 7 (BitVec.ofNat 7 127) (BitVec.ofNat 7 1) = some (BitVec.ofNat 7 126) := by compute
example : Spec.isub_ 1 (BitVec.ofNat 1 1) (BitVec.ofNat 1 0) = some (BitVec.ofNat 1 1) := by compute
example : Spec.isub_ 33 (BitVec.ofNat 33 1) (BitVec.ofNat 33 4294967295) = some (BitVec.ofNat 33 4294967298) := by compute
example : Spec.isub_ 8 (BitVec.ofNat 8 1) (BitVec.ofNat 8 0) = some (BitVec.ofNat 8 1) := by compute
example : Spec.isub_ 7 (BitVec.ofNat 7 1) (BitVec.ofNat 7 127) = some (BitVec.ofNat 7 2) := by compute
example : Spec.isub_ 8 (BitVec.ofNat 8 127) (BitVec.ofNat 8 128) = some (BitVec.ofNat 8 255) := by compute
example : Spec.isub_ 16 (BitVec.ofNat 16 1) (BitVec.ofNat 16 32768) = some (BitVec.ofNat 16 32769) := by compute
example : Spec.isub_ 8 (BitVec.ofNat 8 0) (BitVec.ofNat 8 255) = some (BitVec.ofNat 8 1) := by compute
example : Spec.isub_ 8 (BitVec.ofNat 8 252) (BitVec.ofNat 8 127) = some (BitVec.ofNat 8 125) := by compute
example : Spec.isub_ 64 (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 0) = some (BitVec.ofNat 64 18446744073709551615) := by compute
example : Spec.isub_ 32 (BitVec.ofNat 32 2301354493) (BitVec.ofNat 32 2147483648) = some (BitVec.ofNat 32 153870845) := by compute
example : Spec.isub_ 64 (BitVec.ofNat 64 17767676643455682953) (BitVec.ofNat 64 9223372036854775807) = some (BitVec.ofNat 64 8544304606600907146) := by compute
example : Spec.isub_ 7 (BitVec.ofNat 7 38) (BitVec.ofNat 7 64) = some (BitVec.ofNat 7 102) := by compute
example : Spec.isub_ 8 (BitVec.ofNat 8 128) (BitVec.ofNat 8 25) = some (BitVec.ofNat 8 103) := by compute
example : Spec.isub_ 32 (BitVec.ofNat 32 2147483648) (BitVec.ofNat 32 1) = some (BitVec.ofNat 32 2147483647) := by compute
example : Spec.isub_ 32 (BitVec.ofNat 32 1) (BitVec.ofNat 32 4294967295) = some (BitVec.ofNat 32 2) := by compute
example : Spec.isub_ 33 (BitVec.ofNat 33 4294967295) (BitVec.ofNat 33 1) = some (BitVec.ofNat 33 4294967294) := by compute
example : Spec.isub_ 2 (BitVec.ofNat 2 2) (BitVec.ofNat 2 0) = some (BitVec.ofNat 2 2) := by compute
example : Spec.isub_ 33 (BitVec.ofNat 33 4294967296) (BitVec.ofNat 33 4294967296) = some (BitVec.ofNat 33 0) := by compute
example : Spec.isub_ 64 (BitVec.ofNat 64 12638617455649999871) (BitVec.ofNat 64 18446744073709551615) = some (BitVec.ofNat 64 12638617455649999872) := by compute
example : Spec.isub_ 7 (BitVec.ofNat 7 64) (BitVec.ofNat 7 0) = some (BitVec.ofNat 7 64) := by compute
example : Spec.isub_ 128 (BitVec.ofNat 128 1) (BitVec.ofNat 128 0) = some (BitVec.ofNat 128 1) := by compute
example : Spec.isub_ 16 (BitVec.ofNat 16 42058) (BitVec.ofNat 16 1) = some (BitVec.ofNat 16 42057) := by compute
example : Spec.isub_ 64 (BitVec.ofNat 64 9223372036854775807) (BitVec.ofNat 64 9223372036854775808) = some (BitVec.ofNat 64 18446744073709551615) := by compute
example : Spec.isub_ 128 (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 340282366920938463463374607431768211455) = some (BitVec.ofNat 128 0) := by compute
example : Spec.isub_ 7 (BitVec.ofNat 7 101) (BitVec.ofNat 7 63) = some (BitVec.ofNat 7 38) := by compute
example : Spec.isub_ 33 (BitVec.ofNat 33 1) (BitVec.ofNat 33 5082220663) = some (BitVec.ofNat 33 3507713930) := by compute
example : Spec.isub_ 33 (BitVec.ofNat 33 0) (BitVec.ofNat 33 8589934591) = some (BitVec.ofNat 33 1) := by compute
example : Spec.isub_ 64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 18446744073709551615) = some (BitVec.ofNat 64 2) := by compute
example : Spec.isub_ 128 (BitVec.ofNat 128 6508043589142796237868930535786130860) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 128 176649227049612027969556234251670236589) := by compute
example : Spec.isub_ 2 (BitVec.ofNat 2 3) (BitVec.ofNat 2 2) = some (BitVec.ofNat 2 1) := by compute
example : Spec.isub_ 128 (BitVec.ofNat 128 0) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 128 170141183460469231731687303715884105729) := by compute
example : Spec.isub_ 33 (BitVec.ofNat 33 8589934591) (BitVec.ofNat 33 8589934591) = some (BitVec.ofNat 33 0) := by compute
example : Spec.isub_ 128 (BitVec.ofNat 128 0) (BitVec.ofNat 128 10378633378018530438183241490420399476) = some (BitVec.ofNat 128 329903733542919933025191365941347811980) := by compute
example : Spec.isub_ 33 (BitVec.ofNat 33 6429232115) (BitVec.ofNat 33 1) = some (BitVec.ofNat 33 6429232114) := by compute
example : Spec.isub_ 128 (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 1) = some (BitVec.ofNat 128 170141183460469231731687303715884105726) := by compute
example : Spec.isub_ 7 (BitVec.ofNat 7 63) (BitVec.ofNat 7 0) = some (BitVec.ofNat 7 63) := by compute
example : Spec.isub_ 16 (BitVec.ofNat 16 65535) (BitVec.ofNat 16 0) = some (BitVec.ofNat 16 65535) := by compute
example : Spec.isub_ 16 (BitVec.ofNat 16 32768) (BitVec.ofNat 16 32767) = some (BitVec.ofNat 16 1) := by compute
example : Spec.isub_ 2 (BitVec.ofNat 2 0) (BitVec.ofNat 2 1) = some (BitVec.ofNat 2 3) := by compute
example : Spec.isub_ 2 (BitVec.ofNat 2 3) (BitVec.ofNat 2 3) = some (BitVec.ofNat 2 0) := by compute
example : Spec.isub_ 33 (BitVec.ofNat 33 8589934591) (BitVec.ofNat 33 0) = some (BitVec.ofNat 33 8589934591) := by compute
example : Spec.isub_ 2 (BitVec.ofNat 2 1) (BitVec.ofNat 2 1) = some (BitVec.ofNat 2 0) := by compute
example : Spec.isub_sat_ 32 Sx.S (BitVec.ofNat 32 2147483648) (BitVec.ofNat 32 4229903452) = some (BitVec.ofNat 32 2212547492) := by compute
example : Spec.isub_sat_ 8 Sx.U (BitVec.ofNat 8 220) (BitVec.ofNat 8 128) = some (BitVec.ofNat 8 92) := by compute
example : Spec.isub_sat_ 64 Sx.U (BitVec.ofNat 64 15149701840980851163) (BitVec.ofNat 64 18446744073709551615) = some (BitVec.ofNat 64 0) := by compute
example : Spec.isub_sat_ 1 Sx.S (BitVec.ofNat 1 0) (BitVec.ofNat 1 1) = some (BitVec.ofNat 1 0) := by compute
example : Spec.isub_sat_ 0 Sx.S (BitVec.ofNat 0 0) (BitVec.ofNat 0 0) = none := by compute
example : Spec.isub_sat_ 8 Sx.U (BitVec.ofNat 8 127) (BitVec.ofNat 8 255) = some (BitVec.ofNat 8 0) := by compute
example : Spec.isub_sat_ 16 Sx.S (BitVec.ofNat 16 53125) (BitVec.ofNat 16 32768) = some (BitVec.ofNat 16 20357) := by compute
example : Spec.isub_sat_ 16 Sx.S (BitVec.ofNat 16 65535) (BitVec.ofNat 16 65535) = some (BitVec.ofNat 16 0) := by compute
example : Spec.isub_sat_ 128 Sx.U (BitVec.ofNat 128 1) (BitVec.ofNat 128 0) = some (BitVec.ofNat 128 1) := by compute
example : Spec.isub_sat_ 64 Sx.U (BitVec.ofNat 64 0) (BitVec.ofNat 64 0) = some (BitVec.ofNat 64 0) := by compute
example : Spec.isub_sat_ 2 Sx.S (BitVec.ofNat 2 3) (BitVec.ofNat 2 2) = some (BitVec.ofNat 2 1) := by compute
example : Spec.isub_sat_ 8 Sx.U (BitVec.ofNat 8 255) (BitVec.ofNat 8 128) = some (BitVec.ofNat 8 127) := by compute
example : Spec.isub_sat_ 8 Sx.U (BitVec.ofNat 8 0) (BitVec.ofNat 8 136) = some (BitVec.ofNat 8 0) := by compute
example : Spec.isub_sat_ 64 Sx.S (BitVec.ofNat 64 1) (BitVec.ofNat 64 1) = some (BitVec.ofNat 64 0) := by compute
example : Spec.isub_sat_ 16 Sx.U (BitVec.ofNat 16 1) (BitVec.ofNat 16 0) = some (BitVec.ofNat 16 1) := by compute
example : Spec.isub_sat_ 8 Sx.U (BitVec.ofNat 8 128) (BitVec.ofNat 8 1) = some (BitVec.ofNat 8 127) := by compute
example : Spec.isub_sat_ 33 Sx.S (BitVec.ofNat 33 4294967296) (BitVec.ofNat 33 1) = some (BitVec.ofNat 33 4294967296) := by compute
example : Spec.isub_sat_ 2 Sx.S (BitVec.ofNat 2 2) (BitVec.ofNat 2 0) = some (BitVec.ofNat 2 2) := by compute
example : Spec.isub_sat_ 32 Sx.U (BitVec.ofNat 32 2373004542) (BitVec.ofNat 32 1) = some (BitVec.ofNat 32 2373004541) := by compute
example : Spec.isub_sat_ 1 Sx.S (BitVec.ofNat 1 1) (BitVec.ofNat 1 0) = some (BitVec.ofNat 1 1) := by compute
example : Spec.isub_sat_ 128 Sx.S (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 0) = some (BitVec.ofNat 128 170141183460469231731687303715884105728) := by compute
example : Spec.isub_sat_ 32 Sx.U (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 2147483647) = some (BitVec.ofNat 32 2147483648) := by compute
example : Spec.isub_sat_ 16 Sx.U (BitVec.ofNat 16 0) (BitVec.ofNat 16 36078) = some (BitVec.ofNat 16 0) := by compute
example : Spec.isub_sat_ 64 Sx.S (BitVec.ofNat 64 1) (BitVec.ofNat 64 9223372036854775807) = some (BitVec.ofNat 64 9223372036854775810) := by compute
example : Spec.isub_sat_ 8 Sx.U (BitVec.ofNat 8 1) (BitVec.ofNat 8 127) = some (BitVec.ofNat 8 0) := by compute
example : Spec.isub_sat_ 64 Sx.U (BitVec.ofNat 64 9223372036854775808) (BitVec.ofNat 64 9223372036854775808) = some (BitVec.ofNat 64 0) := by compute
example : Spec.isub_sat_ 128 Sx.S (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 128 170141183460469231731687303715884105727) := by compute
example : Spec.isub_sat_ 64 Sx.S (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 5513531840862050866) = some (BitVec.ofNat 64 12933212232847500749) := by compute
example : Spec.isub_sat_ 128 Sx.U (BitVec.ofNat 128 1) (BitVec.ofNat 128 72153069028393213185868691849865345343) = some (BitVec.ofNat 128 0) := by compute
example : Spec.isub_sat_ 64 Sx.S (BitVec.ofNat 64 9223372036854775807) (BitVec.ofNat 64 9054001536386448559) = some (BitVec.ofNat 64 169370500468327248) := by compute
example : Spec.isub_sat_ 8 Sx.S (BitVec.ofNat 8 1) (BitVec.ofNat 8 0) = some (BitVec.ofNat 8 1) := by compute
example : Spec.isub_sat_ 128 Sx.U (BitVec.ofNat 128 43663323890454052715649348573870641233) (BitVec.ofNat 128 1) = some (BitVec.ofNat 128 43663323890454052715649348573870641232) := by compute
example : Spec.isub_sat_ 16 Sx.U (BitVec.ofNat 16 32767) (BitVec.ofNat 16 1) = some (BitVec.ofNat 16 32766) := by compute
example : Spec.isub_sat_ 128 Sx.S (BitVec.ofNat 128 1) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 128 170141183460469231731687303715884105730) := by compute
example : Spec.isub_sat_ 7 Sx.S (BitVec.ofNat 7 64) (BitVec.ofNat 7 1) = some (BitVec.ofNat 7 64) := by compute
example : Spec.isub_sat_ 128 Sx.S (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 340282366920938463463374607431768211455) = some (BitVec.ofNat 128 0) := by compute
example : Spec.isub_sat_ 7 Sx.S (BitVec.ofNat 7 127) (BitVec.ofNat 7 63) = some (BitVec.ofNat 7 64) := by compute
example : Spec.isub_sat_ 16 Sx.U (BitVec.ofNat 16 32768) (BitVec.ofNat 16 32767) = some (BitVec.ofNat 16 1) := by compute
example : Spec.isub_sat_ 7 Sx.S (BitVec.ofNat 7 0) (BitVec.ofNat 7 127) = some (BitVec.ofNat 7 1) := by compute
example : Spec.isub_sat_ 7 Sx.S (BitVec.ofNat 7 64) (BitVec.ofNat 7 0) = some (BitVec.ofNat 7 64) := by compute
example : Spec.isub_sat_ 32 Sx.U (BitVec.ofNat 32 1) (BitVec.ofNat 32 1) = some (BitVec.ofNat 32 0) := by compute
example : Spec.isub_sat_ 128 Sx.U (BitVec.ofNat 128 0) (BitVec.ofNat 128 1) = some (BitVec.ofNat 128 0) := by compute
example : Spec.isub_sat_ 32 Sx.S (BitVec.ofNat 32 0) (BitVec.ofNat 32 205130274) = some (BitVec.ofNat 32 4089837022) := by compute
example : Spec.isub_sat_ 2 Sx.S (BitVec.ofNat 2 2) (BitVec.ofNat 2 3) = some (BitVec.ofNat 2 3) := by compute
example : Spec.isub_sat_ 33 Sx.U (BitVec.ofNat 33 7131127291) (BitVec.ofNat 33 1) = some (BitVec.ofNat 33 7131127290) := by compute
example : Spec.isub_sat_ 33 Sx.U (BitVec.ofNat 33 4294967295) (BitVec.ofNat 33 4294967296) = some (BitVec.ofNat 33 0) := by compute
example : Spec.isub_sat_ 7 Sx.S (BitVec.ofNat 7 1) (BitVec.ofNat 7 124) = some (BitVec.ofNat 7 5) := by compute
example : Spec.isub_sat_ 7 Sx.U (BitVec.ofNat 7 127) (BitVec.ofNat 7 64) = some (BitVec.ofNat 7 63) := by compute
example : Spec.isub_sat_ 32 Sx.U (BitVec.ofNat 32 2617368024) (BitVec.ofNat 32 4294967295) = some (BitVec.ofNat 32 0) := by compute
example : Spec.isub_sat_ 33 Sx.U (BitVec.ofNat 33 4294967295) (BitVec.ofNat 33 3003416297) = some (BitVec.ofNat 33 1291550998) := by compute
example : Spec.isub_sat_ 32 Sx.U (BitVec.ofNat 32 2147483647) (BitVec.ofNat 32 2147483648) = some (BitVec.ofNat 32 0) := by compute
example : Spec.isub_sat_ 32 Sx.U (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 0) = some (BitVec.ofNat 32 4294967295) := by compute
example : Spec.isub_sat_ 2 Sx.S (BitVec.ofNat 2 1) (BitVec.ofNat 2 2) = some (BitVec.ofNat 2 1) := by compute
example : Spec.isub_sat_ 2 Sx.U (BitVec.ofNat 2 0) (BitVec.ofNat 2 1) = some (BitVec.ofNat 2 0) := by compute
example : Spec.isub_sat_ 33 Sx.S (BitVec.ofNat 33 1) (BitVec.ofNat 33 0) = some (BitVec.ofNat 33 1) := by compute
example : Spec.isub_sat_ 7 Sx.S (BitVec.ofNat 7 75) (BitVec.ofNat 7 1) = some (BitVec.ofNat 7 74) := by compute
example : Spec.isub_sat_ 33 Sx.S (BitVec.ofNat 33 8589934591) (BitVec.ofNat 33 4294967295) = some (BitVec.ofNat 33 4294967296) := by compute
example : Spec.isub_sat_ 33 Sx.S (BitVec.ofNat 33 0) (BitVec.ofNat 33 1) = some (BitVec.ofNat 33 8589934591) := by compute
example : Spec.isub_sat_ 33 Sx.U (BitVec.ofNat 33 8589934591) (BitVec.ofNat 33 8589934591) = some (BitVec.ofNat 33 0) := by compute
example : Spec.isub_sat_ 7 Sx.U (BitVec.ofNat 7 63) (BitVec.ofNat 7 63) = some (BitVec.ofNat 7 0) := by compute
example : Spec.iswizzle_lane_ 128 [BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 242577265106147507261546280927304599481, BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 170141183460469231731687303715884105727, BitVec.ofNat 128 1, BitVec.ofNat 128 170141183460469231731687303715884105727, BitVec.ofNat 128 170141183460469231731687303715884105728, BitVec.ofNat 128 338047748298811280426282391878208455383, BitVec.ofNat 128 170141183460469231731687303715884105727, BitVec.ofNat 128 1, BitVec.ofNat 128 1, BitVec.ofNat 128 170141183460469231731687303715884105728, BitVec.ofNat 128 1, BitVec.ofNat 128 1, BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 170141183460469231731687303715884105727] (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 128 0) := by compute
example : Spec.iswizzle_lane_ 32 [BitVec.ofNat 32 2147483648] (BitVec.ofNat 32 2) = some (BitVec.ofNat 32 0) := by compute
example : Spec.iswizzle_lane_ 2 [] (BitVec.ofNat 2 0) = some (BitVec.ofNat 2 0) := by compute
example : Spec.iswizzle_lane_ 8 [BitVec.ofNat 8 127, BitVec.ofNat 8 1] (BitVec.ofNat 8 1) = some (BitVec.ofNat 8 1) := by compute
example : Spec.iswizzle_lane_ 1 [BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0] (BitVec.ofNat 1 1) = some (BitVec.ofNat 1 1) := by compute
example : Spec.iswizzle_lane_ 64 [BitVec.ofNat 64 9223372036854775808, BitVec.ofNat 64 1, BitVec.ofNat 64 9223372036854775807] (BitVec.ofNat 64 12458131495562995271) = some (BitVec.ofNat 64 0) := by compute
example : Spec.iswizzle_lane_ 0 [BitVec.ofNat 0 0, BitVec.ofNat 0 0] (BitVec.ofNat 0 0) = some (BitVec.ofNat 0 0) := by compute
example : Spec.iswizzle_lane_ 16 [BitVec.ofNat 16 32767, BitVec.ofNat 16 0, BitVec.ofNat 16 32767] (BitVec.ofNat 16 2) = some (BitVec.ofNat 16 32767) := by compute
example : Spec.iswizzle_lane_ 1 [BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1] (BitVec.ofNat 1 0) = some (BitVec.ofNat 1 0) := by compute
example : Spec.iswizzle_lane_ 8 [BitVec.ofNat 8 255, BitVec.ofNat 8 138] (BitVec.ofNat 8 127) = some (BitVec.ofNat 8 0) := by compute
example : Spec.iswizzle_lane_ 8 [BitVec.ofNat 8 127] (BitVec.ofNat 8 0) = some (BitVec.ofNat 8 127) := by compute
example : Spec.iswizzle_lane_ 16 [] (BitVec.ofNat 16 32768) = some (BitVec.ofNat 16 0) := by compute
example : Spec.iswizzle_lane_ 32 [BitVec.ofNat 32 1, BitVec.ofNat 32 4019028838, BitVec.ofNat 32 0] (BitVec.ofNat 32 2147483647) = some (BitVec.ofNat 32 0) := by compute
example : Spec.iswizzle_lane_ 16 [BitVec.ofNat 16 0, BitVec.ofNat 16 1, BitVec.ofNat 16 32768, BitVec.ofNat 16 0, BitVec.ofNat 16 65535, BitVec.ofNat 16 32767, BitVec.ofNat 16 32767, BitVec.ofNat 16 0, BitVec.ofNat 16 1, BitVec.ofNat 16 1, BitVec.ofNat 16 32767, BitVec.ofNat 16 32768, BitVec.ofNat 16 0, BitVec.ofNat 16 1, BitVec.ofNat 16 0, BitVec.ofNat 16 0] (BitVec.ofNat 16 32767) = some (BitVec.ofNat 16 0) := by compute
example : Spec.iswizzle_lane_ 1 [BitVec.ofNat 1 1, BitVec.ofNat 1 0] (BitVec.ofNat 1 0) = some (BitVec.ofNat 1 1) := by compute
example : Spec.iswizzle_lane_ 64 [BitVec.ofNat 64 1, BitVec.ofNat 64 9223372036854775808, BitVec.ofNat 64 1] (BitVec.ofNat 64 2) = some (BitVec.ofNat 64 1) := by compute
example : Spec.iswizzle_lane_ 64 [BitVec.ofNat 64 1] (BitVec.ofNat 64 13231800208100729093) = some (BitVec.ofNat 64 0) := by compute
example : Spec.iswizzle_lane_ 128 [BitVec.ofNat 128 170141183460469231731687303715884105728] (BitVec.ofNat 128 2) = some (BitVec.ofNat 128 0) := by compute
example : Spec.iswizzle_lane_ 64 [BitVec.ofNat 64 0, BitVec.ofNat 64 0, BitVec.ofNat 64 9223372036854775808, BitVec.ofNat 64 9223372036854775807, BitVec.ofNat 64 6771181850537397858] (BitVec.ofNat 64 18446744073709551615) = some (BitVec.ofNat 64 0) := by compute
example : Spec.iswizzle_lane_ 32 [] (BitVec.ofNat 32 1) = some (BitVec.ofNat 32 0) := by compute
example : Spec.iswizzle_lane_ 64 [BitVec.ofNat 64 18446744073709551615, BitVec.ofNat 64 0] (BitVec.ofNat 64 9223372036854775807) = some (BitVec.ofNat 64 0) := by compute
example : Spec.iswizzle_lane_ 33 [BitVec.ofNat 33 4294967295] (BitVec.ofNat 33 2) = some (BitVec.ofNat 33 0) := by compute
example : Spec.iswizzle_lane_ 128 [BitVec.ofNat 128 0, BitVec.ofNat 128 340282366920938463463374607431768211455] (BitVec.ofNat 128 1) = some (BitVec.ofNat 128 340282366920938463463374607431768211455) := by compute
example : Spec.iswizzle_lane_ 8 [BitVec.ofNat 8 1] (BitVec.ofNat 8 1) = some (BitVec.ofNat 8 0) := by compute
example : Spec.iswizzle_lane_ 128 [] (BitVec.ofNat 128 340282366920938463463374607431768211455) = some (BitVec.ofNat 128 0) := by compute
example : Spec.iswizzle_lane_ 8 [BitVec.ofNat 8 0, BitVec.ofNat 8 255, BitVec.ofNat 8 0] (BitVec.ofNat 8 4) = some (BitVec.ofNat 8 0) := by compute
example : Spec.iswizzle_lane_ 32 [BitVec.ofNat 32 1, BitVec.ofNat 32 4294967295, BitVec.ofNat 32 3729153390, BitVec.ofNat 32 4294967295, BitVec.ofNat 32 2147483648, BitVec.ofNat 32 1, BitVec.ofNat 32 2147483647, BitVec.ofNat 32 2147483648, BitVec.ofNat 32 1, BitVec.ofNat 32 1526088168, BitVec.ofNat 32 1, BitVec.ofNat 32 1, BitVec.ofNat 32 2147483647, BitVec.ofNat 32 1, BitVec.ofNat 32 82694866, BitVec.ofNat 32 0] (BitVec.ofNat 32 1) = some (BitVec.ofNat 32 4294967295) := by compute
example : Spec.iswizzle_lane_ 64 [BitVec.ofNat 64 17677808316044492495] (BitVec.ofNat 64 1) = some (BitVec.ofNat 64 0) := by compute
example : Spec.iswizzle_lane_ 32 [BitVec.ofNat 32 2147483648, BitVec.ofNat 32 0] (BitVec.ofNat 32 0) = some (BitVec.ofNat 32 2147483648) := by compute
example : Spec.iswizzle_lane_ 16 [] (BitVec.ofNat 16 1) = some (BitVec.ofNat 16 0) := by compute
example : Spec.iswizzle_lane_ 32 [BitVec.ofNat 32 3264168081, BitVec.ofNat 32 0] (BitVec.ofNat 32 4294967295) = some (BitVec.ofNat 32 0) := by compute
example : Spec.iswizzle_lane_ 8 [BitVec.ofNat 8 0, BitVec.ofNat 8 1] (BitVec.ofNat 8 0) = some (BitVec.ofNat 8 0) := by compute
example : Spec.iswizzle_lane_ 16 [BitVec.ofNat 16 32767, BitVec.ofNat 16 37090, BitVec.ofNat 16 65535, BitVec.ofNat 16 0, BitVec.ofNat 16 65535] (BitVec.ofNat 16 65535) = some (BitVec.ofNat 16 0) := by compute
example : Spec.iswizzle_lane_ 128 [BitVec.ofNat 128 152560729150322808490884593941196204158, BitVec.ofNat 128 314028117434736785309743552457678514483] (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 128 0) := by compute
example : Spec.iswizzle_lane_ 0 [BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0] (BitVec.ofNat 0 0) = some (BitVec.ofNat 0 0) := by compute
example : Spec.iswizzle_lane_ 16 [BitVec.ofNat 16 54004, BitVec.ofNat 16 32767, BitVec.ofNat 16 61763] (BitVec.ofNat 16 3) = some (BitVec.ofNat 16 0) := by compute
example : Spec.iswizzle_lane_ 128 [] (BitVec.ofNat 128 189929281707394249655188383536752361918) = some (BitVec.ofNat 128 0) := by compute
example : Spec.iswizzle_lane_ 32 [BitVec.ofNat 32 4294967295, BitVec.ofNat 32 2147483647, BitVec.ofNat 32 1] (BitVec.ofNat 32 2147483648) = some (BitVec.ofNat 32 0) := by compute
example : Spec.iswizzle_lane_ 128 [BitVec.ofNat 128 340282366920938463463374607431768211455] (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 128 0) := by compute
example : Spec.iswizzle_lane_ 64 [] (BitVec.ofNat 64 9223372036854775808) = some (BitVec.ofNat 64 0) := by compute
example : Spec.iswizzle_lane_ 0 [BitVec.ofNat 0 0] (BitVec.ofNat 0 0) = some (BitVec.ofNat 0 0) := by compute
example : Spec.iswizzle_lane_ 128 [BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 1] (BitVec.ofNat 128 154219089335413597662976927356281013755) = some (BitVec.ofNat 128 0) := by compute
example : Spec.iswizzle_lane_ 32 [BitVec.ofNat 32 2147483647, BitVec.ofNat 32 2147483648, BitVec.ofNat 32 0] (BitVec.ofNat 32 4) = some (BitVec.ofNat 32 0) := by compute
example : Spec.iswizzle_lane_ 16 [] (BitVec.ofNat 16 0) = some (BitVec.ofNat 16 0) := by compute
example : Spec.iswizzle_lane_ 8 [] (BitVec.ofNat 8 1) = some (BitVec.ofNat 8 0) := by compute
example : Spec.iswizzle_lane_ 32 [BitVec.ofNat 32 2147483648] (BitVec.ofNat 32 2147483647) = some (BitVec.ofNat 32 0) := by compute
example : Spec.iswizzle_lane_ 2 [BitVec.ofNat 2 3, BitVec.ofNat 2 3] (BitVec.ofNat 2 2) = some (BitVec.ofNat 2 0) := by compute
example : Spec.iswizzle_lane_ 1 [] (BitVec.ofNat 1 1) = some (BitVec.ofNat 1 0) := by compute
example : Spec.iswizzle_lane_ 8 [BitVec.ofNat 8 236] (BitVec.ofNat 8 255) = some (BitVec.ofNat 8 0) := by compute
example : Spec.iswizzle_lane_ 32 [] (BitVec.ofNat 32 2147483647) = some (BitVec.ofNat 32 0) := by compute
example : Spec.iswizzle_lane_ 0 [] (BitVec.ofNat 0 0) = some (BitVec.ofNat 0 0) := by compute
example : Spec.iswizzle_lane_ 1 [BitVec.ofNat 1 1] (BitVec.ofNat 1 1) = some (BitVec.ofNat 1 0) := by compute
example : Spec.iswizzle_lane_ 8 [BitVec.ofNat 8 128, BitVec.ofNat 8 127, BitVec.ofNat 8 1, BitVec.ofNat 8 127, BitVec.ofNat 8 127, BitVec.ofNat 8 255, BitVec.ofNat 8 1, BitVec.ofNat 8 0, BitVec.ofNat 8 1, BitVec.ofNat 8 210, BitVec.ofNat 8 31, BitVec.ofNat 8 1, BitVec.ofNat 8 127, BitVec.ofNat 8 0, BitVec.ofNat 8 128, BitVec.ofNat 8 127] (BitVec.ofNat 8 255) = some (BitVec.ofNat 8 0) := by compute
example : Spec.iswizzle_lane_ 16 [BitVec.ofNat 16 0] (BitVec.ofNat 16 32768) = some (BitVec.ofNat 16 0) := by compute
example : Spec.iswizzle_lane_ 8 [BitVec.ofNat 8 62, BitVec.ofNat 8 251, BitVec.ofNat 8 127] (BitVec.ofNat 8 128) = some (BitVec.ofNat 8 0) := by compute
example : Spec.iswizzle_lane_ 33 [] (BitVec.ofNat 33 356680910) = some (BitVec.ofNat 33 0) := by compute
example : Spec.iswizzle_lane_ 7 [BitVec.ofNat 7 1, BitVec.ofNat 7 64, BitVec.ofNat 7 63] (BitVec.ofNat 7 4) = some (BitVec.ofNat 7 0) := by compute
example : Spec.iswizzle_lane_ 0 [BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0] (BitVec.ofNat 0 0) = some (BitVec.ofNat 0 0) := by compute
example : Spec.iswizzle_lane_ 64 [BitVec.ofNat 64 11366001644048196804, BitVec.ofNat 64 1, BitVec.ofNat 64 1] (BitVec.ofNat 64 0) = some (BitVec.ofNat 64 11366001644048196804) := by compute
example : Spec.iswizzle_lane_ 32 [BitVec.ofNat 32 0, BitVec.ofNat 32 1, BitVec.ofNat 32 2147483647] (BitVec.ofNat 32 0) = some (BitVec.ofNat 32 0) := by compute
example : Spec.iswizzle_lane_ 33 [] (BitVec.ofNat 33 4294967296) = some (BitVec.ofNat 33 0) := by compute
example : Spec.iswizzle_lane_ 7 [] (BitVec.ofNat 7 63) = some (BitVec.ofNat 7 0) := by compute
example : Spec.iswizzle_lane_ 16 [BitVec.ofNat 16 0, BitVec.ofNat 16 1, BitVec.ofNat 16 32768] (BitVec.ofNat 16 1) = some (BitVec.ofNat 16 1) := by compute
example : Spec.iswizzle_lane_ 2 [BitVec.ofNat 2 1, BitVec.ofNat 2 1, BitVec.ofNat 2 3] (BitVec.ofNat 2 2) = some (BitVec.ofNat 2 3) := by compute
example : Spec.iswizzle_lane_ 33 [BitVec.ofNat 33 1, BitVec.ofNat 33 0, BitVec.ofNat 33 4294967295] (BitVec.ofNat 33 8589934591) = some (BitVec.ofNat 33 0) := by compute
example : Spec.iswizzle_lane_ 33 [] (BitVec.ofNat 33 4294967295) = some (BitVec.ofNat 33 0) := by compute
example : Spec.iswizzle_lane_ 2 [BitVec.ofNat 2 3, BitVec.ofNat 2 2] (BitVec.ofNat 2 1) = some (BitVec.ofNat 2 2) := by compute
example : Spec.iswizzle_lane_ 7 [BitVec.ofNat 7 63, BitVec.ofNat 7 63] (BitVec.ofNat 7 111) = some (BitVec.ofNat 7 0) := by compute
example : Spec.iswizzle_lane_ 33 [] (BitVec.ofNat 33 0) = some (BitVec.ofNat 33 0) := by compute
example : Spec.iswizzle_lane_ 2 [BitVec.ofNat 2 3, BitVec.ofNat 2 0, BitVec.ofNat 2 1] (BitVec.ofNat 2 1) = some (BitVec.ofNat 2 0) := by compute
example : Spec.iswizzle_lane_ 7 [BitVec.ofNat 7 63, BitVec.ofNat 7 63] (BitVec.ofNat 7 0) = some (BitVec.ofNat 7 63) := by compute
example : Spec.iswizzle_lane_ 2 [BitVec.ofNat 2 3] (BitVec.ofNat 2 0) = some (BitVec.ofNat 2 3) := by compute
example : Spec.iswizzle_lane_ 33 [BitVec.ofNat 33 0] (BitVec.ofNat 33 4294967295) = some (BitVec.ofNat 33 0) := by compute
example : Spec.iswizzle_lane_ 7 [] (BitVec.ofNat 7 0) = some (BitVec.ofNat 7 0) := by compute
example : Spec.iswizzle_lane_ 33 [BitVec.ofNat 33 4294967295, BitVec.ofNat 33 4294967296] (BitVec.ofNat 33 4294967296) = some (BitVec.ofNat 33 0) := by compute
example : Spec.iswizzle_lane_ 7 [BitVec.ofNat 7 0, BitVec.ofNat 7 14, BitVec.ofNat 7 1] (BitVec.ofNat 7 4) = some (BitVec.ofNat 7 0) := by compute
example : Spec.iswizzle_lane_ 2 [BitVec.ofNat 2 2, BitVec.ofNat 2 2, BitVec.ofNat 2 2, BitVec.ofNat 2 0, BitVec.ofNat 2 0, BitVec.ofNat 2 2, BitVec.ofNat 2 0, BitVec.ofNat 2 0, BitVec.ofNat 2 2, BitVec.ofNat 2 1, BitVec.ofNat 2 3, BitVec.ofNat 2 1, BitVec.ofNat 2 0, BitVec.ofNat 2 0, BitVec.ofNat 2 1, BitVec.ofNat 2 1] (BitVec.ofNat 2 2) = some (BitVec.ofNat 2 2) := by compute
example : Spec.iswizzle_lane_ 33 [BitVec.ofNat 33 4294967295, BitVec.ofNat 33 4303574615] (BitVec.ofNat 33 4294967295) = some (BitVec.ofNat 33 0) := by compute
example : Spec.iswizzle_lane_ 7 [BitVec.ofNat 7 0] (BitVec.ofNat 7 0) = some (BitVec.ofNat 7 0) := by compute
example : Spec.iswizzle_lane_ 7 [BitVec.ofNat 7 63, BitVec.ofNat 7 64, BitVec.ofNat 7 120, BitVec.ofNat 7 63, BitVec.ofNat 7 63, BitVec.ofNat 7 127, BitVec.ofNat 7 127, BitVec.ofNat 7 127, BitVec.ofNat 7 63, BitVec.ofNat 7 64, BitVec.ofNat 7 63, BitVec.ofNat 7 127, BitVec.ofNat 7 63, BitVec.ofNat 7 127, BitVec.ofNat 7 0, BitVec.ofNat 7 64] (BitVec.ofNat 7 64) = some (BitVec.ofNat 7 0) := by compute
example : Spec.iswizzle_lane_ 7 [BitVec.ofNat 7 0, BitVec.ofNat 7 64, BitVec.ofNat 7 64] (BitVec.ofNat 7 115) = some (BitVec.ofNat 7 0) := by compute
example : Spec.ivadd_pairwise_ 0 [BitVec.ofNat 0 0, BitVec.ofNat 0 0] = some [BitVec.ofNat 0 0] := by compute
example : Spec.ivadd_pairwise_ 32 [BitVec.ofNat 32 2147483648, BitVec.ofNat 32 1, BitVec.ofNat 32 1] = none := by compute
example : Spec.ivadd_pairwise_ 64 [BitVec.ofNat 64 13209542701722937969, BitVec.ofNat 64 18446744073709551615] = some [BitVec.ofNat 64 13209542701722937968] := by compute
example : Spec.ivadd_pairwise_ 8 [] = some [] := by compute
example : Spec.ivadd_pairwise_ 7 [BitVec.ofNat 7 127] = none := by compute
example : Spec.ivadd_pairwise_ 1 [BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1] = none := by compute
example : Spec.ivadd_pairwise_ 16 [BitVec.ofNat 16 0, BitVec.ofNat 16 1, BitVec.ofNat 16 1, BitVec.ofNat 16 65535, BitVec.ofNat 16 65535, BitVec.ofNat 16 0, BitVec.ofNat 16 0, BitVec.ofNat 16 33453, BitVec.ofNat 16 0, BitVec.ofNat 16 0, BitVec.ofNat 16 32767, BitVec.ofNat 16 0, BitVec.ofNat 16 1, BitVec.ofNat 16 32768, BitVec.ofNat 16 65535, BitVec.ofNat 16 32767] = some [BitVec.ofNat 16 1, BitVec.ofNat 16 0, BitVec.ofNat 16 65535, BitVec.ofNat 16 33453, BitVec.ofNat 16 0, BitVec.ofNat 16 32767, BitVec.ofNat 16 32769, BitVec.ofNat 16 32766] := by compute
example : Spec.ivadd_pairwise_ 2 [BitVec.ofNat 2 2, BitVec.ofNat 2 2] = some [BitVec.ofNat 2 0] := by compute
example : Spec.ivadd_pairwise_ 128 [] = some [] := by compute
example : Spec.ivadd_pairwise_ 16 [] = some [] := by compute
example : Spec.ivadd_pairwise_ 16 [BitVec.ofNat 16 1, BitVec.ofNat 16 32768, BitVec.ofNat 16 32767] = none := by compute
example : Spec.ivadd_pairwise_ 8 [BitVec.ofNat 8 0, BitVec.ofNat 8 247] = some [BitVec.ofNat 8 247] := by compute
example : Spec.ivadd_pairwise_ 1 [BitVec.ofNat 1 1, BitVec.ofNat 1 1] = some [BitVec.ofNat 1 0] := by compute
example : Spec.ivadd_pairwise_ 8 [BitVec.ofNat 8 178] = none := by compute
example : Spec.ivadd_pairwise_ 1 [BitVec.ofNat 1 1] = none := by compute
example : Spec.ivadd_pairwise_ 16 [BitVec.ofNat 16 0] = none := by compute
example : Spec.ivadd_pairwise_ 64 [BitVec.ofNat 64 0, BitVec.ofNat 64 9223372036854775808, BitVec.ofNat 64 12256495509710121637, BitVec.ofNat 64 9223372036854775808, BitVec.ofNat 64 9223372036854775808, BitVec.ofNat 64 4143384692877593079, BitVec.ofNat 64 9223372036854775807, BitVec.ofNat 64 18446744073709551615, BitVec.ofNat 64 0, BitVec.ofNat 64 17383382352669344178, BitVec.ofNat 64 1, BitVec.ofNat 64 18446744073709551615, BitVec.ofNat 64 1, BitVec.ofNat 64 0, BitVec.ofNat 64 0, BitVec.ofNat 64 18446744073709551615] = some [BitVec.ofNat 64 9223372036854775808, BitVec.ofNat 64 3033123472855345829, BitVec.ofNat 64 13366756729732368887, BitVec.ofNat 64 9223372036854775806, BitVec.ofNat 64 17383382352669344178, BitVec.ofNat 64 0, BitVec.ofNat 64 1, BitVec.ofNat 64 18446744073709551615] := by compute
example : Spec.ivadd_pairwise_ 33 [BitVec.ofNat 33 4294967295] = none := by compute
example : Spec.ivadd_pairwise_ 8 [BitVec.ofNat 8 240, BitVec.ofNat 8 198] = some [BitVec.ofNat 8 182] := by compute
example : Spec.ivadd_pairwise_ 128 [BitVec.ofNat 128 170141183460469231731687303715884105727, BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 60967673120110814314487422098987508821] = none := by compute
example : Spec.ivadd_pairwise_ 128 [BitVec.ofNat 128 56208318927476098939131820051020697529, BitVec.ofNat 128 0] = some [BitVec.ofNat 128 56208318927476098939131820051020697529] := by compute
example : Spec.ivadd_pairwise_ 1 [BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1] = some [BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1] := by compute
example : Spec.ivadd_pairwise_ 128 [BitVec.ofNat 128 170141183460469231731687303715884105727] = none := by compute
example : Spec.ivadd_pairwise_ 64 [BitVec.ofNat 64 9223372036854775808] = none := by compute
example : Spec.ivadd_pairwise_ 128 [BitVec.ofNat 128 210150406170554659090410586363832841196, BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 1, BitVec.ofNat 128 0, BitVec.ofNat 128 170141183460469231731687303715884105728, BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 1, BitVec.ofNat 128 0, BitVec.ofNat 128 170141183460469231731687303715884105728, BitVec.ofNat 128 0, BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 0, BitVec.ofNat 128 1, BitVec.ofNat 128 1, BitVec.ofNat 128 1, BitVec.ofNat 128 170141183460469231731687303715884105727] = some [BitVec.ofNat 128 210150406170554659090410586363832841195, BitVec.ofNat 128 1, BitVec.ofNat 128 170141183460469231731687303715884105727, BitVec.ofNat 128 1, BitVec.ofNat 128 170141183460469231731687303715884105728, BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 2, BitVec.ofNat 128 170141183460469231731687303715884105728] := by compute
example : Spec.ivadd_pairwise_ 16 [BitVec.ofNat 16 32767, BitVec.ofNat 16 32768] = some [BitVec.ofNat 16 65535] := by compute
example : Spec.ivadd_pairwise_ 7 [BitVec.ofNat 7 1, BitVec.ofNat 7 1, BitVec.ofNat 7 63] = none := by compute
example : Spec.ivadd_pairwise_ 32 [] = some [] := by compute
example : Spec.ivadd_pairwise_ 8 [BitVec.ofNat 8 0, BitVec.ofNat 8 1, BitVec.ofNat 8 0, BitVec.ofNat 8 1, BitVec.ofNat 8 128, BitVec.ofNat 8 127, BitVec.ofNat 8 0, BitVec.ofNat 8 127, BitVec.ofNat 8 1, BitVec.ofNat 8 255] = some [BitVec.ofNat 8 1, BitVec.ofNat 8 1, BitVec.ofNat 8 255, BitVec.ofNat 8 127, BitVec.ofNat 8 0] := by compute
example : Spec.ivadd_pairwise_ 2 [] = some [] := by compute
example : Spec.ivadd_pairwise_ 33 [BitVec.ofNat 33 8589934591, BitVec.ofNat 33 6611024490, BitVec.ofNat 33 0] = none := by compute
example : Spec.ivadd_pairwise_ 1 [] = some [] := by compute
example : Spec.ivadd_pairwise_ 33 [BitVec.ofNat 33 8589934591, BitVec.ofNat 33 0, BitVec.ofNat 33 4294967296, BitVec.ofNat 33 4294967295, BitVec.ofNat 33 4193959756, BitVec.ofNat 33 8589934591, BitVec.ofNat 33 1210396276, BitVec.ofNat 33 2051939237, BitVec.ofNat 33 1, BitVec.ofNat 33 8589934591, BitVec.ofNat 33 4294967295, BitVec.ofNat 33 4294967295, BitVec.ofNat 33 7668071443, BitVec.ofNat 33 0, BitVec.ofNat 33 4294967295, BitVec.ofNat 33 1] = some [BitVec.ofNat 33 8589934591, BitVec.ofNat 33 8589934591, BitVec.ofNat 33 4193959755, BitVec.ofNat 33 3262335513, BitVec.ofNat 33 0, BitVec.ofNat 33 8589934590, BitVec.ofNat 33 7668071443, BitVec.ofNat 33 4294967296] := by compute
example : Spec.ivadd_pairwise_ 2 [BitVec.ofNat 2 0] = none := by compute

end Wasm
