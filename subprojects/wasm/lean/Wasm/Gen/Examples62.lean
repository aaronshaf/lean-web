import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.irelaxed_q15mulr_ Choices.example_4 128 Sx.S (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some [BitVec.ofNat 128 170141183460469231731687303715884105727] := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_1 8 Sx.U (BitVec.ofNat 8 0) (BitVec.ofNat 8 249) = none := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_3 128 Sx.U (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 170141183460469231731687303715884105727) = none := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_2 64 Sx.U (BitVec.ofNat 64 9223372036854775807) (BitVec.ofNat 64 9223372036854775807) = none := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_4 8 Sx.S (BitVec.ofNat 8 127) (BitVec.ofNat 8 0) = some [BitVec.ofNat 8 0] := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_4 64 Sx.U (BitVec.ofNat 64 0) (BitVec.ofNat 64 9223372036854775807) = none := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_4 64 Sx.S (BitVec.ofNat 64 549932500207377804) (BitVec.ofNat 64 9223372036854775808) = some [BitVec.ofNat 64 9223372036854775808] := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_4 64 Sx.U (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 13399721525559037445) = none := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_1 8 Sx.S (BitVec.ofNat 8 127) (BitVec.ofNat 8 127) = some [BitVec.ofNat 8 0] := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_1 2 Sx.S (BitVec.ofNat 2 2) (BitVec.ofNat 2 3) = none := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_3 16 Sx.S (BitVec.ofNat 16 1) (BitVec.ofNat 16 1) = some [BitVec.ofNat 16 0] := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_4 16 Sx.S (BitVec.ofNat 16 32768) (BitVec.ofNat 16 32768) = some [BitVec.ofNat 16 32767] := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_1 16 Sx.S (BitVec.ofNat 16 7441) (BitVec.ofNat 16 65535) = some [BitVec.ofNat 16 0] := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_3 128 Sx.U (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 170141183460469231731687303715884105727) = none := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_4 2 Sx.S (BitVec.ofNat 2 2) (BitVec.ofNat 2 2) = some [BitVec.ofNat 2 1] := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_5 32 Sx.S (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 2147483648) = some [BitVec.ofNat 32 65536] := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_3 16 Sx.S (BitVec.ofNat 16 32768) (BitVec.ofNat 16 32768) = some [BitVec.ofNat 16 32768] := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_1 16 Sx.S (BitVec.ofNat 16 0) (BitVec.ofNat 16 0) = some [BitVec.ofNat 16 0] := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_5 16 Sx.S (BitVec.ofNat 16 32767) (BitVec.ofNat 16 0) = some [BitVec.ofNat 16 0] := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_3 32 Sx.U (BitVec.ofNat 32 0) (BitVec.ofNat 32 2721924664) = none := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_5 1 Sx.S (BitVec.ofNat 1 1) (BitVec.ofNat 1 0) = none := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_1 32 Sx.U (BitVec.ofNat 32 1360375873) (BitVec.ofNat 32 4294967295) = none := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_4 32 Sx.U (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 1) = none := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_3 32 Sx.U (BitVec.ofNat 32 2147483648) (BitVec.ofNat 32 1) = none := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_5 32 Sx.U (BitVec.ofNat 32 1) (BitVec.ofNat 32 2147483647) = none := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_1 7 Sx.S (BitVec.ofNat 7 1) (BitVec.ofNat 7 127) = none := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_2 7 Sx.U (BitVec.ofNat 7 127) (BitVec.ofNat 7 0) = none := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_5 7 Sx.U (BitVec.ofNat 7 63) (BitVec.ofNat 7 1) = none := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_2 2 Sx.S (BitVec.ofNat 2 0) (BitVec.ofNat 2 0) = none := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_5 7 Sx.U (BitVec.ofNat 7 0) (BitVec.ofNat 7 51) = none := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_3 2 Sx.S (BitVec.ofNat 2 3) (BitVec.ofNat 2 1) = none := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_1 33 Sx.S (BitVec.ofNat 33 70642965) (BitVec.ofNat 33 0) = some [BitVec.ofNat 33 0] := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_1 2 Sx.U (BitVec.ofNat 2 1) (BitVec.ofNat 2 3) = none := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_3 33 Sx.S (BitVec.ofNat 33 4294967296) (BitVec.ofNat 33 8589934591) = some [BitVec.ofNat 33 131072] := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_3 33 Sx.U (BitVec.ofNat 33 0) (BitVec.ofNat 33 8545811108) = none := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_2 33 Sx.S (BitVec.ofNat 33 5083986767) (BitVec.ofNat 33 4294967295) = some [BitVec.ofNat 33 4294967296] := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_5 33 Sx.U (BitVec.ofNat 33 4294967295) (BitVec.ofNat 33 4294967296) = none := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_3 33 Sx.S (BitVec.ofNat 33 8589934591) (BitVec.ofNat 33 8589934591) = some [BitVec.ofNat 33 0] := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_2 33 Sx.U (BitVec.ofNat 33 4294967295) (BitVec.ofNat 33 1) = none := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_2 33 Sx.U (BitVec.ofNat 33 1) (BitVec.ofNat 33 6317941417) = none := by compute
example : Spec.irelaxed_q15mulr_ Choices.example_3 7 Sx.U (BitVec.ofNat 7 47) (BitVec.ofNat 7 64) = none := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_3 2 [BitVec.ofNat 2 2, BitVec.ofNat 2 0] (BitVec.ofNat 2 1) = some (BitVec.ofNat 2 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_4 64 [BitVec.ofNat 64 8677540207827103884, BitVec.ofNat 64 9223372036854775807, BitVec.ofNat 64 0] (BitVec.ofNat 64 4) = some (BitVec.ofNat 64 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_1 16 [] (BitVec.ofNat 16 65535) = some (BitVec.ofNat 16 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_5 1 [] (BitVec.ofNat 1 0) = none := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_3 16 [BitVec.ofNat 16 0, BitVec.ofNat 16 32767, BitVec.ofNat 16 30645, BitVec.ofNat 16 32767, BitVec.ofNat 16 1] (BitVec.ofNat 16 32768) = some (BitVec.ofNat 16 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_2 8 [BitVec.ofNat 8 128, BitVec.ofNat 8 1, BitVec.ofNat 8 128] (BitVec.ofNat 8 0) = some (BitVec.ofNat 8 128) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_5 32 [BitVec.ofNat 32 2147483648, BitVec.ofNat 32 826348411] (BitVec.ofNat 32 2147483647) = some (BitVec.ofNat 32 826348411) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_5 128 [] (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 128 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_4 0 [BitVec.ofNat 0 0, BitVec.ofNat 0 0] (BitVec.ofNat 0 0) = some (BitVec.ofNat 0 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_4 0 [BitVec.ofNat 0 0] (BitVec.ofNat 0 0) = some (BitVec.ofNat 0 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_2 16 [BitVec.ofNat 16 49287] (BitVec.ofNat 16 23366) = some (BitVec.ofNat 16 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_5 1 [] (BitVec.ofNat 1 1) = some (BitVec.ofNat 1 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_2 64 [BitVec.ofNat 64 18446744073709551615, BitVec.ofNat 64 1] (BitVec.ofNat 64 9552300332054424113) = some (BitVec.ofNat 64 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_2 32 [BitVec.ofNat 32 1, BitVec.ofNat 32 0] (BitVec.ofNat 32 1) = some (BitVec.ofNat 32 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_2 64 [BitVec.ofNat 64 1, BitVec.ofNat 64 18446744073709551615] (BitVec.ofNat 64 1) = some (BitVec.ofNat 64 18446744073709551615) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_3 64 [BitVec.ofNat 64 10917860484141183147, BitVec.ofNat 64 18446744073709551615, BitVec.ofNat 64 9223372036854775807] (BitVec.ofNat 64 9223372036854775808) = some (BitVec.ofNat 64 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_1 64 [BitVec.ofNat 64 1, BitVec.ofNat 64 0, BitVec.ofNat 64 9223372036854775808, BitVec.ofNat 64 1, BitVec.ofNat 64 7502303725439518159, BitVec.ofNat 64 1, BitVec.ofNat 64 18446744073709551615, BitVec.ofNat 64 18446744073709551615, BitVec.ofNat 64 9223372036854775807, BitVec.ofNat 64 9223372036854775808, BitVec.ofNat 64 9223372036854775808, BitVec.ofNat 64 0, BitVec.ofNat 64 0, BitVec.ofNat 64 9223372036854775808, BitVec.ofNat 64 1, BitVec.ofNat 64 9223372036854775807] (BitVec.ofNat 64 18446744073709551615) = some (BitVec.ofNat 64 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_2 32 [BitVec.ofNat 32 2147483647, BitVec.ofNat 32 2147483647] (BitVec.ofNat 32 34218702) = some (BitVec.ofNat 32 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_2 1 [BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0] (BitVec.ofNat 1 0) = some (BitVec.ofNat 1 1) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_5 2 [BitVec.ofNat 2 0] (BitVec.ofNat 2 0) = some (BitVec.ofNat 2 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_1 2 [BitVec.ofNat 2 2, BitVec.ofNat 2 3] (BitVec.ofNat 2 2) = some (BitVec.ofNat 2 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_5 1 [BitVec.ofNat 1 0] (BitVec.ofNat 1 1) = some (BitVec.ofNat 1 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_2 32 [] (BitVec.ofNat 32 1) = none := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_3 0 [] (BitVec.ofNat 0 0) = none := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_2 32 [BitVec.ofNat 32 4294967295, BitVec.ofNat 32 0] (BitVec.ofNat 32 2147483648) = some (BitVec.ofNat 32 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_2 32 [] (BitVec.ofNat 32 0) = none := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_2 128 [] (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 128 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_1 64 [BitVec.ofNat 64 9223372036854775808, BitVec.ofNat 64 0] (BitVec.ofNat 64 9223372036854775807) = some (BitVec.ofNat 64 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_4 64 [BitVec.ofNat 64 18446744073709551615, BitVec.ofNat 64 18446744073709551615, BitVec.ofNat 64 9223372036854775807] (BitVec.ofNat 64 0) = some (BitVec.ofNat 64 18446744073709551615) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_3 16 [BitVec.ofNat 16 32767, BitVec.ofNat 16 1, BitVec.ofNat 16 65535] (BitVec.ofNat 16 23148) = some (BitVec.ofNat 16 32767) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_5 64 [] (BitVec.ofNat 64 9223372036854775807) = none := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_1 128 [BitVec.ofNat 128 75725257254289884833095248409379365167, BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 0] (BitVec.ofNat 128 2) = some (BitVec.ofNat 128 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_3 1 [BitVec.ofNat 1 1, BitVec.ofNat 1 1] (BitVec.ofNat 1 0) = some (BitVec.ofNat 1 1) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_4 16 [BitVec.ofNat 16 32768] (BitVec.ofNat 16 32767) = some (BitVec.ofNat 16 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_1 7 [BitVec.ofNat 7 127, BitVec.ofNat 7 63, BitVec.ofNat 7 127] (BitVec.ofNat 7 3) = some (BitVec.ofNat 7 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_2 7 [] (BitVec.ofNat 7 127) = some (BitVec.ofNat 7 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_3 128 [BitVec.ofNat 128 170141183460469231731687303715884105727] (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 128 170141183460469231731687303715884105727) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_5 128 [BitVec.ofNat 128 1, BitVec.ofNat 128 170141183460469231731687303715884105728] (BitVec.ofNat 128 0) = some (BitVec.ofNat 128 1) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_4 128 [BitVec.ofNat 128 0, BitVec.ofNat 128 170141183460469231731687303715884105728, BitVec.ofNat 128 340282366920938463463374607431768211455] (BitVec.ofNat 128 3) = some (BitVec.ofNat 128 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_3 16 [] (BitVec.ofNat 16 1) = none := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_1 16 [BitVec.ofNat 16 32767, BitVec.ofNat 16 1] (BitVec.ofNat 16 32768) = some (BitVec.ofNat 16 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_4 1 [BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0] (BitVec.ofNat 1 0) = some (BitVec.ofNat 1 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_2 8 [BitVec.ofNat 8 255, BitVec.ofNat 8 128] (BitVec.ofNat 8 3) = some (BitVec.ofNat 8 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_1 8 [] (BitVec.ofNat 8 128) = some (BitVec.ofNat 8 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_2 128 [BitVec.ofNat 128 1, BitVec.ofNat 128 268626399031258250415041951312129643173, BitVec.ofNat 128 0, BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 1, BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 324722163150258244554344968411648521359, BitVec.ofNat 128 0, BitVec.ofNat 128 1, BitVec.ofNat 128 0, BitVec.ofNat 128 170141183460469231731687303715884105728, BitVec.ofNat 128 0, BitVec.ofNat 128 1, BitVec.ofNat 128 0, BitVec.ofNat 128 170141183460469231731687303715884105727] (BitVec.ofNat 128 1) = some (BitVec.ofNat 128 268626399031258250415041951312129643173) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_3 0 [BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0] (BitVec.ofNat 0 0) = some (BitVec.ofNat 0 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_2 2 [BitVec.ofNat 2 3] (BitVec.ofNat 2 3) = some (BitVec.ofNat 2 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_4 32 [BitVec.ofNat 32 2147483647, BitVec.ofNat 32 4294967295, BitVec.ofNat 32 0] (BitVec.ofNat 32 4294967295) = some (BitVec.ofNat 32 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_1 0 [BitVec.ofNat 0 0, BitVec.ofNat 0 0] (BitVec.ofNat 0 0) = some (BitVec.ofNat 0 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_5 8 [BitVec.ofNat 8 0, BitVec.ofNat 8 1, BitVec.ofNat 8 1] (BitVec.ofNat 8 2) = some (BitVec.ofNat 8 1) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_5 128 [BitVec.ofNat 128 1] (BitVec.ofNat 128 340282366920938463463374607431768211455) = some (BitVec.ofNat 128 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_1 7 [BitVec.ofNat 7 63, BitVec.ofNat 7 63] (BitVec.ofNat 7 1) = some (BitVec.ofNat 7 63) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_2 64 [BitVec.ofNat 64 18446744073709551615] (BitVec.ofNat 64 6969563955400973471) = some (BitVec.ofNat 64 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_4 16 [] (BitVec.ofNat 16 0) = none := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_2 8 [BitVec.ofNat 8 4, BitVec.ofNat 8 0] (BitVec.ofNat 8 255) = some (BitVec.ofNat 8 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_5 8 [BitVec.ofNat 8 255, BitVec.ofNat 8 127, BitVec.ofNat 8 74] (BitVec.ofNat 8 127) = some (BitVec.ofNat 8 127) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_4 32 [BitVec.ofNat 32 2147483648] (BitVec.ofNat 32 0) = some (BitVec.ofNat 32 2147483648) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_3 33 [] (BitVec.ofNat 33 1) = none := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_5 7 [BitVec.ofNat 7 1, BitVec.ofNat 7 43] (BitVec.ofNat 7 64) = some (BitVec.ofNat 7 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_3 0 [BitVec.ofNat 0 0, BitVec.ofNat 0 0] (BitVec.ofNat 0 0) = some (BitVec.ofNat 0 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_2 33 [BitVec.ofNat 33 933985718, BitVec.ofNat 33 1] (BitVec.ofNat 33 0) = some (BitVec.ofNat 33 933985718) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_2 7 [] (BitVec.ofNat 7 0) = none := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_4 33 [BitVec.ofNat 33 1, BitVec.ofNat 33 0, BitVec.ofNat 33 1] (BitVec.ofNat 33 4294967295) = some (BitVec.ofNat 33 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_2 8 [BitVec.ofNat 8 125, BitVec.ofNat 8 128, BitVec.ofNat 8 55] (BitVec.ofNat 8 1) = some (BitVec.ofNat 8 128) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_3 128 [BitVec.ofNat 128 170141183460469231731687303715884105727, BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 170141183460469231731687303715884105728] (BitVec.ofNat 128 26636819863536816000445876035986331616) = some (BitVec.ofNat 128 340282366920938463463374607431768211455) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_5 7 [] (BitVec.ofNat 7 0) = none := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_3 33 [] (BitVec.ofNat 33 1976746714) = none := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_3 7 [BitVec.ofNat 7 1] (BitVec.ofNat 7 127) = some (BitVec.ofNat 7 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_5 2 [] (BitVec.ofNat 2 2) = some (BitVec.ofNat 2 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_3 33 [BitVec.ofNat 33 8589934591, BitVec.ofNat 33 1, BitVec.ofNat 33 282041329] (BitVec.ofNat 33 8589934591) = some (BitVec.ofNat 33 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_5 8 [BitVec.ofNat 8 1] (BitVec.ofNat 8 1) = some (BitVec.ofNat 8 1) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_4 33 [BitVec.ofNat 33 0, BitVec.ofNat 33 8589934591, BitVec.ofNat 33 4294967295] (BitVec.ofNat 33 6245297101) = some (BitVec.ofNat 33 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_4 7 [BitVec.ofNat 7 0, BitVec.ofNat 7 127] (BitVec.ofNat 7 89) = some (BitVec.ofNat 7 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_1 8 [BitVec.ofNat 8 214, BitVec.ofNat 8 127, BitVec.ofNat 8 1, BitVec.ofNat 8 255, BitVec.ofNat 8 127, BitVec.ofNat 8 127, BitVec.ofNat 8 0, BitVec.ofNat 8 255, BitVec.ofNat 8 1, BitVec.ofNat 8 255, BitVec.ofNat 8 1, BitVec.ofNat 8 1, BitVec.ofNat 8 255, BitVec.ofNat 8 1, BitVec.ofNat 8 128, BitVec.ofNat 8 255] (BitVec.ofNat 8 0) = some (BitVec.ofNat 8 214) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_4 33 [BitVec.ofNat 33 2219349637] (BitVec.ofNat 33 4294967296) = some (BitVec.ofNat 33 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_5 33 [BitVec.ofNat 33 0] (BitVec.ofNat 33 2576657980) = some (BitVec.ofNat 33 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_2 2 [BitVec.ofNat 2 2, BitVec.ofNat 2 0, BitVec.ofNat 2 2] (BitVec.ofNat 2 1) = some (BitVec.ofNat 2 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_5 2 [] (BitVec.ofNat 2 3) = some (BitVec.ofNat 2 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_3 2 [BitVec.ofNat 2 0] (BitVec.ofNat 2 0) = some (BitVec.ofNat 2 0) := by compute
example : Spec.irelaxed_swizzle_lane_ Choices.example_5 33 [] (BitVec.ofNat 33 4294967296) = some (BitVec.ofNat 33 0) := by compute
example : Spec.irem_ 1 Sx.U (BitVec.ofNat 1 1) (BitVec.ofNat 1 0) = some none := by compute
example : Spec.irem_ 8 Sx.U (BitVec.ofNat 8 128) (BitVec.ofNat 8 0) = some none := by compute
example : Spec.irem_ 0 Sx.U (BitVec.ofNat 0 0) (BitVec.ofNat 0 0) = some none := by compute
example : Spec.irem_ 64 Sx.U (BitVec.ofNat 64 1) (BitVec.ofNat 64 9223372036854775807) = some (some (BitVec.ofNat 64 1)) := by compute
example : Spec.irem_ 128 Sx.U (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (some (BitVec.ofNat 128 0)) := by compute
example : Spec.irem_ 32 Sx.S (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 1) = some (some (BitVec.ofNat 32 0)) := by compute
example : Spec.irem_ 32 Sx.U (BitVec.ofNat 32 1) (BitVec.ofNat 32 2147483648) = some (some (BitVec.ofNat 32 1)) := by compute
example : Spec.irem_ 2 Sx.U (BitVec.ofNat 2 1) (BitVec.ofNat 2 0) = some none := by compute
example : Spec.irem_ 16 Sx.S (BitVec.ofNat 16 1) (BitVec.ofNat 16 0) = some none := by compute
example : Spec.irem_ 7 Sx.U (BitVec.ofNat 7 64) (BitVec.ofNat 7 127) = some (some (BitVec.ofNat 7 64)) := by compute
example : Spec.irem_ 8 Sx.S (BitVec.ofNat 8 0) (BitVec.ofNat 8 22) = some (some (BitVec.ofNat 8 0)) := by compute
example : Spec.irem_ 64 Sx.S (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 4811270114851739790) = some (some (BitVec.ofNat 64 18446744073709551615)) := by compute
example : Spec.irem_ 8 Sx.U (BitVec.ofNat 8 127) (BitVec.ofNat 8 0) = some none := by compute
example : Spec.irem_ 8 Sx.U (BitVec.ofNat 8 1) (BitVec.ofNat 8 1) = some (some (BitVec.ofNat 8 0)) := by compute
example : Spec.irem_ 128 Sx.S (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 322591615857990153713966950220088636001) = some (some (BitVec.ofNat 128 340282366920938463463374607431768211455)) := by compute
example : Spec.irem_ 16 Sx.U (BitVec.ofNat 16 65535) (BitVec.ofNat 16 65535) = some (some (BitVec.ofNat 16 0)) := by compute
example : Spec.irem_ 128 Sx.U (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 0) = some none := by compute
example : Spec.irem_ 128 Sx.U (BitVec.ofNat 128 0) (BitVec.ofNat 128 340282366920938463463374607431768211455) = some (some (BitVec.ofNat 128 0)) := by compute
example : Spec.irem_ 1 Sx.U (BitVec.ofNat 1 0) (BitVec.ofNat 1 1) = some (some (BitVec.ofNat 1 0)) := by compute
example : Spec.irem_ 16 Sx.U (BitVec.ofNat 16 34912) (BitVec.ofNat 16 32767) = some (some (BitVec.ofNat 16 2145)) := by compute
example : Spec.irem_ 33 Sx.S (BitVec.ofNat 33 2476342952) (BitVec.ofNat 33 8589934591) = some (some (BitVec.ofNat 33 0)) := by compute
example : Spec.irem_ 16 Sx.U (BitVec.ofNat 16 0) (BitVec.ofNat 16 32768) = some (some (BitVec.ofNat 16 0)) := by compute
example : Spec.irem_ 128 Sx.U (BitVec.ofNat 128 1) (BitVec.ofNat 128 1) = some (some (BitVec.ofNat 128 0)) := by compute
example : Spec.irem_ 64 Sx.S (BitVec.ofNat 64 1) (BitVec.ofNat 64 1) = some (some (BitVec.ofNat 64 0)) := by compute
example : Spec.irem_ 2 Sx.U (BitVec.ofNat 2 0) (BitVec.ofNat 2 1) = some (some (BitVec.ofNat 2 0)) := by compute
example : Spec.irem_ 16 Sx.S (BitVec.ofNat 16 32768) (BitVec.ofNat 16 1) = some (some (BitVec.ofNat 16 0)) := by compute
example : Spec.irem_ 64 Sx.U (BitVec.ofNat 64 9223372036854775808) (BitVec.ofNat 64 0) = some none := by compute
example : Spec.irem_ 7 Sx.U (BitVec.ofNat 7 0) (BitVec.ofNat 7 6) = some (some (BitVec.ofNat 7 0)) := by compute
example : Spec.irem_ 32 Sx.S (BitVec.ofNat 32 1276526454) (BitVec.ofNat 32 4012569343) = some (some (BitVec.ofNat 32 146934642)) := by compute
example : Spec.irem_ 64 Sx.S (BitVec.ofNat 64 9223372036854775807) (BitVec.ofNat 64 1) = some (some (BitVec.ofNat 64 0)) := by compute
example : Spec.irem_ 16 Sx.S (BitVec.ofNat 16 32767) (BitVec.ofNat 16 32799) = some (some (BitVec.ofNat 16 30)) := by compute
example : Spec.irem_ 32 Sx.U (BitVec.ofNat 32 2147483648) (BitVec.ofNat 32 0) = some none := by compute
example : Spec.irem_ 64 Sx.S (BitVec.ofNat 64 9362420521396026637) (BitVec.ofNat 64 10542317611023974125) = some (some (BitVec.ofNat 64 17266846984081604128)) := by compute
example : Spec.irem_ 8 Sx.S (BitVec.ofNat 8 127) (BitVec.ofNat 8 128) = some (some (BitVec.ofNat 8 127)) := by compute
example : Spec.irem_ 32 Sx.S (BitVec.ofNat 32 2147483648) (BitVec.ofNat 32 4294967295) = some (some (BitVec.ofNat 32 0)) := by compute
example : Spec.irem_ 7 Sx.U (BitVec.ofNat 7 127) (BitVec.ofNat 7 64) = some (some (BitVec.ofNat 7 63)) := by compute
example : Spec.irem_ 64 Sx.U (BitVec.ofNat 64 0) (BitVec.ofNat 64 0) = some none := by compute
example : Spec.irem_ 128 Sx.S (BitVec.ofNat 128 131446547059725022120603742236368086395) (BitVec.ofNat 128 1) = some (some (BitVec.ofNat 128 0)) := by compute
example : Spec.irem_ 33 Sx.S (BitVec.ofNat 33 8589934591) (BitVec.ofNat 33 0) = some none := by compute
example : Spec.irem_ 7 Sx.S (BitVec.ofNat 7 27) (BitVec.ofNat 7 1) = some (some (BitVec.ofNat 7 0)) := by compute
example : Spec.irem_ 32 Sx.S (BitVec.ofNat 32 2147483647) (BitVec.ofNat 32 1) = some (some (BitVec.ofNat 32 0)) := by compute
example : Spec.irem_ 64 Sx.S (BitVec.ofNat 64 9223372036854775808) (BitVec.ofNat 64 9223372036854775808) = some (some (BitVec.ofNat 64 0)) := by compute
example : Spec.irem_ 64 Sx.S (BitVec.ofNat 64 6028293239327849029) (BitVec.ofNat 64 18446744073709551615) = some (some (BitVec.ofNat 64 0)) := by compute
example : Spec.irem_ 2 Sx.U (BitVec.ofNat 2 3) (BitVec.ofNat 2 3) = some (some (BitVec.ofNat 2 0)) := by compute
example : Spec.irem_ 2 Sx.U (BitVec.ofNat 2 2) (BitVec.ofNat 2 0) = some none := by compute
example : Spec.irem_ 8 Sx.U (BitVec.ofNat 8 255) (BitVec.ofNat 8 128) = some (some (BitVec.ofNat 8 127)) := by compute
example : Spec.irem_ 32 Sx.U (BitVec.ofNat 32 0) (BitVec.ofNat 32 1) = some (some (BitVec.ofNat 32 0)) := by compute
example : Spec.irem_ 33 Sx.S (BitVec.ofNat 33 0) (BitVec.ofNat 33 8589934591) = some (some (BitVec.ofNat 33 0)) := by compute
example : Spec.irem_ 128 Sx.S (BitVec.ofNat 128 1) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (some (BitVec.ofNat 128 1)) := by compute
example : Spec.irem_ 32 Sx.S (BitVec.ofNat 32 2147483647) (BitVec.ofNat 32 2147483647) = some (some (BitVec.ofNat 32 0)) := by compute
example : Spec.irem_ 8 Sx.S (BitVec.ofNat 8 0) (BitVec.ofNat 8 255) = some (some (BitVec.ofNat 8 0)) := by compute
example : Spec.irem_ 8 Sx.S (BitVec.ofNat 8 28) (BitVec.ofNat 8 127) = some (some (BitVec.ofNat 8 28)) := by compute
example : Spec.irem_ 33 Sx.U (BitVec.ofNat 33 5479132812) (BitVec.ofNat 33 4294967295) = some (some (BitVec.ofNat 33 1184165517)) := by compute
example : Spec.irem_ 33 Sx.S (BitVec.ofNat 33 4294967296) (BitVec.ofNat 33 1) = some (some (BitVec.ofNat 33 0)) := by compute
example : Spec.irem_ 33 Sx.U (BitVec.ofNat 33 4294967295) (BitVec.ofNat 33 4294967296) = some (some (BitVec.ofNat 33 4294967295)) := by compute
example : Spec.irem_ 7 Sx.S (BitVec.ofNat 7 1) (BitVec.ofNat 7 0) = some none := by compute
example : Spec.irem_ 33 Sx.S (BitVec.ofNat 33 1) (BitVec.ofNat 33 1) = some (some (BitVec.ofNat 33 0)) := by compute
example : Spec.irem_ 7 Sx.U (BitVec.ofNat 7 63) (BitVec.ofNat 7 63) = some (some (BitVec.ofNat 7 0)) := by compute
example : Spec.irem_ 33 Sx.U (BitVec.ofNat 33 4294967296) (BitVec.ofNat 33 8576838248) = some (some (BitVec.ofNat 33 4294967296)) := by compute
example : Spec.irem_ 2 Sx.U (BitVec.ofNat 2 0) (BitVec.ofNat 2 2) = some (some (BitVec.ofNat 2 0)) := by compute
example : Spec.irev_ 64 (BitVec.ofNat 64 8636242855241451220) = some (BitVec.ofNat 64 3125556679527652334) := by compute
example : Spec.irev_ 64 (BitVec.ofNat 64 0) = some (BitVec.ofNat 64 0) := by compute
example : Spec.irev_ 0 (BitVec.ofNat 0 0) = some (BitVec.ofNat 0 0) := by compute
example : Spec.irev_ 128 (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 128 1) := by compute
example : Spec.irev_ 32 (BitVec.ofNat 32 2147483647) = some (BitVec.ofNat 32 4294967294) := by compute
example : Spec.irev_ 7 (BitVec.ofNat 7 16) = some (BitVec.ofNat 7 4) := by compute
example : Spec.irev_ 2 (BitVec.ofNat 2 2) = some (BitVec.ofNat 2 1) := by compute
example : Spec.irev_ 1 (BitVec.ofNat 1 1) = some (BitVec.ofNat 1 1) := by compute
example : Spec.irev_ 32 (BitVec.ofNat 32 2468410373) = some (BitVec.ofNat 32 2687435977) := by compute
example : Spec.irev_ 64 (BitVec.ofNat 64 18446744073709551615) = some (BitVec.ofNat 64 18446744073709551615) := by compute
example : Spec.irev_ 8 (BitVec.ofNat 8 172) = some (BitVec.ofNat 8 53) := by compute
example : Spec.irev_ 33 (BitVec.ofNat 33 0) = some (BitVec.ofNat 33 0) := by compute
example : Spec.irev_ 1 (BitVec.ofNat 1 0) = some (BitVec.ofNat 1 0) := by compute
example : Spec.irev_ 16 (BitVec.ofNat 16 32768) = some (BitVec.ofNat 16 1) := by compute
example : Spec.irev_ 16 (BitVec.ofNat 16 65535) = some (BitVec.ofNat 16 65535) := by compute

end Wasm
