import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.iextend_ 7 128 Sx.U (BitVec.ofNat 7 127) = some (BitVec.ofNat 7 127) := by compute
example : Spec.iextend_ 33 8 Sx.S (BitVec.ofNat 33 1) = some (BitVec.ofNat 33 1) := by compute
example : Spec.iextend_ 33 0 Sx.U (BitVec.ofNat 33 4294967295) = some (BitVec.ofNat 33 0) := by compute
example : Spec.iextend_ 16 2 Sx.U (BitVec.ofNat 16 0) = some (BitVec.ofNat 16 0) := by compute
example : Spec.iextend_ 7 7 Sx.S (BitVec.ofNat 7 0) = some (BitVec.ofNat 7 0) := by compute
example : Spec.iextend_ 8 128 Sx.U (BitVec.ofNat 8 101) = some (BitVec.ofNat 8 101) := by compute
example : Spec.iextend_ 7 16 Sx.U (BitVec.ofNat 7 110) = some (BitVec.ofNat 7 110) := by compute
example : Spec.iextend_ 128 1 Sx.S (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 128 340282366920938463463374607431768211455) := by compute
example : Spec.iextend_ 128 64 Sx.S (BitVec.ofNat 128 340282366920938463463374607431768211455) = some (BitVec.ofNat 128 340282366920938463463374607431768211455) := by compute
example : Spec.iextend_ 33 16 Sx.U (BitVec.ofNat 33 4294967296) = some (BitVec.ofNat 33 0) := by compute
example : Spec.iextend_ 33 64 Sx.S (BitVec.ofNat 33 8589934591) = none := by compute
example : Spec.iextend_ 2 7 Sx.U (BitVec.ofNat 2 2) = some (BitVec.ofNat 2 2) := by compute
example : Spec.ige_ 8 Sx.S (BitVec.ofNat 8 0) (BitVec.ofNat 8 128) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ige_ 64 Sx.U (BitVec.ofNat 64 13650750780481664096) (BitVec.ofNat 64 1) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ige_ 1 Sx.S (BitVec.ofNat 1 1) (BitVec.ofNat 1 1) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ige_ 128 Sx.S (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ige_ 128 Sx.U (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 0) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ige_ 0 Sx.U (BitVec.ofNat 0 0) (BitVec.ofNat 0 0) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ige_ 16 Sx.S (BitVec.ofNat 16 42376) (BitVec.ofNat 16 32768) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ige_ 33 Sx.S (BitVec.ofNat 33 0) (BitVec.ofNat 33 1) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ige_ 1 Sx.S (BitVec.ofNat 1 1) (BitVec.ofNat 1 0) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ige_ 32 Sx.U (BitVec.ofNat 32 1) (BitVec.ofNat 32 1) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ige_ 32 Sx.U (BitVec.ofNat 32 1727249921) (BitVec.ofNat 32 3898732643) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ige_ 128 Sx.U (BitVec.ofNat 128 270842295365082357380739211249477889778) (BitVec.ofNat 128 340282366920938463463374607431768211455) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ige_ 16 Sx.U (BitVec.ofNat 16 32768) (BitVec.ofNat 16 32768) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ige_ 0 Sx.S (BitVec.ofNat 0 0) (BitVec.ofNat 0 0) = none := by compute
example : Spec.ige_ 1 Sx.U (BitVec.ofNat 1 0) (BitVec.ofNat 1 1) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ige_ 32 Sx.U (BitVec.ofNat 32 2147483647) (BitVec.ofNat 32 0) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ige_ 32 Sx.S (BitVec.ofNat 32 2147483648) (BitVec.ofNat 32 2147483648) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ige_ 8 Sx.S (BitVec.ofNat 8 127) (BitVec.ofNat 8 1) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ige_ 64 Sx.U (BitVec.ofNat 64 9223372036854775808) (BitVec.ofNat 64 0) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ige_ 2 Sx.U (BitVec.ofNat 2 1) (BitVec.ofNat 2 3) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ige_ 7 Sx.U (BitVec.ofNat 7 64) (BitVec.ofNat 7 63) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ige_ 32 Sx.S (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 2147483647) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ige_ 128 Sx.S (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ige_ 16 Sx.U (BitVec.ofNat 16 32768) (BitVec.ofNat 16 32767) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ige_ 128 Sx.S (BitVec.ofNat 128 1) (BitVec.ofNat 128 1) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ige_ 33 Sx.S (BitVec.ofNat 33 4294967296) (BitVec.ofNat 33 0) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ige_ 64 Sx.S (BitVec.ofNat 64 9223372036854775807) (BitVec.ofNat 64 18446744073709551615) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ige_ 64 Sx.U (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 0) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ige_ 8 Sx.S (BitVec.ofNat 8 127) (BitVec.ofNat 8 0) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ige_ 16 Sx.S (BitVec.ofNat 16 65535) (BitVec.ofNat 16 1) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ige_ 33 Sx.U (BitVec.ofNat 33 4294967295) (BitVec.ofNat 33 8589934591) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ige_ 16 Sx.U (BitVec.ofNat 16 0) (BitVec.ofNat 16 4772) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ige_ 8 Sx.S (BitVec.ofNat 8 128) (BitVec.ofNat 8 150) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ige_ 128 Sx.S (BitVec.ofNat 128 0) (BitVec.ofNat 128 115954970832515508045688077637553224356) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ige_ 8 Sx.U (BitVec.ofNat 8 1) (BitVec.ofNat 8 0) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ige_ 64 Sx.U (BitVec.ofNat 64 0) (BitVec.ofNat 64 9223372036854775807) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ige_ 16 Sx.U (BitVec.ofNat 16 32767) (BitVec.ofNat 16 65535) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ige_ 33 Sx.U (BitVec.ofNat 33 8589934591) (BitVec.ofNat 33 0) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ige_ 16 Sx.U (BitVec.ofNat 16 1) (BitVec.ofNat 16 0) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ige_ 64 Sx.S (BitVec.ofNat 64 8172047627501746337) (BitVec.ofNat 64 8264653239825148085) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ige_ 32 Sx.U (BitVec.ofNat 32 0) (BitVec.ofNat 32 1036926229) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ige_ 64 Sx.S (BitVec.ofNat 64 1) (BitVec.ofNat 64 9223372036854775808) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ige_ 32 Sx.S (BitVec.ofNat 32 0) (BitVec.ofNat 32 4294967295) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ige_ 128 Sx.U (BitVec.ofNat 128 1) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ige_ 8 Sx.S (BitVec.ofNat 8 39) (BitVec.ofNat 8 0) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ige_ 33 Sx.U (BitVec.ofNat 33 1) (BitVec.ofNat 33 0) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ige_ 8 Sx.S (BitVec.ofNat 8 255) (BitVec.ofNat 8 193) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ige_ 2 Sx.S (BitVec.ofNat 2 3) (BitVec.ofNat 2 3) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ige_ 2 Sx.S (BitVec.ofNat 2 0) (BitVec.ofNat 2 2) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ige_ 2 Sx.S (BitVec.ofNat 2 2) (BitVec.ofNat 2 0) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ige_ 7 Sx.U (BitVec.ofNat 7 63) (BitVec.ofNat 7 0) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ige_ 8 Sx.S (BitVec.ofNat 8 127) (BitVec.ofNat 8 127) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ige_ 8 Sx.S (BitVec.ofNat 8 127) (BitVec.ofNat 8 255) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ige_ 7 Sx.S (BitVec.ofNat 7 64) (BitVec.ofNat 7 127) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ige_ 7 Sx.U (BitVec.ofNat 7 110) (BitVec.ofNat 7 63) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ige_ 7 Sx.S (BitVec.ofNat 7 127) (BitVec.ofNat 7 64) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ige_ 33 Sx.S (BitVec.ofNat 33 3340046410) (BitVec.ofNat 33 0) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ige_ 33 Sx.S (BitVec.ofNat 33 6476397127) (BitVec.ofNat 33 4294967295) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ige_ 2 Sx.S (BitVec.ofNat 2 1) (BitVec.ofNat 2 1) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ige_ 7 Sx.S (BitVec.ofNat 7 127) (BitVec.ofNat 7 9) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ige_ 33 Sx.U (BitVec.ofNat 33 1) (BitVec.ofNat 33 4260360394) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ige_ 7 Sx.S (BitVec.ofNat 7 64) (BitVec.ofNat 7 1) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ige_ 7 Sx.S (BitVec.ofNat 7 0) (BitVec.ofNat 7 63) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ige_ 7 Sx.S (BitVec.ofNat 7 1) (BitVec.ofNat 7 63) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ige_ 33 Sx.U (BitVec.ofNat 33 6902383832) (BitVec.ofNat 33 4294967296) = some (BitVec.ofNat 32 1) := by compute
example : Spec.igt_ 128 Sx.S (BitVec.ofNat 128 0) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 32 1) := by compute
example : Spec.igt_ 7 Sx.U (BitVec.ofNat 7 64) (BitVec.ofNat 7 1) = some (BitVec.ofNat 32 1) := by compute
example : Spec.igt_ 16 Sx.U (BitVec.ofNat 16 32767) (BitVec.ofNat 16 0) = some (BitVec.ofNat 32 1) := by compute
example : Spec.igt_ 0 Sx.S (BitVec.ofNat 0 0) (BitVec.ofNat 0 0) = none := by compute
example : Spec.igt_ 1 Sx.U (BitVec.ofNat 1 0) (BitVec.ofNat 1 1) = some (BitVec.ofNat 32 0) := by compute
example : Spec.igt_ 64 Sx.U (BitVec.ofNat 64 9223372036854775807) (BitVec.ofNat 64 0) = some (BitVec.ofNat 32 1) := by compute
example : Spec.igt_ 128 Sx.U (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 1) = some (BitVec.ofNat 32 1) := by compute
example : Spec.igt_ 8 Sx.S (BitVec.ofNat 8 127) (BitVec.ofNat 8 0) = some (BitVec.ofNat 32 1) := by compute
example : Spec.igt_ 32 Sx.S (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 2147483647) = some (BitVec.ofNat 32 0) := by compute
example : Spec.igt_ 128 Sx.U (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 52992020028163139791234914775845590664) = some (BitVec.ofNat 32 1) := by compute
example : Spec.igt_ 8 Sx.U (BitVec.ofNat 8 128) (BitVec.ofNat 8 1) = some (BitVec.ofNat 32 1) := by compute
example : Spec.igt_ 1 Sx.S (BitVec.ofNat 1 0) (BitVec.ofNat 1 1) = some (BitVec.ofNat 32 1) := by compute
example : Spec.igt_ 33 Sx.S (BitVec.ofNat 33 4294967295) (BitVec.ofNat 33 1) = some (BitVec.ofNat 32 1) := by compute
example : Spec.igt_ 16 Sx.U (BitVec.ofNat 16 65535) (BitVec.ofNat 16 1) = some (BitVec.ofNat 32 1) := by compute
example : Spec.igt_ 0 Sx.U (BitVec.ofNat 0 0) (BitVec.ofNat 0 0) = some (BitVec.ofNat 32 0) := by compute
example : Spec.igt_ 1 Sx.S (BitVec.ofNat 1 1) (BitVec.ofNat 1 0) = some (BitVec.ofNat 32 0) := by compute
example : Spec.igt_ 32 Sx.U (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 2147483648) = some (BitVec.ofNat 32 1) := by compute
example : Spec.igt_ 64 Sx.U (BitVec.ofNat 64 0) (BitVec.ofNat 64 1) = some (BitVec.ofNat 32 0) := by compute
example : Spec.igt_ 32 Sx.S (BitVec.ofNat 32 1) (BitVec.ofNat 32 3610556999) = some (BitVec.ofNat 32 1) := by compute
example : Spec.igt_ 1 Sx.U (BitVec.ofNat 1 1) (BitVec.ofNat 1 0) = some (BitVec.ofNat 32 1) := by compute
example : Spec.igt_ 32 Sx.S (BitVec.ofNat 32 2147483647) (BitVec.ofNat 32 2147483648) = some (BitVec.ofNat 32 1) := by compute
example : Spec.igt_ 64 Sx.U (BitVec.ofNat 64 9223372036854775808) (BitVec.ofNat 64 1) = some (BitVec.ofNat 32 1) := by compute
example : Spec.igt_ 128 Sx.S (BitVec.ofNat 128 0) (BitVec.ofNat 128 0) = some (BitVec.ofNat 32 0) := by compute
example : Spec.igt_ 64 Sx.U (BitVec.ofNat 64 7277688655556511432) (BitVec.ofNat 64 0) = some (BitVec.ofNat 32 1) := by compute
example : Spec.igt_ 32 Sx.U (BitVec.ofNat 32 2147483648) (BitVec.ofNat 32 0) = some (BitVec.ofNat 32 1) := by compute
example : Spec.igt_ 7 Sx.S (BitVec.ofNat 7 63) (BitVec.ofNat 7 1) = some (BitVec.ofNat 32 1) := by compute
example : Spec.igt_ 16 Sx.S (BitVec.ofNat 16 32768) (BitVec.ofNat 16 32768) = some (BitVec.ofNat 32 0) := by compute
example : Spec.igt_ 8 Sx.U (BitVec.ofNat 8 0) (BitVec.ofNat 8 127) = some (BitVec.ofNat 32 0) := by compute
example : Spec.igt_ 33 Sx.U (BitVec.ofNat 33 4294967295) (BitVec.ofNat 33 4605061279) = some (BitVec.ofNat 32 0) := by compute
example : Spec.igt_ 64 Sx.S (BitVec.ofNat 64 9223372036854775807) (BitVec.ofNat 64 18446744073709551615) = some (BitVec.ofNat 32 1) := by compute
example : Spec.igt_ 128 Sx.S (BitVec.ofNat 128 0) (BitVec.ofNat 128 340282366920938463463374607431768211455) = some (BitVec.ofNat 32 1) := by compute
example : Spec.igt_ 16 Sx.U (BitVec.ofNat 16 1) (BitVec.ofNat 16 32768) = some (BitVec.ofNat 32 0) := by compute
example : Spec.igt_ 16 Sx.U (BitVec.ofNat 16 29995) (BitVec.ofNat 16 62930) = some (BitVec.ofNat 32 0) := by compute
example : Spec.igt_ 128 Sx.S (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 32 0) := by compute
example : Spec.igt_ 32 Sx.S (BitVec.ofNat 32 0) (BitVec.ofNat 32 1) = some (BitVec.ofNat 32 0) := by compute
example : Spec.igt_ 64 Sx.U (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 9223372036854775808) = some (BitVec.ofNat 32 1) := by compute
example : Spec.igt_ 2 Sx.U (BitVec.ofNat 2 1) (BitVec.ofNat 2 2) = some (BitVec.ofNat 32 0) := by compute
example : Spec.igt_ 128 Sx.U (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 1) = some (BitVec.ofNat 32 1) := by compute
example : Spec.igt_ 64 Sx.U (BitVec.ofNat 64 1) (BitVec.ofNat 64 14684874114828184353) = some (BitVec.ofNat 32 0) := by compute
example : Spec.igt_ 8 Sx.U (BitVec.ofNat 8 116) (BitVec.ofNat 8 128) = some (BitVec.ofNat 32 0) := by compute
example : Spec.igt_ 128 Sx.U (BitVec.ofNat 128 1) (BitVec.ofNat 128 78799911634080508058122728685508522428) = some (BitVec.ofNat 32 0) := by compute
example : Spec.igt_ 2 Sx.U (BitVec.ofNat 2 3) (BitVec.ofNat 2 0) = some (BitVec.ofNat 32 1) := by compute
example : Spec.igt_ 33 Sx.S (BitVec.ofNat 33 4294967296) (BitVec.ofNat 33 4294967296) = some (BitVec.ofNat 32 0) := by compute
example : Spec.igt_ 128 Sx.S (BitVec.ofNat 128 309042581239171807332248694949502994226) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 32 0) := by compute
example : Spec.igt_ 16 Sx.U (BitVec.ofNat 16 32767) (BitVec.ofNat 16 65535) = some (BitVec.ofNat 32 0) := by compute
example : Spec.igt_ 16 Sx.U (BitVec.ofNat 16 0) (BitVec.ofNat 16 32768) = some (BitVec.ofNat 32 0) := by compute
example : Spec.igt_ 32 Sx.S (BitVec.ofNat 32 3844758151) (BitVec.ofNat 32 4294967295) = some (BitVec.ofNat 32 0) := by compute
example : Spec.igt_ 7 Sx.U (BitVec.ofNat 7 78) (BitVec.ofNat 7 1) = some (BitVec.ofNat 32 1) := by compute
example : Spec.igt_ 33 Sx.U (BitVec.ofNat 33 8589934591) (BitVec.ofNat 33 0) = some (BitVec.ofNat 32 1) := by compute
example : Spec.igt_ 16 Sx.U (BitVec.ofNat 16 0) (BitVec.ofNat 16 32767) = some (BitVec.ofNat 32 0) := by compute
example : Spec.igt_ 2 Sx.U (BitVec.ofNat 2 0) (BitVec.ofNat 2 2) = some (BitVec.ofNat 32 0) := by compute
example : Spec.igt_ 64 Sx.S (BitVec.ofNat 64 9223372036854775807) (BitVec.ofNat 64 9223372036854775807) = some (BitVec.ofNat 32 0) := by compute
example : Spec.igt_ 8 Sx.S (BitVec.ofNat 8 255) (BitVec.ofNat 8 255) = some (BitVec.ofNat 32 0) := by compute
example : Spec.igt_ 7 Sx.U (BitVec.ofNat 7 0) (BitVec.ofNat 7 1) = some (BitVec.ofNat 32 0) := by compute
example : Spec.igt_ 8 Sx.S (BitVec.ofNat 8 1) (BitVec.ofNat 8 128) = some (BitVec.ofNat 32 1) := by compute
example : Spec.igt_ 2 Sx.S (BitVec.ofNat 2 2) (BitVec.ofNat 2 3) = some (BitVec.ofNat 32 0) := by compute
example : Spec.igt_ 33 Sx.S (BitVec.ofNat 33 0) (BitVec.ofNat 33 4294967296) = some (BitVec.ofNat 32 1) := by compute
example : Spec.igt_ 7 Sx.S (BitVec.ofNat 7 127) (BitVec.ofNat 7 29) = some (BitVec.ofNat 32 0) := by compute
example : Spec.igt_ 33 Sx.S (BitVec.ofNat 33 1) (BitVec.ofNat 33 4294967295) = some (BitVec.ofNat 32 0) := by compute
example : Spec.igt_ 2 Sx.U (BitVec.ofNat 2 3) (BitVec.ofNat 2 1) = some (BitVec.ofNat 32 1) := by compute
example : Spec.igt_ 7 Sx.U (BitVec.ofNat 7 1) (BitVec.ofNat 7 0) = some (BitVec.ofNat 32 1) := by compute
example : Spec.igt_ 7 Sx.S (BitVec.ofNat 7 1) (BitVec.ofNat 7 64) = some (BitVec.ofNat 32 1) := by compute
example : Spec.igt_ 33 Sx.S (BitVec.ofNat 33 2084125077) (BitVec.ofNat 33 8589934591) = some (BitVec.ofNat 32 1) := by compute
example : Spec.igt_ 7 Sx.U (BitVec.ofNat 7 127) (BitVec.ofNat 7 127) = some (BitVec.ofNat 32 0) := by compute
example : Spec.igt_ 7 Sx.S (BitVec.ofNat 7 127) (BitVec.ofNat 7 63) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ile_ 128 Sx.U (BitVec.ofNat 128 0) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ile_ 16 Sx.U (BitVec.ofNat 16 0) (BitVec.ofNat 16 32767) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ile_ 0 Sx.S (BitVec.ofNat 0 0) (BitVec.ofNat 0 0) = none := by compute
example : Spec.ile_ 2 Sx.S (BitVec.ofNat 2 0) (BitVec.ofNat 2 0) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ile_ 8 Sx.U (BitVec.ofNat 8 254) (BitVec.ofNat 8 56) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ile_ 128 Sx.U (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 135292862771029128330715389393915222337) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ile_ 8 Sx.U (BitVec.ofNat 8 1) (BitVec.ofNat 8 0) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ile_ 64 Sx.S (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 0) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ile_ 0 Sx.U (BitVec.ofNat 0 0) (BitVec.ofNat 0 0) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ile_ 32 Sx.S (BitVec.ofNat 32 4057671235) (BitVec.ofNat 32 1) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ile_ 7 Sx.U (BitVec.ofNat 7 64) (BitVec.ofNat 7 127) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ile_ 128 Sx.S (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 0) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ile_ 1 Sx.S (BitVec.ofNat 1 1) (BitVec.ofNat 1 1) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ile_ 128 Sx.S (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 340282366920938463463374607431768211455) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ile_ 1 Sx.S (BitVec.ofNat 1 1) (BitVec.ofNat 1 0) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ile_ 64 Sx.S (BitVec.ofNat 64 13009046197256328574) (BitVec.ofNat 64 1) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ile_ 64 Sx.S (BitVec.ofNat 64 9223372036854775807) (BitVec.ofNat 64 9223372036854775808) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ile_ 8 Sx.S (BitVec.ofNat 8 255) (BitVec.ofNat 8 91) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ile_ 64 Sx.S (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 9223372036854775807) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ile_ 128 Sx.S (BitVec.ofNat 128 1) (BitVec.ofNat 128 133521016700042449194550536100128149216) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ile_ 128 Sx.S (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 1) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ile_ 8 Sx.U (BitVec.ofNat 8 0) (BitVec.ofNat 8 0) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ile_ 8 Sx.U (BitVec.ofNat 8 128) (BitVec.ofNat 8 128) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ile_ 8 Sx.S (BitVec.ofNat 8 1) (BitVec.ofNat 8 1) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ile_ 2 Sx.S (BitVec.ofNat 2 1) (BitVec.ofNat 2 1) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ile_ 32 Sx.S (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 4294967295) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ile_ 8 Sx.S (BitVec.ofNat 8 127) (BitVec.ofNat 8 127) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ile_ 16 Sx.S (BitVec.ofNat 16 32768) (BitVec.ofNat 16 65535) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ile_ 128 Sx.S (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ile_ 64 Sx.S (BitVec.ofNat 64 1) (BitVec.ofNat 64 0) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ile_ 32 Sx.S (BitVec.ofNat 32 2147483648) (BitVec.ofNat 32 2147483647) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ile_ 32 Sx.S (BitVec.ofNat 32 1) (BitVec.ofNat 32 0) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ile_ 64 Sx.U (BitVec.ofNat 64 0) (BitVec.ofNat 64 1) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ile_ 16 Sx.U (BitVec.ofNat 16 51184) (BitVec.ofNat 16 0) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ile_ 16 Sx.U (BitVec.ofNat 16 65535) (BitVec.ofNat 16 32768) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ile_ 32 Sx.S (BitVec.ofNat 32 3784432245) (BitVec.ofNat 32 2147483648) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ile_ 64 Sx.U (BitVec.ofNat 64 1) (BitVec.ofNat 64 18446744073709551615) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ile_ 8 Sx.U (BitVec.ofNat 8 1) (BitVec.ofNat 8 255) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ile_ 1 Sx.U (BitVec.ofNat 1 0) (BitVec.ofNat 1 1) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ile_ 128 Sx.S (BitVec.ofNat 128 242742726337186886022183429900843533484) (BitVec.ofNat 128 340282366920938463463374607431768211455) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ile_ 128 Sx.U (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ile_ 33 Sx.U (BitVec.ofNat 33 8589934591) (BitVec.ofNat 33 1) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ile_ 16 Sx.S (BitVec.ofNat 16 32767) (BitVec.ofNat 16 1) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ile_ 33 Sx.S (BitVec.ofNat 33 4294967295) (BitVec.ofNat 33 0) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ile_ 64 Sx.U (BitVec.ofNat 64 9223372036854775808) (BitVec.ofNat 64 18446744073709551615) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ile_ 32 Sx.S (BitVec.ofNat 32 0) (BitVec.ofNat 32 237251672) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ile_ 16 Sx.S (BitVec.ofNat 16 1) (BitVec.ofNat 16 28429) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ile_ 33 Sx.S (BitVec.ofNat 33 0) (BitVec.ofNat 33 4294967296) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ile_ 32 Sx.U (BitVec.ofNat 32 2147483647) (BitVec.ofNat 32 0) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ile_ 64 Sx.S (BitVec.ofNat 64 9223372036854775808) (BitVec.ofNat 64 11591384534924206657) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ile_ 7 Sx.U (BitVec.ofNat 7 0) (BitVec.ofNat 7 127) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ile_ 2 Sx.S (BitVec.ofNat 2 3) (BitVec.ofNat 2 2) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ile_ 33 Sx.U (BitVec.ofNat 33 4294967296) (BitVec.ofNat 33 4294967296) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ile_ 7 Sx.U (BitVec.ofNat 7 64) (BitVec.ofNat 7 2) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ile_ 2 Sx.S (BitVec.ofNat 2 3) (BitVec.ofNat 2 3) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ile_ 7 Sx.S (BitVec.ofNat 7 1) (BitVec.ofNat 7 0) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ile_ 7 Sx.U (BitVec.ofNat 7 46) (BitVec.ofNat 7 63) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ile_ 33 Sx.S (BitVec.ofNat 33 5902741204) (BitVec.ofNat 33 8589934591) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ile_ 2 Sx.S (BitVec.ofNat 2 2) (BitVec.ofNat 2 1) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ile_ 7 Sx.S (BitVec.ofNat 7 1) (BitVec.ofNat 7 1) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ile_ 33 Sx.U (BitVec.ofNat 33 1) (BitVec.ofNat 33 4294967295) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ile_ 33 Sx.U (BitVec.ofNat 33 7223569622) (BitVec.ofNat 33 2704614925) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ile_ 7 Sx.S (BitVec.ofNat 7 127) (BitVec.ofNat 7 1) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ile_ 7 Sx.S (BitVec.ofNat 7 63) (BitVec.ofNat 7 64) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ilt_ 0 Sx.U (BitVec.ofNat 0 0) (BitVec.ofNat 0 0) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ilt_ 8 Sx.U (BitVec.ofNat 8 0) (BitVec.ofNat 8 1) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ilt_ 32 Sx.S (BitVec.ofNat 32 2448969248) (BitVec.ofNat 32 2147483648) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ilt_ 0 Sx.S (BitVec.ofNat 0 0) (BitVec.ofNat 0 0) = none := by compute
example : Spec.ilt_ 32 Sx.U (BitVec.ofNat 32 0) (BitVec.ofNat 32 4294967295) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ilt_ 1 Sx.S (BitVec.ofNat 1 1) (BitVec.ofNat 1 0) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ilt_ 64 Sx.S (BitVec.ofNat 64 9223372036854775808) (BitVec.ofNat 64 13379017668143542055) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ilt_ 128 Sx.S (BitVec.ofNat 128 233639675561421698366665037340342184747) (BitVec.ofNat 128 0) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ilt_ 33 Sx.U (BitVec.ofNat 33 8589934591) (BitVec.ofNat 33 4294967295) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ilt_ 16 Sx.S (BitVec.ofNat 16 32768) (BitVec.ofNat 16 32767) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ilt_ 2 Sx.U (BitVec.ofNat 2 0) (BitVec.ofNat 2 0) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ilt_ 2 Sx.S (BitVec.ofNat 2 2) (BitVec.ofNat 2 1) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ilt_ 128 Sx.U (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 1) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ilt_ 1 Sx.S (BitVec.ofNat 1 0) (BitVec.ofNat 1 1) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ilt_ 1 Sx.S (BitVec.ofNat 1 0) (BitVec.ofNat 1 0) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ilt_ 2 Sx.S (BitVec.ofNat 2 1) (BitVec.ofNat 2 0) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ilt_ 64 Sx.S (BitVec.ofNat 64 1) (BitVec.ofNat 64 0) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ilt_ 64 Sx.U (BitVec.ofNat 64 0) (BitVec.ofNat 64 1) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ilt_ 16 Sx.U (BitVec.ofNat 16 1) (BitVec.ofNat 16 32768) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ilt_ 128 Sx.S (BitVec.ofNat 128 0) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ilt_ 32 Sx.S (BitVec.ofNat 32 0) (BitVec.ofNat 32 2147483647) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ilt_ 16 Sx.U (BitVec.ofNat 16 65535) (BitVec.ofNat 16 32767) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ilt_ 8 Sx.U (BitVec.ofNat 8 127) (BitVec.ofNat 8 255) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ilt_ 128 Sx.U (BitVec.ofNat 128 1) (BitVec.ofNat 128 340282366920938463463374607431768211455) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ilt_ 32 Sx.U (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 0) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ilt_ 8 Sx.U (BitVec.ofNat 8 128) (BitVec.ofNat 8 128) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ilt_ 16 Sx.S (BitVec.ofNat 16 5011) (BitVec.ofNat 16 65535) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ilt_ 32 Sx.U (BitVec.ofNat 32 2147483648) (BitVec.ofNat 32 2897093722) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ilt_ 64 Sx.S (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 9223372036854775807) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ilt_ 16 Sx.S (BitVec.ofNat 16 0) (BitVec.ofNat 16 1) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ilt_ 64 Sx.S (BitVec.ofNat 64 9223372036854775807) (BitVec.ofNat 64 9223372036854775807) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ilt_ 8 Sx.S (BitVec.ofNat 8 127) (BitVec.ofNat 8 127) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ilt_ 128 Sx.S (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 0) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ilt_ 32 Sx.S (BitVec.ofNat 32 0) (BitVec.ofNat 32 1) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ilt_ 8 Sx.S (BitVec.ofNat 8 255) (BitVec.ofNat 8 41) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ilt_ 8 Sx.S (BitVec.ofNat 8 73) (BitVec.ofNat 8 0) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ilt_ 8 Sx.S (BitVec.ofNat 8 1) (BitVec.ofNat 8 1) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ilt_ 64 Sx.U (BitVec.ofNat 64 1) (BitVec.ofNat 64 9223372036854775808) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ilt_ 32 Sx.S (BitVec.ofNat 32 1) (BitVec.ofNat 32 0) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ilt_ 128 Sx.S (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 283481014852598806129356884929661461601) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ilt_ 64 Sx.S (BitVec.ofNat 64 3558650367619168684) (BitVec.ofNat 64 18446744073709551615) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ilt_ 16 Sx.S (BitVec.ofNat 16 65248) (BitVec.ofNat 16 0) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ilt_ 16 Sx.U (BitVec.ofNat 16 32767) (BitVec.ofNat 16 65535) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ilt_ 16 Sx.U (BitVec.ofNat 16 32767) (BitVec.ofNat 16 11347) = some (BitVec.ofNat 32 0) := by compute

end Wasm
