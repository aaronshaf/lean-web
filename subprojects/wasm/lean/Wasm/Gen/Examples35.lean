import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.iadd_sat_ 64 Sx.U (BitVec.ofNat 64 6949192242620973755) (BitVec.ofNat 64 0) = some (BitVec.ofNat 64 6949192242620973755) := by compute
example : Spec.iadd_sat_ 64 Sx.S (BitVec.ofNat 64 9223372036854775808) (BitVec.ofNat 64 0) = some (BitVec.ofNat 64 9223372036854775808) := by compute
example : Spec.iadd_sat_ 1 Sx.S (BitVec.ofNat 1 0) (BitVec.ofNat 1 0) = some (BitVec.ofNat 1 0) := by compute
example : Spec.iadd_sat_ 16 Sx.S (BitVec.ofNat 16 32768) (BitVec.ofNat 16 1) = some (BitVec.ofNat 16 32769) := by compute
example : Spec.iadd_sat_ 16 Sx.U (BitVec.ofNat 16 61071) (BitVec.ofNat 16 65535) = some (BitVec.ofNat 16 65535) := by compute
example : Spec.iadd_sat_ 64 Sx.S (BitVec.ofNat 64 9223372036854775808) (BitVec.ofNat 64 1) = some (BitVec.ofNat 64 9223372036854775809) := by compute
example : Spec.iadd_sat_ 128 Sx.S (BitVec.ofNat 128 1) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 128 170141183460469231731687303715884105727) := by compute
example : Spec.iadd_sat_ 1 Sx.U (BitVec.ofNat 1 1) (BitVec.ofNat 1 1) = some (BitVec.ofNat 1 1) := by compute
example : Spec.iadd_sat_ 2 Sx.U (BitVec.ofNat 2 0) (BitVec.ofNat 2 0) = some (BitVec.ofNat 2 0) := by compute
example : Spec.iadd_sat_ 16 Sx.U (BitVec.ofNat 16 65535) (BitVec.ofNat 16 32768) = some (BitVec.ofNat 16 65535) := by compute
example : Spec.iadd_sat_ 2 Sx.S (BitVec.ofNat 2 3) (BitVec.ofNat 2 3) = some (BitVec.ofNat 2 2) := by compute
example : Spec.iadd_sat_ 16 Sx.U (BitVec.ofNat 16 37531) (BitVec.ofNat 16 41664) = some (BitVec.ofNat 16 65535) := by compute
example : Spec.iadd_sat_ 8 Sx.U (BitVec.ofNat 8 255) (BitVec.ofNat 8 137) = some (BitVec.ofNat 8 255) := by compute
example : Spec.iadd_sat_ 32 Sx.S (BitVec.ofNat 32 2969414270) (BitVec.ofNat 32 2655904895) = some (BitVec.ofNat 32 2147483648) := by compute
example : Spec.iadd_sat_ 128 Sx.U (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 1) = some (BitVec.ofNat 128 340282366920938463463374607431768211455) := by compute
example : Spec.iadd_sat_ 64 Sx.S (BitVec.ofNat 64 1) (BitVec.ofNat 64 0) = some (BitVec.ofNat 64 1) := by compute
example : Spec.iadd_sat_ 7 Sx.S (BitVec.ofNat 7 127) (BitVec.ofNat 7 1) = some (BitVec.ofNat 7 0) := by compute
example : Spec.iadd_sat_ 8 Sx.S (BitVec.ofNat 8 0) (BitVec.ofNat 8 103) = some (BitVec.ofNat 8 103) := by compute
example : Spec.iadd_sat_ 128 Sx.U (BitVec.ofNat 128 0) (BitVec.ofNat 128 340282366920938463463374607431768211455) = some (BitVec.ofNat 128 340282366920938463463374607431768211455) := by compute
example : Spec.iadd_sat_ 33 Sx.S (BitVec.ofNat 33 7170346398) (BitVec.ofNat 33 0) = some (BitVec.ofNat 33 7170346398) := by compute
example : Spec.iadd_sat_ 64 Sx.S (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 1) = some (BitVec.ofNat 64 0) := by compute
example : Spec.iadd_sat_ 32 Sx.U (BitVec.ofNat 32 2147483648) (BitVec.ofNat 32 2147483647) = some (BitVec.ofNat 32 4294967295) := by compute
example : Spec.iadd_sat_ 32 Sx.U (BitVec.ofNat 32 1) (BitVec.ofNat 32 1) = some (BitVec.ofNat 32 2) := by compute
example : Spec.iadd_sat_ 32 Sx.U (BitVec.ofNat 32 2147483647) (BitVec.ofNat 32 2147483648) = some (BitVec.ofNat 32 4294967295) := by compute
example : Spec.iadd_sat_ 32 Sx.U (BitVec.ofNat 32 0) (BitVec.ofNat 32 4294967295) = some (BitVec.ofNat 32 4294967295) := by compute
example : Spec.iadd_sat_ 7 Sx.U (BitVec.ofNat 7 63) (BitVec.ofNat 7 114) = some (BitVec.ofNat 7 127) := by compute
example : Spec.iadd_sat_ 32 Sx.U (BitVec.ofNat 32 0) (BitVec.ofNat 32 0) = some (BitVec.ofNat 32 0) := by compute
example : Spec.iadd_sat_ 8 Sx.U (BitVec.ofNat 8 1) (BitVec.ofNat 8 255) = some (BitVec.ofNat 8 255) := by compute
example : Spec.iadd_sat_ 128 Sx.U (BitVec.ofNat 128 0) (BitVec.ofNat 128 185324627548274129415671020506209771182) = some (BitVec.ofNat 128 185324627548274129415671020506209771182) := by compute
example : Spec.iadd_sat_ 128 Sx.U (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 0) = some (BitVec.ofNat 128 170141183460469231731687303715884105727) := by compute
example : Spec.iadd_sat_ 8 Sx.S (BitVec.ofNat 8 227) (BitVec.ofNat 8 0) = some (BitVec.ofNat 8 227) := by compute
example : Spec.iadd_sat_ 8 Sx.U (BitVec.ofNat 8 127) (BitVec.ofNat 8 1) = some (BitVec.ofNat 8 128) := by compute
example : Spec.iadd_sat_ 64 Sx.U (BitVec.ofNat 64 7873935907038832905) (BitVec.ofNat 64 18446744073709551615) = some (BitVec.ofNat 64 18446744073709551615) := by compute
example : Spec.iadd_sat_ 8 Sx.S (BitVec.ofNat 8 1) (BitVec.ofNat 8 128) = some (BitVec.ofNat 8 129) := by compute
example : Spec.iadd_sat_ 32 Sx.U (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 0) = some (BitVec.ofNat 32 4294967295) := by compute
example : Spec.iadd_sat_ 33 Sx.U (BitVec.ofNat 33 1) (BitVec.ofNat 33 4294967295) = some (BitVec.ofNat 33 4294967296) := by compute
example : Spec.iadd_sat_ 7 Sx.U (BitVec.ofNat 7 42) (BitVec.ofNat 7 64) = some (BitVec.ofNat 7 106) := by compute
example : Spec.iadd_sat_ 128 Sx.U (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 340282366920938463463374607431768211455) = some (BitVec.ofNat 128 340282366920938463463374607431768211455) := by compute
example : Spec.iadd_sat_ 33 Sx.U (BitVec.ofNat 33 4294967295) (BitVec.ofNat 33 2907672418) = some (BitVec.ofNat 33 7202639713) := by compute
example : Spec.iadd_sat_ 64 Sx.S (BitVec.ofNat 64 9223372036854775807) (BitVec.ofNat 64 18446744073709551615) = some (BitVec.ofNat 64 9223372036854775806) := by compute
example : Spec.iadd_sat_ 64 Sx.S (BitVec.ofNat 64 0) (BitVec.ofNat 64 13092158482636854022) = some (BitVec.ofNat 64 13092158482636854022) := by compute
example : Spec.iadd_sat_ 8 Sx.U (BitVec.ofNat 8 1) (BitVec.ofNat 8 127) = some (BitVec.ofNat 8 128) := by compute
example : Spec.iadd_sat_ 2 Sx.U (BitVec.ofNat 2 1) (BitVec.ofNat 2 2) = some (BitVec.ofNat 2 3) := by compute
example : Spec.iadd_sat_ 7 Sx.U (BitVec.ofNat 7 64) (BitVec.ofNat 7 64) = some (BitVec.ofNat 7 127) := by compute
example : Spec.iadd_sat_ 128 Sx.U (BitVec.ofNat 128 246212529537228695958020411577659904840) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 128 340282366920938463463374607431768211455) := by compute
example : Spec.iadd_sat_ 7 Sx.S (BitVec.ofNat 7 1) (BitVec.ofNat 7 64) = some (BitVec.ofNat 7 65) := by compute
example : Spec.iadd_sat_ 7 Sx.U (BitVec.ofNat 7 0) (BitVec.ofNat 7 0) = some (BitVec.ofNat 7 0) := by compute
example : Spec.iadd_sat_ 33 Sx.S (BitVec.ofNat 33 4294967295) (BitVec.ofNat 33 4294967296) = some (BitVec.ofNat 33 8589934591) := by compute
example : Spec.iadd_sat_ 7 Sx.S (BitVec.ofNat 7 127) (BitVec.ofNat 7 63) = some (BitVec.ofNat 7 62) := by compute
example : Spec.iadd_sat_ 2 Sx.S (BitVec.ofNat 2 2) (BitVec.ofNat 2 1) = some (BitVec.ofNat 2 3) := by compute
example : Spec.iadd_sat_ 7 Sx.U (BitVec.ofNat 7 64) (BitVec.ofNat 7 127) = some (BitVec.ofNat 7 127) := by compute
example : Spec.iadd_sat_ 33 Sx.U (BitVec.ofNat 33 8589934591) (BitVec.ofNat 33 1) = some (BitVec.ofNat 33 8589934591) := by compute
example : Spec.iadd_sat_ 33 Sx.S (BitVec.ofNat 33 0) (BitVec.ofNat 33 8589934591) = some (BitVec.ofNat 33 8589934591) := by compute
example : Spec.iadd_sat_ 64 Sx.U (BitVec.ofNat 64 488464180151373818) (BitVec.ofNat 64 9223372036854775807) = some (BitVec.ofNat 64 9711836217006149625) := by compute
example : Spec.iadd_sat_ 64 Sx.U (BitVec.ofNat 64 0) (BitVec.ofNat 64 9223372036854775808) = some (BitVec.ofNat 64 9223372036854775808) := by compute
example : Spec.iadd_sat_ 33 Sx.U (BitVec.ofNat 33 4294967296) (BitVec.ofNat 33 0) = some (BitVec.ofNat 33 4294967296) := by compute
example : Spec.iand_ 32 (BitVec.ofNat 32 2147483647) (BitVec.ofNat 32 2147483648) = some (BitVec.ofNat 32 0) := by compute
example : Spec.iand_ 128 (BitVec.ofNat 128 0) (BitVec.ofNat 128 231363204343482621602883481703666664126) = some (BitVec.ofNat 128 0) := by compute
example : Spec.iand_ 8 (BitVec.ofNat 8 138) (BitVec.ofNat 8 31) = some (BitVec.ofNat 8 10) := by compute
example : Spec.iand_ 64 (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 9055025948140852826) = some (BitVec.ofNat 64 9055025948140852826) := by compute
example : Spec.iand_ 16 (BitVec.ofNat 16 32768) (BitVec.ofNat 16 32768) = some (BitVec.ofNat 16 32768) := by compute
example : Spec.iand_ 64 (BitVec.ofNat 64 11110676491553499012) (BitVec.ofNat 64 9223372036854775808) = some (BitVec.ofNat 64 9223372036854775808) := by compute
example : Spec.iand_ 0 (BitVec.ofNat 0 0) (BitVec.ofNat 0 0) = some (BitVec.ofNat 0 0) := by compute
example : Spec.iand_ 2 (BitVec.ofNat 2 2) (BitVec.ofNat 2 0) = some (BitVec.ofNat 2 0) := by compute
example : Spec.iand_ 16 (BitVec.ofNat 16 32768) (BitVec.ofNat 16 32767) = some (BitVec.ofNat 16 0) := by compute
example : Spec.iand_ 1 (BitVec.ofNat 1 0) (BitVec.ofNat 1 1) = some (BitVec.ofNat 1 0) := by compute
example : Spec.iand_ 1 (BitVec.ofNat 1 1) (BitVec.ofNat 1 0) = some (BitVec.ofNat 1 0) := by compute
example : Spec.iand_ 16 (BitVec.ofNat 16 0) (BitVec.ofNat 16 13535) = some (BitVec.ofNat 16 0) := by compute
example : Spec.iand_ 64 (BitVec.ofNat 64 9223372036854775808) (BitVec.ofNat 64 1) = some (BitVec.ofNat 64 0) := by compute
example : Spec.iand_ 8 (BitVec.ofNat 8 0) (BitVec.ofNat 8 1) = some (BitVec.ofNat 8 0) := by compute
example : Spec.iand_ 128 (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 128 170141183460469231731687303715884105727) := by compute
example : Spec.iand_ 128 (BitVec.ofNat 128 50519396270326666087298096003410199004) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 128 0) := by compute
example : Spec.iand_ 128 (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 213942739284000769269018744678049436011) = some (BitVec.ofNat 128 170141183460469231731687303715884105728) := by compute
example : Spec.iand_ 32 (BitVec.ofNat 32 2147483647) (BitVec.ofNat 32 4294967295) = some (BitVec.ofNat 32 2147483647) := by compute
example : Spec.iand_ 64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 9223372036854775807) = some (BitVec.ofNat 64 0) := by compute
example : Spec.iand_ 16 (BitVec.ofNat 16 1) (BitVec.ofNat 16 65535) = some (BitVec.ofNat 16 1) := by compute
example : Spec.iand_ 16 (BitVec.ofNat 16 32767) (BitVec.ofNat 16 0) = some (BitVec.ofNat 16 0) := by compute
example : Spec.iand_ 64 (BitVec.ofNat 64 1454774638206640073) (BitVec.ofNat 64 0) = some (BitVec.ofNat 64 0) := by compute
example : Spec.iand_ 128 (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 340282366920938463463374607431768211455) = some (BitVec.ofNat 128 340282366920938463463374607431768211455) := by compute

end Wasm
