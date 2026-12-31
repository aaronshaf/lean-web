import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vvternop_ VecType.V128 VVTernOp.BITSELECT (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 1) (BitVec.ofNat 128 0) = some [BitVec.ofNat 128 1] := by compute
example : Spec.vvunop_ VecType.V128 VVUnOp.NOT (BitVec.ofNat 128 170141183460469231731687303715884105727) = some [BitVec.ofNat 128 170141183460469231731687303715884105728] := by compute
example : Spec.vvunop_ VecType.V128 VVUnOp.NOT (BitVec.ofNat 128 6847472678366862014400902273972861932) = some [BitVec.ofNat 128 333434894242571601448973705157795349523] := by compute
example : Spec.vvunop_ VecType.V128 VVUnOp.NOT (BitVec.ofNat 128 0) = some [BitVec.ofNat 128 340282366920938463463374607431768211455] := by compute
example : Spec.vvunop_ VecType.V128 VVUnOp.NOT (BitVec.ofNat 128 340282366920938463463374607431768211455) = some [BitVec.ofNat 128 0] := by compute
example : Spec.vvunop_ VecType.V128 VVUnOp.NOT (BitVec.ofNat 128 170141183460469231731687303715884105728) = some [BitVec.ofNat 128 170141183460469231731687303715884105727] := by compute
example : Spec.vvunop_ VecType.V128 VVUnOp.NOT (BitVec.ofNat 128 1) = some [BitVec.ofNat 128 340282366920938463463374607431768211454] := by compute
example : Spec.wideop_ NumType.I64 8 (Wideop_.Inn.ADD128 (by decide +kernel)) (BitVec.ofNat 8 127) (BitVec.ofNat 8 72) = some (BitVec.ofNat 8 199) := by compute
example : Spec.wideop_ NumType.I64 1 (Wideop_.Inn.SUB128 (by decide +kernel)) (BitVec.ofNat 1 0) (BitVec.ofNat 1 1) = some (BitVec.ofNat 1 1) := by compute
example : Spec.wideop_ NumType.I64 8 (Wideop_.Inn.SUB128 (by decide +kernel)) (BitVec.ofNat 8 0) (BitVec.ofNat 8 1) = some (BitVec.ofNat 8 255) := by compute
example : Spec.wideop_ NumType.I64 2 (Wideop_.Inn.SUB128 (by decide +kernel)) (BitVec.ofNat 2 1) (BitVec.ofNat 2 2) = some (BitVec.ofNat 2 3) := by compute
example : Spec.wideop_ NumType.I64 128 (Wideop_.Inn.SUB128 (by decide +kernel)) (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 0) = some (BitVec.ofNat 128 170141183460469231731687303715884105728) := by compute
example : Spec.wideop_ NumType.I64 64 (Wideop_.Inn.ADD128 (by decide +kernel)) (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 1703150171882973155) = some (BitVec.ofNat 64 1703150171882973154) := by compute
example : Spec.wideop_ NumType.I64 16 (Wideop_.Inn.ADD128 (by decide +kernel)) (BitVec.ofNat 16 32768) (BitVec.ofNat 16 65535) = some (BitVec.ofNat 16 32767) := by compute
example : Spec.wideop_ NumType.I64 1 (Wideop_.Inn.ADD128 (by decide +kernel)) (BitVec.ofNat 1 0) (BitVec.ofNat 1 0) = some (BitVec.ofNat 1 0) := by compute
example : Spec.wideop_ NumType.I64 128 (Wideop_.Inn.ADD128 (by decide +kernel)) (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 44041221123096063187867474929961814385) = some (BitVec.ofNat 128 214182404583565294919554778645845920113) := by compute
example : Spec.wideop_ NumType.I64 1 (Wideop_.Inn.ADD128 (by decide +kernel)) (BitVec.ofNat 1 1) (BitVec.ofNat 1 0) = some (BitVec.ofNat 1 1) := by compute
example : Spec.wideop_ NumType.I64 32 (Wideop_.Inn.SUB128 (by decide +kernel)) (BitVec.ofNat 32 2147483647) (BitVec.ofNat 32 404989634) = some (BitVec.ofNat 32 1742494013) := by compute
example : Spec.wideop_ NumType.I64 33 (Wideop_.Inn.ADD128 (by decide +kernel)) (BitVec.ofNat 33 8589934591) (BitVec.ofNat 33 2294086864) = some (BitVec.ofNat 33 2294086863) := by compute
example : Spec.wideop_ NumType.I64 0 (Wideop_.Inn.SUB128 (by decide +kernel)) (BitVec.ofNat 0 0) (BitVec.ofNat 0 0) = some (BitVec.ofNat 0 0) := by compute
example : Spec.wideop_ NumType.I64 16 (Wideop_.Inn.SUB128 (by decide +kernel)) (BitVec.ofNat 16 0) (BitVec.ofNat 16 32768) = some (BitVec.ofNat 16 32768) := by compute
example : Spec.wideop_ NumType.I64 16 (Wideop_.Inn.SUB128 (by decide +kernel)) (BitVec.ofNat 16 32768) (BitVec.ofNat 16 32767) = some (BitVec.ofNat 16 1) := by compute
example : Spec.wideop_ NumType.I64 32 (Wideop_.Inn.ADD128 (by decide +kernel)) (BitVec.ofNat 32 1) (BitVec.ofNat 32 0) = some (BitVec.ofNat 32 1) := by compute
example : Spec.wideop_ NumType.I64 33 (Wideop_.Inn.SUB128 (by decide +kernel)) (BitVec.ofNat 33 7606101734) (BitVec.ofNat 33 8589934591) = some (BitVec.ofNat 33 7606101735) := by compute
example : Spec.wideop_ NumType.I64 64 (Wideop_.Inn.ADD128 (by decide +kernel)) (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 9223372036854775807) = some (BitVec.ofNat 64 9223372036854775806) := by compute
example : Spec.wideop_ NumType.I64 64 (Wideop_.Inn.ADD128 (by decide +kernel)) (BitVec.ofNat 64 0) (BitVec.ofNat 64 1) = some (BitVec.ofNat 64 1) := by compute
example : Spec.wideop_ NumType.I64 128 (Wideop_.Inn.ADD128 (by decide +kernel)) (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 1) = some (BitVec.ofNat 128 170141183460469231731687303715884105728) := by compute
example : Spec.wideop_ NumType.I64 16 (Wideop_.Inn.ADD128 (by decide +kernel)) (BitVec.ofNat 16 32767) (BitVec.ofNat 16 0) = some (BitVec.ofNat 16 32767) := by compute
example : Spec.wideop_ NumType.I64 64 (Wideop_.Inn.ADD128 (by decide +kernel)) (BitVec.ofNat 64 9223372036854775807) (BitVec.ofNat 64 18446744073709551615) = some (BitVec.ofNat 64 9223372036854775806) := by compute
example : Spec.wideop_ NumType.I64 7 (Wideop_.Inn.SUB128 (by decide +kernel)) (BitVec.ofNat 7 127) (BitVec.ofNat 7 127) = some (BitVec.ofNat 7 0) := by compute
example : Spec.wideop_ NumType.I64 128 (Wideop_.Inn.SUB128 (by decide +kernel)) (BitVec.ofNat 128 1) (BitVec.ofNat 128 340282366920938463463374607431768211455) = some (BitVec.ofNat 128 2) := by compute
example : Spec.wideop_ NumType.I64 64 (Wideop_.Inn.ADD128 (by decide +kernel)) (BitVec.ofNat 64 0) (BitVec.ofNat 64 9223372036854775808) = some (BitVec.ofNat 64 9223372036854775808) := by compute
example : Spec.wideop_ NumType.I64 16 (Wideop_.Inn.ADD128 (by decide +kernel)) (BitVec.ofNat 16 0) (BitVec.ofNat 16 1) = some (BitVec.ofNat 16 1) := by compute
example : Spec.wideop_ NumType.I64 128 (Wideop_.Inn.SUB128 (by decide +kernel)) (BitVec.ofNat 128 297805970375955905864894543579724346315) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 128 127664786915486674133207239863840240587) := by compute
example : Spec.wideop_ NumType.I64 16 (Wideop_.Inn.SUB128 (by decide +kernel)) (BitVec.ofNat 16 65535) (BitVec.ofNat 16 4912) = some (BitVec.ofNat 16 60623) := by compute
example : Spec.wideop_ NumType.I64 8 (Wideop_.Inn.SUB128 (by decide +kernel)) (BitVec.ofNat 8 244) (BitVec.ofNat 8 128) = some (BitVec.ofNat 8 116) := by compute
example : Spec.wideop_ NumType.I64 128 (Wideop_.Inn.SUB128 (by decide +kernel)) (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 128 1) := by compute
example : Spec.wideop_ NumType.I64 128 (Wideop_.Inn.ADD128 (by decide +kernel)) (BitVec.ofNat 128 0) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 128 170141183460469231731687303715884105727) := by compute
example : Spec.wideop_ NumType.I64 33 (Wideop_.Inn.ADD128 (by decide +kernel)) (BitVec.ofNat 33 1) (BitVec.ofNat 33 4294967295) = some (BitVec.ofNat 33 4294967296) := by compute
example : Spec.wideop_ NumType.I64 32 (Wideop_.Inn.SUB128 (by decide +kernel)) (BitVec.ofNat 32 0) (BitVec.ofNat 32 2147483648) = some (BitVec.ofNat 32 2147483648) := by compute
example : Spec.wideop_ NumType.I64 64 (Wideop_.Inn.SUB128 (by decide +kernel)) (BitVec.ofNat 64 1) (BitVec.ofNat 64 18446744073709551615) = some (BitVec.ofNat 64 2) := by compute
example : Spec.wideop_ NumType.I64 128 (Wideop_.Inn.ADD128 (by decide +kernel)) (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 1) = some (BitVec.ofNat 128 0) := by compute
example : Spec.wideop_ NumType.I64 64 (Wideop_.Inn.ADD128 (by decide +kernel)) (BitVec.ofNat 64 9513737203191764375) (BitVec.ofNat 64 0) = some (BitVec.ofNat 64 9513737203191764375) := by compute
example : Spec.wideop_ NumType.I64 32 (Wideop_.Inn.SUB128 (by decide +kernel)) (BitVec.ofNat 32 2147483648) (BitVec.ofNat 32 1) = some (BitVec.ofNat 32 2147483647) := by compute
example : Spec.wideop_ NumType.I64 32 (Wideop_.Inn.ADD128 (by decide +kernel)) (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 883622774) = some (BitVec.ofNat 32 883622773) := by compute
example : Spec.wideop_ NumType.I64 64 (Wideop_.Inn.SUB128 (by decide +kernel)) (BitVec.ofNat 64 9223372036854775808) (BitVec.ofNat 64 4821009721979070746) = some (BitVec.ofNat 64 4402362314875705062) := by compute
example : Spec.wideop_ NumType.I64 32 (Wideop_.Inn.SUB128 (by decide +kernel)) (BitVec.ofNat 32 3017203041) (BitVec.ofNat 32 2147483647) = some (BitVec.ofNat 32 869719394) := by compute
example : Spec.wideop_ NumType.I64 8 (Wideop_.Inn.ADD128 (by decide +kernel)) (BitVec.ofNat 8 128) (BitVec.ofNat 8 0) = some (BitVec.ofNat 8 128) := by compute
example : Spec.wideop_ NumType.I64 7 (Wideop_.Inn.ADD128 (by decide +kernel)) (BitVec.ofNat 7 1) (BitVec.ofNat 7 1) = some (BitVec.ofNat 7 2) := by compute
example : Spec.wideop_ NumType.I64 16 (Wideop_.Inn.SUB128 (by decide +kernel)) (BitVec.ofNat 16 1) (BitVec.ofNat 16 63519) = some (BitVec.ofNat 16 2018) := by compute
example : Spec.wideop_ NumType.I64 2 (Wideop_.Inn.SUB128 (by decide +kernel)) (BitVec.ofNat 2 2) (BitVec.ofNat 2 1) = some (BitVec.ofNat 2 1) := by compute
example : Spec.wideop_ NumType.I64 16 (Wideop_.Inn.SUB128 (by decide +kernel)) (BitVec.ofNat 16 64256) (BitVec.ofNat 16 1) = some (BitVec.ofNat 16 64255) := by compute
example : Spec.wideop_ NumType.I64 8 (Wideop_.Inn.ADD128 (by decide +kernel)) (BitVec.ofNat 8 255) (BitVec.ofNat 8 255) = some (BitVec.ofNat 8 254) := by compute
example : Spec.wideop_ NumType.I64 2 (Wideop_.Inn.SUB128 (by decide +kernel)) (BitVec.ofNat 2 3) (BitVec.ofNat 2 0) = some (BitVec.ofNat 2 3) := by compute
example : Spec.wideop_ NumType.I64 8 (Wideop_.Inn.SUB128 (by decide +kernel)) (BitVec.ofNat 8 127) (BitVec.ofNat 8 127) = some (BitVec.ofNat 8 0) := by compute
example : Spec.wideop_ NumType.I64 8 (Wideop_.Inn.ADD128 (by decide +kernel)) (BitVec.ofNat 8 1) (BitVec.ofNat 8 1) = some (BitVec.ofNat 8 2) := by compute
example : Spec.wideop_ NumType.I64 33 (Wideop_.Inn.SUB128 (by decide +kernel)) (BitVec.ofNat 33 0) (BitVec.ofNat 33 4294967295) = some (BitVec.ofNat 33 4294967297) := by compute
example : Spec.wideop_ NumType.I64 33 (Wideop_.Inn.SUB128 (by decide +kernel)) (BitVec.ofNat 33 4294967295) (BitVec.ofNat 33 1) = some (BitVec.ofNat 33 4294967294) := by compute
example : Spec.wideop_ NumType.I64 7 (Wideop_.Inn.ADD128 (by decide +kernel)) (BitVec.ofNat 7 0) (BitVec.ofNat 7 64) = some (BitVec.ofNat 7 64) := by compute
example : Spec.wideop_ NumType.I64 33 (Wideop_.Inn.ADD128 (by decide +kernel)) (BitVec.ofNat 33 3901118833) (BitVec.ofNat 33 0) = some (BitVec.ofNat 33 3901118833) := by compute
example : Spec.wideop_ NumType.I64 7 (Wideop_.Inn.SUB128 (by decide +kernel)) (BitVec.ofNat 7 63) (BitVec.ofNat 7 63) = some (BitVec.ofNat 7 0) := by compute
example : Spec.wideop_ NumType.I64 32 (Wideop_.Inn.SUB128 (by decide +kernel)) (BitVec.ofNat 32 1) (BitVec.ofNat 32 4294967295) = some (BitVec.ofNat 32 2) := by compute
example : Spec.wideop_ NumType.I64 7 (Wideop_.Inn.SUB128 (by decide +kernel)) (BitVec.ofNat 7 123) (BitVec.ofNat 7 127) = some (BitVec.ofNat 7 124) := by compute
example : Spec.wideop_ NumType.I64 33 (Wideop_.Inn.ADD128 (by decide +kernel)) (BitVec.ofNat 33 4294967296) (BitVec.ofNat 33 4294967296) = some (BitVec.ofNat 33 0) := by compute
example : Spec.wideop_ NumType.I64 2 (Wideop_.Inn.ADD128 (by decide +kernel)) (BitVec.ofNat 2 0) (BitVec.ofNat 2 1) = some (BitVec.ofNat 2 1) := by compute
example : Spec.wideop_ NumType.I64 2 (Wideop_.Inn.ADD128 (by decide +kernel)) (BitVec.ofNat 2 2) (BitVec.ofNat 2 3) = some (BitVec.ofNat 2 1) := by compute
example : Spec.wideop_ NumType.I64 7 (Wideop_.Inn.ADD128 (by decide +kernel)) (BitVec.ofNat 7 64) (BitVec.ofNat 7 64) = some (BitVec.ofNat 7 0) := by compute
example : Spec.wideop_ NumType.I64 7 (Wideop_.Inn.SUB128 (by decide +kernel)) (BitVec.ofNat 7 12) (BitVec.ofNat 7 0) = some (BitVec.ofNat 7 12) := by compute

end Wasm
