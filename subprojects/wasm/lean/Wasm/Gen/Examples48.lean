import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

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
example : Spec.ilt_ 32 Sx.S (BitVec.ofNat 32 2147483647) (BitVec.ofNat 32 2147483647) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ilt_ 33 Sx.S (BitVec.ofNat 33 8589934591) (BitVec.ofNat 33 3283946373) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ilt_ 7 Sx.S (BitVec.ofNat 7 127) (BitVec.ofNat 7 0) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ilt_ 2 Sx.S (BitVec.ofNat 2 3) (BitVec.ofNat 2 3) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ilt_ 33 Sx.S (BitVec.ofNat 33 4294967295) (BitVec.ofNat 33 0) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ilt_ 128 Sx.S (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ilt_ 7 Sx.S (BitVec.ofNat 7 16) (BitVec.ofNat 7 0) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ilt_ 2 Sx.S (BitVec.ofNat 2 1) (BitVec.ofNat 2 2) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ilt_ 33 Sx.U (BitVec.ofNat 33 0) (BitVec.ofNat 33 1) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ilt_ 33 Sx.U (BitVec.ofNat 33 8423834561) (BitVec.ofNat 33 4294967295) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ilt_ 7 Sx.U (BitVec.ofNat 7 1) (BitVec.ofNat 7 127) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ilt_ 7 Sx.U (BitVec.ofNat 7 63) (BitVec.ofNat 7 1) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ilt_ 7 Sx.U (BitVec.ofNat 7 0) (BitVec.ofNat 7 63) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ilt_ 7 Sx.U (BitVec.ofNat 7 64) (BitVec.ofNat 7 83) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ilt_ 33 Sx.S (BitVec.ofNat 33 4294967296) (BitVec.ofNat 33 4294967295) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ilt_ 7 Sx.U (BitVec.ofNat 7 127) (BitVec.ofNat 7 64) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ilt_ 33 Sx.S (BitVec.ofNat 33 0) (BitVec.ofNat 33 8589934591) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ilt_ 33 Sx.S (BitVec.ofNat 33 1) (BitVec.ofNat 33 4294967296) = some (BitVec.ofNat 32 0) := by compute
example : Spec.imax_ 128 Sx.S (BitVec.ofNat 128 0) (BitVec.ofNat 128 340282366920938463463374607431768211455) = some (BitVec.ofNat 128 0) := by compute
example : Spec.imax_ 1 Sx.U (BitVec.ofNat 1 0) (BitVec.ofNat 1 0) = some (BitVec.ofNat 1 0) := by compute
example : Spec.imax_ 32 Sx.U (BitVec.ofNat 32 2147483647) (BitVec.ofNat 32 1) = some (BitVec.ofNat 32 2147483647) := by compute
example : Spec.imax_ 16 Sx.U (BitVec.ofNat 16 32768) (BitVec.ofNat 16 32767) = some (BitVec.ofNat 16 32768) := by compute
example : Spec.imax_ 0 Sx.S (BitVec.ofNat 0 0) (BitVec.ofNat 0 0) = some (BitVec.ofNat 0 0) := by compute
example : Spec.imax_ 64 Sx.S (BitVec.ofNat 64 9223372036854775808) (BitVec.ofNat 64 9223372036854775807) = some (BitVec.ofNat 64 9223372036854775807) := by compute
example : Spec.imax_ 128 Sx.U (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 128 340282366920938463463374607431768211455) := by compute
example : Spec.imax_ 8 Sx.U (BitVec.ofNat 8 53) (BitVec.ofNat 8 128) = some (BitVec.ofNat 8 128) := by compute
example : Spec.imax_ 2 Sx.U (BitVec.ofNat 2 1) (BitVec.ofNat 2 1) = some (BitVec.ofNat 2 1) := by compute
example : Spec.imax_ 7 Sx.S (BitVec.ofNat 7 1) (BitVec.ofNat 7 127) = some (BitVec.ofNat 7 1) := by compute
example : Spec.imax_ 2 Sx.S (BitVec.ofNat 2 2) (BitVec.ofNat 2 2) = some (BitVec.ofNat 2 2) := by compute
example : Spec.imax_ 128 Sx.U (BitVec.ofNat 128 168116168787880676688448865123962094669) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 128 170141183460469231731687303715884105727) := by compute
example : Spec.imax_ 128 Sx.U (BitVec.ofNat 128 0) (BitVec.ofNat 128 1) = some (BitVec.ofNat 128 1) := by compute
example : Spec.imax_ 64 Sx.S (BitVec.ofNat 64 9223372036854775807) (BitVec.ofNat 64 9223372036854775808) = some (BitVec.ofNat 64 9223372036854775807) := by compute
example : Spec.imax_ 8 Sx.S (BitVec.ofNat 8 1) (BitVec.ofNat 8 128) = some (BitVec.ofNat 8 1) := by compute
example : Spec.imax_ 16 Sx.S (BitVec.ofNat 16 32767) (BitVec.ofNat 16 32768) = some (BitVec.ofNat 16 32767) := by compute
example : Spec.imax_ 32 Sx.U (BitVec.ofNat 32 2147483648) (BitVec.ofNat 32 2147483647) = some (BitVec.ofNat 32 2147483648) := by compute
example : Spec.imax_ 64 Sx.U (BitVec.ofNat 64 1) (BitVec.ofNat 64 3511979782766243265) = some (BitVec.ofNat 64 3511979782766243265) := by compute
example : Spec.imax_ 64 Sx.S (BitVec.ofNat 64 0) (BitVec.ofNat 64 1) = some (BitVec.ofNat 64 1) := by compute
example : Spec.imax_ 128 Sx.U (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 307592022777935876528070341036659687214) = some (BitVec.ofNat 128 307592022777935876528070341036659687214) := by compute
example : Spec.imax_ 16 Sx.U (BitVec.ofNat 16 0) (BitVec.ofNat 16 32767) = some (BitVec.ofNat 16 32767) := by compute
example : Spec.imax_ 7 Sx.U (BitVec.ofNat 7 64) (BitVec.ofNat 7 63) = some (BitVec.ofNat 7 64) := by compute
example : Spec.imax_ 1 Sx.S (BitVec.ofNat 1 0) (BitVec.ofNat 1 1) = some (BitVec.ofNat 1 0) := by compute
example : Spec.imax_ 32 Sx.S (BitVec.ofNat 32 0) (BitVec.ofNat 32 0) = some (BitVec.ofNat 32 0) := by compute
example : Spec.imax_ 32 Sx.U (BitVec.ofNat 32 1) (BitVec.ofNat 32 2) = some (BitVec.ofNat 32 2) := by compute
example : Spec.imax_ 2 Sx.U (BitVec.ofNat 2 1) (BitVec.ofNat 2 0) = some (BitVec.ofNat 2 1) := by compute
example : Spec.imax_ 32 Sx.S (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 4294967295) = some (BitVec.ofNat 32 4294967295) := by compute
example : Spec.imax_ 32 Sx.U (BitVec.ofNat 32 3441704) (BitVec.ofNat 32 1336727352) = some (BitVec.ofNat 32 1336727352) := by compute
example : Spec.imax_ 1 Sx.U (BitVec.ofNat 1 1) (BitVec.ofNat 1 1) = some (BitVec.ofNat 1 1) := by compute
example : Spec.imax_ 16 Sx.S (BitVec.ofNat 16 65535) (BitVec.ofNat 16 0) = some (BitVec.ofNat 16 0) := by compute
example : Spec.imax_ 128 Sx.U (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 1) = some (BitVec.ofNat 128 170141183460469231731687303715884105728) := by compute
example : Spec.imax_ 16 Sx.S (BitVec.ofNat 16 5429) (BitVec.ofNat 16 65535) = some (BitVec.ofNat 16 5429) := by compute
example : Spec.imax_ 128 Sx.U (BitVec.ofNat 128 1) (BitVec.ofNat 128 0) = some (BitVec.ofNat 128 1) := by compute
example : Spec.imax_ 64 Sx.S (BitVec.ofNat 64 11075009724496423240) (BitVec.ofNat 64 18446744073709551615) = some (BitVec.ofNat 64 18446744073709551615) := by compute
example : Spec.imax_ 33 Sx.S (BitVec.ofNat 33 4294967296) (BitVec.ofNat 33 1) = some (BitVec.ofNat 33 1) := by compute
example : Spec.imax_ 2 Sx.U (BitVec.ofNat 2 1) (BitVec.ofNat 2 3) = some (BitVec.ofNat 2 3) := by compute
example : Spec.imax_ 64 Sx.S (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 0) = some (BitVec.ofNat 64 0) := by compute
example : Spec.imax_ 8 Sx.S (BitVec.ofNat 8 255) (BitVec.ofNat 8 167) = some (BitVec.ofNat 8 255) := by compute
example : Spec.imax_ 33 Sx.S (BitVec.ofNat 33 4294967295) (BitVec.ofNat 33 8217012366) = some (BitVec.ofNat 33 4294967295) := by compute
example : Spec.imax_ 8 Sx.S (BitVec.ofNat 8 127) (BitVec.ofNat 8 255) = some (BitVec.ofNat 8 127) := by compute
example : Spec.imax_ 16 Sx.S (BitVec.ofNat 16 65535) (BitVec.ofNat 16 39598) = some (BitVec.ofNat 16 65535) := by compute
example : Spec.imax_ 7 Sx.S (BitVec.ofNat 7 63) (BitVec.ofNat 7 92) = some (BitVec.ofNat 7 63) := by compute
example : Spec.imax_ 7 Sx.U (BitVec.ofNat 7 127) (BitVec.ofNat 7 127) = some (BitVec.ofNat 7 127) := by compute
example : Spec.imax_ 8 Sx.S (BitVec.ofNat 8 128) (BitVec.ofNat 8 128) = some (BitVec.ofNat 8 128) := by compute
example : Spec.imax_ 7 Sx.U (BitVec.ofNat 7 1) (BitVec.ofNat 7 1) = some (BitVec.ofNat 7 1) := by compute
example : Spec.imax_ 16 Sx.U (BitVec.ofNat 16 1) (BitVec.ofNat 16 2) = some (BitVec.ofNat 16 2) := by compute
example : Spec.imax_ 2 Sx.S (BitVec.ofNat 2 0) (BitVec.ofNat 2 2) = some (BitVec.ofNat 2 0) := by compute
example : Spec.imax_ 8 Sx.S (BitVec.ofNat 8 0) (BitVec.ofNat 8 127) = some (BitVec.ofNat 8 127) := by compute
example : Spec.imax_ 8 Sx.U (BitVec.ofNat 8 53) (BitVec.ofNat 8 0) = some (BitVec.ofNat 8 53) := by compute
example : Spec.imax_ 8 Sx.U (BitVec.ofNat 8 0) (BitVec.ofNat 8 1) = some (BitVec.ofNat 8 1) := by compute
example : Spec.imax_ 7 Sx.U (BitVec.ofNat 7 127) (BitVec.ofNat 7 0) = some (BitVec.ofNat 7 127) := by compute
example : Spec.imax_ 33 Sx.U (BitVec.ofNat 33 1) (BitVec.ofNat 33 0) = some (BitVec.ofNat 33 1) := by compute
example : Spec.imax_ 7 Sx.U (BitVec.ofNat 7 0) (BitVec.ofNat 7 64) = some (BitVec.ofNat 7 64) := by compute
example : Spec.imax_ 33 Sx.S (BitVec.ofNat 33 4294967296) (BitVec.ofNat 33 4294967295) = some (BitVec.ofNat 33 4294967295) := by compute
example : Spec.imax_ 7 Sx.U (BitVec.ofNat 7 2) (BitVec.ofNat 7 0) = some (BitVec.ofNat 7 2) := by compute
example : Spec.imax_ 33 Sx.S (BitVec.ofNat 33 8589934591) (BitVec.ofNat 33 8589934591) = some (BitVec.ofNat 33 8589934591) := by compute
example : Spec.imax_ 33 Sx.U (BitVec.ofNat 33 225918236) (BitVec.ofNat 33 1) = some (BitVec.ofNat 33 225918236) := by compute
example : Spec.imax_ 33 Sx.S (BitVec.ofNat 33 0) (BitVec.ofNat 33 4294967296) = some (BitVec.ofNat 33 0) := by compute
example : Spec.imin_ 128 Sx.S (BitVec.ofNat 128 1) (BitVec.ofNat 128 340282366920938463463374607431768211455) = some (BitVec.ofNat 128 340282366920938463463374607431768211455) := by compute
example : Spec.imin_ 8 Sx.U (BitVec.ofNat 8 127) (BitVec.ofNat 8 127) = some (BitVec.ofNat 8 127) := by compute
example : Spec.imin_ 8 Sx.U (BitVec.ofNat 8 0) (BitVec.ofNat 8 1) = some (BitVec.ofNat 8 0) := by compute
example : Spec.imin_ 7 Sx.U (BitVec.ofNat 7 1) (BitVec.ofNat 7 1) = some (BitVec.ofNat 7 1) := by compute
example : Spec.imin_ 1 Sx.U (BitVec.ofNat 1 0) (BitVec.ofNat 1 0) = some (BitVec.ofNat 1 0) := by compute
example : Spec.imin_ 8 Sx.S (BitVec.ofNat 8 255) (BitVec.ofNat 8 1) = some (BitVec.ofNat 8 255) := by compute
example : Spec.imin_ 32 Sx.S (BitVec.ofNat 32 2147483647) (BitVec.ofNat 32 1) = some (BitVec.ofNat 32 1) := by compute
example : Spec.imin_ 7 Sx.U (BitVec.ofNat 7 63) (BitVec.ofNat 7 62) = some (BitVec.ofNat 7 62) := by compute
example : Spec.imin_ 64 Sx.S (BitVec.ofNat 64 0) (BitVec.ofNat 64 18446744073709551615) = some (BitVec.ofNat 64 18446744073709551615) := by compute
example : Spec.imin_ 8 Sx.U (BitVec.ofNat 8 1) (BitVec.ofNat 8 189) = some (BitVec.ofNat 8 1) := by compute
example : Spec.imin_ 16 Sx.U (BitVec.ofNat 16 32768) (BitVec.ofNat 16 1) = some (BitVec.ofNat 16 1) := by compute
example : Spec.imin_ 0 Sx.S (BitVec.ofNat 0 0) (BitVec.ofNat 0 0) = some (BitVec.ofNat 0 0) := by compute
example : Spec.imin_ 32 Sx.S (BitVec.ofNat 32 1) (BitVec.ofNat 32 2147483648) = some (BitVec.ofNat 32 2147483648) := by compute
example : Spec.imin_ 1 Sx.S (BitVec.ofNat 1 0) (BitVec.ofNat 1 1) = some (BitVec.ofNat 1 1) := by compute
example : Spec.imin_ 1 Sx.S (BitVec.ofNat 1 1) (BitVec.ofNat 1 1) = some (BitVec.ofNat 1 1) := by compute
example : Spec.imin_ 64 Sx.U (BitVec.ofNat 64 7972001844116542852) (BitVec.ofNat 64 7972001844116542852) = some (BitVec.ofNat 64 7972001844116542852) := by compute
example : Spec.imin_ 64 Sx.U (BitVec.ofNat 64 9223372036854775807) (BitVec.ofNat 64 9223372036854775807) = some (BitVec.ofNat 64 9223372036854775807) := by compute
example : Spec.imin_ 8 Sx.U (BitVec.ofNat 8 128) (BitVec.ofNat 8 255) = some (BitVec.ofNat 8 128) := by compute
example : Spec.imin_ 32 Sx.S (BitVec.ofNat 32 0) (BitVec.ofNat 32 0) = some (BitVec.ofNat 32 0) := by compute
example : Spec.imin_ 64 Sx.S (BitVec.ofNat 64 9223372036854775808) (BitVec.ofNat 64 0) = some (BitVec.ofNat 64 9223372036854775808) := by compute
example : Spec.imin_ 64 Sx.U (BitVec.ofNat 64 3560808678947533248) (BitVec.ofNat 64 1) = some (BitVec.ofNat 64 1) := by compute
example : Spec.imin_ 128 Sx.S (BitVec.ofNat 128 155082123970698844273918495314464923) (BitVec.ofNat 128 1) = some (BitVec.ofNat 128 1) := by compute
example : Spec.imin_ 32 Sx.S (BitVec.ofNat 32 2147483648) (BitVec.ofNat 32 4294967295) = some (BitVec.ofNat 32 2147483648) := by compute
example : Spec.imin_ 16 Sx.U (BitVec.ofNat 16 32767) (BitVec.ofNat 16 32767) = some (BitVec.ofNat 16 32767) := by compute
example : Spec.imin_ 8 Sx.U (BitVec.ofNat 8 160) (BitVec.ofNat 8 128) = some (BitVec.ofNat 8 128) := by compute
example : Spec.imin_ 64 Sx.S (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 9223372036854775808) = some (BitVec.ofNat 64 9223372036854775808) := by compute
example : Spec.imin_ 33 Sx.S (BitVec.ofNat 33 1) (BitVec.ofNat 33 5611089693) = some (BitVec.ofNat 33 5611089693) := by compute
example : Spec.imin_ 33 Sx.U (BitVec.ofNat 33 4294967295) (BitVec.ofNat 33 4294967295) = some (BitVec.ofNat 33 4294967295) := by compute
example : Spec.imin_ 16 Sx.U (BitVec.ofNat 16 65535) (BitVec.ofNat 16 38536) = some (BitVec.ofNat 16 38536) := by compute
example : Spec.imin_ 33 Sx.S (BitVec.ofNat 33 8589934591) (BitVec.ofNat 33 1) = some (BitVec.ofNat 33 8589934591) := by compute
example : Spec.imin_ 2 Sx.U (BitVec.ofNat 2 3) (BitVec.ofNat 2 0) = some (BitVec.ofNat 2 0) := by compute
example : Spec.imin_ 33 Sx.U (BitVec.ofNat 33 1) (BitVec.ofNat 33 4294967296) = some (BitVec.ofNat 33 1) := by compute
example : Spec.imin_ 16 Sx.S (BitVec.ofNat 16 0) (BitVec.ofNat 16 0) = some (BitVec.ofNat 16 0) := by compute
example : Spec.imin_ 128 Sx.U (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 128 170141183460469231731687303715884105728) := by compute
example : Spec.imin_ 8 Sx.S (BitVec.ofNat 8 255) (BitVec.ofNat 8 0) = some (BitVec.ofNat 8 255) := by compute
example : Spec.imin_ 2 Sx.U (BitVec.ofNat 2 1) (BitVec.ofNat 2 2) = some (BitVec.ofNat 2 1) := by compute
example : Spec.imin_ 128 Sx.U (BitVec.ofNat 128 1) (BitVec.ofNat 128 0) = some (BitVec.ofNat 128 0) := by compute
example : Spec.imin_ 33 Sx.S (BitVec.ofNat 33 4294967295) (BitVec.ofNat 33 0) = some (BitVec.ofNat 33 0) := by compute
example : Spec.imin_ 128 Sx.U (BitVec.ofNat 128 0) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 128 0) := by compute
example : Spec.imin_ 32 Sx.U (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 4294967294) = some (BitVec.ofNat 32 4294967294) := by compute
example : Spec.imin_ 7 Sx.U (BitVec.ofNat 7 102) (BitVec.ofNat 7 0) = some (BitVec.ofNat 7 0) := by compute
example : Spec.imin_ 32 Sx.S (BitVec.ofNat 32 2147483648) (BitVec.ofNat 32 2147483647) = some (BitVec.ofNat 32 2147483648) := by compute
example : Spec.imin_ 16 Sx.U (BitVec.ofNat 16 1) (BitVec.ofNat 16 1) = some (BitVec.ofNat 16 1) := by compute
example : Spec.imin_ 16 Sx.S (BitVec.ofNat 16 47574) (BitVec.ofNat 16 32767) = some (BitVec.ofNat 16 47574) := by compute
example : Spec.imin_ 7 Sx.S (BitVec.ofNat 7 0) (BitVec.ofNat 7 64) = some (BitVec.ofNat 7 64) := by compute
example : Spec.imin_ 64 Sx.U (BitVec.ofNat 64 0) (BitVec.ofNat 64 9223372036854775807) = some (BitVec.ofNat 64 0) := by compute
example : Spec.imin_ 33 Sx.U (BitVec.ofNat 33 1) (BitVec.ofNat 33 1) = some (BitVec.ofNat 33 1) := by compute
example : Spec.imin_ 128 Sx.U (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 215012615900693261283901773988185429819) = some (BitVec.ofNat 128 170141183460469231731687303715884105727) := by compute
example : Spec.imin_ 16 Sx.S (BitVec.ofNat 16 1) (BitVec.ofNat 16 32768) = some (BitVec.ofNat 16 32768) := by compute
example : Spec.imin_ 16 Sx.S (BitVec.ofNat 16 1) (BitVec.ofNat 16 65535) = some (BitVec.ofNat 16 65535) := by compute
example : Spec.imin_ 128 Sx.U (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 128 170141183460469231731687303715884105727) := by compute
example : Spec.imin_ 32 Sx.S (BitVec.ofNat 32 3011460397) (BitVec.ofNat 32 1861794165) = some (BitVec.ofNat 32 3011460397) := by compute
example : Spec.imin_ 7 Sx.U (BitVec.ofNat 7 29) (BitVec.ofNat 7 1) = some (BitVec.ofNat 7 1) := by compute
example : Spec.imin_ 33 Sx.U (BitVec.ofNat 33 42232963) (BitVec.ofNat 33 8589934591) = some (BitVec.ofNat 33 42232963) := by compute
example : Spec.imin_ 2 Sx.U (BitVec.ofNat 2 1) (BitVec.ofNat 2 3) = some (BitVec.ofNat 2 1) := by compute
example : Spec.imin_ 7 Sx.S (BitVec.ofNat 7 64) (BitVec.ofNat 7 0) = some (BitVec.ofNat 7 64) := by compute
example : Spec.imin_ 2 Sx.U (BitVec.ofNat 2 2) (BitVec.ofNat 2 1) = some (BitVec.ofNat 2 1) := by compute
example : Spec.imin_ 7 Sx.S (BitVec.ofNat 7 127) (BitVec.ofNat 7 0) = some (BitVec.ofNat 7 127) := by compute
example : Spec.imin_ 2 Sx.U (BitVec.ofNat 2 0) (BitVec.ofNat 2 0) = some (BitVec.ofNat 2 0) := by compute
example : Spec.imin_ 7 Sx.S (BitVec.ofNat 7 63) (BitVec.ofNat 7 35) = some (BitVec.ofNat 7 35) := by compute
example : Spec.importsd [Decl.IMPORT [Char.ofNat 0x7FF] [Char.ofNat 0x7F] (ExternType.TAG (TypeUse.IDX (BitVec.ofNat 32 0)))] = [Import.IMPORT [Char.ofNat 0x7FF] [Char.ofNat 0x7F] (ExternType.TAG (TypeUse.IDX (BitVec.ofNat 32 0)))] := by compute
example : Spec.importsd [] = [] := by compute
example : Spec.importsd [Decl.DATA [] DataMode.PASSIVE] = [] := by compute
example : Spec.importsd [Decl.TAG (TypeUse.REC 0), Decl.TABLE (TableType.mk AddrType.I32 (Limits.mk (BitVec.ofNat 64 13409227082927614659) none) (RefType.REF (some Null.NULL) HeapType.EQ)) [Instr.VLOAD_LANE VecType.V128 (Sz.mk 64 (by decide +kernel)) (BitVec.ofNat 32 1) { ALIGN := BitVec.ofNat 32 4294967295, OFFSET := BitVec.ofNat 64 9223372036854775808 : MemArg } (BitVec.ofNat 8 1), Instr.ARRAY_NEW_DATA (BitVec.ofNat 32 0) (BitVec.ofNat 32 2)], Decl.MEMORY (MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 18446744073709551615) none))] = [] := by compute
example : Spec.importsd [Decl.GLOBAL (GlobalType.mk none ValType.F64) [], Decl.IMPORT [Char.ofNat 0x7F, Char.ofNat 0x10000] [Char.ofNat 0xFFFF, Char.ofNat 0x800, Char.ofNat 0x00] (ExternType.GLOBAL (GlobalType.mk (some Mut.MUT) ValType.I32))] = [Import.IMPORT [Char.ofNat 0x7F, Char.ofNat 0x10000] [Char.ofNat 0xFFFF, Char.ofNat 0x800, Char.ofNat 0x00] (ExternType.GLOBAL (GlobalType.mk (some Mut.MUT) ValType.I32))] := by compute
example : Spec.importsd [Decl.IMPORT [] [] (ExternType.FUNC (TypeUse.IDX (BitVec.ofNat 32 4294967295))), Decl.TYPE (RecType.REC []), Decl.START (BitVec.ofNat 32 2607003300), Decl.IMPORT [] [] (ExternType.GLOBAL (GlobalType.mk none (ValType.REF none HeapType.NOFUNC)))] = [Import.IMPORT [] [] (ExternType.FUNC (TypeUse.IDX (BitVec.ofNat 32 4294967295))), Import.IMPORT [] [] (ExternType.GLOBAL (GlobalType.mk none (ValType.REF none HeapType.NOFUNC)))] := by compute
example : Spec.imul_ 0 (BitVec.ofNat 0 0) (BitVec.ofNat 0 0) = BitVec.ofNat 0 0 := by compute
example : Spec.imul_ 8 (BitVec.ofNat 8 128) (BitVec.ofNat 8 222) = BitVec.ofNat 8 0 := by compute
example : Spec.imul_ 128 (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 95680343504134796067123111698495234343) = BitVec.ofNat 128 74460839956334435664564192017388871385 := by compute
example : Spec.imul_ 64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 18446744073709551615) = BitVec.ofNat 64 0 := by compute
example : Spec.imul_ 7 (BitVec.ofNat 7 34) (BitVec.ofNat 7 82) = BitVec.ofNat 7 100 := by compute
example : Spec.imul_ 7 (BitVec.ofNat 7 0) (BitVec.ofNat 7 1) = BitVec.ofNat 7 0 := by compute
example : Spec.imul_ 32 (BitVec.ofNat 32 2147483647) (BitVec.ofNat 32 0) = BitVec.ofNat 32 0 := by compute
example : Spec.imul_ 1 (BitVec.ofNat 1 0) (BitVec.ofNat 1 0) = BitVec.ofNat 1 0 := by compute
example : Spec.imul_ 16 (BitVec.ofNat 16 0) (BitVec.ofNat 16 32767) = BitVec.ofNat 16 0 := by compute
example : Spec.imul_ 16 (BitVec.ofNat 16 32768) (BitVec.ofNat 16 32768) = BitVec.ofNat 16 0 := by compute
example : Spec.imul_ 1 (BitVec.ofNat 1 1) (BitVec.ofNat 1 1) = BitVec.ofNat 1 1 := by compute
example : Spec.imul_ 64 (BitVec.ofNat 64 2642882250674839294) (BitVec.ofNat 64 15809179647502489579) = BitVec.ofNat 64 6299793499686552874 := by compute
example : Spec.imul_ 64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 9223372036854775808) = BitVec.ofNat 64 9223372036854775808 := by compute
example : Spec.imul_ 128 (BitVec.ofNat 128 1) (BitVec.ofNat 128 170141183460469231731687303715884105727) = BitVec.ofNat 128 170141183460469231731687303715884105727 := by compute
example : Spec.imul_ 64 (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 9223372036854775808) = BitVec.ofNat 64 9223372036854775808 := by compute
example : Spec.imul_ 64 (BitVec.ofNat 64 9223372036854775808) (BitVec.ofNat 64 1) = BitVec.ofNat 64 9223372036854775808 := by compute
example : Spec.imul_ 64 (BitVec.ofNat 64 9223372036854775807) (BitVec.ofNat 64 9223372036854775807) = BitVec.ofNat 64 1 := by compute
example : Spec.imul_ 8 (BitVec.ofNat 8 127) (BitVec.ofNat 8 1) = BitVec.ofNat 8 127 := by compute
example : Spec.imul_ 33 (BitVec.ofNat 33 4294967295) (BitVec.ofNat 33 0) = BitVec.ofNat 33 0 := by compute
example : Spec.imul_ 8 (BitVec.ofNat 8 0) (BitVec.ofNat 8 0) = BitVec.ofNat 8 0 := by compute
example : Spec.imul_ 32 (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 1) = BitVec.ofNat 32 4294967295 := by compute
example : Spec.imul_ 8 (BitVec.ofNat 8 1) (BitVec.ofNat 8 1) = BitVec.ofNat 8 1 := by compute
example : Spec.imul_ 8 (BitVec.ofNat 8 255) (BitVec.ofNat 8 255) = BitVec.ofNat 8 1 := by compute
example : Spec.imul_ 128 (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 340282366920938463463374607431768211455) = BitVec.ofNat 128 1 := by compute
example : Spec.imul_ 64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 0) = BitVec.ofNat 64 0 := by compute
example : Spec.imul_ 7 (BitVec.ofNat 7 63) (BitVec.ofNat 7 70) = BitVec.ofNat 7 58 := by compute
example : Spec.imul_ 128 (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 1) = BitVec.ofNat 128 170141183460469231731687303715884105728 := by compute
example : Spec.imul_ 33 (BitVec.ofNat 33 0) (BitVec.ofNat 33 0) = BitVec.ofNat 33 0 := by compute
example : Spec.imul_ 128 (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 0) = BitVec.ofNat 128 0 := by compute
example : Spec.imul_ 128 (BitVec.ofNat 128 0) (BitVec.ofNat 128 170141183460469231731687303715884105728) = BitVec.ofNat 128 0 := by compute
example : Spec.imul_ 33 (BitVec.ofNat 33 1) (BitVec.ofNat 33 1) = BitVec.ofNat 33 1 := by compute
example : Spec.imul_ 16 (BitVec.ofNat 16 1) (BitVec.ofNat 16 32767) = BitVec.ofNat 16 32767 := by compute
example : Spec.imul_ 33 (BitVec.ofNat 33 4294967296) (BitVec.ofNat 33 4699721027) = BitVec.ofNat 33 4294967296 := by compute
example : Spec.imul_ 32 (BitVec.ofNat 32 1) (BitVec.ofNat 32 4294967295) = BitVec.ofNat 32 4294967295 := by compute
example : Spec.imul_ 8 (BitVec.ofNat 8 1) (BitVec.ofNat 8 128) = BitVec.ofNat 8 128 := by compute
example : Spec.imul_ 16 (BitVec.ofNat 16 32767) (BitVec.ofNat 16 39951) = BitVec.ofNat 16 58353 := by compute
example : Spec.imul_ 8 (BitVec.ofNat 8 74) (BitVec.ofNat 8 30) = BitVec.ofNat 8 172 := by compute
example : Spec.imul_ 7 (BitVec.ofNat 7 64) (BitVec.ofNat 7 63) = BitVec.ofNat 7 64 := by compute
example : Spec.imul_ 2 (BitVec.ofNat 2 2) (BitVec.ofNat 2 0) = BitVec.ofNat 2 0 := by compute
example : Spec.imul_ 128 (BitVec.ofNat 128 263055266438871064849498916662203839552) (BitVec.ofNat 128 1) = BitVec.ofNat 128 263055266438871064849498916662203839552 := by compute
example : Spec.imul_ 33 (BitVec.ofNat 33 4164834650) (BitVec.ofNat 33 4294967296) = BitVec.ofNat 33 0 := by compute
example : Spec.imul_ 8 (BitVec.ofNat 8 0) (BitVec.ofNat 8 127) = BitVec.ofNat 8 0 := by compute
example : Spec.imul_ 33 (BitVec.ofNat 33 8589934591) (BitVec.ofNat 33 8589934591) = BitVec.ofNat 33 1 := by compute
example : Spec.imul_ 16 (BitVec.ofNat 16 65535) (BitVec.ofNat 16 1) = BitVec.ofNat 16 65535 := by compute
example : Spec.imul_ 16 (BitVec.ofNat 16 32768) (BitVec.ofNat 16 65535) = BitVec.ofNat 16 32768 := by compute
example : Spec.imul_ 16 (BitVec.ofNat 16 59774) (BitVec.ofNat 16 0) = BitVec.ofNat 16 0 := by compute
example : Spec.imul_ 33 (BitVec.ofNat 33 0) (BitVec.ofNat 33 4294967295) = BitVec.ofNat 33 0 := by compute
example : Spec.imul_ 2 (BitVec.ofNat 2 1) (BitVec.ofNat 2 2) = BitVec.ofNat 2 2 := by compute
example : Spec.imul_ 2 (BitVec.ofNat 2 2) (BitVec.ofNat 2 3) = BitVec.ofNat 2 2 := by compute
example : Spec.imul_ 2 (BitVec.ofNat 2 0) (BitVec.ofNat 2 2) = BitVec.ofNat 2 0 := by compute
example : Spec.imul_ 32 (BitVec.ofNat 32 969451274) (BitVec.ofNat 32 2147483648) = BitVec.ofNat 32 0 := by compute
example : Spec.imul_ 7 (BitVec.ofNat 7 64) (BitVec.ofNat 7 0) = BitVec.ofNat 7 0 := by compute
example : Spec.imul_ 2 (BitVec.ofNat 2 0) (BitVec.ofNat 2 1) = BitVec.ofNat 2 0 := by compute
example : Spec.imul_ 2 (BitVec.ofNat 2 3) (BitVec.ofNat 2 0) = BitVec.ofNat 2 0 := by compute
example : Spec.imul_ 32 (BitVec.ofNat 32 2958128231) (BitVec.ofNat 32 4191669264) = BitVec.ofNat 32 3747240560 := by compute
example : Spec.imul_ 32 (BitVec.ofNat 32 2147483648) (BitVec.ofNat 32 2147483647) = BitVec.ofNat 32 2147483648 := by compute
example : Spec.imul_ 7 (BitVec.ofNat 7 44) (BitVec.ofNat 7 127) = BitVec.ofNat 7 84 := by compute
example : Spec.imul_ 32 (BitVec.ofNat 32 0) (BitVec.ofNat 32 4294967295) = BitVec.ofNat 32 0 := by compute
example : Spec.imul_ 7 (BitVec.ofNat 7 1) (BitVec.ofNat 7 64) = BitVec.ofNat 7 64 := by compute
example : Spec.imul_ 7 (BitVec.ofNat 7 127) (BitVec.ofNat 7 63) = BitVec.ofNat 7 65 := by compute
example : Spec.ine_ 16 (BitVec.ofNat 16 63448) (BitVec.ofNat 16 6927) = BitVec.ofNat 32 1 := by compute
example : Spec.ine_ 1 (BitVec.ofNat 1 1) (BitVec.ofNat 1 0) = BitVec.ofNat 32 1 := by compute
example : Spec.ine_ 128 (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 340282366920938463463374607431768211455) = BitVec.ofNat 32 1 := by compute
example : Spec.ine_ 0 (BitVec.ofNat 0 0) (BitVec.ofNat 0 0) = BitVec.ofNat 32 0 := by compute
example : Spec.ine_ 64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 9223372036854775807) = BitVec.ofNat 32 1 := by compute
example : Spec.ine_ 32 (BitVec.ofNat 32 29789210) (BitVec.ofNat 32 2012327448) = BitVec.ofNat 32 1 := by compute
example : Spec.ine_ 33 (BitVec.ofNat 33 8589934591) (BitVec.ofNat 33 4294967295) = BitVec.ofNat 32 1 := by compute
example : Spec.ine_ 8 (BitVec.ofNat 8 117) (BitVec.ofNat 8 128) = BitVec.ofNat 32 1 := by compute
example : Spec.ine_ 32 (BitVec.ofNat 32 1) (BitVec.ofNat 32 2147483647) = BitVec.ofNat 32 1 := by compute
example : Spec.ine_ 32 (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 1) = BitVec.ofNat 32 1 := by compute
example : Spec.ine_ 7 (BitVec.ofNat 7 63) (BitVec.ofNat 7 56) = BitVec.ofNat 32 1 := by compute
example : Spec.ine_ 8 (BitVec.ofNat 8 127) (BitVec.ofNat 8 1) = BitVec.ofNat 32 1 := by compute
example : Spec.ine_ 64 (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 9482936054607412825) = BitVec.ofNat 32 1 := by compute
example : Spec.ine_ 16 (BitVec.ofNat 16 65535) (BitVec.ofNat 16 1) = BitVec.ofNat 32 1 := by compute
example : Spec.ine_ 7 (BitVec.ofNat 7 127) (BitVec.ofNat 7 127) = BitVec.ofNat 32 0 := by compute
example : Spec.ine_ 64 (BitVec.ofNat 64 7783559776492725919) (BitVec.ofNat 64 0) = BitVec.ofNat 32 1 := by compute
example : Spec.ine_ 32 (BitVec.ofNat 32 1) (BitVec.ofNat 32 0) = BitVec.ofNat 32 1 := by compute
example : Spec.ine_ 32 (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 4294967295) = BitVec.ofNat 32 0 := by compute
example : Spec.ine_ 128 (BitVec.ofNat 128 0) (BitVec.ofNat 128 0) = BitVec.ofNat 32 0 := by compute
example : Spec.ine_ 128 (BitVec.ofNat 128 0) (BitVec.ofNat 128 1) = BitVec.ofNat 32 1 := by compute
example : Spec.ine_ 64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 1) = BitVec.ofNat 32 0 := by compute
example : Spec.ine_ 1 (BitVec.ofNat 1 1) (BitVec.ofNat 1 1) = BitVec.ofNat 32 0 := by compute
example : Spec.ine_ 64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 18446744073709551615) = BitVec.ofNat 32 1 := by compute
example : Spec.ine_ 2 (BitVec.ofNat 2 0) (BitVec.ofNat 2 2) = BitVec.ofNat 32 1 := by compute
example : Spec.ine_ 64 (BitVec.ofNat 64 9223372036854775808) (BitVec.ofNat 64 9223372036854775808) = BitVec.ofNat 32 0 := by compute
example : Spec.ine_ 1 (BitVec.ofNat 1 0) (BitVec.ofNat 1 1) = BitVec.ofNat 32 1 := by compute
example : Spec.ine_ 16 (BitVec.ofNat 16 0) (BitVec.ofNat 16 32768) = BitVec.ofNat 32 1 := by compute
example : Spec.ine_ 128 (BitVec.ofNat 128 134058465124357637320235046646958690071) (BitVec.ofNat 128 170141183460469231731687303715884105728) = BitVec.ofNat 32 1 := by compute
example : Spec.ine_ 7 (BitVec.ofNat 7 64) (BitVec.ofNat 7 63) = BitVec.ofNat 32 1 := by compute
example : Spec.ine_ 8 (BitVec.ofNat 8 1) (BitVec.ofNat 8 146) = BitVec.ofNat 32 1 := by compute
example : Spec.ine_ 32 (BitVec.ofNat 32 2147483648) (BitVec.ofNat 32 1544047581) = BitVec.ofNat 32 1 := by compute
example : Spec.ine_ 7 (BitVec.ofNat 7 90) (BitVec.ofNat 7 63) = BitVec.ofNat 32 1 := by compute
example : Spec.ine_ 64 (BitVec.ofNat 64 9223372036854775807) (BitVec.ofNat 64 9223372036854775808) = BitVec.ofNat 32 1 := by compute
example : Spec.ine_ 16 (BitVec.ofNat 16 32767) (BitVec.ofNat 16 32767) = BitVec.ofNat 32 0 := by compute
example : Spec.ine_ 128 (BitVec.ofNat 128 0) (BitVec.ofNat 128 314218325339352945181251891787363315484) = BitVec.ofNat 32 1 := by compute
example : Spec.ine_ 16 (BitVec.ofNat 16 32768) (BitVec.ofNat 16 0) = BitVec.ofNat 32 1 := by compute

end Wasm
