import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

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
example : Spec.ivadd_pairwise_ 32 [BitVec.ofNat 32 3074076145, BitVec.ofNat 32 2147483647] = some [BitVec.ofNat 32 926592496] := by compute
example : Spec.ivadd_pairwise_ 32 [BitVec.ofNat 32 3077292452] = none := by compute
example : Spec.ivadd_pairwise_ 64 [] = some [] := by compute
example : Spec.ivadd_pairwise_ 0 [BitVec.ofNat 0 0] = none := by compute
example : Spec.ivadd_pairwise_ 64 [BitVec.ofNat 64 9223372036854775807, BitVec.ofNat 64 6931790957880265635, BitVec.ofNat 64 18446744073709551615] = none := by compute
example : Spec.ivadd_pairwise_ 0 [BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0] = none := by compute
example : Spec.ivadd_pairwise_ 33 [] = some [] := by compute
example : Spec.ivadd_pairwise_ 33 [BitVec.ofNat 33 8589934591, BitVec.ofNat 33 4294967296] = some [BitVec.ofNat 33 4294967295] := by compute
example : Spec.ivadd_pairwise_ 32 [BitVec.ofNat 32 0, BitVec.ofNat 32 2147483647, BitVec.ofNat 32 2147483647, BitVec.ofNat 32 1403712495, BitVec.ofNat 32 2272615865, BitVec.ofNat 32 2147483647, BitVec.ofNat 32 0, BitVec.ofNat 32 1, BitVec.ofNat 32 1, BitVec.ofNat 32 1, BitVec.ofNat 32 2147483648, BitVec.ofNat 32 0, BitVec.ofNat 32 1, BitVec.ofNat 32 4294967295, BitVec.ofNat 32 2147483648, BitVec.ofNat 32 1] = some [BitVec.ofNat 32 2147483647, BitVec.ofNat 32 3551196142, BitVec.ofNat 32 125132216, BitVec.ofNat 32 1, BitVec.ofNat 32 2, BitVec.ofNat 32 2147483648, BitVec.ofNat 32 0, BitVec.ofNat 32 2147483649] := by compute
example : Spec.ivadd_pairwise_ 32 [BitVec.ofNat 32 0, BitVec.ofNat 32 2147483648, BitVec.ofNat 32 3722979346] = none := by compute
example : Spec.ivadd_pairwise_ 0 [] = some [] := by compute
example : Spec.ivadd_pairwise_ 0 [BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0] = none := by compute
example : Spec.ivadd_pairwise_ 2 [BitVec.ofNat 2 2, BitVec.ofNat 2 1] = some [BitVec.ofNat 2 3] := by compute
example : Spec.ivadd_pairwise_ 7 [BitVec.ofNat 7 0, BitVec.ofNat 7 17, BitVec.ofNat 7 0, BitVec.ofNat 7 0, BitVec.ofNat 7 127, BitVec.ofNat 7 127, BitVec.ofNat 7 0, BitVec.ofNat 7 45, BitVec.ofNat 7 0, BitVec.ofNat 7 63, BitVec.ofNat 7 63, BitVec.ofNat 7 64, BitVec.ofNat 7 64, BitVec.ofNat 7 127, BitVec.ofNat 7 64, BitVec.ofNat 7 1] = some [BitVec.ofNat 7 17, BitVec.ofNat 7 0, BitVec.ofNat 7 126, BitVec.ofNat 7 45, BitVec.ofNat 7 63, BitVec.ofNat 7 127, BitVec.ofNat 7 63, BitVec.ofNat 7 65] := by compute
example : Spec.ivadd_pairwise_ 7 [BitVec.ofNat 7 1, BitVec.ofNat 7 127] = some [BitVec.ofNat 7 0] := by compute
example : Spec.ivadd_pairwise_ 7 [] = some [] := by compute
example : Spec.ivadd_pairwise_ 2 [BitVec.ofNat 2 2, BitVec.ofNat 2 1, BitVec.ofNat 2 3, BitVec.ofNat 2 0, BitVec.ofNat 2 1, BitVec.ofNat 2 2, BitVec.ofNat 2 2, BitVec.ofNat 2 3, BitVec.ofNat 2 2, BitVec.ofNat 2 2, BitVec.ofNat 2 0, BitVec.ofNat 2 3, BitVec.ofNat 2 3, BitVec.ofNat 2 0, BitVec.ofNat 2 1, BitVec.ofNat 2 0] = some [BitVec.ofNat 2 3, BitVec.ofNat 2 3, BitVec.ofNat 2 3, BitVec.ofNat 2 1, BitVec.ofNat 2 0, BitVec.ofNat 2 3, BitVec.ofNat 2 3, BitVec.ofNat 2 1] := by compute
example : Spec.ivbitmaskop_ (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (BitVec.ofNat 128 170141183460469231731687303715884105727) = none := by compute
example : Spec.ivbitmaskop_ (Shape.X LaneType.I64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) (BitVec.ofNat 128 27977801306960305859175332259720776526) = some (BitVec.ofNat 32 1) := by compute
example : Spec.ivbitmaskop_ (Shape.X LaneType.I64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) (BitVec.ofNat 128 1) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ivbitmaskop_ (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (BitVec.ofNat 128 340282366920938463463374607431768211455) = some (BitVec.ofNat 32 255) := by compute
example : Spec.ivbitmaskop_ (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 32 32767) := by compute
example : Spec.ivbitmaskop_ (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 32 128) := by compute
example : Spec.ivbitmaskop_ (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (BitVec.ofNat 128 0) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ivbitmaskop_ (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (BitVec.ofNat 128 1) = none := by compute
example : Spec.ivbitmaskop_ (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) (BitVec.ofNat 128 340282366920938463463374607431768211455) = none := by compute
example : Spec.ivdot_ 128 [BitVec.ofNat 128 61297484199875448692070514157150756928, BitVec.ofNat 128 160056863402577601917856862660267306350, BitVec.ofNat 128 0] [BitVec.ofNat 128 128163329099445742211654994761194968741] = none := by compute
example : Spec.ivdot_ 8 [BitVec.ofNat 8 204, BitVec.ofNat 8 1] [BitVec.ofNat 8 1, BitVec.ofNat 8 105, BitVec.ofNat 8 255] = none := by compute
example : Spec.ivdot_ 8 [BitVec.ofNat 8 255, BitVec.ofNat 8 255] [] = none := by compute
example : Spec.ivdot_ 16 [BitVec.ofNat 16 1] [BitVec.ofNat 16 6346, BitVec.ofNat 16 65535, BitVec.ofNat 16 1] = none := by compute
example : Spec.ivdot_ 7 [BitVec.ofNat 7 1, BitVec.ofNat 7 64, BitVec.ofNat 7 63, BitVec.ofNat 7 63, BitVec.ofNat 7 27, BitVec.ofNat 7 127, BitVec.ofNat 7 0, BitVec.ofNat 7 127, BitVec.ofNat 7 127, BitVec.ofNat 7 0] [BitVec.ofNat 7 64, BitVec.ofNat 7 59, BitVec.ofNat 7 1, BitVec.ofNat 7 121, BitVec.ofNat 7 64] = none := by compute
example : Spec.ivdot_ 1 [BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0] [BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0] = some [BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1] := by compute
example : Spec.ivdot_ 8 [] [BitVec.ofNat 8 127] = none := by compute
example : Spec.ivdot_ 64 [BitVec.ofNat 64 0] [BitVec.ofNat 64 1, BitVec.ofNat 64 18446744073709551615, BitVec.ofNat 64 9223372036854775808] = none := by compute
example : Spec.ivdot_ 0 [BitVec.ofNat 0 0, BitVec.ofNat 0 0] [BitVec.ofNat 0 0] = none := by compute
example : Spec.ivdot_ 64 [BitVec.ofNat 64 18446744073709551615] [BitVec.ofNat 64 9223372036854775807] = none := by compute
example : Spec.ivdot_ 32 [BitVec.ofNat 32 4294967295, BitVec.ofNat 32 2147483647, BitVec.ofNat 32 2147483648, BitVec.ofNat 32 2147483648, BitVec.ofNat 32 1] [BitVec.ofNat 32 0] = none := by compute
example : Spec.ivdot_ 64 [BitVec.ofNat 64 1, BitVec.ofNat 64 18446744073709551615] [BitVec.ofNat 64 9223372036854775807, BitVec.ofNat 64 0] = some [BitVec.ofNat 64 9223372036854775807] := by compute
example : Spec.ivdot_ 128 [] [BitVec.ofNat 128 1, BitVec.ofNat 128 170141183460469231731687303715884105728, BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 170141183460469231731687303715884105727, BitVec.ofNat 128 0, BitVec.ofNat 128 170141183460469231731687303715884105727, BitVec.ofNat 128 1, BitVec.ofNat 128 0, BitVec.ofNat 128 170141183460469231731687303715884105727, BitVec.ofNat 128 0, BitVec.ofNat 128 170141183460469231731687303715884105728, BitVec.ofNat 128 265664575252337023900592876668573199770, BitVec.ofNat 128 170141183460469231731687303715884105728, BitVec.ofNat 128 99766965387182917925187270967548652027, BitVec.ofNat 128 170141183460469231731687303715884105728, BitVec.ofNat 128 1] = none := by compute
example : Spec.ivdot_ 33 [] [BitVec.ofNat 33 0, BitVec.ofNat 33 1, BitVec.ofNat 33 3404584486, BitVec.ofNat 33 4294967295, BitVec.ofNat 33 0, BitVec.ofNat 33 1, BitVec.ofNat 33 0, BitVec.ofNat 33 8589934591, BitVec.ofNat 33 0, BitVec.ofNat 33 0, BitVec.ofNat 33 8466109175, BitVec.ofNat 33 1, BitVec.ofNat 33 3224829572, BitVec.ofNat 33 4294967295, BitVec.ofNat 33 8589934591, BitVec.ofNat 33 1] = none := by compute
example : Spec.ivdot_ 1 [BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0] [BitVec.ofNat 1 1] = none := by compute
example : Spec.ivdot_ 0 [BitVec.ofNat 0 0] [BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0] = none := by compute
example : Spec.ivdot_ 0 [BitVec.ofNat 0 0, BitVec.ofNat 0 0] [BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0] = none := by compute
example : Spec.ivdot_ 16 [] [] = some [] := by compute
example : Spec.ivdot_ 64 [BitVec.ofNat 64 9223372036854775807, BitVec.ofNat 64 18446744073709551615] [] = none := by compute
example : Spec.ivdot_ 64 [] [BitVec.ofNat 64 0, BitVec.ofNat 64 9223372036854775808, BitVec.ofNat 64 0, BitVec.ofNat 64 1, BitVec.ofNat 64 1, BitVec.ofNat 64 9223372036854775808, BitVec.ofNat 64 18446744073709551615, BitVec.ofNat 64 0, BitVec.ofNat 64 1, BitVec.ofNat 64 18446744073709551615, BitVec.ofNat 64 0, BitVec.ofNat 64 6452769432741785952, BitVec.ofNat 64 1, BitVec.ofNat 64 9223372036854775807, BitVec.ofNat 64 9223372036854775808, BitVec.ofNat 64 0] = none := by compute
example : Spec.ivdot_ 32 [BitVec.ofNat 32 1] [] = none := by compute
example : Spec.ivdot_ 16 [BitVec.ofNat 16 32768] [] = none := by compute
example : Spec.ivdot_ 1 [BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0] [BitVec.ofNat 1 1] = none := by compute
example : Spec.ivdot_ 7 [BitVec.ofNat 7 0, BitVec.ofNat 7 1, BitVec.ofNat 7 63, BitVec.ofNat 7 127, BitVec.ofNat 7 64] [] = none := by compute
example : Spec.ivdot_ 1 [] [BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0] = none := by compute
example : Spec.ivdot_ 128 [BitVec.ofNat 128 1] [] = none := by compute
example : Spec.ivdot_ 1 [BitVec.ofNat 1 1] [BitVec.ofNat 1 1, BitVec.ofNat 1 1] = none := by compute
example : Spec.ivdot_ 128 [BitVec.ofNat 128 13870796794512321439492735272278418938, BitVec.ofNat 128 0, BitVec.ofNat 128 170141183460469231731687303715884105727, BitVec.ofNat 128 0, BitVec.ofNat 128 170141183460469231731687303715884105728, BitVec.ofNat 128 170141183460469231731687303715884105728, BitVec.ofNat 128 18573643493073051666697661146283632389, BitVec.ofNat 128 170141183460469231731687303715884105728, BitVec.ofNat 128 280456365466140326861001349316831305157, BitVec.ofNat 128 0, BitVec.ofNat 128 1, BitVec.ofNat 128 170141183460469231731687303715884105728, BitVec.ofNat 128 170141183460469231731687303715884105728, BitVec.ofNat 128 170141183460469231731687303715884105727, BitVec.ofNat 128 170141183460469231731687303715884105727, BitVec.ofNat 128 170141183460469231731687303715884105728] [BitVec.ofNat 128 0, BitVec.ofNat 128 170141183460469231731687303715884105728] = none := by compute
example : Spec.ivdot_ 16 [BitVec.ofNat 16 65535, BitVec.ofNat 16 35501] [BitVec.ofNat 16 65535, BitVec.ofNat 16 65535, BitVec.ofNat 16 32415] = none := by compute
example : Spec.ivdot_ 128 [BitVec.ofNat 128 170141183460469231731687303715884105727, BitVec.ofNat 128 0, BitVec.ofNat 128 170141183460469231731687303715884105727, BitVec.ofNat 128 1, BitVec.ofNat 128 170141183460469231731687303715884105727, BitVec.ofNat 128 0, BitVec.ofNat 128 297487579520735526936756308971933403359, BitVec.ofNat 128 170141183460469231731687303715884105728, BitVec.ofNat 128 0, BitVec.ofNat 128 170141183460469231731687303715884105727] [BitVec.ofNat 128 170141183460469231731687303715884105727, BitVec.ofNat 128 1, BitVec.ofNat 128 170141183460469231731687303715884105727] = none := by compute
example : Spec.ivdot_ 64 [BitVec.ofNat 64 225616089514600440, BitVec.ofNat 64 1, BitVec.ofNat 64 9223372036854775808, BitVec.ofNat 64 18446744073709551615, BitVec.ofNat 64 2339699210782350058] [BitVec.ofNat 64 9223372036854775808] = none := by compute
example : Spec.ivdot_ 32 [BitVec.ofNat 32 2147483648, BitVec.ofNat 32 2147483647, BitVec.ofNat 32 4294967295] [BitVec.ofNat 32 4294967295, BitVec.ofNat 32 2201333318] = none := by compute
example : Spec.ivdot_ 1 [BitVec.ofNat 1 0, BitVec.ofNat 1 1] [] = none := by compute
example : Spec.ivdot_ 128 [BitVec.ofNat 128 181046837168615043278183277413300884518, BitVec.ofNat 128 0] [BitVec.ofNat 128 340282366920938463463374607431768211455] = none := by compute
example : Spec.ivdot_ 8 [] [BitVec.ofNat 8 201, BitVec.ofNat 8 127] = none := by compute
example : Spec.ivdot_ 33 [BitVec.ofNat 33 1918212107, BitVec.ofNat 33 4294967295, BitVec.ofNat 33 1896673407, BitVec.ofNat 33 8589934591, BitVec.ofNat 33 8589934591, BitVec.ofNat 33 0, BitVec.ofNat 33 4294967296, BitVec.ofNat 33 3102438471, BitVec.ofNat 33 0, BitVec.ofNat 33 4294967296, BitVec.ofNat 33 1, BitVec.ofNat 33 1451775906, BitVec.ofNat 33 1, BitVec.ofNat 33 1, BitVec.ofNat 33 4294967296, BitVec.ofNat 33 1] [] = none := by compute
example : Spec.ivdot_ 32 [BitVec.ofNat 32 2147483647, BitVec.ofNat 32 3135499986] [BitVec.ofNat 32 4294967295, BitVec.ofNat 32 4294967295, BitVec.ofNat 32 4294967295, BitVec.ofNat 32 4294967295, BitVec.ofNat 32 1, BitVec.ofNat 32 1, BitVec.ofNat 32 0, BitVec.ofNat 32 2147483648, BitVec.ofNat 32 2147483648, BitVec.ofNat 32 1, BitVec.ofNat 32 2147483647, BitVec.ofNat 32 2147483647, BitVec.ofNat 32 2147483648, BitVec.ofNat 32 1384080755, BitVec.ofNat 32 2147483647, BitVec.ofNat 32 0] = none := by compute
example : Spec.ivdot_ 7 [BitVec.ofNat 7 127, BitVec.ofNat 7 1] [BitVec.ofNat 7 64, BitVec.ofNat 7 127] = some [BitVec.ofNat 7 63] := by compute
example : Spec.ivdot_ 16 [BitVec.ofNat 16 32767, BitVec.ofNat 16 65535, BitVec.ofNat 16 1] [BitVec.ofNat 16 32767, BitVec.ofNat 16 0] = none := by compute
example : Spec.ivdot_ 2 [BitVec.ofNat 2 0, BitVec.ofNat 2 0, BitVec.ofNat 2 0, BitVec.ofNat 2 2, BitVec.ofNat 2 3, BitVec.ofNat 2 3, BitVec.ofNat 2 3, BitVec.ofNat 2 2, BitVec.ofNat 2 3, BitVec.ofNat 2 1] [BitVec.ofNat 2 2, BitVec.ofNat 2 2, BitVec.ofNat 2 3] = none := by compute
example : Spec.ivdot_ 1 [BitVec.ofNat 1 1] [] = none := by compute
example : Spec.ivdot_ 1 [BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0] [BitVec.ofNat 1 0, BitVec.ofNat 1 1] = none := by compute
example : Spec.ivdot_ 8 [BitVec.ofNat 8 255, BitVec.ofNat 8 246, BitVec.ofNat 8 1, BitVec.ofNat 8 127, BitVec.ofNat 8 73, BitVec.ofNat 8 1, BitVec.ofNat 8 255, BitVec.ofNat 8 255, BitVec.ofNat 8 1, BitVec.ofNat 8 255, BitVec.ofNat 8 1, BitVec.ofNat 8 127, BitVec.ofNat 8 1, BitVec.ofNat 8 255, BitVec.ofNat 8 153, BitVec.ofNat 8 127] [BitVec.ofNat 8 255, BitVec.ofNat 8 158, BitVec.ofNat 8 1] = none := by compute
example : Spec.ivdot_ 33 [BitVec.ofNat 33 1, BitVec.ofNat 33 4294967295, BitVec.ofNat 33 4294967295, BitVec.ofNat 33 0, BitVec.ofNat 33 0, BitVec.ofNat 33 1, BitVec.ofNat 33 4294967295, BitVec.ofNat 33 4294967295, BitVec.ofNat 33 0, BitVec.ofNat 33 4294967296] [BitVec.ofNat 33 1] = none := by compute
example : Spec.ivdot_ 8 [BitVec.ofNat 8 1, BitVec.ofNat 8 0, BitVec.ofNat 8 116, BitVec.ofNat 8 255, BitVec.ofNat 8 128] [BitVec.ofNat 8 127, BitVec.ofNat 8 127, BitVec.ofNat 8 255, BitVec.ofNat 8 0, BitVec.ofNat 8 128] = none := by compute
example : Spec.ivdot_ 16 [BitVec.ofNat 16 65535, BitVec.ofNat 16 65535] [BitVec.ofNat 16 65535] = none := by compute
example : Spec.ivdot_ 16 [BitVec.ofNat 16 32767, BitVec.ofNat 16 1, BitVec.ofNat 16 32767, BitVec.ofNat 16 32768, BitVec.ofNat 16 29473, BitVec.ofNat 16 32767, BitVec.ofNat 16 10825, BitVec.ofNat 16 65535, BitVec.ofNat 16 65535, BitVec.ofNat 16 0, BitVec.ofNat 16 1, BitVec.ofNat 16 1, BitVec.ofNat 16 4756, BitVec.ofNat 16 0, BitVec.ofNat 16 56335, BitVec.ofNat 16 0] [BitVec.ofNat 16 32767, BitVec.ofNat 16 32767, BitVec.ofNat 16 43200, BitVec.ofNat 16 32767, BitVec.ofNat 16 32768, BitVec.ofNat 16 0, BitVec.ofNat 16 65535, BitVec.ofNat 16 65535, BitVec.ofNat 16 52176, BitVec.ofNat 16 13878, BitVec.ofNat 16 0, BitVec.ofNat 16 1, BitVec.ofNat 16 0, BitVec.ofNat 16 0, BitVec.ofNat 16 32768, BitVec.ofNat 16 0] = some [BitVec.ofNat 16 32768, BitVec.ofNat 16 55104, BitVec.ofNat 16 32768, BitVec.ofNat 16 54712, BitVec.ofNat 16 13360, BitVec.ofNat 16 1, BitVec.ofNat 16 0, BitVec.ofNat 16 32768] := by compute
example : Spec.ivdot_ 0 [BitVec.ofNat 0 0, BitVec.ofNat 0 0] [] = none := by compute
example : Spec.ivdot_ 8 [BitVec.ofNat 8 127] [BitVec.ofNat 8 128] = none := by compute
example : Spec.ivdot_ 33 [BitVec.ofNat 33 4294967296, BitVec.ofNat 33 0, BitVec.ofNat 33 1] [] = none := by compute
example : Spec.ivdot_ 0 [BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0] [BitVec.ofNat 0 0, BitVec.ofNat 0 0] = none := by compute
example : Spec.ivdot_ 0 [] [BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0] = none := by compute
example : Spec.ivdot_ 33 [] [BitVec.ofNat 33 4294967296, BitVec.ofNat 33 0, BitVec.ofNat 33 0] = none := by compute
example : Spec.ivdot_ 33 [] [] = some [] := by compute
example : Spec.ivdot_ 32 [] [] = some [] := by compute
example : Spec.ivdot_ 32 [BitVec.ofNat 32 0, BitVec.ofNat 32 1237067682] [BitVec.ofNat 32 4294967295, BitVec.ofNat 32 4294967295, BitVec.ofNat 32 4294967295] = none := by compute
example : Spec.ivdot_ 33 [BitVec.ofNat 33 0] [BitVec.ofNat 33 4294967296, BitVec.ofNat 33 4294967296] = none := by compute
example : Spec.ivdot_ 7 [BitVec.ofNat 7 46, BitVec.ofNat 7 64, BitVec.ofNat 7 63] [BitVec.ofNat 7 0] = none := by compute
example : Spec.ivdot_ 7 [] [BitVec.ofNat 7 64, BitVec.ofNat 7 20] = none := by compute
example : Spec.ivdot_ 2 [BitVec.ofNat 2 3, BitVec.ofNat 2 0] [BitVec.ofNat 2 2, BitVec.ofNat 2 1] = some [BitVec.ofNat 2 2] := by compute
example : Spec.ivdot_ 7 [BitVec.ofNat 7 1] [BitVec.ofNat 7 127, BitVec.ofNat 7 0] = none := by compute
example : Spec.ivdot_ 2 [] [] = some [] := by compute
example : Spec.ivdot_ 2 [BitVec.ofNat 2 1, BitVec.ofNat 2 1, BitVec.ofNat 2 0] [BitVec.ofNat 2 0, BitVec.ofNat 2 3, BitVec.ofNat 2 2, BitVec.ofNat 2 1, BitVec.ofNat 2 3, BitVec.ofNat 2 3, BitVec.ofNat 2 3, BitVec.ofNat 2 3, BitVec.ofNat 2 1, BitVec.ofNat 2 3, BitVec.ofNat 2 3, BitVec.ofNat 2 2, BitVec.ofNat 2 3, BitVec.ofNat 2 1, BitVec.ofNat 2 3, BitVec.ofNat 2 3] = none := by compute
example : Spec.ivdot_ 2 [BitVec.ofNat 2 2] [BitVec.ofNat 2 0] = none := by compute
example : Spec.ivdot_sat_ 8 [BitVec.ofNat 8 255] [BitVec.ofNat 8 1, BitVec.ofNat 8 1, BitVec.ofNat 8 0, BitVec.ofNat 8 1, BitVec.ofNat 8 120, BitVec.ofNat 8 128, BitVec.ofNat 8 255, BitVec.ofNat 8 1, BitVec.ofNat 8 58, BitVec.ofNat 8 127, BitVec.ofNat 8 128, BitVec.ofNat 8 128, BitVec.ofNat 8 0, BitVec.ofNat 8 20, BitVec.ofNat 8 128, BitVec.ofNat 8 127] = none := by compute
example : Spec.ivdot_sat_ 1 [BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0] [BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1] = none := by compute
example : Spec.ivdot_sat_ 128 [] [BitVec.ofNat 128 304039619200596017370241698499921153482] = none := by compute
example : Spec.ivdot_sat_ 0 [] [BitVec.ofNat 0 0, BitVec.ofNat 0 0] = none := by compute
example : Spec.ivdot_sat_ 32 [BitVec.ofNat 32 2147483647, BitVec.ofNat 32 2147483648] [] = none := by compute
example : Spec.ivdot_sat_ 16 [BitVec.ofNat 16 32768, BitVec.ofNat 16 0, BitVec.ofNat 16 21358] [BitVec.ofNat 16 32768, BitVec.ofNat 16 65535] = none := by compute
example : Spec.ivdot_sat_ 64 [BitVec.ofNat 64 9223372036854775807] [BitVec.ofNat 64 9223372036854775808, BitVec.ofNat 64 9223372036854775807, BitVec.ofNat 64 18446744073709551615, BitVec.ofNat 64 9223372036854775807, BitVec.ofNat 64 9223372036854775808, BitVec.ofNat 64 9223372036854775808, BitVec.ofNat 64 9223372036854775807, BitVec.ofNat 64 18446744073709551615, BitVec.ofNat 64 9223372036854775807, BitVec.ofNat 64 9223372036854775807, BitVec.ofNat 64 0, BitVec.ofNat 64 18446744073709551615, BitVec.ofNat 64 0, BitVec.ofNat 64 0, BitVec.ofNat 64 9223372036854775807, BitVec.ofNat 64 9223372036854775808] = none := by compute
example : Spec.ivdot_sat_ 33 [BitVec.ofNat 33 1, BitVec.ofNat 33 4294967295, BitVec.ofNat 33 4294967295] [BitVec.ofNat 33 4294967295] = none := by compute
example : Spec.ivdot_sat_ 16 [] [] = some [] := by compute
example : Spec.ivdot_sat_ 128 [BitVec.ofNat 128 0, BitVec.ofNat 128 170141183460469231731687303715884105728, BitVec.ofNat 128 1] [BitVec.ofNat 128 1, BitVec.ofNat 128 170141183460469231731687303715884105728, BitVec.ofNat 128 0] = none := by compute
example : Spec.ivdot_sat_ 32 [BitVec.ofNat 32 2147483647, BitVec.ofNat 32 3030302745, BitVec.ofNat 32 1] [BitVec.ofNat 32 4294967295] = none := by compute
example : Spec.ivdot_sat_ 2 [] [] = some [] := by compute
example : Spec.ivdot_sat_ 64 [BitVec.ofNat 64 9223372036854775808, BitVec.ofNat 64 0, BitVec.ofNat 64 9223372036854775807] [] = none := by compute
example : Spec.ivdot_sat_ 32 [BitVec.ofNat 32 2875986142] [BitVec.ofNat 32 311552596, BitVec.ofNat 32 1, BitVec.ofNat 32 2147483647] = none := by compute
example : Spec.ivdot_sat_ 0 [BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0] [] = none := by compute
example : Spec.ivdot_sat_ 0 [] [] = some [] := by compute
example : Spec.ivdot_sat_ 7 [BitVec.ofNat 7 64, BitVec.ofNat 7 0, BitVec.ofNat 7 63, BitVec.ofNat 7 102, BitVec.ofNat 7 0, BitVec.ofNat 7 63, BitVec.ofNat 7 0, BitVec.ofNat 7 127, BitVec.ofNat 7 0, BitVec.ofNat 7 127, BitVec.ofNat 7 0, BitVec.ofNat 7 63, BitVec.ofNat 7 64, BitVec.ofNat 7 127, BitVec.ofNat 7 0, BitVec.ofNat 7 63] [BitVec.ofNat 7 0] = none := by compute
example : Spec.ivdot_sat_ 32 [BitVec.ofNat 32 3926765538, BitVec.ofNat 32 1] [BitVec.ofNat 32 2147483647, BitVec.ofNat 32 3854980623] = some [BitVec.ofNat 32 4223182381] := by compute
example : Spec.ivdot_sat_ 1 [BitVec.ofNat 1 0, BitVec.ofNat 1 0] [BitVec.ofNat 1 1, BitVec.ofNat 1 0] = some [BitVec.ofNat 1 0] := by compute
example : Spec.ivdot_sat_ 2 [BitVec.ofNat 2 3, BitVec.ofNat 2 1] [BitVec.ofNat 2 0, BitVec.ofNat 2 0, BitVec.ofNat 2 1] = none := by compute
example : Spec.ivdot_sat_ 16 [BitVec.ofNat 16 0] [BitVec.ofNat 16 65535, BitVec.ofNat 16 65535, BitVec.ofNat 16 32768, BitVec.ofNat 16 0, BitVec.ofNat 16 32768, BitVec.ofNat 16 53107, BitVec.ofNat 16 32768, BitVec.ofNat 16 32767, BitVec.ofNat 16 65535, BitVec.ofNat 16 0, BitVec.ofNat 16 32768, BitVec.ofNat 16 65535, BitVec.ofNat 16 32768, BitVec.ofNat 16 65535, BitVec.ofNat 16 1, BitVec.ofNat 16 65535] = none := by compute
example : Spec.ivdot_sat_ 33 [BitVec.ofNat 33 1, BitVec.ofNat 33 0] [BitVec.ofNat 33 8589934591, BitVec.ofNat 33 1] = some [BitVec.ofNat 33 8589934591] := by compute
example : Spec.ivdot_sat_ 64 [BitVec.ofNat 64 10342395652788304728, BitVec.ofNat 64 9223372036854775807] [BitVec.ofNat 64 9223372036854775808, BitVec.ofNat 64 0, BitVec.ofNat 64 18446744073709551615] = none := by compute
example : Spec.ivdot_sat_ 32 [] [BitVec.ofNat 32 0, BitVec.ofNat 32 4294967295, BitVec.ofNat 32 2147483647, BitVec.ofNat 32 1, BitVec.ofNat 32 1, BitVec.ofNat 32 0, BitVec.ofNat 32 2147483647, BitVec.ofNat 32 1, BitVec.ofNat 32 768525907, BitVec.ofNat 32 0, BitVec.ofNat 32 2147483647, BitVec.ofNat 32 4294967295, BitVec.ofNat 32 0, BitVec.ofNat 32 2147483648, BitVec.ofNat 32 4294967295, BitVec.ofNat 32 2147483647] = none := by compute
example : Spec.ivdot_sat_ 16 [BitVec.ofNat 16 50598, BitVec.ofNat 16 1] [BitVec.ofNat 16 1] = none := by compute
example : Spec.ivdot_sat_ 1 [BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0] [BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1] = none := by compute
example : Spec.ivdot_sat_ 64 [BitVec.ofNat 64 0, BitVec.ofNat 64 0] [BitVec.ofNat 64 12093750333438889188, BitVec.ofNat 64 1] = some [BitVec.ofNat 64 0] := by compute
example : Spec.ivdot_sat_ 8 [BitVec.ofNat 8 128, BitVec.ofNat 8 0, BitVec.ofNat 8 1, BitVec.ofNat 8 127, BitVec.ofNat 8 0] [BitVec.ofNat 8 1, BitVec.ofNat 8 0, BitVec.ofNat 8 128] = none := by compute
example : Spec.ivdot_sat_ 0 [BitVec.ofNat 0 0] [BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0] = none := by compute
example : Spec.ivdot_sat_ 1 [BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0] [] = none := by compute
example : Spec.ivdot_sat_ 0 [BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0] [BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0] = none := by compute
example : Spec.ivdot_sat_ 8 [BitVec.ofNat 8 0, BitVec.ofNat 8 128] [BitVec.ofNat 8 61, BitVec.ofNat 8 0, BitVec.ofNat 8 127] = none := by compute
example : Spec.ivdot_sat_ 64 [] [BitVec.ofNat 64 18446744073709551615] = none := by compute
example : Spec.ivdot_sat_ 33 [BitVec.ofNat 33 4294967296, BitVec.ofNat 33 8589934591, BitVec.ofNat 33 1] [BitVec.ofNat 33 7664579239, BitVec.ofNat 33 0, BitVec.ofNat 33 1, BitVec.ofNat 33 4294967295, BitVec.ofNat 33 1, BitVec.ofNat 33 4294967296, BitVec.ofNat 33 0, BitVec.ofNat 33 4294967296, BitVec.ofNat 33 3448855916, BitVec.ofNat 33 4294967295, BitVec.ofNat 33 8110338431, BitVec.ofNat 33 8589934591, BitVec.ofNat 33 8589934591, BitVec.ofNat 33 4294967295, BitVec.ofNat 33 8589934591, BitVec.ofNat 33 0] = none := by compute
example : Spec.ivdot_sat_ 1 [] [BitVec.ofNat 1 1] = none := by compute
example : Spec.ivdot_sat_ 32 [BitVec.ofNat 32 0, BitVec.ofNat 32 0, BitVec.ofNat 32 1, BitVec.ofNat 32 2147483648, BitVec.ofNat 32 4294967295, BitVec.ofNat 32 305308234, BitVec.ofNat 32 4128216776, BitVec.ofNat 32 189468233, BitVec.ofNat 32 4294967295, BitVec.ofNat 32 2147483648, BitVec.ofNat 32 1747274476, BitVec.ofNat 32 4268448761, BitVec.ofNat 32 2147483647, BitVec.ofNat 32 1900726195, BitVec.ofNat 32 2147483648, BitVec.ofNat 32 1] [BitVec.ofNat 32 4294967295, BitVec.ofNat 32 4294967295] = none := by compute
example : Spec.ivdot_sat_ 16 [BitVec.ofNat 16 0, BitVec.ofNat 16 0, BitVec.ofNat 16 32767] [] = none := by compute
example : Spec.ivdot_sat_ 7 [BitVec.ofNat 7 0, BitVec.ofNat 7 63] [] = none := by compute
example : Spec.ivdot_sat_ 8 [] [] = some [] := by compute
example : Spec.ivdot_sat_ 1 [] [BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1] = none := by compute
example : Spec.ivdot_sat_ 16 [BitVec.ofNat 16 32767, BitVec.ofNat 16 1, BitVec.ofNat 16 0, BitVec.ofNat 16 65535, BitVec.ofNat 16 50078, BitVec.ofNat 16 1, BitVec.ofNat 16 65535, BitVec.ofNat 16 65535, BitVec.ofNat 16 32767, BitVec.ofNat 16 32768, BitVec.ofNat 16 13504, BitVec.ofNat 16 21854, BitVec.ofNat 16 37049, BitVec.ofNat 16 32767, BitVec.ofNat 16 32767, BitVec.ofNat 16 32768] [BitVec.ofNat 16 1, BitVec.ofNat 16 1] = none := by compute
example : Spec.ivdot_sat_ 33 [BitVec.ofNat 33 7097119504] [BitVec.ofNat 33 4294967295] = none := by compute
example : Spec.ivdot_sat_ 64 [BitVec.ofNat 64 18446744073709551615, BitVec.ofNat 64 0] [] = none := by compute
example : Spec.ivdot_sat_ 1 [BitVec.ofNat 1 0] [BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0] = none := by compute
example : Spec.ivdot_sat_ 33 [] [BitVec.ofNat 33 8589934591, BitVec.ofNat 33 8589934591, BitVec.ofNat 33 8589934591] = none := by compute
example : Spec.ivdot_sat_ 0 [BitVec.ofNat 0 0, BitVec.ofNat 0 0] [BitVec.ofNat 0 0, BitVec.ofNat 0 0] = none := by compute
example : Spec.ivdot_sat_ 128 [BitVec.ofNat 128 170141183460469231731687303715884105727] [BitVec.ofNat 128 1, BitVec.ofNat 128 170141183460469231731687303715884105728, BitVec.ofNat 128 1, BitVec.ofNat 128 64198856469274285033586204958974402152, BitVec.ofNat 128 1, BitVec.ofNat 128 22480022733999391973033623205527298059, BitVec.ofNat 128 170141183460469231731687303715884105728, BitVec.ofNat 128 170141183460469231731687303715884105727, BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 163713283251483266168761346023372499392, BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 73491485401976169170884875228968394640, BitVec.ofNat 128 0, BitVec.ofNat 128 0, BitVec.ofNat 128 340282366920938463463374607431768211455] = none := by compute
example : Spec.ivdot_sat_ 128 [BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 170141183460469231731687303715884105728] [] = none := by compute
example : Spec.ivdot_sat_ 8 [BitVec.ofNat 8 0, BitVec.ofNat 8 1, BitVec.ofNat 8 131] [BitVec.ofNat 8 1, BitVec.ofNat 8 127] = none := by compute
example : Spec.ivdot_sat_ 8 [BitVec.ofNat 8 255] [BitVec.ofNat 8 45] = none := by compute
example : Spec.ivdot_sat_ 7 [BitVec.ofNat 7 127, BitVec.ofNat 7 64, BitVec.ofNat 7 127] [] = none := by compute
example : Spec.ivdot_sat_ 128 [BitVec.ofNat 128 170141183460469231731687303715884105728, BitVec.ofNat 128 170141183460469231731687303715884105727, BitVec.ofNat 128 170141183460469231731687303715884105728, BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 170141183460469231731687303715884105728, BitVec.ofNat 128 338786795011288111513936543649566582177, BitVec.ofNat 128 1, BitVec.ofNat 128 340282366920938463463374607431768211455, BitVec.ofNat 128 0, BitVec.ofNat 128 170141183460469231731687303715884105727, BitVec.ofNat 128 1, BitVec.ofNat 128 170141183460469231731687303715884105728, BitVec.ofNat 128 170141183460469231731687303715884105728, BitVec.ofNat 128 1, BitVec.ofNat 128 170141183460469231731687303715884105727, BitVec.ofNat 128 170141183460469231731687303715884105727] [BitVec.ofNat 128 170141183460469231731687303715884105727, BitVec.ofNat 128 96348961225742281739537946398563555495] = none := by compute
example : Spec.ivdot_sat_ 8 [BitVec.ofNat 8 255, BitVec.ofNat 8 0, BitVec.ofNat 8 255, BitVec.ofNat 8 99, BitVec.ofNat 8 217] [BitVec.ofNat 8 120, BitVec.ofNat 8 128] = none := by compute
example : Spec.ivdot_sat_ 7 [] [BitVec.ofNat 7 0, BitVec.ofNat 7 0] = none := by compute
example : Spec.ivdot_sat_ 2 [] [BitVec.ofNat 2 1] = none := by compute
example : Spec.ivdot_sat_ 2 [BitVec.ofNat 2 0, BitVec.ofNat 2 1, BitVec.ofNat 2 2] [BitVec.ofNat 2 2] = none := by compute
example : Spec.ivdot_sat_ 2 [BitVec.ofNat 2 2] [BitVec.ofNat 2 3] = none := by compute
example : Spec.ivdot_sat_ 8 [] [BitVec.ofNat 8 0] = none := by compute
example : Spec.ivdot_sat_ 0 [BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0, BitVec.ofNat 0 0] [BitVec.ofNat 0 0] = none := by compute

end Wasm
