import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.iconcat_ NumType.I64 128 (BitVec.ofNat 64 9223372036854775807) (BitVec.ofNat 64 9223372036854775807) = some (BitVec.ofNat 128 170141183460469231722463931679029329919) := by compute
example : Spec.iconcat_ NumType.I64 8 (BitVec.ofNat 64 17468063093629391384) (BitVec.ofNat 64 14840099693049133015) = none := by compute
example : Spec.iconcat_ NumType.F64 32 (fN.POS (FNMag.NORM 4503599625273344 (30 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.I32 1 (BitVec.ofNat 32 2147483647) (BitVec.ofNat 32 2147483648) = none := by compute
example : Spec.iconcat_ NumType.I32 64 (BitVec.ofNat 32 0) (BitVec.ofNat 32 2147483647) = some (BitVec.ofNat 64 9223372032559808512) := by compute
example : Spec.iconcat_ NumType.I64 1 (BitVec.ofNat 64 1) (BitVec.ofNat 64 18446744073709551615) = none := by compute
example : Spec.iconcat_ NumType.F32 7 (fN.POS (FNMag.NORM 8257536 (5 : Int) (by decide +kernel))) (fN.POS FNMag.INF) = none := by compute
example : Spec.iconcat_ NumType.I32 64 (BitVec.ofNat 32 915801658) (BitVec.ofNat 32 2147483648) = some (BitVec.ofNat 64 9223372037770577466) := by compute
example : Spec.iconcat_ NumType.F64 0 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.I32 0 (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 4294967295) = none := by compute
example : Spec.iconcat_ NumType.F32 32 (fN.POS (FNMag.NORM 0 (32 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 1 (31 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.I64 128 (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 9223372036854775808) = some (BitVec.ofNat 128 170141183460469231750134047789593657343) := by compute
example : Spec.iconcat_ NumType.F64 32 (fN.NEG (FNMag.NORM 0 (32 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.I64 0 (BitVec.ofNat 64 0) (BitVec.ofNat 64 1) = none := by compute
example : Spec.iconcat_ NumType.I64 32 (BitVec.ofNat 64 9223372036854775808) (BitVec.ofNat 64 9223372036854775807) = none := by compute
example : Spec.iconcat_ NumType.I32 64 (BitVec.ofNat 32 1) (BitVec.ofNat 32 1) = some (BitVec.ofNat 64 4294967297) := by compute
example : Spec.iconcat_ NumType.F64 16 (fN.NEG (FNMag.NORM 4503462188417024 (15 : Int) (by decide +kernel))) (fN.NEG FNMag.INF) = none := by compute
example : Spec.iconcat_ NumType.I32 32 (BitVec.ofNat 32 2147483648) (BitVec.ofNat 32 4137466104) = some (BitVec.ofNat 32 4137466104) := by compute
example : Spec.iconcat_ NumType.F64 8 (fN.POS (FNMag.NORM 0 (8 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 16 (fN.POS FNMag.INF) (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 16 (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 8 (fN.POS (FNMag.NORM 1884215978478919 (4 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 0 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.I32 0 (BitVec.ofNat 32 1) (BitVec.ofNat 32 0) = none := by compute
example : Spec.iconcat_ NumType.F64 32 (fN.NEG (FNMag.NORM 4503599625273344 (30 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 128 (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 32 (fN.POS (FNMag.NORM 1485803 (-93) (by decide +kernel))) (fN.NEG (FNMag.NORM 8388607 (31 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 64 (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 16 (fN.NEG (FNMag.NORM 4503462188417024 (14 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 137438953472 (15 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 32 (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 16 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 2 (fN.NEG (FNMag.NORM 1898128921073060 (-3) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 64 (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 32 (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 64 (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 128 (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 0 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.I32 128 (BitVec.ofNat 32 2147483648) (BitVec.ofNat 32 3022721127) = some (BitVec.ofNat 128 12982488387540746240) := by compute
example : Spec.iconcat_ NumType.F32 1 (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 128 (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 32 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 1 (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 128 (fN.NEG (FNMag.NORM 1 (127 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 1 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 6521532 (32 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 32 (fN.NEG (FNMag.NORM 0 (31 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 7 (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (7 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 33 (fN.POS (FNMag.NORM 0 (32 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 524288 (32 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 16 (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (16 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 32 (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 0 (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 128 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 1 (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) (fN.POS FNMag.INF) = none := by compute
example : Spec.iconcat_ NumType.F64 0 (fN.NEG FNMag.INF) (fN.NEG (FNMag.NORM 3090413689314133 (1020 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 128 (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 128 (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 4503599627370495 (127 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 16 (fN.POS (FNMag.NORM 4503324749463552 (14 : Int) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 8 (fN.NEG (FNMag.NORM 8323072 (6 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (7 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 8 (fN.NEG (FNMag.NORM 0 (8 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 64 (fN.NEG (FNMag.NORM 4503599627370495 (62 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 32 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 1048576 (31 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 33 (fN.NEG (FNMag.NORM 1 (32 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 1 (fN.POS FNMag.INF) (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 1 (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 16 (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 4503530907893760 (15 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 128 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 128 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 32 (fN.POS (FNMag.NORM 1048576 (31 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 4503599625273344 (30 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 128 (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 128 (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 16 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 1 (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 32 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 32 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 64 (fN.POS (FNMag.NORM 1 (63 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 128 (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 128 (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 33 (fN.POS (FNMag.NORM 1 (32 : Int) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 16 (fN.NEG (FNMag.NORM 8388096 (14 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 128 (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 32 (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 1 (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 0 (fN.NEG FNMag.INF) (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 8 (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (8 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 1 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.POS (FNMag.NORM 4950555 (0 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 128 (fN.NEG (FNMag.NORM 2260495 (-4) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 1 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 2 (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 32 (fN.NEG (FNMag.NORM 8388607 (31 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 32 (fN.POS (FNMag.NORM 4503599625273344 (31 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 1 (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 64 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 64 (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) (fN.NEG (FNMag.NORM 1 (63 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 1 (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 16 (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 1 (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 8 (fN.NEG (FNMag.NORM 4433230883192832 (6 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 64 (fN.NEG (FNMag.NORM 8388607 (62 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 8 (fN.NEG (FNMag.NORM 17592186044416 (7 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 0 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 0 (fN.POS (FNMag.NAN 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 64 (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 64 (fN.POS (FNMag.NORM 8388607 (62 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 8388607 (62 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 16 (fN.POS (FNMag.NORM 8388352 (15 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 7638331 (-62) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 8 (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (8 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 32 (fN.NEG (FNMag.NORM 0 (31 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 1 (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 32 (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 128 (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (127 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 1 (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 0 (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 16 (fN.POS (FNMag.NORM 2617947962785335 (-4) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (15 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 32 (fN.NEG (FNMag.NORM 1 (31 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (31 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 2 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 32 (fN.NEG (FNMag.NORM 4503599626321920 (31 : Int) (by decide +kernel))) (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 128 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) (fN.POS (FNMag.NORM 1178998439316574 (255 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 8 (fN.NEG (FNMag.NORM 8323072 (7 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 8323072 (7 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 1 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 1 (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 2 (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 128 (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 8 (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) (fN.POS (FNMag.NORM 4468415255281664 (7 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 1 (fN.POS (FNMag.NAN 1 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 16 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 16 (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 4503462188417024 (14 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 1 (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 8 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) (fN.POS (FNMag.NORM 4433230883192832 (6 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 128 (fN.POS (FNMag.NORM 4503599627370495 (127 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 1 (127 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 0 (fN.NEG (FNMag.NORM 4123365 (-4) (by decide +kernel))) (fN.NEG FNMag.INF) = none := by compute
example : Spec.iconcat_ NumType.F64 1 (fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 8 (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) (fN.POS (FNMag.NORM 32768 (7 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 16 (fN.NEG FNMag.INF) (fN.NEG (FNMag.NORM 8388352 (14 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 0 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 64 (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) (fN.POS (FNMag.NORM 8388607 (63 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 128 (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) (fN.NEG (FNMag.NORM 4503599627370495 (127 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 0 (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 8 (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) (fN.POS (FNMag.NORM 3432384688165095 (0 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 1 (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 64 (fN.POS (FNMag.NORM 1 (63 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 1 (63 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 33 (fN.NEG (FNMag.NORM 0 (33 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 0 (33 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 8 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) (fN.POS (FNMag.NORM 8257536 (6 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 2 (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 128 (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 4503599627370495 (126 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 8 (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) (fN.POS (FNMag.NORM 4468415255281664 (6 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 128 (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 1960227 (-32) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F64 128 (fN.NEG (FNMag.NAN 1 (by decide +kernel))) (fN.NEG (FNMag.NORM 4503599627370495 (126 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 1 (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 32 (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) (fN.POS (FNMag.NORM 8388607 (31 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 8 (fN.NEG (FNMag.NORM 8257536 (6 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 65536 (7 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 64 (fN.POS (FNMag.NORM 0 (63 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 6097463 (-2) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 8 (fN.POS (FNMag.NORM 8355840 (7 : Int) (by decide +kernel))) (fN.NEG (FNMag.NORM 8323072 (6 : Int) (by decide +kernel))) = none := by compute
example : Spec.iconcat_ NumType.F32 8 (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) (fN.POS (FNMag.NORM 8323072 (6 : Int) (by decide +kernel))) = none := by compute
example : Spec.ictz_ 1 (BitVec.ofNat 1 0) = some (BitVec.ofNat 1 1) := by compute
example : Spec.ictz_ 128 (BitVec.ofNat 128 38746347682485713370488564557436430739) = some (BitVec.ofNat 128 0) := by compute
example : Spec.ictz_ 16 (BitVec.ofNat 16 65535) = some (BitVec.ofNat 16 0) := by compute
example : Spec.ictz_ 64 (BitVec.ofNat 64 0) = some (BitVec.ofNat 64 64) := by compute
example : Spec.ictz_ 128 (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 128 127) := by compute
example : Spec.ictz_ 64 (BitVec.ofNat 64 9223372036854775807) = some (BitVec.ofNat 64 0) := by compute
example : Spec.ictz_ 16 (BitVec.ofNat 16 1) = some (BitVec.ofNat 16 0) := by compute
example : Spec.ictz_ 16 (BitVec.ofNat 16 0) = some (BitVec.ofNat 16 16) := by compute
example : Spec.ictz_ 32 (BitVec.ofNat 32 1322724800) = some (BitVec.ofNat 32 6) := by compute
example : Spec.ictz_ 2 (BitVec.ofNat 2 0) = some (BitVec.ofNat 2 2) := by compute
example : Spec.ictz_ 0 (BitVec.ofNat 0 0) = some (BitVec.ofNat 0 0) := by compute
example : Spec.ictz_ 8 (BitVec.ofNat 8 0) = some (BitVec.ofNat 8 8) := by compute
example : Spec.ictz_ 33 (BitVec.ofNat 33 5259521611) = some (BitVec.ofNat 33 0) := by compute
example : Spec.ictz_ 8 (BitVec.ofNat 8 128) = some (BitVec.ofNat 8 7) := by compute
example : Spec.ictz_ 32 (BitVec.ofNat 32 1) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ictz_ 32 (BitVec.ofNat 32 4294967295) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ictz_ 64 (BitVec.ofNat 64 18446744073709551615) = some (BitVec.ofNat 64 0) := by compute
example : Spec.ictz_ 8 (BitVec.ofNat 8 127) = some (BitVec.ofNat 8 0) := by compute
example : Spec.ictz_ 2 (BitVec.ofNat 2 1) = some (BitVec.ofNat 2 0) := by compute
example : Spec.ictz_ 1 (BitVec.ofNat 1 1) = some (BitVec.ofNat 1 0) := by compute
example : Spec.ictz_ 32 (BitVec.ofNat 32 2147483648) = some (BitVec.ofNat 32 31) := by compute
example : Spec.ictz_ 16 (BitVec.ofNat 16 32767) = some (BitVec.ofNat 16 0) := by compute
example : Spec.ictz_ 16 (BitVec.ofNat 16 7959) = some (BitVec.ofNat 16 0) := by compute
example : Spec.ictz_ 64 (BitVec.ofNat 64 1) = some (BitVec.ofNat 64 0) := by compute
example : Spec.ictz_ 32 (BitVec.ofNat 32 2147483647) = some (BitVec.ofNat 32 0) := by compute
example : Spec.ictz_ 16 (BitVec.ofNat 16 32768) = some (BitVec.ofNat 16 15) := by compute
example : Spec.ictz_ 32 (BitVec.ofNat 32 0) = some (BitVec.ofNat 32 32) := by compute
example : Spec.ictz_ 8 (BitVec.ofNat 8 255) = some (BitVec.ofNat 8 0) := by compute
example : Spec.ictz_ 128 (BitVec.ofNat 128 1) = some (BitVec.ofNat 128 0) := by compute
example : Spec.ictz_ 128 (BitVec.ofNat 128 0) = some (BitVec.ofNat 128 128) := by compute
example : Spec.ictz_ 64 (BitVec.ofNat 64 8251986673294429488) = some (BitVec.ofNat 64 4) := by compute
example : Spec.ictz_ 64 (BitVec.ofNat 64 9223372036854775808) = some (BitVec.ofNat 64 63) := by compute
example : Spec.ictz_ 33 (BitVec.ofNat 33 0) = some (BitVec.ofNat 33 33) := by compute
example : Spec.ictz_ 33 (BitVec.ofNat 33 8589934591) = some (BitVec.ofNat 33 0) := by compute
example : Spec.ictz_ 33 (BitVec.ofNat 33 1) = some (BitVec.ofNat 33 0) := by compute
example : Spec.ictz_ 128 (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 128 0) := by compute
example : Spec.ictz_ 8 (BitVec.ofNat 8 219) = some (BitVec.ofNat 8 0) := by compute
example : Spec.ictz_ 128 (BitVec.ofNat 128 340282366920938463463374607431768211455) = some (BitVec.ofNat 128 0) := by compute
example : Spec.ictz_ 8 (BitVec.ofNat 8 1) = some (BitVec.ofNat 8 0) := by compute
example : Spec.ictz_ 7 (BitVec.ofNat 7 1) = some (BitVec.ofNat 7 0) := by compute
example : Spec.ictz_ 2 (BitVec.ofNat 2 3) = some (BitVec.ofNat 2 0) := by compute

end Wasm
