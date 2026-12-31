import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.inv_fbytes_ 32 [UInt8.ofNat 255, UInt8.ofNat 1, UInt8.ofNat 0, UInt8.ofNat 255] = some (fN.NEG (FNMag.NORM 511 (127 : Int) (by decide +kernel))) := by compute
example : Spec.inv_fmagbits_ 64 4503599627370495 2048 = none := by compute
example : Spec.inv_fmagbits_ 16 0 0 = none := by compute
example : Spec.inv_fmagbits_ 32 0 2 = some (FNMag.SUBNORM 2 (by decide +kernel)) := by compute
example : Spec.inv_fmagbits_ 16 65536 1 = none := by compute
example : Spec.inv_fmagbits_ 32 2147483647 31 = none := by compute
example : Spec.inv_fmagbits_ 32 33 8388607 = some (FNMag.NORM 8388607 (-94) (by decide +kernel)) := by compute
example : Spec.inv_fmagbits_ 64 2046 9223372036854775808 = none := by compute
example : Spec.inv_fmagbits_ 64 18446744073709551615 8 = none := by compute
example : Spec.inv_fmagbits_ 64 2047 9223372036854775807 = none := by compute
example : Spec.inv_fmagbits_ 64 9223372036854775808 18446744073709551616 = none := by compute
example : Spec.inv_fmagbits_ 16 2 65535 = none := by compute
example : Spec.inv_fmagbits_ 16 1 2 = none := by compute
example : Spec.inv_fmagbits_ 32 31 255 = some (FNMag.NORM 255 (-96) (by decide +kernel)) := by compute
example : Spec.inv_fmagbits_ 32 256 16777216 = none := by compute
example : Spec.inv_fmagbits_ 64 2047 4503599627370496 = none := by compute
example : Spec.inv_fmagbits_ 32 16777216 16777215 = none := by compute
example : Spec.inv_fmagbits_ 32 255 4294967295 = none := by compute
example : Spec.inv_fmagbits_ 64 2047 1 = some (FNMag.NAN 1 (by decide +kernel)) := by compute
example : Spec.inv_fmagbits_ 16 2 0 = none := by compute
example : Spec.inv_fmagbits_ 32 16777215 0 = none := by compute
example : Spec.inv_fmagbits_ 32 255 0 = some FNMag.INF := by compute
example : Spec.inv_fsize 63 = none := by compute
example : Spec.inv_fsize 32 = some Fnn.F32 := by compute
example : Spec.inv_fsize 2 = none := by compute
example : Spec.inv_fsize 65 = none := by compute
example : Spec.inv_fsize 31 = none := by compute
example : Spec.inv_fsize 64 = some Fnn.F64 := by compute
example : Spec.inv_fsize 0 = none := by compute
example : Spec.inv_fsize 1 = none := by compute
example : Spec.inv_fsize 3 = none := by compute
example : Spec.inv_ibits_ 32 [BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0] = none := by compute
example : Spec.inv_ibits_ 0 [BitVec.ofNat 1 1] = none := by compute
example : Spec.inv_ibits_ 8 [BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1] = none := by compute
example : Spec.inv_ibits_ 1 [] = none := by compute
example : Spec.inv_ibits_ 64 [BitVec.ofNat 1 0] = none := by compute
example : Spec.inv_ibits_ 15 [BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1] = some (BitVec.ofNat 15 20973) := by compute
example : Spec.inv_ibits_ 1 [BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1] = none := by compute
example : Spec.inv_ibits_ 32 [BitVec.ofNat 1 1, BitVec.ofNat 1 0] = none := by compute
example : Spec.inv_ibits_ 128 [BitVec.ofNat 1 1, BitVec.ofNat 1 1] = none := by compute
example : Spec.inv_ibits_ 0 [] = some (BitVec.ofNat 0 0) := by compute
example : Spec.inv_ibits_ 16 [BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0] = none := by compute
example : Spec.inv_ibits_ 32 [BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0] = some (BitVec.ofNat 32 1643765988) := by compute
example : Spec.inv_ibits_ 64 [BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0] = some (BitVec.ofNat 64 5056111748214209682) := by compute
example : Spec.inv_ibits_ 8 [BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1] = some (BitVec.ofNat 8 217) := by compute
example : Spec.inv_ibits_ 64 [BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0] = none := by compute
example : Spec.inv_ibits_ 33 [BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0] = some (BitVec.ofNat 33 4009764736) := by compute
example : Spec.inv_ibytes_ 32 [] = none := by compute
example : Spec.inv_ibytes_ 1 [UInt8.ofNat 127, UInt8.ofNat 128] = none := by compute
example : Spec.inv_ibytes_ 0 [UInt8.ofNat 0] = none := by compute
example : Spec.inv_ibytes_ 1 [UInt8.ofNat 0, UInt8.ofNat 255, UInt8.ofNat 0] = none := by compute
example : Spec.inv_ibytes_ 64 [UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 0, UInt8.ofNat 255, UInt8.ofNat 241, UInt8.ofNat 255, UInt8.ofNat 127, UInt8.ofNat 128] = some (BitVec.ofNat 64 9259400773727485951) := by compute
example : Spec.inv_ibytes_ 128 [UInt8.ofNat 214, UInt8.ofNat 128, UInt8.ofNat 255, UInt8.ofNat 127, UInt8.ofNat 128, UInt8.ofNat 255, UInt8.ofNat 0, UInt8.ofNat 126, UInt8.ofNat 1, UInt8.ofNat 127, UInt8.ofNat 255, UInt8.ofNat 127, UInt8.ofNat 255, UInt8.ofNat 46, UInt8.ofNat 255, UInt8.ofNat 255] = some (BitVec.ofNat 128 340278127857716609849373825325101711574) := by compute
example : Spec.inv_ibytes_ 2 [UInt8.ofNat 128, UInt8.ofNat 127, UInt8.ofNat 128] = none := by compute
example : Spec.inv_ibytes_ 16 [] = none := by compute
example : Spec.inv_ibytes_ 16 [UInt8.ofNat 0, UInt8.ofNat 255] = some (BitVec.ofNat 16 65280) := by compute
example : Spec.inv_ibytes_ 32 [UInt8.ofNat 1, UInt8.ofNat 1, UInt8.ofNat 255, UInt8.ofNat 0] = some (BitVec.ofNat 32 16711937) := by compute
example : Spec.inv_ibytes_ 8 [UInt8.ofNat 255] = some (BitVec.ofNat 8 255) := by compute
example : Spec.inv_isize 32 = some AddrType.I32 := by compute
example : Spec.inv_isize 64 = some AddrType.I64 := by compute
example : Spec.inv_isize 63 = none := by compute
example : Spec.inv_isize 31 = none := by compute
example : Spec.inv_isize 8 = none := by compute
example : Spec.inv_isize 2 = none := by compute
example : Spec.inv_isize 1 = none := by compute
example : Spec.inv_isize 0 = none := by compute
example : Spec.inv_jsize 15 = none := by compute
example : Spec.inv_jsize 8 = some Jnn.I8 := by compute
example : Spec.inv_jsize 64 = some Jnn.I64 := by compute
example : Spec.inv_jsize 17 = none := by compute
example : Spec.inv_jsize 16 = some Jnn.I16 := by compute
example : Spec.inv_jsize 0 = none := by compute
example : Spec.inv_jsize 32 = some Jnn.I32 := by compute
example : Spec.inv_jsize 2 = none := by compute
example : Spec.inv_jsize 31 = none := by compute
example : Spec.inv_jsize 63 = none := by compute
example : Spec.inv_jsize 7 = none := by compute
example : Spec.inv_jsize 100 = none := by compute
example : Spec.inv_jsize 1 = none := by compute
example : Spec.inv_jsizenn 15 = none := by compute
example : Spec.inv_jsizenn 7 = none := by compute
example : Spec.inv_jsizenn 0 = none := by compute
example : Spec.inv_jsizenn 8 = some Jnn.I8 := by compute
example : Spec.inv_jsizenn 2 = none := by compute
example : Spec.inv_jsizenn 1 = none := by compute
example : Spec.inv_jsizenn 16 = some Jnn.I16 := by compute
example : Spec.inv_jsizenn 33 = none := by compute
example : Spec.inv_lanes_ (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) [BitVec.ofNat 8 174] = none := by compute
example : Spec.inv_lanes_ (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) [] = none := by compute
example : Spec.inv_lanes_ (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) [] = none := by compute
example : Spec.inv_lanes_ (Shape.X LaneType.I64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) [BitVec.ofNat 64 7629339915587788199, BitVec.ofNat 64 1] = some (BitVec.ofNat 128 26076083989297339815) := by compute
example : Spec.inv_lanes_ (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) [BitVec.ofNat 32 2147483647, BitVec.ofNat 32 4294967295, BitVec.ofNat 32 2147483647] = none := by compute
example : Spec.inv_lanes_ (Shape.X LaneType.I64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) [BitVec.ofNat 64 1, BitVec.ofNat 64 1, BitVec.ofNat 64 17410224583462929402] = none := by compute
example : Spec.inv_lanes_ (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) [fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))] = none := by compute
example : Spec.inv_lanes_ (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) [fN.NEG (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel)), fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel)), fN.POS (FNMag.SUBNORM 0 (by decide +kernel)), fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel)), fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel)), fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel)), fN.POS FNMag.INF, fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel)), fN.POS (FNMag.SUBNORM 1 (by decide +kernel))] = none := by compute
example : Spec.inv_lanes_ (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) [BitVec.ofNat 32 0] = none := by compute
example : Spec.inv_lanes_ (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) [fN.POS (FNMag.SUBNORM 1 (by decide +kernel))] = none := by compute
example : Spec.inv_lanes_ (Shape.X LaneType.I64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) [BitVec.ofNat 64 0, BitVec.ofNat 64 18446744073709551615, BitVec.ofNat 64 9223372036854775808, BitVec.ofNat 64 12801462115504058392, BitVec.ofNat 64 9223372036854775808, BitVec.ofNat 64 18446744073709551615, BitVec.ofNat 64 9223372036854775807, BitVec.ofNat 64 18446744073709551615, BitVec.ofNat 64 9223372036854775808, BitVec.ofNat 64 13006746106442352306, BitVec.ofNat 64 9223372036854775807, BitVec.ofNat 64 9223372036854775808, BitVec.ofNat 64 9223372036854775808, BitVec.ofNat 64 18446744073709551615, BitVec.ofNat 64 9223372036854775807, BitVec.ofNat 64 1] = none := by compute
example : Spec.inv_lanes_ (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) [BitVec.ofNat 8 89, BitVec.ofNat 8 128, BitVec.ofNat 8 1] = none := by compute
example : Spec.inv_lanes_ (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) [fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel)), fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel)), fN.POS FNMag.INF] = none := by compute
example : Spec.inv_lanes_ (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) [fN.POS (FNMag.NAN 4194304 (by decide +kernel))] = none := by compute
example : Spec.inv_lanes_ (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) [BitVec.ofNat 8 6, BitVec.ofNat 8 1, BitVec.ofNat 8 128, BitVec.ofNat 8 127, BitVec.ofNat 8 0, BitVec.ofNat 8 255, BitVec.ofNat 8 0, BitVec.ofNat 8 0, BitVec.ofNat 8 128, BitVec.ofNat 8 128, BitVec.ofNat 8 128, BitVec.ofNat 8 1, BitVec.ofNat 8 1, BitVec.ofNat 8 128, BitVec.ofNat 8 0, BitVec.ofNat 8 255] = some (BitVec.ofNat 128 338955735153275811857374749943297736966) := by compute
example : Spec.inv_lanes_ (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) [BitVec.ofNat 16 63245] = none := by compute
example : Spec.inv_lanes_ (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) [fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))] = none := by compute
example : Spec.inv_lanes_ (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) [BitVec.ofNat 16 32768, BitVec.ofNat 16 32768] = none := by compute
example : Spec.inv_lanes_ (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) [fN.NEG (FNMag.NAN 1 (by decide +kernel)), fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))] = none := by compute
example : Spec.inv_lanes_ (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) [fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel)), fN.NEG (FNMag.NORM 854357566815099 (-24) (by decide +kernel))] = some (BitVec.ofNat 128 253150616562672391890488902668941000704) := by compute
example : Spec.inv_lanes_ (Shape.X LaneType.I64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) [BitVec.ofNat 64 9223372036854775808] = none := by compute
example : Spec.inv_lanes_ (Shape.X LaneType.I64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) [] = none := by compute
example : Spec.inv_lanes_ (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) [BitVec.ofNat 32 4294967295, BitVec.ofNat 32 2147483648] = none := by compute
example : Spec.inv_lanes_ (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) [BitVec.ofNat 16 65535, BitVec.ofNat 16 65535, BitVec.ofNat 16 32768] = none := by compute
example : Spec.inv_lanes_ (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) [] = none := by compute
example : Spec.inv_lanes_ (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) [] = none := by compute
example : Spec.inv_lanes_ (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) [BitVec.ofNat 8 193, BitVec.ofNat 8 0] = none := by compute
example : Spec.inv_lanes_ (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) [fN.POS (FNMag.SUBNORM 1 (by decide +kernel)), fN.POS (FNMag.SUBNORM 1 (by decide +kernel))] = some (BitVec.ofNat 128 18446744073709551617) := by compute
example : Spec.inv_lanes_ (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) [fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel)), fN.POS (FNMag.NAN 4194305 (by decide +kernel)), fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))] = none := by compute
example : Spec.inv_lanes_ (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) [BitVec.ofNat 32 4039603083, BitVec.ofNat 32 0, BitVec.ofNat 32 1, BitVec.ofNat 32 1, BitVec.ofNat 32 1, BitVec.ofNat 32 4294967295, BitVec.ofNat 32 1, BitVec.ofNat 32 2147483648, BitVec.ofNat 32 2314841989, BitVec.ofNat 32 1, BitVec.ofNat 32 4294967295, BitVec.ofNat 32 685832981, BitVec.ofNat 32 1334044679, BitVec.ofNat 32 0, BitVec.ofNat 32 1, BitVec.ofNat 32 1264089664] = none := by compute
example : Spec.inv_lanes_ (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) [] = none := by compute
example : Spec.inv_lanes_ (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) [fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel)), fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))] = some (BitVec.ofNat 128 340240828546070184851569735497989226495) := by compute
example : Spec.inv_littleendian [UInt8.ofNat 1] = [BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1] := by compute
example : Spec.inv_littleendian [UInt8.ofNat 255] = [BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1] := by compute
example : Spec.inv_littleendian [UInt8.ofNat 1, UInt8.ofNat 255] = [BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1] := by compute
example : Spec.inv_littleendian [] = [] := by compute
example : Spec.inv_littleendian [UInt8.ofNat 69, UInt8.ofNat 128, UInt8.ofNat 128] = [BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1] := by compute
example : Spec.inv_littleendian [UInt8.ofNat 1, UInt8.ofNat 0] = [BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1] := by compute
example : Spec.inv_nbytes_ NumType.F32 [UInt8.ofNat 0, UInt8.ofNat 128, UInt8.ofNat 0, UInt8.ofNat 127] = some (fN.POS (FNMag.NORM 32768 (127 : Int) (by decide +kernel))) := by compute
example : Spec.inv_nbytes_ NumType.I64 [UInt8.ofNat 128, UInt8.ofNat 171, UInt8.ofNat 0] = none := by compute
example : Spec.inv_nbytes_ NumType.F64 [] = none := by compute
example : Spec.inv_nbytes_ NumType.I32 [UInt8.ofNat 1] = none := by compute
example : Spec.inv_nbytes_ NumType.F64 [UInt8.ofNat 0] = none := by compute
example : Spec.inv_nbytes_ NumType.I64 [UInt8.ofNat 1, UInt8.ofNat 127, UInt8.ofNat 1, UInt8.ofNat 0, UInt8.ofNat 127, UInt8.ofNat 255, UInt8.ofNat 128, UInt8.ofNat 127] = some (BitVec.ofNat 64 9187624160761839361) := by compute
example : Spec.inv_nbytes_ NumType.I32 [UInt8.ofNat 128, UInt8.ofNat 1, UInt8.ofNat 255, UInt8.ofNat 127, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 127, UInt8.ofNat 1, UInt8.ofNat 0] = none := by compute
example : Spec.inv_nbytes_ NumType.I32 [] = none := by compute
example : Spec.inv_nbytes_ NumType.I64 [UInt8.ofNat 1, UInt8.ofNat 75] = none := by compute
example : Spec.inv_nbytes_ NumType.I32 [UInt8.ofNat 1, UInt8.ofNat 128] = none := by compute
example : Spec.inv_nbytes_ NumType.F64 [UInt8.ofNat 128, UInt8.ofNat 1, UInt8.ofNat 93, UInt8.ofNat 0, UInt8.ofNat 127, UInt8.ofNat 37, UInt8.ofNat 1, UInt8.ofNat 127] = some (fN.POS (FNMag.NORM 322702373880192 (1009 : Int) (by decide +kernel))) := by compute
example : Spec.inv_signed_ 2 (-5) = none := by compute
example : Spec.inv_signed_ 16 (1 : Int) = some 1 := by compute
example : Spec.inv_signed_ 32 (-1) = some 4294967295 := by compute
example : Spec.inv_signed_ 64 (-9223372036854775808) = some 9223372036854775808 := by compute
example : Spec.inv_signed_ 64 (-9223372036854775809) = none := by compute
example : Spec.inv_signed_ 8 (0 : Int) = some 0 := by compute
example : Spec.inv_signed_ 0 (0 : Int) = none := by compute
example : Spec.inv_signed_ 1 (0 : Int) = some 0 := by compute
example : Spec.inv_signed_ 128 (-170141183460469231731687303715884105728) = some 170141183460469231731687303715884105728 := by compute
example : Spec.inv_signed_ 32 (4294967296 : Int) = none := by compute
example : Spec.inv_signed_ 16 (32767 : Int) = some 32767 := by compute
example : Spec.inv_signed_ 2 (1 : Int) = some 1 := by compute
example : Spec.inv_signed_ 8 (255 : Int) = none := by compute
example : Spec.inv_signed_ 33 (4294967296 : Int) = none := by compute
example : Spec.inv_vbytes_ VecType.V128 [UInt8.ofNat 255] = none := by compute

end Wasm
