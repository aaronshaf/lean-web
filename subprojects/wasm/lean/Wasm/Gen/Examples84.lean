import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.reinterpret__ NumType.F64 NumType.F32 (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F32 NumType.I64 (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F32 NumType.I64 (fN.NEG (FNMag.NORM 0 (63 : Int) (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F32 NumType.F32 (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) = some (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) := by compute
example : Spec.reinterpret__ NumType.F32 NumType.I64 (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F64 NumType.I64 (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) = some (BitVec.ofNat 64 18446744073709551615) := by compute
example : Spec.reinterpret__ NumType.F64 NumType.I64 (fN.NEG (FNMag.NORM 4503599627370495 (62 : Int) (by decide +kernel))) = some (BitVec.ofNat 64 14114281232179134463) := by compute
example : Spec.reinterpret__ NumType.F64 NumType.I32 (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F32 NumType.I64 (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F64 NumType.I32 (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = none := by compute
example : Spec.reinterpret__ NumType.F64 NumType.I64 (fN.NEG (FNMag.NORM 3938936984637587 (-2) (by decide +kernel))) = some (BitVec.ofNat 64 13825486193384689811) := by compute
example : Spec.reinterpret__ NumType.F32 NumType.F32 (fN.NEG (FNMag.NORM 7168241 (-16) (by decide +kernel))) = some (fN.NEG (FNMag.NORM 7168241 (-16) (by decide +kernel))) := by compute
example : Spec.reinterpret__ NumType.F64 NumType.I64 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some (BitVec.ofNat 64 13826050856027422720) := by compute
example : Spec.reinterpret__ NumType.F64 NumType.F32 (fN.NEG (FNMag.NORM 4503599626321920 (31 : Int) (by decide +kernel))) = none := by compute
example : Spec.relaxed2 (X := Nat) Choices.example_2 (Relaxed2.mk 1 (by decide +kernel)) 31 8 = some 8 := by compute
example : Spec.relaxed2 (X := Nat) Choices.example_3 (Relaxed2.mk 0 (by decide +kernel)) 2 2 = some 2 := by compute
example : Spec.relaxed2 (X := Nat) Choices.example_1 (Relaxed2.mk 1 (by decide +kernel)) 31 100 = some 31 := by compute
example : Spec.relaxed2 (X := Nat) Choices.example_4 (Relaxed2.mk 0 (by decide +kernel)) 1 0 = some 1 := by compute
example : Spec.relaxed2 (X := Nat) Choices.example_5 (Relaxed2.mk 0 (by decide +kernel)) 255 1 = some 255 := by compute
example : Spec.relaxed2 (X := Nat) Choices.example_3 (Relaxed2.mk 1 (by decide +kernel)) 0 0 = some 0 := by compute
example : Spec.relaxed4 (X := Nat) Choices.example_3 (Relaxed4.mk 1 (by decide +kernel)) 0 0 3 1 = some 0 := by compute
example : Spec.relaxed4 (X := Nat) Choices.example_4 (Relaxed4.mk 3 (by decide +kernel)) 1 255 2 0 = some 0 := by compute
example : Spec.relaxed4 (X := Nat) Choices.example_2 (Relaxed4.mk 2 (by decide +kernel)) 3 7 1 33 = some 1 := by compute
example : Spec.relaxed4 (X := Nat) Choices.example_5 (Relaxed4.mk 3 (by decide +kernel)) 2 1 0 2 = some 2 := by compute
example : Spec.relaxed4 (X := Nat) Choices.example_1 (Relaxed4.mk 0 (by decide +kernel)) 1 2 1 100 = some 1 := by compute
example : Spec.relaxed4 (X := Nat) Choices.example_1 (Relaxed4.mk 2 (by decide +kernel)) 2 1 1 8 = some 2 := by compute
example : Spec.relaxed4 (X := Nat) Choices.example_4 (Relaxed4.mk 3 (by decide +kernel)) 0 0 1 1 = some 1 := by compute
example : Spec.relaxed4 (X := Nat) Choices.example_2 (Relaxed4.mk 0 (by decide +kernel)) 8 2 0 8 = some 8 := by compute
example : Spec.relaxed4 (X := Nat) Choices.example_4 (Relaxed4.mk 1 (by decide +kernel)) 33 2 0 2 = some 2 := by compute
example : Spec.relaxed4 (X := Nat) Choices.example_2 (Relaxed4.mk 0 (by decide +kernel)) 8 3 31 2 = some 8 := by compute
example : Spec.relaxed_trunc__ Choices.example_4 32 32 Sx.U (fN.NEG (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some [BitVec.ofNat 32 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_2 64 8 Sx.U (fN.POS (FNMag.NORM 35184372088832 (7 : Int) (by decide +kernel))) = some [BitVec.ofNat 8 129] := by compute
example : Spec.relaxed_trunc__ Choices.example_5 64 16 Sx.S (fN.NEG (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some [BitVec.ofNat 16 65535] := by compute
example : Spec.relaxed_trunc__ Choices.example_1 64 128 Sx.S (fN.POS (FNMag.NORM 4503599627370495 (126 : Int) (by decide +kernel))) = some [BitVec.ofNat 128 170141183460469212842221372237303250944] := by compute
example : Spec.relaxed_trunc__ Choices.example_4 16 1 Sx.S (fN.NEG FNMag.INF) = some [BitVec.ofNat 1 1] := by compute
example : Spec.relaxed_trunc__ Choices.example_2 64 0 Sx.U (fN.POS (FNMag.NORM 972420425699388 (2 : Int) (by decide +kernel))) = some [BitVec.ofNat 0 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_3 16 0 Sx.U (fN.POS FNMag.INF) = some [BitVec.ofNat 0 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_2 32 64 Sx.S (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [BitVec.ofNat 64 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_3 64 2 Sx.U (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some [BitVec.ofNat 2 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_5 32 0 Sx.U (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some [BitVec.ofNat 0 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_3 16 0 Sx.S (fN.POS FNMag.INF) = none := by compute
example : Spec.relaxed_trunc__ Choices.example_2 16 0 Sx.S (fN.NEG FNMag.INF) = none := by compute
example : Spec.relaxed_trunc__ Choices.example_3 64 0 Sx.S (fN.NEG (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = none := by compute
example : Spec.relaxed_trunc__ Choices.example_4 32 64 Sx.U (fN.POS (FNMag.NORM 8388607 (63 : Int) (by decide +kernel))) = some [BitVec.ofNat 64 18446742974197923840] := by compute
example : Spec.relaxed_trunc__ Choices.example_4 64 0 Sx.U (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some [BitVec.ofNat 0 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_4 64 32 Sx.U (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some [BitVec.ofNat 32 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_1 32 1 Sx.S (fN.POS (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = some [BitVec.ofNat 1 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_3 64 1 Sx.U (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some [BitVec.ofNat 1 0, BitVec.ofNat 1 1] := by compute
example : Spec.relaxed_trunc__ Choices.example_5 32 8 Sx.S (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [BitVec.ofNat 8 255] := by compute
example : Spec.relaxed_trunc__ Choices.example_5 64 1 Sx.S (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some [BitVec.ofNat 1 0, BitVec.ofNat 1 1] := by compute
example : Spec.relaxed_trunc__ Choices.example_3 32 1 Sx.S (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some [BitVec.ofNat 1 1] := by compute
example : Spec.relaxed_trunc__ Choices.example_2 16 0 Sx.U (fN.NEG FNMag.INF) = some [BitVec.ofNat 0 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_2 32 1 Sx.S (fN.NEG (FNMag.NORM 0 (-126) (by decide +kernel))) = some [BitVec.ofNat 1 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_3 64 0 Sx.S (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = none := by compute
example : Spec.relaxed_trunc__ Choices.example_2 64 32 Sx.S (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [BitVec.ofNat 32 4294967294] := by compute
example : Spec.relaxed_trunc__ Choices.example_3 32 1 Sx.U (fN.NEG (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some [BitVec.ofNat 1 0, BitVec.ofNat 1 1] := by compute
example : Spec.relaxed_trunc__ Choices.example_2 64 128 Sx.S (fN.POS (FNMag.NORM 4503599627370495 (126 : Int) (by decide +kernel))) = some [BitVec.ofNat 128 170141183460469212842221372237303250944] := by compute
example : Spec.relaxed_trunc__ Choices.example_1 32 8 Sx.S (fN.POS (FNMag.NORM 2948378 (3 : Int) (by decide +kernel))) = some [BitVec.ofNat 8 10] := by compute
example : Spec.relaxed_trunc__ Choices.example_2 32 0 Sx.S (fN.POS (FNMag.NORM 0 (-126) (by decide +kernel))) = none := by compute
example : Spec.relaxed_trunc__ Choices.example_5 64 1 Sx.U (fN.NEG (FNMag.NAN 2251799813685249 (by decide +kernel))) = some [BitVec.ofNat 1 0, BitVec.ofNat 1 1] := by compute
example : Spec.relaxed_trunc__ Choices.example_3 64 8 Sx.S (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) = some [BitVec.ofNat 8 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_2 64 64 Sx.S (fN.POS (FNMag.NORM 2980881175592616 (0 : Int) (by decide +kernel))) = some [BitVec.ofNat 64 1] := by compute
example : Spec.relaxed_trunc__ Choices.example_3 32 1 Sx.U (fN.POS (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some [BitVec.ofNat 1 0, BitVec.ofNat 1 1] := by compute
example : Spec.relaxed_trunc__ Choices.example_1 32 0 Sx.U (fN.NEG (FNMag.NAN 4194305 (by decide +kernel))) = some [BitVec.ofNat 0 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_3 32 8 Sx.S (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [BitVec.ofNat 8 2] := by compute
example : Spec.relaxed_trunc__ Choices.example_2 32 0 Sx.U (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) = some [BitVec.ofNat 0 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_5 32 0 Sx.S (fN.NEG (FNMag.NORM 4194304 (1 : Int) (by decide +kernel))) = none := by compute
example : Spec.relaxed_trunc__ Choices.example_5 32 1 Sx.S (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) = some [BitVec.ofNat 1 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_1 32 128 Sx.S (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [BitVec.ofNat 128 340282366920938463463374607431768211455] := by compute
example : Spec.relaxed_trunc__ Choices.example_1 32 16 Sx.U (fN.POS (FNMag.NORM 8388352 (15 : Int) (by decide +kernel))) = some [BitVec.ofNat 16 65535] := by compute
example : Spec.relaxed_trunc__ Choices.example_1 32 1 Sx.U (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some [BitVec.ofNat 1 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_2 32 0 Sx.S (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some [BitVec.ofNat 0 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_3 32 64 Sx.U (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [BitVec.ofNat 64 1] := by compute
example : Spec.relaxed_trunc__ Choices.example_3 32 16 Sx.U (fN.POS (FNMag.NORM 256 (15 : Int) (by decide +kernel))) = some [BitVec.ofNat 16 32769] := by compute
example : Spec.relaxed_trunc__ Choices.example_5 32 8 Sx.U (fN.POS (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some [BitVec.ofNat 8 2] := by compute
example : Spec.relaxed_trunc__ Choices.example_2 64 2 Sx.S (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [BitVec.ofNat 2 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_4 32 128 Sx.S (fN.NEG (FNMag.SUBNORM 8388607 (by decide +kernel))) = some [BitVec.ofNat 128 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_4 32 1 Sx.S (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some [BitVec.ofNat 1 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_5 32 1 Sx.U (fN.NEG (FNMag.NORM 2097152 (1 : Int) (by decide +kernel))) = some [BitVec.ofNat 1 0, BitVec.ofNat 1 1] := by compute
example : Spec.relaxed_trunc__ Choices.example_3 32 7 Sx.S (fN.POS (FNMag.NORM 6468173 (4 : Int) (by decide +kernel))) = some [BitVec.ofNat 7 28] := by compute
example : Spec.relaxed_trunc__ Choices.example_1 64 1 Sx.U (fN.POS FNMag.INF) = some [BitVec.ofNat 1 1] := by compute
example : Spec.relaxed_trunc__ Choices.example_2 64 1 Sx.U (fN.POS (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some [BitVec.ofNat 1 1] := by compute
example : Spec.relaxed_trunc__ Choices.example_3 64 1 Sx.S (fN.POS (FNMag.NORM 2251799813685248 (0 : Int) (by decide +kernel))) = some [BitVec.ofNat 1 0, BitVec.ofNat 1 1] := by compute
example : Spec.relaxed_trunc__ Choices.example_5 32 128 Sx.U (fN.POS (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some [BitVec.ofNat 128 340282346638528859811704183484516925440] := by compute
example : Spec.relaxed_trunc__ Choices.example_3 32 0 Sx.S (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) = none := by compute
example : Spec.relaxed_trunc__ Choices.example_1 64 16 Sx.S (fN.NEG (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some [BitVec.ofNat 16 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_4 64 7 Sx.S (fN.NEG (FNMag.NORM 4433230883192832 (5 : Int) (by decide +kernel))) = some [BitVec.ofNat 7 65] := by compute
example : Spec.relaxed_trunc__ Choices.example_3 32 0 Sx.U (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some [BitVec.ofNat 0 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_5 64 128 Sx.S (fN.POS (FNMag.NORM 2251799813685248 (-1) (by decide +kernel))) = some [BitVec.ofNat 128 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_4 64 16 Sx.S (fN.NEG (FNMag.NORM 0 (15 : Int) (by decide +kernel))) = some [BitVec.ofNat 16 32768] := by compute
example : Spec.relaxed_trunc__ Choices.example_2 64 1 Sx.S (fN.NEG (FNMag.NORM 1125899906842624 (1 : Int) (by decide +kernel))) = some [BitVec.ofNat 1 1] := by compute
example : Spec.relaxed_trunc__ Choices.example_4 64 8 Sx.U (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some [BitVec.ofNat 8 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_4 64 1 Sx.S (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [BitVec.ofNat 1 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_4 64 8 Sx.U (fN.NEG (FNMag.NAN 4503599627370495 (by decide +kernel))) = some [BitVec.ofNat 8 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_3 64 128 Sx.U (fN.NEG (FNMag.NORM 0 (-1022) (by decide +kernel))) = some [BitVec.ofNat 128 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_3 64 1 Sx.S (fN.POS (FNMag.NAN 2251799813685248 (by decide +kernel))) = some [BitVec.ofNat 1 0, BitVec.ofNat 1 1] := by compute
example : Spec.relaxed_trunc__ Choices.example_3 64 1 Sx.S (fN.NEG FNMag.INF) = some [BitVec.ofNat 1 0, BitVec.ofNat 1 1] := by compute
example : Spec.relaxed_trunc__ Choices.example_2 32 8 Sx.U (fN.NEG (FNMag.NORM 65536 (7 : Int) (by decide +kernel))) = some [BitVec.ofNat 8 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_4 64 8 Sx.S (fN.POS (FNMag.NORM 4468415255281664 (7 : Int) (by decide +kernel))) = some [BitVec.ofNat 8 127] := by compute
example : Spec.relaxed_trunc__ Choices.example_1 64 1 Sx.U (fN.POS (FNMag.NAN 2251799813685249 (by decide +kernel))) = some [BitVec.ofNat 1 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_2 64 8 Sx.S (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) = some [BitVec.ofNat 8 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_3 64 16 Sx.S (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [BitVec.ofNat 16 1] := by compute
example : Spec.relaxed_trunc__ Choices.example_1 32 2 Sx.S (fN.POS (FNMag.NAN 8388607 (by decide +kernel))) = some [BitVec.ofNat 2 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_2 64 128 Sx.U (fN.POS (FNMag.NORM 4503599627370495 (127 : Int) (by decide +kernel))) = some [BitVec.ofNat 128 340282366920938425684442744474606501888] := by compute
example : Spec.relaxed_trunc__ Choices.example_4 32 7 Sx.S (fN.NEG (FNMag.NORM 8257536 (6 : Int) (by decide +kernel))) = some [BitVec.ofNat 7 64] := by compute
example : Spec.relaxed_trunc__ Choices.example_2 32 7 Sx.S (fN.POS (FNMag.NAN 4194304 (by decide +kernel))) = some [BitVec.ofNat 7 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_3 64 1 Sx.U (fN.POS (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some [BitVec.ofNat 1 0, BitVec.ofNat 1 1] := by compute
example : Spec.relaxed_trunc__ Choices.example_2 64 8 Sx.U (fN.NEG (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some [BitVec.ofNat 8 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_1 32 1 Sx.S (fN.POS (FNMag.NORM 4194304 (0 : Int) (by decide +kernel))) = some [BitVec.ofNat 1 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_1 32 0 Sx.S (fN.POS (FNMag.NAN 4194305 (by decide +kernel))) = some [BitVec.ofNat 0 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_1 32 8 Sx.U (fN.NEG (FNMag.NORM 8388607 (127 : Int) (by decide +kernel))) = some [BitVec.ofNat 8 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_5 32 8 Sx.S (fN.NEG (FNMag.NORM 8257536 (6 : Int) (by decide +kernel))) = some [BitVec.ofNat 8 129] := by compute
example : Spec.relaxed_trunc__ Choices.example_5 32 0 Sx.U (fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))) = some [BitVec.ofNat 0 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_2 32 8 Sx.U (fN.NEG (FNMag.NORM 8355840 (7 : Int) (by decide +kernel))) = some [BitVec.ofNat 8 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_5 64 0 Sx.U (fN.NEG (FNMag.SUBNORM 1 (by decide +kernel))) = some [BitVec.ofNat 0 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_3 32 7 Sx.U (fN.POS (FNMag.NORM 4194304 (-1) (by decide +kernel))) = some [BitVec.ofNat 7 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_1 64 8 Sx.U (fN.POS (FNMag.NORM 4486007441326080 (7 : Int) (by decide +kernel))) = some [BitVec.ofNat 8 255] := by compute
example : Spec.relaxed_trunc__ Choices.example_1 32 0 Sx.U (fN.NEG FNMag.INF) = some [BitVec.ofNat 0 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_3 32 32 Sx.U (fN.POS (FNMag.NORM 0 (31 : Int) (by decide +kernel))) = some [BitVec.ofNat 32 2147483648] := by compute
example : Spec.relaxed_trunc__ Choices.example_2 64 8 Sx.U (fN.POS (FNMag.NORM 0 (8 : Int) (by decide +kernel))) = some [BitVec.ofNat 8 255] := by compute
example : Spec.relaxed_trunc__ Choices.example_1 32 1 Sx.S (fN.NEG (FNMag.NORM 4326258 (-93) (by decide +kernel))) = some [BitVec.ofNat 1 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_1 32 7 Sx.U (fN.NEG (FNMag.NORM 65536 (6 : Int) (by decide +kernel))) = some [BitVec.ofNat 7 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_5 64 0 Sx.U (fN.NEG (FNMag.NAN 1 (by decide +kernel))) = some [BitVec.ofNat 0 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_4 32 0 Sx.S (fN.POS FNMag.INF) = none := by compute
example : Spec.relaxed_trunc__ Choices.example_1 64 0 Sx.S (fN.NEG (FNMag.NORM 2554785394019379 (-4) (by decide +kernel))) = none := by compute
example : Spec.relaxed_trunc__ Choices.example_4 32 7 Sx.S (fN.NEG (FNMag.NORM 0 (23 : Int) (by decide +kernel))) = some [BitVec.ofNat 7 64] := by compute
example : Spec.relaxed_trunc__ Choices.example_5 64 64 Sx.U (fN.POS (FNMag.NORM 0 (52 : Int) (by decide +kernel))) = some [BitVec.ofNat 64 4503599627370496] := by compute
example : Spec.relaxed_trunc__ Choices.example_4 64 16 Sx.S (fN.NEG (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [BitVec.ofNat 16 65535] := by compute
example : Spec.relaxed_trunc__ Choices.example_5 32 1 Sx.S (fN.NEG (FNMag.NAN 4194304 (by decide +kernel))) = some [BitVec.ofNat 1 0, BitVec.ofNat 1 1] := by compute
example : Spec.relaxed_trunc__ Choices.example_1 32 128 Sx.U (fN.POS (FNMag.SUBNORM 1 (by decide +kernel))) = some [BitVec.ofNat 128 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_5 32 0 Sx.S (fN.POS (FNMag.SUBNORM 8388607 (by decide +kernel))) = none := by compute
example : Spec.relaxed_trunc__ Choices.example_3 64 16 Sx.U (fN.POS (FNMag.SUBNORM 4503599627370495 (by decide +kernel))) = some [BitVec.ofNat 16 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_4 32 32 Sx.S (fN.NEG (FNMag.NORM 8388607 (30 : Int) (by decide +kernel))) = some [BitVec.ofNat 32 2147483776] := by compute
example : Spec.relaxed_trunc__ Choices.example_4 32 0 Sx.S (fN.NEG (FNMag.NAN 8388607 (by decide +kernel))) = some [BitVec.ofNat 0 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_4 32 64 Sx.S (fN.NEG (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [BitVec.ofNat 64 18446744073709551614] := by compute
example : Spec.relaxed_trunc__ Choices.example_2 64 128 Sx.U (fN.POS (FNMag.NORM 1 (127 : Int) (by decide +kernel))) = some [BitVec.ofNat 128 170141183460469269510619166673045815296] := by compute
example : Spec.relaxed_trunc__ Choices.example_2 64 2 Sx.S (fN.NEG (FNMag.NAN 2251799813685248 (by decide +kernel))) = some [BitVec.ofNat 2 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_2 32 1 Sx.S (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) = some [BitVec.ofNat 1 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_3 64 0 Sx.U (fN.POS (FNMag.NORM 4503599627370495 (1023 : Int) (by decide +kernel))) = some [BitVec.ofNat 0 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_5 64 1 Sx.U (fN.POS (FNMag.NORM 0 (0 : Int) (by decide +kernel))) = some [BitVec.ofNat 1 1] := by compute
example : Spec.relaxed_trunc__ Choices.example_2 32 1 Sx.U (fN.POS (FNMag.NAN 1 (by decide +kernel))) = some [BitVec.ofNat 1 0] := by compute
example : Spec.relaxed_trunc__ Choices.example_1 32 8 Sx.S (fN.POS (FNMag.NORM 8257536 (6 : Int) (by decide +kernel))) = some [BitVec.ofNat 8 127] := by compute
example : Spec.relaxed_trunc__ Choices.example_3 32 33 Sx.S (fN.NEG (FNMag.NORM 0 (32 : Int) (by decide +kernel))) = some [BitVec.ofNat 33 4294967296] := by compute
example : Spec.relaxed_trunc__ Choices.example_2 64 33 Sx.S (fN.NEG (FNMag.NORM 2251799813685248 (1 : Int) (by decide +kernel))) = some [BitVec.ofNat 33 8589934589] := by compute
example : Spec.relaxed_trunc__ Choices.example_5 64 64 Sx.U (fN.POS (FNMag.NORM 0 (63 : Int) (by decide +kernel))) = some [BitVec.ofNat 64 9223372036854775808] := by compute
example : Spec.relaxed_trunc__ Choices.example_4 32 16 Sx.U (fN.POS (FNMag.NORM 128 (15 : Int) (by decide +kernel))) = some [BitVec.ofNat 16 32768] := by compute
example : Spec.relaxed_trunc__ Choices.example_5 32 16 Sx.S (fN.POS (FNMag.NORM 8388352 (14 : Int) (by decide +kernel))) = some [BitVec.ofNat 16 32767] := by compute

end Wasm
