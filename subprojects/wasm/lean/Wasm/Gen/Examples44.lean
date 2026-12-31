import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.ibitselect_ 32 (BitVec.ofNat 32 2070740821) (BitVec.ofNat 32 0) (BitVec.ofNat 32 4294967295) = some (BitVec.ofNat 32 2070740821) := by compute
example : Spec.ibitselect_ 2 (BitVec.ofNat 2 0) (BitVec.ofNat 2 0) (BitVec.ofNat 2 2) = some (BitVec.ofNat 2 0) := by compute
example : Spec.ibitselect_ 2 (BitVec.ofNat 2 2) (BitVec.ofNat 2 1) (BitVec.ofNat 2 3) = some (BitVec.ofNat 2 2) := by compute
example : Spec.ibitselect_ 33 (BitVec.ofNat 33 95842427) (BitVec.ofNat 33 4294967295) (BitVec.ofNat 33 0) = some (BitVec.ofNat 33 4294967295) := by compute
example : Spec.ibytes_ 128 (BitVec.ofNat 128 170141183460469231731687303715884105728) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 128] := by compute
example : Spec.ibytes_ 16 (BitVec.ofNat 16 1) = some [UInt8.ofNat 1, UInt8.ofNat 0] := by compute
example : Spec.ibytes_ 0 (BitVec.ofNat 0 0) = some [] := by compute
example : Spec.ibytes_ 32 (BitVec.ofNat 32 2147483647) = some [UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 127] := by compute
example : Spec.ibytes_ 16 (BitVec.ofNat 16 65535) = some [UInt8.ofNat 255, UInt8.ofNat 255] := by compute
example : Spec.ibytes_ 64 (BitVec.ofNat 64 9223372036854775807) = some [UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 127] := by compute
example : Spec.ibytes_ 16 (BitVec.ofNat 16 32768) = some [UInt8.ofNat 0, UInt8.ofNat 128] := by compute
example : Spec.ibytes_ 8 (BitVec.ofNat 8 0) = some [UInt8.ofNat 0] := by compute
example : Spec.ibytes_ 33 (BitVec.ofNat 33 4294967295) = none := by compute
example : Spec.ibytes_ 1 (BitVec.ofNat 1 0) = none := by compute
example : Spec.ibytes_ 16 (BitVec.ofNat 16 33545) = some [UInt8.ofNat 9, UInt8.ofNat 131] := by compute
example : Spec.ibytes_ 32 (BitVec.ofNat 32 1) = some [UInt8.ofNat 1, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0] := by compute
example : Spec.ibytes_ 32 (BitVec.ofNat 32 0) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0] := by compute
example : Spec.ibytes_ 1 (BitVec.ofNat 1 1) = none := by compute
example : Spec.ibytes_ 128 (BitVec.ofNat 128 332633370216985256742330416442212509366) = some [UInt8.ofNat 182, UInt8.ofNat 102, UInt8.ofNat 222, UInt8.ofNat 110, UInt8.ofNat 85, UInt8.ofNat 37, UInt8.ofNat 96, UInt8.ofNat 143, UInt8.ofNat 147, UInt8.ofNat 229, UInt8.ofNat 207, UInt8.ofNat 147, UInt8.ofNat 88, UInt8.ofNat 219, UInt8.ofNat 62, UInt8.ofNat 250] := by compute
example : Spec.ibytes_ 8 (BitVec.ofNat 8 44) = some [UInt8.ofNat 44] := by compute
example : Spec.ibytes_ 64 (BitVec.ofNat 64 18446744073709551615) = some [UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255] := by compute
example : Spec.ibytes_ 128 (BitVec.ofNat 128 170141183460469231731687303715884105727) = some [UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 127] := by compute
example : Spec.ibytes_ 7 (BitVec.ofNat 7 63) = none := by compute
example : Spec.ibytes_ 64 (BitVec.ofNat 64 9223372036854775808) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 128] := by compute
example : Spec.ibytes_ 64 (BitVec.ofNat 64 1) = some [UInt8.ofNat 1, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0] := by compute
example : Spec.ibytes_ 128 (BitVec.ofNat 128 340282366920938463463374607431768211455) = some [UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255] := by compute
example : Spec.ibytes_ 2 (BitVec.ofNat 2 0) = none := by compute
example : Spec.ibytes_ 32 (BitVec.ofNat 32 825261654) = some [UInt8.ofNat 86, UInt8.ofNat 126, UInt8.ofNat 48, UInt8.ofNat 49] := by compute
example : Spec.ibytes_ 64 (BitVec.ofNat 64 14844071177789670282) = some [UInt8.ofNat 138, UInt8.ofNat 131, UInt8.ofNat 196, UInt8.ofNat 196, UInt8.ofNat 22, UInt8.ofNat 188, UInt8.ofNat 0, UInt8.ofNat 206] := by compute
example : Spec.ibytes_ 64 (BitVec.ofNat 64 0) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0] := by compute
example : Spec.ibytes_ 8 (BitVec.ofNat 8 128) = some [UInt8.ofNat 128] := by compute
example : Spec.ibytes_ 33 (BitVec.ofNat 33 0) = none := by compute
example : Spec.ibytes_ 2 (BitVec.ofNat 2 3) = none := by compute
example : Spec.ibytes_ 16 (BitVec.ofNat 16 32767) = some [UInt8.ofNat 255, UInt8.ofNat 127] := by compute
example : Spec.ibytes_ 32 (BitVec.ofNat 32 2147483648) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 128] := by compute
example : Spec.ibytes_ 128 (BitVec.ofNat 128 1) = some [UInt8.ofNat 1, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0] := by compute
example : Spec.ibytes_ 32 (BitVec.ofNat 32 4294967295) = some [UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255] := by compute
example : Spec.ibytes_ 2 (BitVec.ofNat 2 2) = none := by compute
example : Spec.ibytes_ 7 (BitVec.ofNat 7 16) = none := by compute
example : Spec.ibytes_ 7 (BitVec.ofNat 7 1) = none := by compute

end Wasm
