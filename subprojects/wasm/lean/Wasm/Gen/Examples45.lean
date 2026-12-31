import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.ibytes_ 128 (BitVec.ofNat 128 0) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0] := by compute
example : Spec.ibytes_ 8 (BitVec.ofNat 8 1) = some [UInt8.ofNat 1] := by compute
example : Spec.ibytes_ 16 (BitVec.ofNat 16 0) = some [UInt8.ofNat 0, UInt8.ofNat 0] := by compute
example : Spec.ibytes_ 8 (BitVec.ofNat 8 255) = some [UInt8.ofNat 255] := by compute
example : Spec.ibytes_ 8 (BitVec.ofNat 8 127) = some [UInt8.ofNat 127] := by compute
example : Spec.ibytes_ 2 (BitVec.ofNat 2 1) = none := by compute
example : Spec.ibytes_ 7 (BitVec.ofNat 7 64) = none := by compute
example : Spec.ibytes_ 7 (BitVec.ofNat 7 0) = none := by compute
example : Spec.ibytes_ 7 (BitVec.ofNat 7 127) = none := by compute
example : Spec.ibytes_ 33 (BitVec.ofNat 33 7699923108) = none := by compute
example : Spec.ibytes_ 33 (BitVec.ofNat 33 8589934591) = none := by compute
example : Spec.ibytes_ 33 (BitVec.ofNat 33 1) = none := by compute
example : Spec.ibytes_ 33 (BitVec.ofNat 33 4294967296) = none := by compute
example : Spec.iclz_ 16 (BitVec.ofNat 16 1) = some (BitVec.ofNat 16 15) := by compute
example : Spec.iclz_ 0 (BitVec.ofNat 0 0) = some (BitVec.ofNat 0 0) := by compute
example : Spec.iclz_ 2 (BitVec.ofNat 2 1) = some (BitVec.ofNat 2 1) := by compute
example : Spec.iclz_ 8 (BitVec.ofNat 8 0) = some (BitVec.ofNat 8 8) := by compute
example : Spec.iclz_ 32 (BitVec.ofNat 32 761338442) = some (BitVec.ofNat 32 2) := by compute
example : Spec.iclz_ 64 (BitVec.ofNat 64 9454041386392631766) = some (BitVec.ofNat 64 0) := by compute
example : Spec.iclz_ 128 (BitVec.ofNat 128 1) = some (BitVec.ofNat 128 127) := by compute
example : Spec.iclz_ 1 (BitVec.ofNat 1 0) = some (BitVec.ofNat 1 1) := by compute
example : Spec.iclz_ 16 (BitVec.ofNat 16 32767) = some (BitVec.ofNat 16 1) := by compute
example : Spec.iclz_ 128 (BitVec.ofNat 128 170141183460469231731687303715884105728) = some (BitVec.ofNat 128 0) := by compute
example : Spec.iclz_ 32 (BitVec.ofNat 32 2147483648) = some (BitVec.ofNat 32 0) := by compute
example : Spec.iclz_ 64 (BitVec.ofNat 64 9223372036854775808) = some (BitVec.ofNat 64 0) := by compute
example : Spec.iclz_ 33 (BitVec.ofNat 33 4294967295) = some (BitVec.ofNat 33 1) := by compute
example : Spec.iclz_ 8 (BitVec.ofNat 8 127) = some (BitVec.ofNat 8 1) := by compute
example : Spec.iclz_ 64 (BitVec.ofNat 64 1) = some (BitVec.ofNat 64 63) := by compute
example : Spec.iclz_ 7 (BitVec.ofNat 7 64) = some (BitVec.ofNat 7 0) := by compute
example : Spec.iclz_ 8 (BitVec.ofNat 8 1) = some (BitVec.ofNat 8 7) := by compute
example : Spec.iclz_ 1 (BitVec.ofNat 1 1) = some (BitVec.ofNat 1 0) := by compute
example : Spec.iclz_ 16 (BitVec.ofNat 16 64993) = some (BitVec.ofNat 16 0) := by compute
example : Spec.iclz_ 64 (BitVec.ofNat 64 9223372036854775807) = some (BitVec.ofNat 64 1) := by compute
example : Spec.iclz_ 8 (BitVec.ofNat 8 255) = some (BitVec.ofNat 8 0) := by compute
example : Spec.iclz_ 32 (BitVec.ofNat 32 1) = some (BitVec.ofNat 32 31) := by compute
example : Spec.iclz_ 8 (BitVec.ofNat 8 128) = some (BitVec.ofNat 8 0) := by compute
example : Spec.iclz_ 7 (BitVec.ofNat 7 1) = some (BitVec.ofNat 7 6) := by compute
example : Spec.iclz_ 32 (BitVec.ofNat 32 0) = some (BitVec.ofNat 32 32) := by compute
example : Spec.iclz_ 32 (BitVec.ofNat 32 2147483647) = some (BitVec.ofNat 32 1) := by compute
example : Spec.iclz_ 7 (BitVec.ofNat 7 63) = some (BitVec.ofNat 7 1) := by compute
example : Spec.iclz_ 16 (BitVec.ofNat 16 65535) = some (BitVec.ofNat 16 0) := by compute
example : Spec.iclz_ 16 (BitVec.ofNat 16 32768) = some (BitVec.ofNat 16 0) := by compute
example : Spec.iclz_ 128 (BitVec.ofNat 128 340282366920938463463374607431768211455) = some (BitVec.ofNat 128 0) := by compute
example : Spec.iclz_ 2 (BitVec.ofNat 2 3) = some (BitVec.ofNat 2 0) := by compute
example : Spec.iclz_ 2 (BitVec.ofNat 2 2) = some (BitVec.ofNat 2 0) := by compute
example : Spec.iclz_ 2 (BitVec.ofNat 2 0) = some (BitVec.ofNat 2 2) := by compute
example : Spec.iclz_ 64 (BitVec.ofNat 64 18446744073709551615) = some (BitVec.ofNat 64 0) := by compute
example : Spec.iclz_ 32 (BitVec.ofNat 32 4294967295) = some (BitVec.ofNat 32 0) := by compute
example : Spec.iclz_ 16 (BitVec.ofNat 16 0) = some (BitVec.ofNat 16 16) := by compute
example : Spec.iclz_ 128 (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 128 1) := by compute
example : Spec.iclz_ 64 (BitVec.ofNat 64 0) = some (BitVec.ofNat 64 64) := by compute
example : Spec.iclz_ 8 (BitVec.ofNat 8 7) = some (BitVec.ofNat 8 5) := by compute
example : Spec.iclz_ 128 (BitVec.ofNat 128 0) = some (BitVec.ofNat 128 128) := by compute
example : Spec.iclz_ 128 (BitVec.ofNat 128 18508640354739218120278690013751040369) = some (BitVec.ofNat 128 4) := by compute
example : Spec.iclz_ 33 (BitVec.ofNat 33 0) = some (BitVec.ofNat 33 33) := by compute
example : Spec.iclz_ 33 (BitVec.ofNat 33 6499363842) = some (BitVec.ofNat 33 0) := by compute
example : Spec.iclz_ 7 (BitVec.ofNat 7 0) = some (BitVec.ofNat 7 7) := by compute
example : Spec.iclz_ 33 (BitVec.ofNat 33 4294967296) = some (BitVec.ofNat 33 0) := by compute
example : Spec.iclz_ 33 (BitVec.ofNat 33 1) = some (BitVec.ofNat 33 32) := by compute
example : Spec.iclz_ 7 (BitVec.ofNat 7 116) = some (BitVec.ofNat 7 0) := by compute
example : Spec.iclz_ 7 (BitVec.ofNat 7 127) = some (BitVec.ofNat 7 0) := by compute
example : Spec.iclz_ 33 (BitVec.ofNat 33 8589934591) = some (BitVec.ofNat 33 0) := by compute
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

end Wasm
