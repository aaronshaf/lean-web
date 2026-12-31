import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.irev_ 64 (BitVec.ofNat 64 1) = some (BitVec.ofNat 64 9223372036854775808) := by compute
example : Spec.irev_ 33 (BitVec.ofNat 33 1643592112) = some (BitVec.ofNat 33 456777484) := by compute
example : Spec.irev_ 32 (BitVec.ofNat 32 1) = some (BitVec.ofNat 32 2147483648) := by compute
example : Spec.irev_ 16 (BitVec.ofNat 16 0) = some (BitVec.ofNat 16 0) := by compute
example : Spec.irev_ 32 (BitVec.ofNat 32 4294967295) = some (BitVec.ofNat 32 4294967295) := by compute
example : Spec.irev_ 16 (BitVec.ofNat 16 1) = some (BitVec.ofNat 16 32768) := by compute
example : Spec.irev_ 16 (BitVec.ofNat 16 32767) = some (BitVec.ofNat 16 65534) := by compute
example : Spec.irev_ 16 (BitVec.ofNat 16 42694) = some (BitVec.ofNat 16 25445) := by compute
example : Spec.irev_ 128 (BitVec.ofNat 128 293450993391462881713870057279911111267) = some (BitVec.ofNat 128 263624573857601139922105420159125103419) := by compute
example : Spec.irev_ 128 (BitVec.ofNat 128 340282366920938463463374607431768211455) = some (BitVec.ofNat 128 340282366920938463463374607431768211455) := by compute
example : Spec.irev_ 128 (BitVec.ofNat 128 1) = some (BitVec.ofNat 128 170141183460469231731687303715884105728) := by compute
example : Spec.irev_ 33 (BitVec.ofNat 33 8589934591) = some (BitVec.ofNat 33 8589934591) := by compute
example : Spec.irev_ 64 (BitVec.ofNat 64 9223372036854775808) = some (BitVec.ofNat 64 1) := by compute
example : Spec.irev_ 8 (BitVec.ofNat 8 255) = some (BitVec.ofNat 8 255) := by compute
example : Spec.irev_ 64 (BitVec.ofNat 64 9223372036854775807) = some (BitVec.ofNat 64 18446744073709551614) := by compute
example : Spec.irev_ 8 (BitVec.ofNat 8 127) = some (BitVec.ofNat 8 254) := by compute
example : Spec.irev_ 8 (BitVec.ofNat 8 1) = some (BitVec.ofNat 8 128) := by compute
example : Spec.irev_ 128 (BitVec.ofNat 128 0) = some (BitVec.ofNat 128 0) := by compute
example : Spec.irev_ 8 (BitVec.ofNat 8 128) = some (BitVec.ofNat 8 1) := by compute
example : Spec.irev_ 128 (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 128 340282366920938463463374607431768211454) := by compute
example : Spec.irev_ 7 (BitVec.ofNat 7 64) = some (BitVec.ofNat 7 1) := by compute
example : Spec.irev_ 8 (BitVec.ofNat 8 0) = some (BitVec.ofNat 8 0) := by compute
example : Spec.irev_ 32 (BitVec.ofNat 32 0) = some (BitVec.ofNat 32 0) := by compute
example : Spec.irev_ 7 (BitVec.ofNat 7 0) = some (BitVec.ofNat 7 0) := by compute
example : Spec.irev_ 32 (BitVec.ofNat 32 2147483648) = some (BitVec.ofNat 32 1) := by compute
example : Spec.irev_ 2 (BitVec.ofNat 2 3) = some (BitVec.ofNat 2 3) := by compute
example : Spec.irev_ 7 (BitVec.ofNat 7 127) = some (BitVec.ofNat 7 127) := by compute
example : Spec.irev_ 33 (BitVec.ofNat 33 1) = some (BitVec.ofNat 33 4294967296) := by compute
example : Spec.irev_ 2 (BitVec.ofNat 2 1) = some (BitVec.ofNat 2 2) := by compute
example : Spec.irev_ 7 (BitVec.ofNat 7 63) = some (BitVec.ofNat 7 126) := by compute
example : Spec.irev_ 33 (BitVec.ofNat 33 4294967295) = some (BitVec.ofNat 33 8589934590) := by compute
example : Spec.irev_ 7 (BitVec.ofNat 7 1) = some (BitVec.ofNat 7 64) := by compute
example : Spec.irev_ 2 (BitVec.ofNat 2 0) = some (BitVec.ofNat 2 0) := by compute
example : Spec.irev_ 33 (BitVec.ofNat 33 4294967296) = some (BitVec.ofNat 33 1) := by compute
example : Spec.irotl_ 32 (BitVec.ofNat 32 2147483647) (BitVec.ofNat 32 4294967295) = some (BitVec.ofNat 32 3221225471) := by compute
example : Spec.irotl_ 64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 9223372036854775807) = some (BitVec.ofNat 64 0) := by compute
example : Spec.irotl_ 0 (BitVec.ofNat 0 0) (BitVec.ofNat 0 0) = none := by compute
example : Spec.irotl_ 2 (BitVec.ofNat 2 2) (BitVec.ofNat 2 3) = some (BitVec.ofNat 2 1) := by compute
example : Spec.irotl_ 1 (BitVec.ofNat 1 1) (BitVec.ofNat 1 0) = some (BitVec.ofNat 1 1) := by compute
example : Spec.irotl_ 8 (BitVec.ofNat 8 0) (BitVec.ofNat 8 0) = some (BitVec.ofNat 8 0) := by compute
example : Spec.irotl_ 128 (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 340282366920938463463374607431768211455) = some (BitVec.ofNat 128 85070591730234615865843651857942052864) := by compute
example : Spec.irotl_ 16 (BitVec.ofNat 16 0) (BitVec.ofNat 16 0) = some (BitVec.ofNat 16 0) := by compute
example : Spec.irotl_ 8 (BitVec.ofNat 8 127) (BitVec.ofNat 8 1) = some (BitVec.ofNat 8 254) := by compute

end Wasm
