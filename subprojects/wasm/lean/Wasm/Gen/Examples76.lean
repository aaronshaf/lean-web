import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.ixor_ 128 (BitVec.ofNat 128 170141183460469231731687303715884105727) (BitVec.ofNat 128 1) = some (BitVec.ofNat 128 170141183460469231731687303715884105726) := by compute
example : Spec.ixor_ 128 (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some (BitVec.ofNat 128 170141183460469231731687303715884105728) := by compute
example : Spec.ixor_ 16 (BitVec.ofNat 16 59572) (BitVec.ofNat 16 56328) = some (BitVec.ofNat 16 13500) := by compute
example : Spec.ixor_ 16 (BitVec.ofNat 16 65535) (BitVec.ofNat 16 0) = some (BitVec.ofNat 16 65535) := by compute
example : Spec.ixor_ 8 (BitVec.ofNat 8 128) (BitVec.ofNat 8 154) = some (BitVec.ofNat 8 26) := by compute
example : Spec.ixor_ 64 (BitVec.ofNat 64 12289197153424363596) (BitVec.ofNat 64 0) = some (BitVec.ofNat 64 12289197153424363596) := by compute
example : Spec.ixor_ 64 (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 2274663036511102504) = some (BitVec.ofNat 64 16172081037198449111) := by compute
example : Spec.ixor_ 2 (BitVec.ofNat 2 0) (BitVec.ofNat 2 1) = some (BitVec.ofNat 2 1) := by compute
example : Spec.ixor_ 7 (BitVec.ofNat 7 1) (BitVec.ofNat 7 1) = some (BitVec.ofNat 7 0) := by compute
example : Spec.ixor_ 2 (BitVec.ofNat 2 2) (BitVec.ofNat 2 0) = some (BitVec.ofNat 2 2) := by compute
example : Spec.ixor_ 64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 9223372036854775807) = some (BitVec.ofNat 64 9223372036854775806) := by compute
example : Spec.ixor_ 33 (BitVec.ofNat 33 4294967296) (BitVec.ofNat 33 0) = some (BitVec.ofNat 33 4294967296) := by compute
example : Spec.ixor_ 2 (BitVec.ofNat 2 3) (BitVec.ofNat 2 1) = some (BitVec.ofNat 2 2) := by compute
example : Spec.ixor_ 33 (BitVec.ofNat 33 4294967295) (BitVec.ofNat 33 8460898362) = some (BitVec.ofNat 33 4424003525) := by compute
example : Spec.ixor_ 33 (BitVec.ofNat 33 1) (BitVec.ofNat 33 4294967295) = some (BitVec.ofNat 33 4294967294) := by compute
example : Spec.ixor_ 7 (BitVec.ofNat 7 0) (BitVec.ofNat 7 47) = some (BitVec.ofNat 7 47) := by compute
example : Spec.ixor_ 7 (BitVec.ofNat 7 63) (BitVec.ofNat 7 127) = some (BitVec.ofNat 7 64) := by compute
example : Spec.ixor_ 7 (BitVec.ofNat 7 64) (BitVec.ofNat 7 127) = some (BitVec.ofNat 7 63) := by compute
example : Spec.ixor_ 7 (BitVec.ofNat 7 1) (BitVec.ofNat 7 0) = some (BitVec.ofNat 7 1) := by compute
example : Spec.jsize Jnn.I64 = 64 := by compute
example : Spec.jsize Jnn.I32 = 32 := by compute
example : Spec.jsize Jnn.I16 = 16 := by compute
example : Spec.jsize Jnn.I8 = 8 := by compute
example : Spec.jsizenn Jnn.I64 = 64 := by compute
example : Spec.jsizenn Jnn.I16 = 16 := by compute
example : Spec.jsizenn Jnn.I8 = 8 := by compute
example : Spec.jsizenn Jnn.I32 = 32 := by compute
example : Spec.lanes_ (Shape.X LaneType.I64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) (BitVec.ofNat 128 1) = some [BitVec.ofNat 64 1, BitVec.ofNat 64 0] := by compute
example : Spec.lanes_ (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some [fN.NEG (FNMag.NAN 8388607 (by decide +kernel)), fN.NEG (FNMag.NAN 8388607 (by decide +kernel)), fN.NEG (FNMag.NAN 8388607 (by decide +kernel)), fN.POS (FNMag.NAN 8388607 (by decide +kernel))] := by compute
example : Spec.lanes_ (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (BitVec.ofNat 128 0) = some [BitVec.ofNat 32 0, BitVec.ofNat 32 0, BitVec.ofNat 32 0, BitVec.ofNat 32 0] := by compute
example : Spec.lanes_ (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel)), fN.POS (FNMag.SUBNORM 0 (by decide +kernel)), fN.POS (FNMag.SUBNORM 0 (by decide +kernel)), fN.NEG (FNMag.SUBNORM 0 (by decide +kernel))] := by compute
example : Spec.lanes_ (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) (BitVec.ofNat 128 0) = some [fN.POS (FNMag.SUBNORM 0 (by decide +kernel)), fN.POS (FNMag.SUBNORM 0 (by decide +kernel))] := by compute

end Wasm
