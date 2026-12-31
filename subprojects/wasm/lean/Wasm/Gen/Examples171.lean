import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vvbinop_ VecType.V128 VVBinOp.ANDNOT (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 0) = some [BitVec.ofNat 128 340282366920938463463374607431768211455] := by compute
example : Spec.vvbinop_ VecType.V128 VVBinOp.XOR (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 170141183460469231731687303715884105727) = some [BitVec.ofNat 128 170141183460469231731687303715884105728] := by compute
example : Spec.vvbinop_ VecType.V128 VVBinOp.ANDNOT (BitVec.ofNat 128 0) (BitVec.ofNat 128 1) = some [BitVec.ofNat 128 0] := by compute
example : Spec.vvternop_ VecType.V128 VVTernOp.BITSELECT (BitVec.ofNat 128 170141183460469231731687303715884105728) (BitVec.ofNat 128 105387623562290493984065218461235792383) (BitVec.ofNat 128 340282366920938463463374607431768211455) = some [BitVec.ofNat 128 170141183460469231731687303715884105728] := by compute
example : Spec.vvternop_ VecType.V128 VVTernOp.BITSELECT (BitVec.ofNat 128 0) (BitVec.ofNat 128 1) (BitVec.ofNat 128 340282366920938463463374607431768211455) = some [BitVec.ofNat 128 0] := by compute
example : Spec.vvternop_ VecType.V128 VVTernOp.BITSELECT (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 0) (BitVec.ofNat 128 170141183460469231731687303715884105728) = some [BitVec.ofNat 128 170141183460469231731687303715884105728] := by compute

end Wasm
