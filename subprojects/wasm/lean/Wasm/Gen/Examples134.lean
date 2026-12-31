import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.vrelop_ (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) VRelOp.Jnn.NE (BitVec.ofNat 128 311730597172544485727789004404132667221) (BitVec.ofNat 128 1) = some (BitVec.ofNat 128 340282366920938463463374607431768211455) := by compute
example : Spec.vrelop_ (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) VRelOp.Jnn.NE (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 148678027754368032532118227411547966382) = some (BitVec.ofNat 128 340282366920938463463374607431768211455) := by compute
example : Spec.vrelop_ (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (VRelOp.Jnn.GT Sx.S (by decide +kernel)) (BitVec.ofNat 128 75129154624911103884282581539071566617) (BitVec.ofNat 128 340282366920938463463374607431768211455) = some (BitVec.ofNat 128 338958331143093404895281651863326228735) := by compute

end Wasm
