import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.zeroop (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (VCvtOp.Fnn_Inn.RELAXED_TRUNC Sx.U (some ZeroOp.ZERO) (by decide +kernel)) = some (some ZeroOp.ZERO) := by compute
example : Spec.zeroop (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (VCvtOp.Fnn_Inn.RELAXED_TRUNC Sx.U none (by decide +kernel)) = some none := by compute
example : Spec.zeroop (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (VCvtOp.Fnn_Inn.RELAXED_TRUNC Sx.S (some ZeroOp.ZERO) (by decide +kernel)) = some (some ZeroOp.ZERO) := by compute
example : Spec.zeroop (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (VCvtOp.Fnn_Inn.TRUNC_SAT Sx.S none (by decide +kernel)) = some none := by compute
example : Spec.zeroop (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) (VCvtOp.Jnn_Fnn.CONVERT (some HalfOp.LOW) Sx.U (by decide +kernel)) = some none := by compute
example : Spec.zeroop (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (VCvtOp.Fnn_Inn.TRUNC_SAT Sx.U none (by decide +kernel)) = some none := by compute
example : Spec.zeroop (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) (VCvtOp.Jnn_Fnn.CONVERT (some HalfOp.LOW) Sx.S (by decide +kernel)) = some none := by compute
example : Spec.zeroop (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (VCvtOp.Fnn_Inn.RELAXED_TRUNC Sx.S none (by decide +kernel)) = some none := by compute
example : Spec.zsize (StorageType.REF none HeapType.ARRAY) = none := by compute
example : Spec.zsize StorageType.I32 = some 32 := by compute
example : Spec.zsize StorageType.I16 = some 16 := by compute
example : Spec.zsize StorageType.V128 = some 128 := by compute
example : Spec.zsize StorageType.BOT = none := by compute
example : Spec.zsize StorageType.I64 = some 64 := by compute
example : Spec.zsize StorageType.F32 = some 32 := by compute
example : Spec.zsize StorageType.F64 = some 64 := by compute
example : Spec.zsize StorageType.I8 = some 8 := by compute

end Wasm
