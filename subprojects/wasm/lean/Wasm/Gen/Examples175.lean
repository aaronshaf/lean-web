import Wasm.Gen.ExampleChoices
import Wasm.Tactic.Compute

/-!
Examples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.
-/

namespace Wasm

example : Spec.zbytes_ StorageType.F64 (fN.POS (FNMag.NORM 0 (-1) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 224, UInt8.ofNat 63] := by compute
example : Spec.zbytes_ StorageType.F64 (fN.NEG (FNMag.NORM 0 (-1) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 224, UInt8.ofNat 191] := by compute
example : Spec.zbytes_ StorageType.F64 (fN.POS (FNMag.NORM 0 (1 : Int) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 64] := by compute
example : Spec.zbytes_ StorageType.F64 (fN.POS (FNMag.NAN 4503599627370495 (by decide +kernel))) = some [UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 255, UInt8.ofNat 127] := by compute
example : Spec.zbytes_ StorageType.F64 (fN.POS (FNMag.NORM 0 (-1022) (by decide +kernel))) = some [UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 16, UInt8.ofNat 0] := by compute
example : Spec.zero LaneType.I64 = some (BitVec.ofNat 64 0) := by compute
example : Spec.zero LaneType.F32 = some (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) := by compute
example : Spec.zero LaneType.I32 = some (BitVec.ofNat 32 0) := by compute
example : Spec.zero LaneType.I16 = some (BitVec.ofNat 16 0) := by compute
example : Spec.zero LaneType.I8 = some (BitVec.ofNat 8 0) := by compute
example : Spec.zero LaneType.F64 = some (fN.POS (FNMag.SUBNORM 0 (by decide +kernel))) := by compute
example : Spec.zeroes [] = 0 := by compute
example : Spec.zeroes [BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1] = 1 := by compute
example : Spec.zeroes [BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 1] = 0 := by compute
example : Spec.zeroes [BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0, BitVec.ofNat 1 1, BitVec.ofNat 1 0, BitVec.ofNat 1 0] = 0 := by compute
example : Spec.zeroes [BitVec.ofNat 1 0] = 1 := by compute
example : Spec.zeroes [BitVec.ofNat 1 0, BitVec.ofNat 1 0] = 2 := by compute
example : Spec.zeroop (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (VCvtOp.Fnn_Fnn.DEMOTE ZeroOp.ZERO (by decide +kernel)) = some (some ZeroOp.ZERO) := by compute
example : Spec.zeroop (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.I64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) (VCvtOp.Jnn_Jnn.EXTEND HalfOp.HIGH Sx.S (by decide +kernel)) = some none := by compute
example : Spec.zeroop (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (VCvtOp.Jnn_Jnn.EXTEND HalfOp.HIGH Sx.S (by decide +kernel)) = some none := by compute
example : Spec.zeroop (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (VCvtOp.Jnn_Fnn.CONVERT (some HalfOp.LOW) Sx.S (by decide +kernel)) = some none := by compute
example : Spec.zeroop (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (VCvtOp.Jnn_Jnn.EXTEND HalfOp.HIGH Sx.U (by decide +kernel)) = some none := by compute
example : Spec.zeroop (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (VCvtOp.Fnn_Inn.TRUNC_SAT Sx.U (some ZeroOp.ZERO) (by decide +kernel)) = some (some ZeroOp.ZERO) := by compute
example : Spec.zeroop (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) (VCvtOp.Fnn_Fnn.PROMOTE_LOW (by decide +kernel)) = some none := by compute
example : Spec.zeroop (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (VCvtOp.Jnn_Fnn.CONVERT none Sx.U (by decide +kernel)) = some none := by compute
example : Spec.zeroop (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (VCvtOp.Jnn_Jnn.EXTEND HalfOp.LOW Sx.S (by decide +kernel)) = some none := by compute
example : Spec.zeroop (Shape.X LaneType.F64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (VCvtOp.Fnn_Inn.TRUNC_SAT Sx.S (some ZeroOp.ZERO) (by decide +kernel)) = some (some ZeroOp.ZERO) := by compute
example : Spec.zeroop (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (VCvtOp.Jnn_Jnn.EXTEND HalfOp.LOW Sx.S (by decide +kernel)) = some none := by compute
example : Spec.zeroop (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (VCvtOp.Jnn_Fnn.CONVERT (some HalfOp.LOW) Sx.U (by decide +kernel)) = some none := by compute
example : Spec.zeroop (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.F32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (VCvtOp.Jnn_Fnn.CONVERT none Sx.S (by decide +kernel)) = some none := by compute
example : Spec.zeroop (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.I64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) (VCvtOp.Jnn_Jnn.EXTEND HalfOp.HIGH Sx.U (by decide +kernel)) = some none := by compute
example : Spec.zeroop (Shape.X LaneType.I32 (Dim.mk 4 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.I64 (Dim.mk 2 (by decide +kernel)) (by decide +kernel)) (VCvtOp.Jnn_Jnn.EXTEND HalfOp.LOW Sx.U (by decide +kernel)) = some none := by compute
example : Spec.zeroop (Shape.X LaneType.I8 (Dim.mk 16 (by decide +kernel)) (by decide +kernel)) (Shape.X LaneType.I16 (Dim.mk 8 (by decide +kernel)) (by decide +kernel)) (VCvtOp.Jnn_Jnn.EXTEND HalfOp.HIGH Sx.U (by decide +kernel)) = some none := by compute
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
