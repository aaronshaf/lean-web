import Wasm.Gen.NumericsScalar

/-!
Generated from `specification/wasm-latest/3.2-numerics.vector.spectec` of the WebAssembly specification. Do not edit.
-/

set_option linter.unusedVariables false

namespace Wasm

def Spec.lanes_ : (shape : Shape) → Vec_ VecType.V128 → Option (List (Lane_ (Spec.lanetype shape)))
  | Shape.X LaneType.I32 M h, v => do
    let bytes ← Spec.ibytes_ 128 v
    let n ← Rat.toNat? ((Spec.lsize LaneType.I32 : Rat) / (8 : Rat))
    (List.range M.i).mapM fun j => if j * n + n ≤ bytes.length then Spec.inv_ibytes_ (Spec.lsize LaneType.I32) ((bytes.drop (j * n)).take n) else none
  | Shape.X LaneType.I64 M h, v => do
    let bytes ← Spec.ibytes_ 128 v
    let n ← Rat.toNat? ((Spec.lsize LaneType.I64 : Rat) / (8 : Rat))
    (List.range M.i).mapM fun j => if j * n + n ≤ bytes.length then Spec.inv_ibytes_ (Spec.lsize LaneType.I64) ((bytes.drop (j * n)).take n) else none
  | Shape.X LaneType.I8 M h, v => do
    let bytes ← Spec.ibytes_ 128 v
    let n ← Rat.toNat? ((Spec.lsize LaneType.I8 : Rat) / (8 : Rat))
    (List.range M.i).mapM fun j => if j * n + n ≤ bytes.length then Spec.inv_ibytes_ (Spec.lsize LaneType.I8) ((bytes.drop (j * n)).take n) else none
  | Shape.X LaneType.I16 M h, v => do
    let bytes ← Spec.ibytes_ 128 v
    let n ← Rat.toNat? ((Spec.lsize LaneType.I16 : Rat) / (8 : Rat))
    (List.range M.i).mapM fun j => if j * n + n ≤ bytes.length then Spec.inv_ibytes_ (Spec.lsize LaneType.I16) ((bytes.drop (j * n)).take n) else none
  | Shape.X LaneType.F32 M h, v => do
    let bytes ← Spec.ibytes_ 128 v
    let n ← Rat.toNat? ((Spec.size NumType.F32 : Rat) / (8 : Rat))
    (List.range M.i).mapM fun j => if j * n + n ≤ bytes.length then Spec.inv_fbytes_ (Spec.size NumType.F32) ((bytes.drop (j * n)).take n) else none
  | Shape.X LaneType.F64 M h, v => do
    let bytes ← Spec.ibytes_ 128 v
    let n ← Rat.toNat? ((Spec.size NumType.F64 : Rat) / (8 : Rat))
    (List.range M.i).mapM fun j => if j * n + n ≤ bytes.length then Spec.inv_fbytes_ (Spec.size NumType.F64) ((bytes.drop (j * n)).take n) else none

def Spec.inv_lanes_ : (shape : Shape) → List (Lane_ (Spec.lanetype shape)) → Option (Vec_ VecType.V128)
  | Shape.X LaneType.I32 M h, cs => do
    if h_1 : Dim.mk_ok cs.length then
      if Dim.mk cs.length h_1 = M then
        let bytess ← cs.mapM fun c => Spec.ibytes_ (Spec.lsize LaneType.I32) c
        Spec.inv_ibytes_ 128 (Spec.concat_ bytess)
      else none
    else none
  | Shape.X LaneType.I64 M h, cs => do
    if h_1 : Dim.mk_ok cs.length then
      if Dim.mk cs.length h_1 = M then
        let bytess ← cs.mapM fun c => Spec.ibytes_ (Spec.lsize LaneType.I64) c
        Spec.inv_ibytes_ 128 (Spec.concat_ bytess)
      else none
    else none
  | Shape.X LaneType.I8 M h, cs => do
    if h_1 : Dim.mk_ok cs.length then
      if Dim.mk cs.length h_1 = M then
        let bytess ← cs.mapM fun c => Spec.ibytes_ (Spec.lsize LaneType.I8) c
        Spec.inv_ibytes_ 128 (Spec.concat_ bytess)
      else none
    else none
  | Shape.X LaneType.I16 M h, cs => do
    if h_1 : Dim.mk_ok cs.length then
      if Dim.mk cs.length h_1 = M then
        let bytess ← cs.mapM fun c => Spec.ibytes_ (Spec.lsize LaneType.I16) c
        Spec.inv_ibytes_ 128 (Spec.concat_ bytess)
      else none
    else none
  | Shape.X LaneType.F32 M h, cs => do
    if h_1 : Dim.mk_ok cs.length then
      if Dim.mk cs.length h_1 = M then
        let bytess ← cs.mapM fun c => Spec.fbytes_ (Spec.size NumType.F32) c
        Spec.inv_ibytes_ 128 (Spec.concat_ bytess)
      else none
    else none
  | Shape.X LaneType.F64 M h, cs => do
    if h_1 : Dim.mk_ok cs.length then
      if Dim.mk cs.length h_1 = M then
        let bytess ← cs.mapM fun c => Spec.fbytes_ (Spec.size NumType.F64) c
        Spec.inv_ibytes_ 128 (Spec.concat_ bytess)
      else none
    else none

def Spec.zeroop : (shape_1 : Shape) → (shape_2 : Shape) → VCvtOp shape_1 shape_2 → Option (Option ZeroOp)
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.I32 M_2 h_1, VCvtOp.Jnn_Jnn.EXTEND half sx h_2 => some none
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.I64 M_2 h_1, VCvtOp.Jnn_Jnn.EXTEND half sx h_2 => some none
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.I8 M_2 h_1, VCvtOp.Jnn_Jnn.EXTEND half sx h_2 => some none
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.I16 M_2 h_1, VCvtOp.Jnn_Jnn.EXTEND half sx h_2 => some none
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.I32 M_2 h_1, VCvtOp.Jnn_Jnn.EXTEND half sx h_2 => some none
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.I64 M_2 h_1, VCvtOp.Jnn_Jnn.EXTEND half sx h_2 => some none
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.I8 M_2 h_1, VCvtOp.Jnn_Jnn.EXTEND half sx h_2 => some none
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.I16 M_2 h_1, VCvtOp.Jnn_Jnn.EXTEND half sx h_2 => some none
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.I32 M_2 h_1, VCvtOp.Jnn_Jnn.EXTEND half sx h_2 => some none
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.I64 M_2 h_1, VCvtOp.Jnn_Jnn.EXTEND half sx h_2 => some none
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.I8 M_2 h_1, VCvtOp.Jnn_Jnn.EXTEND half sx h_2 => some none
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.I16 M_2 h_1, VCvtOp.Jnn_Jnn.EXTEND half sx h_2 => some none
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.I32 M_2 h_1, VCvtOp.Jnn_Jnn.EXTEND half sx h_2 => some none
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.I64 M_2 h_1, VCvtOp.Jnn_Jnn.EXTEND half sx h_2 => some none
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.I8 M_2 h_1, VCvtOp.Jnn_Jnn.EXTEND half sx h_2 => some none
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.I16 M_2 h_1, VCvtOp.Jnn_Jnn.EXTEND half sx h_2 => some none
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.F32 M_2 h_1, VCvtOp.Jnn_Fnn.CONVERT half? sx h_2 => some none
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.F64 M_2 h_1, VCvtOp.Jnn_Fnn.CONVERT half? sx h_2 => some none
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.F32 M_2 h_1, VCvtOp.Jnn_Fnn.CONVERT half? sx h_2 => some none
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.F64 M_2 h_1, VCvtOp.Jnn_Fnn.CONVERT half? sx h_2 => some none
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.F32 M_2 h_1, VCvtOp.Jnn_Fnn.CONVERT half? sx h_2 => some none
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.F64 M_2 h_1, VCvtOp.Jnn_Fnn.CONVERT half? sx h_2 => some none
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.F32 M_2 h_1, VCvtOp.Jnn_Fnn.CONVERT half? sx h_2 => some none
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.F64 M_2 h_1, VCvtOp.Jnn_Fnn.CONVERT half? sx h_2 => some none
  | Shape.X LaneType.F32 M_1 h, Shape.X LaneType.I32 M_2 h_1, VCvtOp.Fnn_Inn.TRUNC_SAT sx zero? h_2 => some zero?
  | Shape.X LaneType.F32 M_1 h, Shape.X LaneType.I64 M_2 h_1, VCvtOp.Fnn_Inn.TRUNC_SAT sx zero? h_2 => some zero?
  | Shape.X LaneType.F64 M_1 h, Shape.X LaneType.I32 M_2 h_1, VCvtOp.Fnn_Inn.TRUNC_SAT sx zero? h_2 => some zero?
  | Shape.X LaneType.F64 M_1 h, Shape.X LaneType.I64 M_2 h_1, VCvtOp.Fnn_Inn.TRUNC_SAT sx zero? h_2 => some zero?
  | Shape.X LaneType.F32 M_1 h, Shape.X LaneType.I32 M_2 h_1, VCvtOp.Fnn_Inn.RELAXED_TRUNC sx zero? h_2 => some zero?
  | Shape.X LaneType.F32 M_1 h, Shape.X LaneType.I64 M_2 h_1, VCvtOp.Fnn_Inn.RELAXED_TRUNC sx zero? h_2 => some zero?
  | Shape.X LaneType.F64 M_1 h, Shape.X LaneType.I32 M_2 h_1, VCvtOp.Fnn_Inn.RELAXED_TRUNC sx zero? h_2 => some zero?
  | Shape.X LaneType.F64 M_1 h, Shape.X LaneType.I64 M_2 h_1, VCvtOp.Fnn_Inn.RELAXED_TRUNC sx zero? h_2 => some zero?
  | Shape.X LaneType.F32 M_1 h, Shape.X LaneType.F32 M_2 h_1, VCvtOp.Fnn_Fnn.DEMOTE zero h_2 => some (some zero)
  | Shape.X LaneType.F32 M_1 h, Shape.X LaneType.F64 M_2 h_1, VCvtOp.Fnn_Fnn.DEMOTE zero h_2 => some (some zero)
  | Shape.X LaneType.F64 M_1 h, Shape.X LaneType.F32 M_2 h_1, VCvtOp.Fnn_Fnn.DEMOTE zero h_2 => some (some zero)
  | Shape.X LaneType.F64 M_1 h, Shape.X LaneType.F64 M_2 h_1, VCvtOp.Fnn_Fnn.DEMOTE zero h_2 => some (some zero)
  | Shape.X LaneType.F32 M_1 h, Shape.X LaneType.F32 M_2 h_1, VCvtOp.Fnn_Fnn.PROMOTE_LOW h_2 => some none
  | Shape.X LaneType.F32 M_1 h, Shape.X LaneType.F64 M_2 h_1, VCvtOp.Fnn_Fnn.PROMOTE_LOW h_2 => some none
  | Shape.X LaneType.F64 M_1 h, Shape.X LaneType.F32 M_2 h_1, VCvtOp.Fnn_Fnn.PROMOTE_LOW h_2 => some none
  | Shape.X LaneType.F64 M_1 h, Shape.X LaneType.F64 M_2 h_1, VCvtOp.Fnn_Fnn.PROMOTE_LOW h_2 => some none
  | _, _, _ => none

def Spec.halfop : (shape_1 : Shape) → (shape_2 : Shape) → VCvtOp shape_1 shape_2 → Option (Option HalfOp)
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.I32 M_2 h_1, VCvtOp.Jnn_Jnn.EXTEND half sx h_2 => some (some half)
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.I64 M_2 h_1, VCvtOp.Jnn_Jnn.EXTEND half sx h_2 => some (some half)
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.I8 M_2 h_1, VCvtOp.Jnn_Jnn.EXTEND half sx h_2 => some (some half)
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.I16 M_2 h_1, VCvtOp.Jnn_Jnn.EXTEND half sx h_2 => some (some half)
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.I32 M_2 h_1, VCvtOp.Jnn_Jnn.EXTEND half sx h_2 => some (some half)
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.I64 M_2 h_1, VCvtOp.Jnn_Jnn.EXTEND half sx h_2 => some (some half)
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.I8 M_2 h_1, VCvtOp.Jnn_Jnn.EXTEND half sx h_2 => some (some half)
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.I16 M_2 h_1, VCvtOp.Jnn_Jnn.EXTEND half sx h_2 => some (some half)
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.I32 M_2 h_1, VCvtOp.Jnn_Jnn.EXTEND half sx h_2 => some (some half)
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.I64 M_2 h_1, VCvtOp.Jnn_Jnn.EXTEND half sx h_2 => some (some half)
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.I8 M_2 h_1, VCvtOp.Jnn_Jnn.EXTEND half sx h_2 => some (some half)
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.I16 M_2 h_1, VCvtOp.Jnn_Jnn.EXTEND half sx h_2 => some (some half)
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.I32 M_2 h_1, VCvtOp.Jnn_Jnn.EXTEND half sx h_2 => some (some half)
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.I64 M_2 h_1, VCvtOp.Jnn_Jnn.EXTEND half sx h_2 => some (some half)
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.I8 M_2 h_1, VCvtOp.Jnn_Jnn.EXTEND half sx h_2 => some (some half)
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.I16 M_2 h_1, VCvtOp.Jnn_Jnn.EXTEND half sx h_2 => some (some half)
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.F32 M_2 h_1, VCvtOp.Jnn_Fnn.CONVERT half? sx h_2 => some half?
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.F64 M_2 h_1, VCvtOp.Jnn_Fnn.CONVERT half? sx h_2 => some half?
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.F32 M_2 h_1, VCvtOp.Jnn_Fnn.CONVERT half? sx h_2 => some half?
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.F64 M_2 h_1, VCvtOp.Jnn_Fnn.CONVERT half? sx h_2 => some half?
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.F32 M_2 h_1, VCvtOp.Jnn_Fnn.CONVERT half? sx h_2 => some half?
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.F64 M_2 h_1, VCvtOp.Jnn_Fnn.CONVERT half? sx h_2 => some half?
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.F32 M_2 h_1, VCvtOp.Jnn_Fnn.CONVERT half? sx h_2 => some half?
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.F64 M_2 h_1, VCvtOp.Jnn_Fnn.CONVERT half? sx h_2 => some half?
  | Shape.X LaneType.F32 M_1 h, Shape.X LaneType.I32 M_2 h_1, VCvtOp.Fnn_Inn.TRUNC_SAT sx zero? h_2 => some none
  | Shape.X LaneType.F32 M_1 h, Shape.X LaneType.I64 M_2 h_1, VCvtOp.Fnn_Inn.TRUNC_SAT sx zero? h_2 => some none
  | Shape.X LaneType.F64 M_1 h, Shape.X LaneType.I32 M_2 h_1, VCvtOp.Fnn_Inn.TRUNC_SAT sx zero? h_2 => some none
  | Shape.X LaneType.F64 M_1 h, Shape.X LaneType.I64 M_2 h_1, VCvtOp.Fnn_Inn.TRUNC_SAT sx zero? h_2 => some none
  | Shape.X LaneType.F32 M_1 h, Shape.X LaneType.I32 M_2 h_1, VCvtOp.Fnn_Inn.RELAXED_TRUNC sx zero? h_2 => some none
  | Shape.X LaneType.F32 M_1 h, Shape.X LaneType.I64 M_2 h_1, VCvtOp.Fnn_Inn.RELAXED_TRUNC sx zero? h_2 => some none
  | Shape.X LaneType.F64 M_1 h, Shape.X LaneType.I32 M_2 h_1, VCvtOp.Fnn_Inn.RELAXED_TRUNC sx zero? h_2 => some none
  | Shape.X LaneType.F64 M_1 h, Shape.X LaneType.I64 M_2 h_1, VCvtOp.Fnn_Inn.RELAXED_TRUNC sx zero? h_2 => some none
  | Shape.X LaneType.F32 M_1 h, Shape.X LaneType.F32 M_2 h_1, VCvtOp.Fnn_Fnn.DEMOTE zero h_2 => some none
  | Shape.X LaneType.F32 M_1 h, Shape.X LaneType.F64 M_2 h_1, VCvtOp.Fnn_Fnn.DEMOTE zero h_2 => some none
  | Shape.X LaneType.F64 M_1 h, Shape.X LaneType.F32 M_2 h_1, VCvtOp.Fnn_Fnn.DEMOTE zero h_2 => some none
  | Shape.X LaneType.F64 M_1 h, Shape.X LaneType.F64 M_2 h_1, VCvtOp.Fnn_Fnn.DEMOTE zero h_2 => some none
  | Shape.X LaneType.F32 M_1 h, Shape.X LaneType.F32 M_2 h_1, VCvtOp.Fnn_Fnn.PROMOTE_LOW h_2 => some (some HalfOp.LOW)
  | Shape.X LaneType.F32 M_1 h, Shape.X LaneType.F64 M_2 h_1, VCvtOp.Fnn_Fnn.PROMOTE_LOW h_2 => some (some HalfOp.LOW)
  | Shape.X LaneType.F64 M_1 h, Shape.X LaneType.F32 M_2 h_1, VCvtOp.Fnn_Fnn.PROMOTE_LOW h_2 => some (some HalfOp.LOW)
  | Shape.X LaneType.F64 M_1 h, Shape.X LaneType.F64 M_2 h_1, VCvtOp.Fnn_Fnn.PROMOTE_LOW h_2 => some (some HalfOp.LOW)
  | _, _, _ => none

def Spec.half : HalfOp → Nat → Nat → Nat
  | HalfOp.LOW, i, j => i
  | HalfOp.HIGH, i, j => j

def Spec.iswizzle_lane_ (N : Nat) (cs : List (iN N)) (i : iN N) : Option (iN N) :=
  if i.toNat < cs.length then cs[i.toNat]?
  else uN.mk? N 0

def Spec.irelaxed_swizzle_lane_ (P : Choices) (N : Nat) (cs : List (iN N)) (i : iN N) : Option (iN N) := do
  if i.toNat < cs.length then cs[i.toNat]?
  else if ∃ n ∈ Spec.signed_ N i.toNat, n < (0 : Int) then uN.mk? N 0
  else
    let c ← uN.mk? N 0
    if cs.length ≠ 0 then
      let i_1 ← cs[i.toNat % cs.length]?
      Spec.relaxed2 P P.R_swizzle c i_1
    else none

def Spec.ivunop_ (f_ : (N : Nat) → (iN N) → Option (iN N)) : Shape → Vec_ VecType.V128 → Option (List (Vec_ VecType.V128))
  | Shape.X LaneType.I32 M h, v_1 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I32 M h) v_1
    let is ← lanes.mapM fun c_1 => f_ (Spec.lsizenn LaneType.I32) c_1
    let vec ← Spec.inv_lanes_ (Shape.X LaneType.I32 M h) is
    some [vec]
  | Shape.X LaneType.I64 M h, v_1 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I64 M h) v_1
    let is ← lanes.mapM fun c_1 => f_ (Spec.lsizenn LaneType.I64) c_1
    let vec ← Spec.inv_lanes_ (Shape.X LaneType.I64 M h) is
    some [vec]
  | Shape.X LaneType.I8 M h, v_1 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I8 M h) v_1
    let is ← lanes.mapM fun c_1 => f_ (Spec.lsizenn LaneType.I8) c_1
    let vec ← Spec.inv_lanes_ (Shape.X LaneType.I8 M h) is
    some [vec]
  | Shape.X LaneType.I16 M h, v_1 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I16 M h) v_1
    let is ← lanes.mapM fun c_1 => f_ (Spec.lsizenn LaneType.I16) c_1
    let vec ← Spec.inv_lanes_ (Shape.X LaneType.I16 M h) is
    some [vec]
  | _, _ => none

def Spec.fvunop_ (f_ : (N : Nat) → (fN N) → Option (List (fN N))) : Shape → Vec_ VecType.V128 → Option (List (Vec_ VecType.V128))
  | Shape.X LaneType.F32 M h, v_1 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.F32 M h) v_1
    let fss ← lanes.mapM fun c_1 => f_ (Spec.sizenn NumType.F32) c_1
    (Spec.setproduct_ fss).mapM fun cs => Spec.inv_lanes_ (Shape.X LaneType.F32 M h) cs
  | Shape.X LaneType.F64 M h, v_1 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.F64 M h) v_1
    let fss ← lanes.mapM fun c_1 => f_ (Spec.sizenn NumType.F64) c_1
    (Spec.setproduct_ fss).mapM fun cs => Spec.inv_lanes_ (Shape.X LaneType.F64 M h) cs
  | _, _ => none

def Spec.ivbinop_ (f_ : (N : Nat) → (iN N) → (iN N) → Option (iN N)) : Shape → Vec_ VecType.V128 → Vec_ VecType.V128 → Option (List (Vec_ VecType.V128))
  | Shape.X LaneType.I32 M h, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I32 M h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I32 M h) v_2
    if lanes.length = lanes_1.length then
      let is ← (List.zip lanes lanes_1).mapM fun (c_1, c_2) => f_ (Spec.lsizenn LaneType.I32) c_1 c_2
      let vec ← Spec.inv_lanes_ (Shape.X LaneType.I32 M h) is
      some [vec]
    else none
  | Shape.X LaneType.I64 M h, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I64 M h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I64 M h) v_2
    if lanes.length = lanes_1.length then
      let is ← (List.zip lanes lanes_1).mapM fun (c_1, c_2) => f_ (Spec.lsizenn LaneType.I64) c_1 c_2
      let vec ← Spec.inv_lanes_ (Shape.X LaneType.I64 M h) is
      some [vec]
    else none
  | Shape.X LaneType.I8 M h, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I8 M h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I8 M h) v_2
    if lanes.length = lanes_1.length then
      let is ← (List.zip lanes lanes_1).mapM fun (c_1, c_2) => f_ (Spec.lsizenn LaneType.I8) c_1 c_2
      let vec ← Spec.inv_lanes_ (Shape.X LaneType.I8 M h) is
      some [vec]
    else none
  | Shape.X LaneType.I16 M h, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I16 M h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I16 M h) v_2
    if lanes.length = lanes_1.length then
      let is ← (List.zip lanes lanes_1).mapM fun (c_1, c_2) => f_ (Spec.lsizenn LaneType.I16) c_1 c_2
      let vec ← Spec.inv_lanes_ (Shape.X LaneType.I16 M h) is
      some [vec]
    else none
  | _, _, _ => none

def Spec.ivbinopsx_ (f_ : (N : Nat) → Sx → (iN N) → (iN N) → Option (iN N)) : Shape → Sx → Vec_ VecType.V128 → Vec_ VecType.V128 → Option (List (Vec_ VecType.V128))
  | Shape.X LaneType.I32 M h, sx, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I32 M h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I32 M h) v_2
    if lanes.length = lanes_1.length then
      let is ← (List.zip lanes lanes_1).mapM fun (c_1, c_2) => f_ (Spec.lsizenn LaneType.I32) sx c_1 c_2
      let vec ← Spec.inv_lanes_ (Shape.X LaneType.I32 M h) is
      some [vec]
    else none
  | Shape.X LaneType.I64 M h, sx, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I64 M h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I64 M h) v_2
    if lanes.length = lanes_1.length then
      let is ← (List.zip lanes lanes_1).mapM fun (c_1, c_2) => f_ (Spec.lsizenn LaneType.I64) sx c_1 c_2
      let vec ← Spec.inv_lanes_ (Shape.X LaneType.I64 M h) is
      some [vec]
    else none
  | Shape.X LaneType.I8 M h, sx, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I8 M h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I8 M h) v_2
    if lanes.length = lanes_1.length then
      let is ← (List.zip lanes lanes_1).mapM fun (c_1, c_2) => f_ (Spec.lsizenn LaneType.I8) sx c_1 c_2
      let vec ← Spec.inv_lanes_ (Shape.X LaneType.I8 M h) is
      some [vec]
    else none
  | Shape.X LaneType.I16 M h, sx, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I16 M h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I16 M h) v_2
    if lanes.length = lanes_1.length then
      let is ← (List.zip lanes lanes_1).mapM fun (c_1, c_2) => f_ (Spec.lsizenn LaneType.I16) sx c_1 c_2
      let vec ← Spec.inv_lanes_ (Shape.X LaneType.I16 M h) is
      some [vec]
    else none
  | _, _, _, _ => none

def Spec.ivbinopsxnd_ (f_ : (N : Nat) → Sx → (iN N) → (iN N) → Option (List (iN N))) : Shape → Sx → Vec_ VecType.V128 → Vec_ VecType.V128 → Option (List (Vec_ VecType.V128))
  | Shape.X LaneType.I32 M h, sx, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I32 M h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I32 M h) v_2
    if lanes.length = lanes_1.length then
      let iss ← (List.zip lanes lanes_1).mapM fun (c_1, c_2) => f_ (Spec.lsizenn LaneType.I32) sx c_1 c_2
      (Spec.setproduct_ iss).mapM fun cs => Spec.inv_lanes_ (Shape.X LaneType.I32 M h) cs
    else none
  | Shape.X LaneType.I64 M h, sx, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I64 M h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I64 M h) v_2
    if lanes.length = lanes_1.length then
      let iss ← (List.zip lanes lanes_1).mapM fun (c_1, c_2) => f_ (Spec.lsizenn LaneType.I64) sx c_1 c_2
      (Spec.setproduct_ iss).mapM fun cs => Spec.inv_lanes_ (Shape.X LaneType.I64 M h) cs
    else none
  | Shape.X LaneType.I8 M h, sx, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I8 M h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I8 M h) v_2
    if lanes.length = lanes_1.length then
      let iss ← (List.zip lanes lanes_1).mapM fun (c_1, c_2) => f_ (Spec.lsizenn LaneType.I8) sx c_1 c_2
      (Spec.setproduct_ iss).mapM fun cs => Spec.inv_lanes_ (Shape.X LaneType.I8 M h) cs
    else none
  | Shape.X LaneType.I16 M h, sx, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I16 M h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I16 M h) v_2
    if lanes.length = lanes_1.length then
      let iss ← (List.zip lanes lanes_1).mapM fun (c_1, c_2) => f_ (Spec.lsizenn LaneType.I16) sx c_1 c_2
      (Spec.setproduct_ iss).mapM fun cs => Spec.inv_lanes_ (Shape.X LaneType.I16 M h) cs
    else none
  | _, _, _, _ => none

def Spec.fvbinop_ (f_ : (N : Nat) → (fN N) → (fN N) → Option (List (fN N))) : Shape → Vec_ VecType.V128 → Vec_ VecType.V128 → Option (List (Vec_ VecType.V128))
  | Shape.X LaneType.F32 M h, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.F32 M h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.F32 M h) v_2
    if lanes.length = lanes_1.length then
      let fss ← (List.zip lanes lanes_1).mapM fun (c_1, c_2) => f_ (Spec.sizenn NumType.F32) c_1 c_2
      (Spec.setproduct_ fss).mapM fun cs => Spec.inv_lanes_ (Shape.X LaneType.F32 M h) cs
    else none
  | Shape.X LaneType.F64 M h, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.F64 M h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.F64 M h) v_2
    if lanes.length = lanes_1.length then
      let fss ← (List.zip lanes lanes_1).mapM fun (c_1, c_2) => f_ (Spec.sizenn NumType.F64) c_1 c_2
      (Spec.setproduct_ fss).mapM fun cs => Spec.inv_lanes_ (Shape.X LaneType.F64 M h) cs
    else none
  | _, _, _ => none

def Spec.ivternopnd_ (f_ : (N : Nat) → (iN N) → (iN N) → (iN N) → Option (List (iN N))) : Shape → Vec_ VecType.V128 → Vec_ VecType.V128 → Vec_ VecType.V128 → Option (List (Vec_ VecType.V128))
  | Shape.X LaneType.I32 M h, v_1, v_2, v_3 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I32 M h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I32 M h) v_2
    let lanes_2 ← Spec.lanes_ (Shape.X LaneType.I32 M h) v_3
    if lanes.length = lanes_1.length ∧ lanes.length = lanes_2.length then
      let iss ← (List.zip lanes (List.zip lanes_1 lanes_2)).mapM fun (c_1, c_2, c_3) => f_ (Spec.lsizenn LaneType.I32) c_1 c_2 c_3
      (Spec.setproduct_ iss).mapM fun cs => Spec.inv_lanes_ (Shape.X LaneType.I32 M h) cs
    else none
  | Shape.X LaneType.I64 M h, v_1, v_2, v_3 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I64 M h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I64 M h) v_2
    let lanes_2 ← Spec.lanes_ (Shape.X LaneType.I64 M h) v_3
    if lanes.length = lanes_1.length ∧ lanes.length = lanes_2.length then
      let iss ← (List.zip lanes (List.zip lanes_1 lanes_2)).mapM fun (c_1, c_2, c_3) => f_ (Spec.lsizenn LaneType.I64) c_1 c_2 c_3
      (Spec.setproduct_ iss).mapM fun cs => Spec.inv_lanes_ (Shape.X LaneType.I64 M h) cs
    else none
  | Shape.X LaneType.I8 M h, v_1, v_2, v_3 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I8 M h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I8 M h) v_2
    let lanes_2 ← Spec.lanes_ (Shape.X LaneType.I8 M h) v_3
    if lanes.length = lanes_1.length ∧ lanes.length = lanes_2.length then
      let iss ← (List.zip lanes (List.zip lanes_1 lanes_2)).mapM fun (c_1, c_2, c_3) => f_ (Spec.lsizenn LaneType.I8) c_1 c_2 c_3
      (Spec.setproduct_ iss).mapM fun cs => Spec.inv_lanes_ (Shape.X LaneType.I8 M h) cs
    else none
  | Shape.X LaneType.I16 M h, v_1, v_2, v_3 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I16 M h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I16 M h) v_2
    let lanes_2 ← Spec.lanes_ (Shape.X LaneType.I16 M h) v_3
    if lanes.length = lanes_1.length ∧ lanes.length = lanes_2.length then
      let iss ← (List.zip lanes (List.zip lanes_1 lanes_2)).mapM fun (c_1, c_2, c_3) => f_ (Spec.lsizenn LaneType.I16) c_1 c_2 c_3
      (Spec.setproduct_ iss).mapM fun cs => Spec.inv_lanes_ (Shape.X LaneType.I16 M h) cs
    else none
  | _, _, _, _ => none

def Spec.fvternop_ (f_ : (N : Nat) → (fN N) → (fN N) → (fN N) → Option (List (fN N))) : Shape → Vec_ VecType.V128 → Vec_ VecType.V128 → Vec_ VecType.V128 → Option (List (Vec_ VecType.V128))
  | Shape.X LaneType.F32 M h, v_1, v_2, v_3 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.F32 M h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.F32 M h) v_2
    let lanes_2 ← Spec.lanes_ (Shape.X LaneType.F32 M h) v_3
    if lanes.length = lanes_1.length ∧ lanes.length = lanes_2.length then
      let fss ← (List.zip lanes (List.zip lanes_1 lanes_2)).mapM fun (c_1, c_2, c_3) => f_ (Spec.sizenn NumType.F32) c_1 c_2 c_3
      (Spec.setproduct_ fss).mapM fun cs => Spec.inv_lanes_ (Shape.X LaneType.F32 M h) cs
    else none
  | Shape.X LaneType.F64 M h, v_1, v_2, v_3 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.F64 M h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.F64 M h) v_2
    let lanes_2 ← Spec.lanes_ (Shape.X LaneType.F64 M h) v_3
    if lanes.length = lanes_1.length ∧ lanes.length = lanes_2.length then
      let fss ← (List.zip lanes (List.zip lanes_1 lanes_2)).mapM fun (c_1, c_2, c_3) => f_ (Spec.sizenn NumType.F64) c_1 c_2 c_3
      (Spec.setproduct_ fss).mapM fun cs => Spec.inv_lanes_ (Shape.X LaneType.F64 M h) cs
    else none
  | _, _, _, _ => none

def Spec.ivrelop_ (f_ : (N : Nat) → (iN N) → (iN N) → Option U32) : Shape → Vec_ VecType.V128 → Vec_ VecType.V128 → Option (Vec_ VecType.V128)
  | Shape.X LaneType.I32 M h, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I32 M h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I32 M h) v_2
    if lanes.length = lanes_1.length then
      let is ← (List.zip lanes lanes_1).mapM fun (c_1, c_2) => do let u32 ← f_ (Spec.lsizenn LaneType.I32) c_1 c_2; let c ← uN.mk? 1 u32.toNat; Spec.extend__ 1 (Spec.lsizenn LaneType.I32) Sx.S c
      Spec.inv_lanes_ (Shape.X LaneType.I32 M h) is
    else none
  | Shape.X LaneType.I64 M h, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I64 M h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I64 M h) v_2
    if lanes.length = lanes_1.length then
      let is ← (List.zip lanes lanes_1).mapM fun (c_1, c_2) => do let u32 ← f_ (Spec.lsizenn LaneType.I64) c_1 c_2; let c ← uN.mk? 1 u32.toNat; Spec.extend__ 1 (Spec.lsizenn LaneType.I64) Sx.S c
      Spec.inv_lanes_ (Shape.X LaneType.I64 M h) is
    else none
  | Shape.X LaneType.I8 M h, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I8 M h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I8 M h) v_2
    if lanes.length = lanes_1.length then
      let is ← (List.zip lanes lanes_1).mapM fun (c_1, c_2) => do let u32 ← f_ (Spec.lsizenn LaneType.I8) c_1 c_2; let c ← uN.mk? 1 u32.toNat; Spec.extend__ 1 (Spec.lsizenn LaneType.I8) Sx.S c
      Spec.inv_lanes_ (Shape.X LaneType.I8 M h) is
    else none
  | Shape.X LaneType.I16 M h, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I16 M h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I16 M h) v_2
    if lanes.length = lanes_1.length then
      let is ← (List.zip lanes lanes_1).mapM fun (c_1, c_2) => do let u32 ← f_ (Spec.lsizenn LaneType.I16) c_1 c_2; let c ← uN.mk? 1 u32.toNat; Spec.extend__ 1 (Spec.lsizenn LaneType.I16) Sx.S c
      Spec.inv_lanes_ (Shape.X LaneType.I16 M h) is
    else none
  | _, _, _ => none

def Spec.ivrelopsx_ (f_ : (N : Nat) → Sx → (iN N) → (iN N) → Option U32) : Shape → Sx → Vec_ VecType.V128 → Vec_ VecType.V128 → Option (Vec_ VecType.V128)
  | Shape.X LaneType.I32 M h, sx, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I32 M h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I32 M h) v_2
    if lanes.length = lanes_1.length then
      let is ← (List.zip lanes lanes_1).mapM fun (c_1, c_2) => do let u32 ← f_ (Spec.lsizenn LaneType.I32) sx c_1 c_2; let c ← uN.mk? 1 u32.toNat; Spec.extend__ 1 (Spec.lsizenn LaneType.I32) Sx.S c
      Spec.inv_lanes_ (Shape.X LaneType.I32 M h) is
    else none
  | Shape.X LaneType.I64 M h, sx, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I64 M h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I64 M h) v_2
    if lanes.length = lanes_1.length then
      let is ← (List.zip lanes lanes_1).mapM fun (c_1, c_2) => do let u32 ← f_ (Spec.lsizenn LaneType.I64) sx c_1 c_2; let c ← uN.mk? 1 u32.toNat; Spec.extend__ 1 (Spec.lsizenn LaneType.I64) Sx.S c
      Spec.inv_lanes_ (Shape.X LaneType.I64 M h) is
    else none
  | Shape.X LaneType.I8 M h, sx, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I8 M h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I8 M h) v_2
    if lanes.length = lanes_1.length then
      let is ← (List.zip lanes lanes_1).mapM fun (c_1, c_2) => do let u32 ← f_ (Spec.lsizenn LaneType.I8) sx c_1 c_2; let c ← uN.mk? 1 u32.toNat; Spec.extend__ 1 (Spec.lsizenn LaneType.I8) Sx.S c
      Spec.inv_lanes_ (Shape.X LaneType.I8 M h) is
    else none
  | Shape.X LaneType.I16 M h, sx, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I16 M h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I16 M h) v_2
    if lanes.length = lanes_1.length then
      let is ← (List.zip lanes lanes_1).mapM fun (c_1, c_2) => do let u32 ← f_ (Spec.lsizenn LaneType.I16) sx c_1 c_2; let c ← uN.mk? 1 u32.toNat; Spec.extend__ 1 (Spec.lsizenn LaneType.I16) Sx.S c
      Spec.inv_lanes_ (Shape.X LaneType.I16 M h) is
    else none
  | _, _, _, _ => none

theorem Lane__of_Inn (v : Inn) : List (uN (Spec.size v.toNumType)) = List (Lane_ v.toLaneType) := by cases v <;> rfl

def Spec.fvrelop_ (f_ : (N : Nat) → (fN N) → (fN N) → Option U32) : Shape → Vec_ VecType.V128 → Vec_ VecType.V128 → Option (Vec_ VecType.V128)
  | Shape.X LaneType.F32 M h, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.F32 M h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.F32 M h) v_2
    if lanes.length = lanes_1.length then
      let is ← (List.zip lanes lanes_1).mapM fun (c_1, c_2) => do let u32 ← f_ (Spec.sizenn NumType.F32) c_1 c_2; let c ← uN.mk? 1 u32.toNat; Spec.extend__ 1 (Spec.sizenn NumType.F32) Sx.S c
      let v ← Spec.inv_isize (Spec.fsize Fnn.F32)
      if h_1 : Shape.X_ok v.toLaneType M then
        let us ← is.mapM fun c_3 => uN.mk? (Spec.size v.toNumType) c_3.toNat
        Spec.inv_lanes_ (Shape.X v.toLaneType M h_1) (cast (Lane__of_Inn v) us)
      else none
    else none
  | Shape.X LaneType.F64 M h, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.F64 M h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.F64 M h) v_2
    if lanes.length = lanes_1.length then
      let is ← (List.zip lanes lanes_1).mapM fun (c_1, c_2) => do let u32 ← f_ (Spec.sizenn NumType.F64) c_1 c_2; let c ← uN.mk? 1 u32.toNat; Spec.extend__ 1 (Spec.sizenn NumType.F64) Sx.S c
      let v ← Spec.inv_isize (Spec.fsize Fnn.F64)
      if h_1 : Shape.X_ok v.toLaneType M then
        let us ← is.mapM fun c_3 => uN.mk? (Spec.size v.toNumType) c_3.toNat
        Spec.inv_lanes_ (Shape.X v.toLaneType M h_1) (cast (Lane__of_Inn v) us)
      else none
    else none
  | _, _, _ => none

def Spec.ivshiftop_ (f_ : (N : Nat) → (iN N) → (iN N) → Option (iN N)) : Shape → Vec_ VecType.V128 → U32 → Option (Vec_ VecType.V128)
  | Shape.X LaneType.I32 M h, v_1, i => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I32 M h) v_1
    let is ← lanes.mapM fun c_1 => f_ (Spec.lsizenn LaneType.I32) c_1 i
    Spec.inv_lanes_ (Shape.X LaneType.I32 M h) is
  | Shape.X LaneType.I64 M h, v_1, i => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I64 M h) v_1
    let is ← lanes.mapM fun c_1 => do let c ← uN.mk? 64 i.toNat; f_ (Spec.lsizenn LaneType.I64) c_1 c
    Spec.inv_lanes_ (Shape.X LaneType.I64 M h) is
  | Shape.X LaneType.I8 M h, v_1, i => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I8 M h) v_1
    let is ← lanes.mapM fun c_1 => do let c ← uN.mk? 8 i.toNat; f_ (Spec.lsizenn LaneType.I8) c_1 c
    Spec.inv_lanes_ (Shape.X LaneType.I8 M h) is
  | Shape.X LaneType.I16 M h, v_1, i => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I16 M h) v_1
    let is ← lanes.mapM fun c_1 => do let c ← uN.mk? 16 i.toNat; f_ (Spec.lsizenn LaneType.I16) c_1 c
    Spec.inv_lanes_ (Shape.X LaneType.I16 M h) is
  | _, _, _ => none

def Spec.ivshiftopsx_ (f_ : (N : Nat) → Sx → (iN N) → (iN N) → Option (iN N)) : Shape → Sx → Vec_ VecType.V128 → U32 → Option (Vec_ VecType.V128)
  | Shape.X LaneType.I32 M h, sx, v_1, i => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I32 M h) v_1
    let is ← lanes.mapM fun c_1 => f_ (Spec.lsizenn LaneType.I32) sx c_1 i
    Spec.inv_lanes_ (Shape.X LaneType.I32 M h) is
  | Shape.X LaneType.I64 M h, sx, v_1, i => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I64 M h) v_1
    let is ← lanes.mapM fun c_1 => do let c ← uN.mk? 64 i.toNat; f_ (Spec.lsizenn LaneType.I64) sx c_1 c
    Spec.inv_lanes_ (Shape.X LaneType.I64 M h) is
  | Shape.X LaneType.I8 M h, sx, v_1, i => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I8 M h) v_1
    let is ← lanes.mapM fun c_1 => do let c ← uN.mk? 8 i.toNat; f_ (Spec.lsizenn LaneType.I8) sx c_1 c
    Spec.inv_lanes_ (Shape.X LaneType.I8 M h) is
  | Shape.X LaneType.I16 M h, sx, v_1, i => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I16 M h) v_1
    let is ← lanes.mapM fun c_1 => do let c ← uN.mk? 16 i.toNat; f_ (Spec.lsizenn LaneType.I16) sx c_1 c
    Spec.inv_lanes_ (Shape.X LaneType.I16 M h) is
  | _, _, _, _ => none

def Spec.ivbitmaskop_ : Shape → Vec_ VecType.V128 → Option U32
  | Shape.X LaneType.I32 M h, v_1 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I32 M h) v_1
    let bits ← lanes.mapM fun c_1 => do let u32 ← Spec.ilt_ (Spec.lsizenn LaneType.I32) Sx.S c_1 (BitVec.ofNat 32 0); Bit.mk? u32.toNat
    if M.i ≤ 32 then
      let i ← Spec.inv_ibits_ 32 (bits ++ List.replicate (32 - M.i) (BitVec.ofNat 1 0))
      Spec.irev_ 32 i
    else none
  | Shape.X LaneType.I64 M h, v_1 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I64 M h) v_1
    let bits ← lanes.mapM fun c_1 => do let u32 ← Spec.ilt_ (Spec.lsizenn LaneType.I64) Sx.S c_1 (BitVec.ofNat 64 0); Bit.mk? u32.toNat
    if M.i ≤ 32 then
      let i ← Spec.inv_ibits_ 32 (bits ++ List.replicate (32 - M.i) (BitVec.ofNat 1 0))
      Spec.irev_ 32 i
    else none
  | Shape.X LaneType.I8 M h, v_1 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I8 M h) v_1
    let bits ← lanes.mapM fun c_1 => do let u32 ← Spec.ilt_ (Spec.lsizenn LaneType.I8) Sx.S c_1 (BitVec.ofNat 8 0); Bit.mk? u32.toNat
    if M.i ≤ 32 then
      let i ← Spec.inv_ibits_ 32 (bits ++ List.replicate (32 - M.i) (BitVec.ofNat 1 0))
      Spec.irev_ 32 i
    else none
  | Shape.X LaneType.I16 M h, v_1 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I16 M h) v_1
    let bits ← lanes.mapM fun c_1 => do let u32 ← Spec.ilt_ (Spec.lsizenn LaneType.I16) Sx.S c_1 (BitVec.ofNat 16 0); Bit.mk? u32.toNat
    if M.i ≤ 32 then
      let i ← Spec.inv_ibits_ 32 (bits ++ List.replicate (32 - M.i) (BitVec.ofNat 1 0))
      Spec.irev_ 32 i
    else none
  | _, _ => none

def Spec.ivswizzlop_ (f_ : (N : Nat) → (List (iN N)) → (iN N) → Option (iN N)) : Shape → Vec_ VecType.V128 → Vec_ VecType.V128 → Option (Vec_ VecType.V128)
  | Shape.X LaneType.I32 M h, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I32 M h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I32 M h) v_2
    let is ← lanes_1.mapM fun c_2 => f_ (Spec.lsizenn LaneType.I32) lanes c_2
    Spec.inv_lanes_ (Shape.X LaneType.I32 M h) is
  | Shape.X LaneType.I64 M h, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I64 M h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I64 M h) v_2
    let is ← lanes_1.mapM fun c_2 => f_ (Spec.lsizenn LaneType.I64) lanes c_2
    Spec.inv_lanes_ (Shape.X LaneType.I64 M h) is
  | Shape.X LaneType.I8 M h, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I8 M h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I8 M h) v_2
    let is ← lanes_1.mapM fun c_2 => f_ (Spec.lsizenn LaneType.I8) lanes c_2
    Spec.inv_lanes_ (Shape.X LaneType.I8 M h) is
  | Shape.X LaneType.I16 M h, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I16 M h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I16 M h) v_2
    let is ← lanes_1.mapM fun c_2 => f_ (Spec.lsizenn LaneType.I16) lanes c_2
    Spec.inv_lanes_ (Shape.X LaneType.I16 M h) is
  | _, _, _ => none

def Spec.ivshufflop_ : Shape → List LaneIdx → Vec_ VecType.V128 → Vec_ VecType.V128 → Option (Vec_ VecType.V128)
  | Shape.X LaneType.I32 M h, is, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I32 M h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I32 M h) v_2
    let lanes_2 ← is.mapM fun i => (lanes ++ lanes_1)[i.toNat]?
    Spec.inv_lanes_ (Shape.X LaneType.I32 M h) lanes_2
  | Shape.X LaneType.I64 M h, is, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I64 M h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I64 M h) v_2
    let lanes_2 ← is.mapM fun i => (lanes ++ lanes_1)[i.toNat]?
    Spec.inv_lanes_ (Shape.X LaneType.I64 M h) lanes_2
  | Shape.X LaneType.I8 M h, is, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I8 M h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I8 M h) v_2
    let lanes_2 ← is.mapM fun i => (lanes ++ lanes_1)[i.toNat]?
    Spec.inv_lanes_ (Shape.X LaneType.I8 M h) lanes_2
  | Shape.X LaneType.I16 M h, is, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I16 M h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I16 M h) v_2
    let lanes_2 ← is.mapM fun i => (lanes ++ lanes_1)[i.toNat]?
    Spec.inv_lanes_ (Shape.X LaneType.I16 M h) lanes_2
  | _, _, _, _ => none

def Spec.vvunop_ : (vectype : VecType) → VVUnOp → Vec_ vectype → Option (List (Vec_ vectype))
  | vnn, VVUnOp.NOT, v => do
    let i ← Spec.inot_ (Spec.vsizenn vnn) v
    some [i]

def Spec.vvbinop_ : (vectype : VecType) → VVBinOp → Vec_ vectype → Vec_ vectype → Option (List (Vec_ vectype))
  | vnn, VVBinOp.AND, v_1, v_2 => do
    let i ← Spec.iand_ (Spec.vsizenn vnn) v_1 v_2
    some [i]
  | vnn, VVBinOp.ANDNOT, v_1, v_2 => do
    let i ← Spec.iandnot_ (Spec.vsizenn vnn) v_1 v_2
    some [i]
  | vnn, VVBinOp.OR, v_1, v_2 => do
    let i ← Spec.ior_ (Spec.vsizenn vnn) v_1 v_2
    some [i]
  | vnn, VVBinOp.XOR, v_1, v_2 => do
    let i ← Spec.ixor_ (Spec.vsizenn vnn) v_1 v_2
    some [i]

def Spec.vvternop_ : (vectype : VecType) → VVTernOp → Vec_ vectype → Vec_ vectype → Vec_ vectype → Option (List (Vec_ vectype))
  | vnn, VVTernOp.BITSELECT, v_1, v_2, v_3 => do
    let i ← Spec.ibitselect_ (Spec.vsizenn vnn) v_1 v_2 v_3
    some [i]

def Spec.vunop_ (P : Choices) : (shape : Shape) → VUnOp shape → Vec_ VecType.V128 → Option (List (Vec_ VecType.V128))
  | Shape.X LaneType.F32 M h, VUnOp.Fnn.ABS, v => Spec.fvunop_ (fun x1 x2 => some (Spec.fabs_ x1 x2)) (Shape.X LaneType.F32 M h) v
  | Shape.X LaneType.F64 M h, VUnOp.Fnn.ABS, v => Spec.fvunop_ (fun x1 x2 => some (Spec.fabs_ x1 x2)) (Shape.X LaneType.F64 M h) v
  | Shape.X LaneType.F32 M h, VUnOp.Fnn.NEG, v => Spec.fvunop_ (fun x1 x2 => some (Spec.fneg_ x1 x2)) (Shape.X LaneType.F32 M h) v
  | Shape.X LaneType.F64 M h, VUnOp.Fnn.NEG, v => Spec.fvunop_ (fun x1 x2 => some (Spec.fneg_ x1 x2)) (Shape.X LaneType.F64 M h) v
  | Shape.X LaneType.F32 M h, VUnOp.Fnn.SQRT, v => Spec.fvunop_ (Spec.fsqrt_ P) (Shape.X LaneType.F32 M h) v
  | Shape.X LaneType.F64 M h, VUnOp.Fnn.SQRT, v => Spec.fvunop_ (Spec.fsqrt_ P) (Shape.X LaneType.F64 M h) v
  | Shape.X LaneType.F32 M h, VUnOp.Fnn.CEIL, v => Spec.fvunop_ (Spec.fceil_ P) (Shape.X LaneType.F32 M h) v
  | Shape.X LaneType.F64 M h, VUnOp.Fnn.CEIL, v => Spec.fvunop_ (Spec.fceil_ P) (Shape.X LaneType.F64 M h) v
  | Shape.X LaneType.F32 M h, VUnOp.Fnn.FLOOR, v => Spec.fvunop_ (Spec.ffloor_ P) (Shape.X LaneType.F32 M h) v
  | Shape.X LaneType.F64 M h, VUnOp.Fnn.FLOOR, v => Spec.fvunop_ (Spec.ffloor_ P) (Shape.X LaneType.F64 M h) v
  | Shape.X LaneType.F32 M h, VUnOp.Fnn.TRUNC, v => Spec.fvunop_ (Spec.ftrunc_ P) (Shape.X LaneType.F32 M h) v
  | Shape.X LaneType.F64 M h, VUnOp.Fnn.TRUNC, v => Spec.fvunop_ (Spec.ftrunc_ P) (Shape.X LaneType.F64 M h) v
  | Shape.X LaneType.F32 M h, VUnOp.Fnn.NEAREST, v => Spec.fvunop_ (Spec.fnearest_ P) (Shape.X LaneType.F32 M h) v
  | Shape.X LaneType.F64 M h, VUnOp.Fnn.NEAREST, v => Spec.fvunop_ (Spec.fnearest_ P) (Shape.X LaneType.F64 M h) v
  | Shape.X LaneType.I32 M h, VUnOp.Jnn.ABS, v => Spec.ivunop_ Spec.iabs_ (Shape.X LaneType.I32 M h) v
  | Shape.X LaneType.I64 M h, VUnOp.Jnn.ABS, v => Spec.ivunop_ Spec.iabs_ (Shape.X LaneType.I64 M h) v
  | Shape.X LaneType.I8 M h, VUnOp.Jnn.ABS, v => Spec.ivunop_ Spec.iabs_ (Shape.X LaneType.I8 M h) v
  | Shape.X LaneType.I16 M h, VUnOp.Jnn.ABS, v => Spec.ivunop_ Spec.iabs_ (Shape.X LaneType.I16 M h) v
  | Shape.X LaneType.I32 M h, VUnOp.Jnn.NEG, v => Spec.ivunop_ Spec.ineg_ (Shape.X LaneType.I32 M h) v
  | Shape.X LaneType.I64 M h, VUnOp.Jnn.NEG, v => Spec.ivunop_ Spec.ineg_ (Shape.X LaneType.I64 M h) v
  | Shape.X LaneType.I8 M h, VUnOp.Jnn.NEG, v => Spec.ivunop_ Spec.ineg_ (Shape.X LaneType.I8 M h) v
  | Shape.X LaneType.I16 M h, VUnOp.Jnn.NEG, v => Spec.ivunop_ Spec.ineg_ (Shape.X LaneType.I16 M h) v
  | Shape.X LaneType.I32 M h, VUnOp.Jnn.POPCNT h_1, v => Spec.ivunop_ Spec.ipopcnt_ (Shape.X LaneType.I32 M h) v
  | Shape.X LaneType.I64 M h, VUnOp.Jnn.POPCNT h_1, v => Spec.ivunop_ Spec.ipopcnt_ (Shape.X LaneType.I64 M h) v
  | Shape.X LaneType.I8 M h, VUnOp.Jnn.POPCNT h_1, v => Spec.ivunop_ Spec.ipopcnt_ (Shape.X LaneType.I8 M h) v
  | Shape.X LaneType.I16 M h, VUnOp.Jnn.POPCNT h_1, v => Spec.ivunop_ Spec.ipopcnt_ (Shape.X LaneType.I16 M h) v

def Spec.vbinop_ (P : Choices) : (shape : Shape) → VBinOp shape → Vec_ VecType.V128 → Vec_ VecType.V128 → Option (List (Vec_ VecType.V128))
  | Shape.X LaneType.I32 M h, VBinOp.Jnn.ADD, v_1, v_2 => Spec.ivbinop_ (fun x1 x2 x3 => some (Spec.iadd_ x1 x2 x3)) (Shape.X LaneType.I32 M h) v_1 v_2
  | Shape.X LaneType.I64 M h, VBinOp.Jnn.ADD, v_1, v_2 => Spec.ivbinop_ (fun x1 x2 x3 => some (Spec.iadd_ x1 x2 x3)) (Shape.X LaneType.I64 M h) v_1 v_2
  | Shape.X LaneType.I8 M h, VBinOp.Jnn.ADD, v_1, v_2 => Spec.ivbinop_ (fun x1 x2 x3 => some (Spec.iadd_ x1 x2 x3)) (Shape.X LaneType.I8 M h) v_1 v_2
  | Shape.X LaneType.I16 M h, VBinOp.Jnn.ADD, v_1, v_2 => Spec.ivbinop_ (fun x1 x2 x3 => some (Spec.iadd_ x1 x2 x3)) (Shape.X LaneType.I16 M h) v_1 v_2
  | Shape.X LaneType.I32 M h, VBinOp.Jnn.SUB, v_1, v_2 => Spec.ivbinop_ Spec.isub_ (Shape.X LaneType.I32 M h) v_1 v_2
  | Shape.X LaneType.I64 M h, VBinOp.Jnn.SUB, v_1, v_2 => Spec.ivbinop_ Spec.isub_ (Shape.X LaneType.I64 M h) v_1 v_2
  | Shape.X LaneType.I8 M h, VBinOp.Jnn.SUB, v_1, v_2 => Spec.ivbinop_ Spec.isub_ (Shape.X LaneType.I8 M h) v_1 v_2
  | Shape.X LaneType.I16 M h, VBinOp.Jnn.SUB, v_1, v_2 => Spec.ivbinop_ Spec.isub_ (Shape.X LaneType.I16 M h) v_1 v_2
  | Shape.X LaneType.I32 M h, VBinOp.Jnn.MUL h_1, v_1, v_2 => Spec.ivbinop_ (fun x1 x2 x3 => some (Spec.imul_ x1 x2 x3)) (Shape.X LaneType.I32 M h) v_1 v_2
  | Shape.X LaneType.I64 M h, VBinOp.Jnn.MUL h_1, v_1, v_2 => Spec.ivbinop_ (fun x1 x2 x3 => some (Spec.imul_ x1 x2 x3)) (Shape.X LaneType.I64 M h) v_1 v_2
  | Shape.X LaneType.I8 M h, VBinOp.Jnn.MUL h_1, v_1, v_2 => Spec.ivbinop_ (fun x1 x2 x3 => some (Spec.imul_ x1 x2 x3)) (Shape.X LaneType.I8 M h) v_1 v_2
  | Shape.X LaneType.I16 M h, VBinOp.Jnn.MUL h_1, v_1, v_2 => Spec.ivbinop_ (fun x1 x2 x3 => some (Spec.imul_ x1 x2 x3)) (Shape.X LaneType.I16 M h) v_1 v_2
  | Shape.X LaneType.I32 M h, VBinOp.Jnn.ADD_SAT sx h_1, v_1, v_2 => Spec.ivbinopsx_ Spec.iadd_sat_ (Shape.X LaneType.I32 M h) sx v_1 v_2
  | Shape.X LaneType.I64 M h, VBinOp.Jnn.ADD_SAT sx h_1, v_1, v_2 => Spec.ivbinopsx_ Spec.iadd_sat_ (Shape.X LaneType.I64 M h) sx v_1 v_2
  | Shape.X LaneType.I8 M h, VBinOp.Jnn.ADD_SAT sx h_1, v_1, v_2 => Spec.ivbinopsx_ Spec.iadd_sat_ (Shape.X LaneType.I8 M h) sx v_1 v_2
  | Shape.X LaneType.I16 M h, VBinOp.Jnn.ADD_SAT sx h_1, v_1, v_2 => Spec.ivbinopsx_ Spec.iadd_sat_ (Shape.X LaneType.I16 M h) sx v_1 v_2
  | Shape.X LaneType.I32 M h, VBinOp.Jnn.SUB_SAT sx h_1, v_1, v_2 => Spec.ivbinopsx_ Spec.isub_sat_ (Shape.X LaneType.I32 M h) sx v_1 v_2
  | Shape.X LaneType.I64 M h, VBinOp.Jnn.SUB_SAT sx h_1, v_1, v_2 => Spec.ivbinopsx_ Spec.isub_sat_ (Shape.X LaneType.I64 M h) sx v_1 v_2
  | Shape.X LaneType.I8 M h, VBinOp.Jnn.SUB_SAT sx h_1, v_1, v_2 => Spec.ivbinopsx_ Spec.isub_sat_ (Shape.X LaneType.I8 M h) sx v_1 v_2
  | Shape.X LaneType.I16 M h, VBinOp.Jnn.SUB_SAT sx h_1, v_1, v_2 => Spec.ivbinopsx_ Spec.isub_sat_ (Shape.X LaneType.I16 M h) sx v_1 v_2
  | Shape.X LaneType.I32 M h, VBinOp.Jnn.MIN sx h_1, v_1, v_2 => Spec.ivbinopsx_ Spec.imin_ (Shape.X LaneType.I32 M h) sx v_1 v_2
  | Shape.X LaneType.I64 M h, VBinOp.Jnn.MIN sx h_1, v_1, v_2 => Spec.ivbinopsx_ Spec.imin_ (Shape.X LaneType.I64 M h) sx v_1 v_2
  | Shape.X LaneType.I8 M h, VBinOp.Jnn.MIN sx h_1, v_1, v_2 => Spec.ivbinopsx_ Spec.imin_ (Shape.X LaneType.I8 M h) sx v_1 v_2
  | Shape.X LaneType.I16 M h, VBinOp.Jnn.MIN sx h_1, v_1, v_2 => Spec.ivbinopsx_ Spec.imin_ (Shape.X LaneType.I16 M h) sx v_1 v_2
  | Shape.X LaneType.I32 M h, VBinOp.Jnn.MAX sx h_1, v_1, v_2 => Spec.ivbinopsx_ Spec.imax_ (Shape.X LaneType.I32 M h) sx v_1 v_2
  | Shape.X LaneType.I64 M h, VBinOp.Jnn.MAX sx h_1, v_1, v_2 => Spec.ivbinopsx_ Spec.imax_ (Shape.X LaneType.I64 M h) sx v_1 v_2
  | Shape.X LaneType.I8 M h, VBinOp.Jnn.MAX sx h_1, v_1, v_2 => Spec.ivbinopsx_ Spec.imax_ (Shape.X LaneType.I8 M h) sx v_1 v_2
  | Shape.X LaneType.I16 M h, VBinOp.Jnn.MAX sx h_1, v_1, v_2 => Spec.ivbinopsx_ Spec.imax_ (Shape.X LaneType.I16 M h) sx v_1 v_2
  | Shape.X LaneType.I32 M h, VBinOp.Jnn.AVGR_U h_1, v_1, v_2 => Spec.ivbinopsx_ Spec.iavgr_ (Shape.X LaneType.I32 M h) Sx.U v_1 v_2
  | Shape.X LaneType.I64 M h, VBinOp.Jnn.AVGR_U h_1, v_1, v_2 => Spec.ivbinopsx_ Spec.iavgr_ (Shape.X LaneType.I64 M h) Sx.U v_1 v_2
  | Shape.X LaneType.I8 M h, VBinOp.Jnn.AVGR_U h_1, v_1, v_2 => Spec.ivbinopsx_ Spec.iavgr_ (Shape.X LaneType.I8 M h) Sx.U v_1 v_2
  | Shape.X LaneType.I16 M h, VBinOp.Jnn.AVGR_U h_1, v_1, v_2 => Spec.ivbinopsx_ Spec.iavgr_ (Shape.X LaneType.I16 M h) Sx.U v_1 v_2
  | Shape.X LaneType.I32 M h, VBinOp.Jnn.Q15MULR_SAT_S h_1, v_1, v_2 => Spec.ivbinopsx_ Spec.iq15mulr_sat_ (Shape.X LaneType.I32 M h) Sx.S v_1 v_2
  | Shape.X LaneType.I64 M h, VBinOp.Jnn.Q15MULR_SAT_S h_1, v_1, v_2 => Spec.ivbinopsx_ Spec.iq15mulr_sat_ (Shape.X LaneType.I64 M h) Sx.S v_1 v_2
  | Shape.X LaneType.I8 M h, VBinOp.Jnn.Q15MULR_SAT_S h_1, v_1, v_2 => Spec.ivbinopsx_ Spec.iq15mulr_sat_ (Shape.X LaneType.I8 M h) Sx.S v_1 v_2
  | Shape.X LaneType.I16 M h, VBinOp.Jnn.Q15MULR_SAT_S h_1, v_1, v_2 => Spec.ivbinopsx_ Spec.iq15mulr_sat_ (Shape.X LaneType.I16 M h) Sx.S v_1 v_2
  | Shape.X LaneType.I32 M h, VBinOp.Jnn.RELAXED_Q15MULR_S h_1, v_1, v_2 => Spec.ivbinopsxnd_ (Spec.irelaxed_q15mulr_ P) (Shape.X LaneType.I32 M h) Sx.S v_1 v_2
  | Shape.X LaneType.I64 M h, VBinOp.Jnn.RELAXED_Q15MULR_S h_1, v_1, v_2 => Spec.ivbinopsxnd_ (Spec.irelaxed_q15mulr_ P) (Shape.X LaneType.I64 M h) Sx.S v_1 v_2
  | Shape.X LaneType.I8 M h, VBinOp.Jnn.RELAXED_Q15MULR_S h_1, v_1, v_2 => Spec.ivbinopsxnd_ (Spec.irelaxed_q15mulr_ P) (Shape.X LaneType.I8 M h) Sx.S v_1 v_2
  | Shape.X LaneType.I16 M h, VBinOp.Jnn.RELAXED_Q15MULR_S h_1, v_1, v_2 => Spec.ivbinopsxnd_ (Spec.irelaxed_q15mulr_ P) (Shape.X LaneType.I16 M h) Sx.S v_1 v_2
  | Shape.X LaneType.F32 M h, VBinOp.Fnn.ADD, v_1, v_2 => Spec.fvbinop_ (Spec.fadd_ P) (Shape.X LaneType.F32 M h) v_1 v_2
  | Shape.X LaneType.F64 M h, VBinOp.Fnn.ADD, v_1, v_2 => Spec.fvbinop_ (Spec.fadd_ P) (Shape.X LaneType.F64 M h) v_1 v_2
  | Shape.X LaneType.F32 M h, VBinOp.Fnn.SUB, v_1, v_2 => Spec.fvbinop_ (Spec.fsub_ P) (Shape.X LaneType.F32 M h) v_1 v_2
  | Shape.X LaneType.F64 M h, VBinOp.Fnn.SUB, v_1, v_2 => Spec.fvbinop_ (Spec.fsub_ P) (Shape.X LaneType.F64 M h) v_1 v_2
  | Shape.X LaneType.F32 M h, VBinOp.Fnn.MUL, v_1, v_2 => Spec.fvbinop_ (Spec.fmul_ P) (Shape.X LaneType.F32 M h) v_1 v_2
  | Shape.X LaneType.F64 M h, VBinOp.Fnn.MUL, v_1, v_2 => Spec.fvbinop_ (Spec.fmul_ P) (Shape.X LaneType.F64 M h) v_1 v_2
  | Shape.X LaneType.F32 M h, VBinOp.Fnn.DIV, v_1, v_2 => Spec.fvbinop_ (Spec.fdiv_ P) (Shape.X LaneType.F32 M h) v_1 v_2
  | Shape.X LaneType.F64 M h, VBinOp.Fnn.DIV, v_1, v_2 => Spec.fvbinop_ (Spec.fdiv_ P) (Shape.X LaneType.F64 M h) v_1 v_2
  | Shape.X LaneType.F32 M h, VBinOp.Fnn.MIN, v_1, v_2 => Spec.fvbinop_ (Spec.fmin_ P) (Shape.X LaneType.F32 M h) v_1 v_2
  | Shape.X LaneType.F64 M h, VBinOp.Fnn.MIN, v_1, v_2 => Spec.fvbinop_ (Spec.fmin_ P) (Shape.X LaneType.F64 M h) v_1 v_2
  | Shape.X LaneType.F32 M h, VBinOp.Fnn.MAX, v_1, v_2 => Spec.fvbinop_ (Spec.fmax_ P) (Shape.X LaneType.F32 M h) v_1 v_2
  | Shape.X LaneType.F64 M h, VBinOp.Fnn.MAX, v_1, v_2 => Spec.fvbinop_ (Spec.fmax_ P) (Shape.X LaneType.F64 M h) v_1 v_2
  | Shape.X LaneType.F32 M h, VBinOp.Fnn.PMIN, v_1, v_2 => Spec.fvbinop_ Spec.fpmin_ (Shape.X LaneType.F32 M h) v_1 v_2
  | Shape.X LaneType.F64 M h, VBinOp.Fnn.PMIN, v_1, v_2 => Spec.fvbinop_ Spec.fpmin_ (Shape.X LaneType.F64 M h) v_1 v_2
  | Shape.X LaneType.F32 M h, VBinOp.Fnn.PMAX, v_1, v_2 => Spec.fvbinop_ Spec.fpmax_ (Shape.X LaneType.F32 M h) v_1 v_2
  | Shape.X LaneType.F64 M h, VBinOp.Fnn.PMAX, v_1, v_2 => Spec.fvbinop_ Spec.fpmax_ (Shape.X LaneType.F64 M h) v_1 v_2
  | Shape.X LaneType.F32 M h, VBinOp.Fnn.RELAXED_MIN, v_1, v_2 => Spec.fvbinop_ (Spec.frelaxed_min_ P) (Shape.X LaneType.F32 M h) v_1 v_2
  | Shape.X LaneType.F64 M h, VBinOp.Fnn.RELAXED_MIN, v_1, v_2 => Spec.fvbinop_ (Spec.frelaxed_min_ P) (Shape.X LaneType.F64 M h) v_1 v_2
  | Shape.X LaneType.F32 M h, VBinOp.Fnn.RELAXED_MAX, v_1, v_2 => Spec.fvbinop_ (Spec.frelaxed_max_ P) (Shape.X LaneType.F32 M h) v_1 v_2
  | Shape.X LaneType.F64 M h, VBinOp.Fnn.RELAXED_MAX, v_1, v_2 => Spec.fvbinop_ (Spec.frelaxed_max_ P) (Shape.X LaneType.F64 M h) v_1 v_2

def Spec.vternop_ (P : Choices) : (shape : Shape) → VTernOp shape → Vec_ VecType.V128 → Vec_ VecType.V128 → Vec_ VecType.V128 → Option (List (Vec_ VecType.V128))
  | Shape.X LaneType.I32 M h, VTernOp.Jnn.RELAXED_LANESELECT, v_1, v_2, v_3 => Spec.ivternopnd_ (Spec.irelaxed_laneselect_ P) (Shape.X LaneType.I32 M h) v_1 v_2 v_3
  | Shape.X LaneType.I64 M h, VTernOp.Jnn.RELAXED_LANESELECT, v_1, v_2, v_3 => Spec.ivternopnd_ (Spec.irelaxed_laneselect_ P) (Shape.X LaneType.I64 M h) v_1 v_2 v_3
  | Shape.X LaneType.I8 M h, VTernOp.Jnn.RELAXED_LANESELECT, v_1, v_2, v_3 => Spec.ivternopnd_ (Spec.irelaxed_laneselect_ P) (Shape.X LaneType.I8 M h) v_1 v_2 v_3
  | Shape.X LaneType.I16 M h, VTernOp.Jnn.RELAXED_LANESELECT, v_1, v_2, v_3 => Spec.ivternopnd_ (Spec.irelaxed_laneselect_ P) (Shape.X LaneType.I16 M h) v_1 v_2 v_3
  | Shape.X LaneType.F32 M h, VTernOp.Fnn.RELAXED_MADD, v_1, v_2, v_3 => Spec.fvternop_ (Spec.frelaxed_madd_ P) (Shape.X LaneType.F32 M h) v_1 v_2 v_3
  | Shape.X LaneType.F64 M h, VTernOp.Fnn.RELAXED_MADD, v_1, v_2, v_3 => Spec.fvternop_ (Spec.frelaxed_madd_ P) (Shape.X LaneType.F64 M h) v_1 v_2 v_3
  | Shape.X LaneType.F32 M h, VTernOp.Fnn.RELAXED_NMADD, v_1, v_2, v_3 => Spec.fvternop_ (Spec.frelaxed_nmadd_ P) (Shape.X LaneType.F32 M h) v_1 v_2 v_3
  | Shape.X LaneType.F64 M h, VTernOp.Fnn.RELAXED_NMADD, v_1, v_2, v_3 => Spec.fvternop_ (Spec.frelaxed_nmadd_ P) (Shape.X LaneType.F64 M h) v_1 v_2 v_3

def Spec.vrelop_ : (shape : Shape) → VRelOp shape → Vec_ VecType.V128 → Vec_ VecType.V128 → Option (Vec_ VecType.V128)
  | Shape.X LaneType.I32 M h, VRelOp.Jnn.EQ, v_1, v_2 => Spec.ivrelop_ (fun x1 x2 x3 => some (Spec.ieq_ x1 x2 x3)) (Shape.X LaneType.I32 M h) v_1 v_2
  | Shape.X LaneType.I64 M h, VRelOp.Jnn.EQ, v_1, v_2 => Spec.ivrelop_ (fun x1 x2 x3 => some (Spec.ieq_ x1 x2 x3)) (Shape.X LaneType.I64 M h) v_1 v_2
  | Shape.X LaneType.I8 M h, VRelOp.Jnn.EQ, v_1, v_2 => Spec.ivrelop_ (fun x1 x2 x3 => some (Spec.ieq_ x1 x2 x3)) (Shape.X LaneType.I8 M h) v_1 v_2
  | Shape.X LaneType.I16 M h, VRelOp.Jnn.EQ, v_1, v_2 => Spec.ivrelop_ (fun x1 x2 x3 => some (Spec.ieq_ x1 x2 x3)) (Shape.X LaneType.I16 M h) v_1 v_2
  | Shape.X LaneType.I32 M h, VRelOp.Jnn.NE, v_1, v_2 => Spec.ivrelop_ (fun x1 x2 x3 => some (Spec.ine_ x1 x2 x3)) (Shape.X LaneType.I32 M h) v_1 v_2
  | Shape.X LaneType.I64 M h, VRelOp.Jnn.NE, v_1, v_2 => Spec.ivrelop_ (fun x1 x2 x3 => some (Spec.ine_ x1 x2 x3)) (Shape.X LaneType.I64 M h) v_1 v_2
  | Shape.X LaneType.I8 M h, VRelOp.Jnn.NE, v_1, v_2 => Spec.ivrelop_ (fun x1 x2 x3 => some (Spec.ine_ x1 x2 x3)) (Shape.X LaneType.I8 M h) v_1 v_2
  | Shape.X LaneType.I16 M h, VRelOp.Jnn.NE, v_1, v_2 => Spec.ivrelop_ (fun x1 x2 x3 => some (Spec.ine_ x1 x2 x3)) (Shape.X LaneType.I16 M h) v_1 v_2
  | Shape.X LaneType.I32 M h, VRelOp.Jnn.LT sx h_1, v_1, v_2 => Spec.ivrelopsx_ Spec.ilt_ (Shape.X LaneType.I32 M h) sx v_1 v_2
  | Shape.X LaneType.I64 M h, VRelOp.Jnn.LT sx h_1, v_1, v_2 => Spec.ivrelopsx_ Spec.ilt_ (Shape.X LaneType.I64 M h) sx v_1 v_2
  | Shape.X LaneType.I8 M h, VRelOp.Jnn.LT sx h_1, v_1, v_2 => Spec.ivrelopsx_ Spec.ilt_ (Shape.X LaneType.I8 M h) sx v_1 v_2
  | Shape.X LaneType.I16 M h, VRelOp.Jnn.LT sx h_1, v_1, v_2 => Spec.ivrelopsx_ Spec.ilt_ (Shape.X LaneType.I16 M h) sx v_1 v_2
  | Shape.X LaneType.I32 M h, VRelOp.Jnn.GT sx h_1, v_1, v_2 => Spec.ivrelopsx_ Spec.igt_ (Shape.X LaneType.I32 M h) sx v_1 v_2
  | Shape.X LaneType.I64 M h, VRelOp.Jnn.GT sx h_1, v_1, v_2 => Spec.ivrelopsx_ Spec.igt_ (Shape.X LaneType.I64 M h) sx v_1 v_2
  | Shape.X LaneType.I8 M h, VRelOp.Jnn.GT sx h_1, v_1, v_2 => Spec.ivrelopsx_ Spec.igt_ (Shape.X LaneType.I8 M h) sx v_1 v_2
  | Shape.X LaneType.I16 M h, VRelOp.Jnn.GT sx h_1, v_1, v_2 => Spec.ivrelopsx_ Spec.igt_ (Shape.X LaneType.I16 M h) sx v_1 v_2
  | Shape.X LaneType.I32 M h, VRelOp.Jnn.LE sx h_1, v_1, v_2 => Spec.ivrelopsx_ Spec.ile_ (Shape.X LaneType.I32 M h) sx v_1 v_2
  | Shape.X LaneType.I64 M h, VRelOp.Jnn.LE sx h_1, v_1, v_2 => Spec.ivrelopsx_ Spec.ile_ (Shape.X LaneType.I64 M h) sx v_1 v_2
  | Shape.X LaneType.I8 M h, VRelOp.Jnn.LE sx h_1, v_1, v_2 => Spec.ivrelopsx_ Spec.ile_ (Shape.X LaneType.I8 M h) sx v_1 v_2
  | Shape.X LaneType.I16 M h, VRelOp.Jnn.LE sx h_1, v_1, v_2 => Spec.ivrelopsx_ Spec.ile_ (Shape.X LaneType.I16 M h) sx v_1 v_2
  | Shape.X LaneType.I32 M h, VRelOp.Jnn.GE sx h_1, v_1, v_2 => Spec.ivrelopsx_ Spec.ige_ (Shape.X LaneType.I32 M h) sx v_1 v_2
  | Shape.X LaneType.I64 M h, VRelOp.Jnn.GE sx h_1, v_1, v_2 => Spec.ivrelopsx_ Spec.ige_ (Shape.X LaneType.I64 M h) sx v_1 v_2
  | Shape.X LaneType.I8 M h, VRelOp.Jnn.GE sx h_1, v_1, v_2 => Spec.ivrelopsx_ Spec.ige_ (Shape.X LaneType.I8 M h) sx v_1 v_2
  | Shape.X LaneType.I16 M h, VRelOp.Jnn.GE sx h_1, v_1, v_2 => Spec.ivrelopsx_ Spec.ige_ (Shape.X LaneType.I16 M h) sx v_1 v_2
  | Shape.X LaneType.F32 M h, VRelOp.Fnn.EQ, v_1, v_2 => Spec.fvrelop_ (fun x1 x2 x3 => some (Spec.feq_ x1 x2 x3)) (Shape.X LaneType.F32 M h) v_1 v_2
  | Shape.X LaneType.F64 M h, VRelOp.Fnn.EQ, v_1, v_2 => Spec.fvrelop_ (fun x1 x2 x3 => some (Spec.feq_ x1 x2 x3)) (Shape.X LaneType.F64 M h) v_1 v_2
  | Shape.X LaneType.F32 M h, VRelOp.Fnn.NE, v_1, v_2 => Spec.fvrelop_ (fun x1 x2 x3 => some (Spec.fne_ x1 x2 x3)) (Shape.X LaneType.F32 M h) v_1 v_2
  | Shape.X LaneType.F64 M h, VRelOp.Fnn.NE, v_1, v_2 => Spec.fvrelop_ (fun x1 x2 x3 => some (Spec.fne_ x1 x2 x3)) (Shape.X LaneType.F64 M h) v_1 v_2
  | Shape.X LaneType.F32 M h, VRelOp.Fnn.LT, v_1, v_2 => Spec.fvrelop_ Spec.flt_ (Shape.X LaneType.F32 M h) v_1 v_2
  | Shape.X LaneType.F64 M h, VRelOp.Fnn.LT, v_1, v_2 => Spec.fvrelop_ Spec.flt_ (Shape.X LaneType.F64 M h) v_1 v_2
  | Shape.X LaneType.F32 M h, VRelOp.Fnn.GT, v_1, v_2 => Spec.fvrelop_ Spec.fgt_ (Shape.X LaneType.F32 M h) v_1 v_2
  | Shape.X LaneType.F64 M h, VRelOp.Fnn.GT, v_1, v_2 => Spec.fvrelop_ Spec.fgt_ (Shape.X LaneType.F64 M h) v_1 v_2
  | Shape.X LaneType.F32 M h, VRelOp.Fnn.LE, v_1, v_2 => Spec.fvrelop_ Spec.fle_ (Shape.X LaneType.F32 M h) v_1 v_2
  | Shape.X LaneType.F64 M h, VRelOp.Fnn.LE, v_1, v_2 => Spec.fvrelop_ Spec.fle_ (Shape.X LaneType.F64 M h) v_1 v_2
  | Shape.X LaneType.F32 M h, VRelOp.Fnn.GE, v_1, v_2 => Spec.fvrelop_ Spec.fge_ (Shape.X LaneType.F32 M h) v_1 v_2
  | Shape.X LaneType.F64 M h, VRelOp.Fnn.GE, v_1, v_2 => Spec.fvrelop_ Spec.fge_ (Shape.X LaneType.F64 M h) v_1 v_2

def Spec.lcvtop__ (P : Choices) : (shape_1 : Shape) → (shape_2 : Shape) → VCvtOp shape_1 shape_2 → Lane_ (Spec.lanetype shape_1) → Option (List (Lane_ (Spec.lanetype shape_2)))
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.I32 M_2 h_1, VCvtOp.Jnn_Jnn.EXTEND half sx h_2, c_1 => do
    let i ← Spec.extend__ (Spec.lsizenn1 LaneType.I32) (Spec.lsizenn2 LaneType.I32) sx c_1
    some [i]
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.I64 M_2 h_1, VCvtOp.Jnn_Jnn.EXTEND half sx h_2, c_1 => do
    let i ← Spec.extend__ (Spec.lsizenn1 LaneType.I32) (Spec.lsizenn2 LaneType.I64) sx c_1
    some [i]
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.I8 M_2 h_1, VCvtOp.Jnn_Jnn.EXTEND half sx h_2, c_1 => do
    let i ← Spec.extend__ (Spec.lsizenn1 LaneType.I32) (Spec.lsizenn2 LaneType.I8) sx c_1
    some [i]
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.I16 M_2 h_1, VCvtOp.Jnn_Jnn.EXTEND half sx h_2, c_1 => do
    let i ← Spec.extend__ (Spec.lsizenn1 LaneType.I32) (Spec.lsizenn2 LaneType.I16) sx c_1
    some [i]
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.I32 M_2 h_1, VCvtOp.Jnn_Jnn.EXTEND half sx h_2, c_1 => do
    let i ← Spec.extend__ (Spec.lsizenn1 LaneType.I64) (Spec.lsizenn2 LaneType.I32) sx c_1
    some [i]
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.I64 M_2 h_1, VCvtOp.Jnn_Jnn.EXTEND half sx h_2, c_1 => do
    let i ← Spec.extend__ (Spec.lsizenn1 LaneType.I64) (Spec.lsizenn2 LaneType.I64) sx c_1
    some [i]
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.I8 M_2 h_1, VCvtOp.Jnn_Jnn.EXTEND half sx h_2, c_1 => do
    let i ← Spec.extend__ (Spec.lsizenn1 LaneType.I64) (Spec.lsizenn2 LaneType.I8) sx c_1
    some [i]
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.I16 M_2 h_1, VCvtOp.Jnn_Jnn.EXTEND half sx h_2, c_1 => do
    let i ← Spec.extend__ (Spec.lsizenn1 LaneType.I64) (Spec.lsizenn2 LaneType.I16) sx c_1
    some [i]
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.I32 M_2 h_1, VCvtOp.Jnn_Jnn.EXTEND half sx h_2, c_1 => do
    let i ← Spec.extend__ (Spec.lsizenn1 LaneType.I8) (Spec.lsizenn2 LaneType.I32) sx c_1
    some [i]
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.I64 M_2 h_1, VCvtOp.Jnn_Jnn.EXTEND half sx h_2, c_1 => do
    let i ← Spec.extend__ (Spec.lsizenn1 LaneType.I8) (Spec.lsizenn2 LaneType.I64) sx c_1
    some [i]
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.I8 M_2 h_1, VCvtOp.Jnn_Jnn.EXTEND half sx h_2, c_1 => do
    let i ← Spec.extend__ (Spec.lsizenn1 LaneType.I8) (Spec.lsizenn2 LaneType.I8) sx c_1
    some [i]
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.I16 M_2 h_1, VCvtOp.Jnn_Jnn.EXTEND half sx h_2, c_1 => do
    let i ← Spec.extend__ (Spec.lsizenn1 LaneType.I8) (Spec.lsizenn2 LaneType.I16) sx c_1
    some [i]
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.I32 M_2 h_1, VCvtOp.Jnn_Jnn.EXTEND half sx h_2, c_1 => do
    let i ← Spec.extend__ (Spec.lsizenn1 LaneType.I16) (Spec.lsizenn2 LaneType.I32) sx c_1
    some [i]
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.I64 M_2 h_1, VCvtOp.Jnn_Jnn.EXTEND half sx h_2, c_1 => do
    let i ← Spec.extend__ (Spec.lsizenn1 LaneType.I16) (Spec.lsizenn2 LaneType.I64) sx c_1
    some [i]
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.I8 M_2 h_1, VCvtOp.Jnn_Jnn.EXTEND half sx h_2, c_1 => do
    let i ← Spec.extend__ (Spec.lsizenn1 LaneType.I16) (Spec.lsizenn2 LaneType.I8) sx c_1
    some [i]
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.I16 M_2 h_1, VCvtOp.Jnn_Jnn.EXTEND half sx h_2, c_1 => do
    let i ← Spec.extend__ (Spec.lsizenn1 LaneType.I16) (Spec.lsizenn2 LaneType.I16) sx c_1
    some [i]
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.F32 M_2 h_1, VCvtOp.Jnn_Fnn.CONVERT half? sx h_2, c_1 => do
    let f ← Spec.convert__ (Spec.lsizenn1 LaneType.I32) (Spec.lsizenn2 LaneType.F32) sx c_1
    some [f]
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.F64 M_2 h_1, VCvtOp.Jnn_Fnn.CONVERT half? sx h_2, c_1 => do
    let f ← Spec.convert__ (Spec.lsizenn1 LaneType.I32) (Spec.lsizenn2 LaneType.F64) sx c_1
    some [f]
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.F32 M_2 h_1, VCvtOp.Jnn_Fnn.CONVERT half? sx h_2, c_1 => do
    let f ← Spec.convert__ (Spec.lsizenn1 LaneType.I64) (Spec.lsizenn2 LaneType.F32) sx c_1
    some [f]
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.F64 M_2 h_1, VCvtOp.Jnn_Fnn.CONVERT half? sx h_2, c_1 => do
    let f ← Spec.convert__ (Spec.lsizenn1 LaneType.I64) (Spec.lsizenn2 LaneType.F64) sx c_1
    some [f]
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.F32 M_2 h_1, VCvtOp.Jnn_Fnn.CONVERT half? sx h_2, c_1 => do
    let f ← Spec.convert__ (Spec.lsizenn1 LaneType.I8) (Spec.lsizenn2 LaneType.F32) sx c_1
    some [f]
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.F64 M_2 h_1, VCvtOp.Jnn_Fnn.CONVERT half? sx h_2, c_1 => do
    let f ← Spec.convert__ (Spec.lsizenn1 LaneType.I8) (Spec.lsizenn2 LaneType.F64) sx c_1
    some [f]
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.F32 M_2 h_1, VCvtOp.Jnn_Fnn.CONVERT half? sx h_2, c_1 => do
    let f ← Spec.convert__ (Spec.lsizenn1 LaneType.I16) (Spec.lsizenn2 LaneType.F32) sx c_1
    some [f]
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.F64 M_2 h_1, VCvtOp.Jnn_Fnn.CONVERT half? sx h_2, c_1 => do
    let f ← Spec.convert__ (Spec.lsizenn1 LaneType.I16) (Spec.lsizenn2 LaneType.F64) sx c_1
    some [f]
  | Shape.X LaneType.F32 M_1 h, Shape.X LaneType.I32 M_2 h_1, VCvtOp.Fnn_Inn.TRUNC_SAT sx zero? h_2, c_1 => do
    let i? ← Spec.trunc_sat__ (Spec.lsizenn1 LaneType.F32) (Spec.lsizenn2 LaneType.I32) sx c_1
    some i?.toList
  | Shape.X LaneType.F32 M_1 h, Shape.X LaneType.I64 M_2 h_1, VCvtOp.Fnn_Inn.TRUNC_SAT sx zero? h_2, c_1 => do
    let i? ← Spec.trunc_sat__ (Spec.lsizenn1 LaneType.F32) (Spec.lsizenn2 LaneType.I64) sx c_1
    some i?.toList
  | Shape.X LaneType.F64 M_1 h, Shape.X LaneType.I32 M_2 h_1, VCvtOp.Fnn_Inn.TRUNC_SAT sx zero? h_2, c_1 => do
    let i? ← Spec.trunc_sat__ (Spec.lsizenn1 LaneType.F64) (Spec.lsizenn2 LaneType.I32) sx c_1
    some i?.toList
  | Shape.X LaneType.F64 M_1 h, Shape.X LaneType.I64 M_2 h_1, VCvtOp.Fnn_Inn.TRUNC_SAT sx zero? h_2, c_1 => do
    let i? ← Spec.trunc_sat__ (Spec.lsizenn1 LaneType.F64) (Spec.lsizenn2 LaneType.I64) sx c_1
    some i?.toList
  | Shape.X LaneType.F32 M_1 h, Shape.X LaneType.I32 M_2 h_1, VCvtOp.Fnn_Inn.RELAXED_TRUNC sx zero? h_2, c_1 => Spec.relaxed_trunc__ P (Spec.lsizenn1 LaneType.F32) (Spec.lsizenn2 LaneType.I32) sx c_1
  | Shape.X LaneType.F32 M_1 h, Shape.X LaneType.I64 M_2 h_1, VCvtOp.Fnn_Inn.RELAXED_TRUNC sx zero? h_2, c_1 => Spec.relaxed_trunc__ P (Spec.lsizenn1 LaneType.F32) (Spec.lsizenn2 LaneType.I64) sx c_1
  | Shape.X LaneType.F64 M_1 h, Shape.X LaneType.I32 M_2 h_1, VCvtOp.Fnn_Inn.RELAXED_TRUNC sx zero? h_2, c_1 => Spec.relaxed_trunc__ P (Spec.lsizenn1 LaneType.F64) (Spec.lsizenn2 LaneType.I32) sx c_1
  | Shape.X LaneType.F64 M_1 h, Shape.X LaneType.I64 M_2 h_1, VCvtOp.Fnn_Inn.RELAXED_TRUNC sx zero? h_2, c_1 => Spec.relaxed_trunc__ P (Spec.lsizenn1 LaneType.F64) (Spec.lsizenn2 LaneType.I64) sx c_1
  | Shape.X LaneType.F32 M_1 h, Shape.X LaneType.F32 M_2 h_1, VCvtOp.Fnn_Fnn.DEMOTE ZeroOp.ZERO h_2, c_1 => Spec.demote__ P (Spec.lsizenn1 LaneType.F32) (Spec.lsizenn2 LaneType.F32) c_1
  | Shape.X LaneType.F32 M_1 h, Shape.X LaneType.F64 M_2 h_1, VCvtOp.Fnn_Fnn.DEMOTE ZeroOp.ZERO h_2, c_1 => Spec.demote__ P (Spec.lsizenn1 LaneType.F32) (Spec.lsizenn2 LaneType.F64) c_1
  | Shape.X LaneType.F64 M_1 h, Shape.X LaneType.F32 M_2 h_1, VCvtOp.Fnn_Fnn.DEMOTE ZeroOp.ZERO h_2, c_1 => Spec.demote__ P (Spec.lsizenn1 LaneType.F64) (Spec.lsizenn2 LaneType.F32) c_1
  | Shape.X LaneType.F64 M_1 h, Shape.X LaneType.F64 M_2 h_1, VCvtOp.Fnn_Fnn.DEMOTE ZeroOp.ZERO h_2, c_1 => Spec.demote__ P (Spec.lsizenn1 LaneType.F64) (Spec.lsizenn2 LaneType.F64) c_1
  | Shape.X LaneType.F32 M_1 h, Shape.X LaneType.F32 M_2 h_1, VCvtOp.Fnn_Fnn.PROMOTE_LOW h_2, c_1 => Spec.promote__ P (Spec.lsizenn1 LaneType.F32) (Spec.lsizenn2 LaneType.F32) c_1
  | Shape.X LaneType.F32 M_1 h, Shape.X LaneType.F64 M_2 h_1, VCvtOp.Fnn_Fnn.PROMOTE_LOW h_2, c_1 => Spec.promote__ P (Spec.lsizenn1 LaneType.F32) (Spec.lsizenn2 LaneType.F64) c_1
  | Shape.X LaneType.F64 M_1 h, Shape.X LaneType.F32 M_2 h_1, VCvtOp.Fnn_Fnn.PROMOTE_LOW h_2, c_1 => Spec.promote__ P (Spec.lsizenn1 LaneType.F64) (Spec.lsizenn2 LaneType.F32) c_1
  | Shape.X LaneType.F64 M_1 h, Shape.X LaneType.F64 M_2 h_1, VCvtOp.Fnn_Fnn.PROMOTE_LOW h_2, c_1 => Spec.promote__ P (Spec.lsizenn1 LaneType.F64) (Spec.lsizenn2 LaneType.F64) c_1
  | _, _, _, _ => none

/-- `$vcvtop__ = …` -/
inductive Spec.vcvtop__ (P : Choices) : (shape_1 : Shape) → (shape_2 : Shape) → VCvtOp shape_1 shape_2 → Vec_ VecType.V128 → Vec_ VecType.V128 → Prop where
  | clause_1 {lnn_1 : Lnn} {M : Dim} {lnn_2 : Lnn} (h : Shape.X_ok lnn_1 M) (h_1 : Shape.X_ok lnn_2 M)
      {vcvtop : VCvtOp (Shape.X lnn_1 M h) (Shape.X lnn_2 M h_1)} {v_1 v : Vec_ VecType.V128}
      {c_1s : List (Lane_ (Spec.lanetype (Shape.X lnn_1 M h)))} {css : List (List (Lane_ lnn_2))}
      {laness : List (List (Lane_ (Spec.lanetype (Shape.X lnn_2 M h_1))))} {vecs : List (Vec_ VecType.V128)} :
      Spec.halfop (Shape.X lnn_1 M h) (Shape.X lnn_2 M h_1) vcvtop = some none →
      Spec.zeroop (Shape.X lnn_1 M h) (Shape.X lnn_2 M h_1) vcvtop = some none →
      Spec.lanes_ (Shape.X lnn_1 M h) v_1 = some c_1s →
      (c_1s.mapM fun c_1 => Spec.lcvtop__ P (Shape.X lnn_1 M h) (Shape.X lnn_2 M h_1) vcvtop c_1) = some laness →
      css = Spec.setproduct_ laness →
      (css.mapM fun cs => Spec.inv_lanes_ (Shape.X lnn_2 M h_1) cs) = some vecs →
      v ∈ vecs →
      Spec.vcvtop__ P (Shape.X lnn_1 M h) (Shape.X lnn_2 M h_1) vcvtop v_1 v
  | clause_2 {lnn_1 : Lnn} {M_1 : Dim} {lnn_2 : Lnn} {M_2 : Dim} (h : Shape.X_ok lnn_1 M_1) (h_1 : Shape.X_ok lnn_2 M_2)
      {vcvtop : VCvtOp (Shape.X lnn_1 M_1 h) (Shape.X lnn_2 M_2 h_1)} {v_1 v : Vec_ VecType.V128} {half : HalfOp}
      {c_1s : List (Lane_ (Spec.lanetype (Shape.X lnn_1 M_1 h)))} {css : List (List (Lane_ lnn_2))}
      {lanes : List (Lane_ (Spec.lanetype (Shape.X lnn_1 M_1 h)))}
      {laness : List (List (Lane_ (Spec.lanetype (Shape.X lnn_2 M_2 h_1))))} {vecs : List (Vec_ VecType.V128)} :
      Spec.halfop (Shape.X lnn_1 M_1 h) (Shape.X lnn_2 M_2 h_1) vcvtop = some (some half) →
      Spec.lanes_ (Shape.X lnn_1 M_1 h) v_1 = some lanes →
      Spec.half half 0 M_2.i + M_2.i ≤ lanes.length →
      c_1s = (lanes.drop (Spec.half half 0 M_2.i)).take M_2.i →
      (c_1s.mapM fun c_1 => Spec.lcvtop__ P (Shape.X lnn_1 M_1 h) (Shape.X lnn_2 M_2 h_1) vcvtop c_1) = some laness →
      css = Spec.setproduct_ laness →
      (css.mapM fun cs => Spec.inv_lanes_ (Shape.X lnn_2 M_2 h_1) cs) = some vecs →
      v ∈ vecs →
      Spec.vcvtop__ P (Shape.X lnn_1 M_1 h) (Shape.X lnn_2 M_2 h_1) vcvtop v_1 v
  | clause_3 {lnn_1 : Lnn} {M_1 : Dim} {lnn_2 : Lnn} {M_2 : Dim} (h : Shape.X_ok lnn_1 M_1) (h_1 : Shape.X_ok lnn_2 M_2)
      {vcvtop : VCvtOp (Shape.X lnn_1 M_1 h) (Shape.X lnn_2 M_2 h_1)} {v_1 v : Vec_ VecType.V128}
      {c_1s : List (Lane_ (Spec.lanetype (Shape.X lnn_1 M_1 h)))} {css : List (List (Lane_ lnn_2))}
      {laness : List (List (Lane_ (Spec.lanetype (Shape.X lnn_2 M_2 h_1))))} {lane : Lane_ lnn_2}
      {vecs : List (Vec_ VecType.V128)} :
      Spec.zeroop (Shape.X lnn_1 M_1 h) (Shape.X lnn_2 M_2 h_1) vcvtop = some (some ZeroOp.ZERO) →
      Spec.lanes_ (Shape.X lnn_1 M_1 h) v_1 = some c_1s →
      (c_1s.mapM fun c_1 => Spec.lcvtop__ P (Shape.X lnn_1 M_1 h) (Shape.X lnn_2 M_2 h_1) vcvtop c_1) = some laness →
      Spec.zero lnn_2 = some lane →
      css = Spec.setproduct_ (List.append laness (List.replicate M_1.i [lane])) →
      (css.mapM fun cs => Spec.inv_lanes_ (Shape.X lnn_2 M_2 h_1) cs) = some vecs →
      v ∈ vecs →
      Spec.vcvtop__ P (Shape.X lnn_1 M_1 h) (Shape.X lnn_2 M_2 h_1) vcvtop v_1 v

def Spec.vshiftop_ : (ishape : IShape) → VShiftOp ishape → Vec_ VecType.V128 → U32 → Option (Vec_ VecType.V128)
  | IShape.mk (Shape.X LaneType.I32 M h) h_1, VShiftOp.Jnn.SHL, v, i => do
    if Spec.lsizenn LaneType.I32 ≠ 0 then
      let c ← uN.mk? 32 (i.toNat % Spec.lsizenn LaneType.I32)
      Spec.ivshiftop_ Spec.ishl_ (Shape.X LaneType.I32 M h) v c
    else none
  | IShape.mk (Shape.X LaneType.I64 M h) h_1, VShiftOp.Jnn.SHL, v, i => do
    if Spec.lsizenn LaneType.I64 ≠ 0 then
      let c ← uN.mk? 32 (i.toNat % Spec.lsizenn LaneType.I64)
      Spec.ivshiftop_ Spec.ishl_ (Shape.X LaneType.I64 M h) v c
    else none
  | IShape.mk (Shape.X LaneType.I8 M h) h_1, VShiftOp.Jnn.SHL, v, i => do
    if Spec.lsizenn LaneType.I8 ≠ 0 then
      let c ← uN.mk? 32 (i.toNat % Spec.lsizenn LaneType.I8)
      Spec.ivshiftop_ Spec.ishl_ (Shape.X LaneType.I8 M h) v c
    else none
  | IShape.mk (Shape.X LaneType.I16 M h) h_1, VShiftOp.Jnn.SHL, v, i => do
    if Spec.lsizenn LaneType.I16 ≠ 0 then
      let c ← uN.mk? 32 (i.toNat % Spec.lsizenn LaneType.I16)
      Spec.ivshiftop_ Spec.ishl_ (Shape.X LaneType.I16 M h) v c
    else none
  | IShape.mk (Shape.X LaneType.I32 M h) h_1, VShiftOp.Jnn.SHR sx, v, i => do
    if Spec.lsizenn LaneType.I32 ≠ 0 then
      let c ← uN.mk? 32 (i.toNat % Spec.lsizenn LaneType.I32)
      Spec.ivshiftopsx_ Spec.ishr_ (Shape.X LaneType.I32 M h) sx v c
    else none
  | IShape.mk (Shape.X LaneType.I64 M h) h_1, VShiftOp.Jnn.SHR sx, v, i => do
    if Spec.lsizenn LaneType.I64 ≠ 0 then
      let c ← uN.mk? 32 (i.toNat % Spec.lsizenn LaneType.I64)
      Spec.ivshiftopsx_ Spec.ishr_ (Shape.X LaneType.I64 M h) sx v c
    else none
  | IShape.mk (Shape.X LaneType.I8 M h) h_1, VShiftOp.Jnn.SHR sx, v, i => do
    if Spec.lsizenn LaneType.I8 ≠ 0 then
      let c ← uN.mk? 32 (i.toNat % Spec.lsizenn LaneType.I8)
      Spec.ivshiftopsx_ Spec.ishr_ (Shape.X LaneType.I8 M h) sx v c
    else none
  | IShape.mk (Shape.X LaneType.I16 M h) h_1, VShiftOp.Jnn.SHR sx, v, i => do
    if Spec.lsizenn LaneType.I16 ≠ 0 then
      let c ← uN.mk? 32 (i.toNat % Spec.lsizenn LaneType.I16)
      Spec.ivshiftopsx_ Spec.ishr_ (Shape.X LaneType.I16 M h) sx v c
    else none
  | _, _, _, _ => none

def Spec.vbitmaskop_ : IShape → Vec_ VecType.V128 → Option U32
  | IShape.mk (Shape.X LaneType.I32 M h) h_1, v => Spec.ivbitmaskop_ (Shape.X LaneType.I32 M h) v
  | IShape.mk (Shape.X LaneType.I64 M h) h_1, v => Spec.ivbitmaskop_ (Shape.X LaneType.I64 M h) v
  | IShape.mk (Shape.X LaneType.I8 M h) h_1, v => Spec.ivbitmaskop_ (Shape.X LaneType.I8 M h) v
  | IShape.mk (Shape.X LaneType.I16 M h) h_1, v => Spec.ivbitmaskop_ (Shape.X LaneType.I16 M h) v
  | _, _ => none

def Spec.vswizzlop_ (P : Choices) : (bshape : BShape) → VSwizzleOp bshape → Vec_ VecType.V128 → Vec_ VecType.V128 → Option (Vec_ VecType.V128)
  | BShape.mk (Shape.X LaneType.I8 M h) h_1, VSwizzleOp.Only.SWIZZLE, v_1, v_2 => Spec.ivswizzlop_ Spec.iswizzle_lane_ (Shape.X LaneType.I8 M h) v_1 v_2
  | BShape.mk (Shape.X LaneType.I8 M h) h_1, VSwizzleOp.Only.RELAXED_SWIZZLE, v_1, v_2 => Spec.ivswizzlop_ (Spec.irelaxed_swizzle_lane_ P) (Shape.X LaneType.I8 M h) v_1 v_2
  | _, _, _, _ => none

def Spec.vshufflop_ : BShape → List LaneIdx → Vec_ VecType.V128 → Vec_ VecType.V128 → Option (Vec_ VecType.V128)
  | BShape.mk (Shape.X LaneType.I8 M h) h_1, is, v_1, v_2 => Spec.ivshufflop_ (Shape.X LaneType.I8 M h) is v_1 v_2
  | _, _, _, _ => none

def Spec.vnarrowop__ : Shape → Shape → Sx → Vec_ VecType.V128 → Vec_ VecType.V128 → Option (Vec_ VecType.V128)
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.I32 M_2 h_1, sx, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I32 M_1 h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I32 M_1 h) v_2
    let is ← lanes.mapM fun c_1 => Spec.narrow__ (Spec.lsize LaneType.I32) (Spec.lsize LaneType.I32) sx c_1
    let is_1 ← lanes_1.mapM fun c_2 => Spec.narrow__ (Spec.lsize LaneType.I32) (Spec.lsize LaneType.I32) sx c_2
    Spec.inv_lanes_ (Shape.X LaneType.I32 M_2 h_1) (is ++ is_1)
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.I64 M_2 h_1, sx, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I32 M_1 h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I32 M_1 h) v_2
    let is ← lanes.mapM fun c_1 => Spec.narrow__ (Spec.lsize LaneType.I32) (Spec.lsize LaneType.I64) sx c_1
    let is_1 ← lanes_1.mapM fun c_2 => Spec.narrow__ (Spec.lsize LaneType.I32) (Spec.lsize LaneType.I64) sx c_2
    Spec.inv_lanes_ (Shape.X LaneType.I64 M_2 h_1) (is ++ is_1)
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.I8 M_2 h_1, sx, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I32 M_1 h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I32 M_1 h) v_2
    let is ← lanes.mapM fun c_1 => Spec.narrow__ (Spec.lsize LaneType.I32) (Spec.lsize LaneType.I8) sx c_1
    let is_1 ← lanes_1.mapM fun c_2 => Spec.narrow__ (Spec.lsize LaneType.I32) (Spec.lsize LaneType.I8) sx c_2
    Spec.inv_lanes_ (Shape.X LaneType.I8 M_2 h_1) (is ++ is_1)
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.I16 M_2 h_1, sx, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I32 M_1 h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I32 M_1 h) v_2
    let is ← lanes.mapM fun c_1 => Spec.narrow__ (Spec.lsize LaneType.I32) (Spec.lsize LaneType.I16) sx c_1
    let is_1 ← lanes_1.mapM fun c_2 => Spec.narrow__ (Spec.lsize LaneType.I32) (Spec.lsize LaneType.I16) sx c_2
    Spec.inv_lanes_ (Shape.X LaneType.I16 M_2 h_1) (is ++ is_1)
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.I32 M_2 h_1, sx, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I64 M_1 h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I64 M_1 h) v_2
    let is ← lanes.mapM fun c_1 => Spec.narrow__ (Spec.lsize LaneType.I64) (Spec.lsize LaneType.I32) sx c_1
    let is_1 ← lanes_1.mapM fun c_2 => Spec.narrow__ (Spec.lsize LaneType.I64) (Spec.lsize LaneType.I32) sx c_2
    Spec.inv_lanes_ (Shape.X LaneType.I32 M_2 h_1) (is ++ is_1)
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.I64 M_2 h_1, sx, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I64 M_1 h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I64 M_1 h) v_2
    let is ← lanes.mapM fun c_1 => Spec.narrow__ (Spec.lsize LaneType.I64) (Spec.lsize LaneType.I64) sx c_1
    let is_1 ← lanes_1.mapM fun c_2 => Spec.narrow__ (Spec.lsize LaneType.I64) (Spec.lsize LaneType.I64) sx c_2
    Spec.inv_lanes_ (Shape.X LaneType.I64 M_2 h_1) (is ++ is_1)
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.I8 M_2 h_1, sx, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I64 M_1 h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I64 M_1 h) v_2
    let is ← lanes.mapM fun c_1 => Spec.narrow__ (Spec.lsize LaneType.I64) (Spec.lsize LaneType.I8) sx c_1
    let is_1 ← lanes_1.mapM fun c_2 => Spec.narrow__ (Spec.lsize LaneType.I64) (Spec.lsize LaneType.I8) sx c_2
    Spec.inv_lanes_ (Shape.X LaneType.I8 M_2 h_1) (is ++ is_1)
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.I16 M_2 h_1, sx, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I64 M_1 h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I64 M_1 h) v_2
    let is ← lanes.mapM fun c_1 => Spec.narrow__ (Spec.lsize LaneType.I64) (Spec.lsize LaneType.I16) sx c_1
    let is_1 ← lanes_1.mapM fun c_2 => Spec.narrow__ (Spec.lsize LaneType.I64) (Spec.lsize LaneType.I16) sx c_2
    Spec.inv_lanes_ (Shape.X LaneType.I16 M_2 h_1) (is ++ is_1)
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.I32 M_2 h_1, sx, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I8 M_1 h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I8 M_1 h) v_2
    let is ← lanes.mapM fun c_1 => Spec.narrow__ (Spec.lsize LaneType.I8) (Spec.lsize LaneType.I32) sx c_1
    let is_1 ← lanes_1.mapM fun c_2 => Spec.narrow__ (Spec.lsize LaneType.I8) (Spec.lsize LaneType.I32) sx c_2
    Spec.inv_lanes_ (Shape.X LaneType.I32 M_2 h_1) (is ++ is_1)
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.I64 M_2 h_1, sx, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I8 M_1 h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I8 M_1 h) v_2
    let is ← lanes.mapM fun c_1 => Spec.narrow__ (Spec.lsize LaneType.I8) (Spec.lsize LaneType.I64) sx c_1
    let is_1 ← lanes_1.mapM fun c_2 => Spec.narrow__ (Spec.lsize LaneType.I8) (Spec.lsize LaneType.I64) sx c_2
    Spec.inv_lanes_ (Shape.X LaneType.I64 M_2 h_1) (is ++ is_1)
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.I8 M_2 h_1, sx, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I8 M_1 h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I8 M_1 h) v_2
    let is ← lanes.mapM fun c_1 => Spec.narrow__ (Spec.lsize LaneType.I8) (Spec.lsize LaneType.I8) sx c_1
    let is_1 ← lanes_1.mapM fun c_2 => Spec.narrow__ (Spec.lsize LaneType.I8) (Spec.lsize LaneType.I8) sx c_2
    Spec.inv_lanes_ (Shape.X LaneType.I8 M_2 h_1) (is ++ is_1)
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.I16 M_2 h_1, sx, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I8 M_1 h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I8 M_1 h) v_2
    let is ← lanes.mapM fun c_1 => Spec.narrow__ (Spec.lsize LaneType.I8) (Spec.lsize LaneType.I16) sx c_1
    let is_1 ← lanes_1.mapM fun c_2 => Spec.narrow__ (Spec.lsize LaneType.I8) (Spec.lsize LaneType.I16) sx c_2
    Spec.inv_lanes_ (Shape.X LaneType.I16 M_2 h_1) (is ++ is_1)
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.I32 M_2 h_1, sx, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I16 M_1 h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I16 M_1 h) v_2
    let is ← lanes.mapM fun c_1 => Spec.narrow__ (Spec.lsize LaneType.I16) (Spec.lsize LaneType.I32) sx c_1
    let is_1 ← lanes_1.mapM fun c_2 => Spec.narrow__ (Spec.lsize LaneType.I16) (Spec.lsize LaneType.I32) sx c_2
    Spec.inv_lanes_ (Shape.X LaneType.I32 M_2 h_1) (is ++ is_1)
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.I64 M_2 h_1, sx, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I16 M_1 h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I16 M_1 h) v_2
    let is ← lanes.mapM fun c_1 => Spec.narrow__ (Spec.lsize LaneType.I16) (Spec.lsize LaneType.I64) sx c_1
    let is_1 ← lanes_1.mapM fun c_2 => Spec.narrow__ (Spec.lsize LaneType.I16) (Spec.lsize LaneType.I64) sx c_2
    Spec.inv_lanes_ (Shape.X LaneType.I64 M_2 h_1) (is ++ is_1)
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.I8 M_2 h_1, sx, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I16 M_1 h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I16 M_1 h) v_2
    let is ← lanes.mapM fun c_1 => Spec.narrow__ (Spec.lsize LaneType.I16) (Spec.lsize LaneType.I8) sx c_1
    let is_1 ← lanes_1.mapM fun c_2 => Spec.narrow__ (Spec.lsize LaneType.I16) (Spec.lsize LaneType.I8) sx c_2
    Spec.inv_lanes_ (Shape.X LaneType.I8 M_2 h_1) (is ++ is_1)
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.I16 M_2 h_1, sx, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I16 M_1 h) v_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I16 M_1 h) v_2
    let is ← lanes.mapM fun c_1 => Spec.narrow__ (Spec.lsize LaneType.I16) (Spec.lsize LaneType.I16) sx c_1
    let is_1 ← lanes_1.mapM fun c_2 => Spec.narrow__ (Spec.lsize LaneType.I16) (Spec.lsize LaneType.I16) sx c_2
    Spec.inv_lanes_ (Shape.X LaneType.I16 M_2 h_1) (is ++ is_1)
  | _, _, _, _, _ => none

def Spec.ivadd_pairwise_ (N : Nat) (is : List (iN N)) : Option (List (iN N)) := do
  let chunks ← chunks? 2 (is.map fun i => i.toNat)
  let ns_1 ← chunks.mapM fun ns => (match ns with | [j_1, j_2] => some j_1 | _ => none)
  let ns_2 ← chunks.mapM fun ns => (match ns with | [j_1, j_2] => some j_2 | _ => none)
  if ns_1.length = ns_2.length then (List.zip ns_1 ns_2).mapM fun (j_1_1, j_2_1) => do let c ← uN.mk? N j_1_1; let c_1 ← uN.mk? N j_2_1; some (Spec.iadd_ N c c_1)
  else none

def Spec.ivextunop__ (f_ : (N : Nat) → (List (iN N)) → Option (List (iN N))) : Shape → Shape → Sx → Vec_ VecType.V128 → Option (Vec_ VecType.V128)
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.I32 M_2 h_1, sx, v_1 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I32 M_1 h) v_1
    let is ← lanes.mapM fun c_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I32) (Spec.lsizenn2 LaneType.I32) sx c_1
    let is_1 ← f_ (Spec.lsizenn2 LaneType.I32) is
    Spec.inv_lanes_ (Shape.X LaneType.I32 M_2 h_1) is_1
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.I64 M_2 h_1, sx, v_1 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I32 M_1 h) v_1
    let is ← lanes.mapM fun c_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I32) (Spec.lsizenn2 LaneType.I64) sx c_1
    let is_1 ← f_ (Spec.lsizenn2 LaneType.I64) is
    Spec.inv_lanes_ (Shape.X LaneType.I64 M_2 h_1) is_1
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.I8 M_2 h_1, sx, v_1 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I32 M_1 h) v_1
    let is ← lanes.mapM fun c_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I32) (Spec.lsizenn2 LaneType.I8) sx c_1
    let is_1 ← f_ (Spec.lsizenn2 LaneType.I8) is
    Spec.inv_lanes_ (Shape.X LaneType.I8 M_2 h_1) is_1
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.I16 M_2 h_1, sx, v_1 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I32 M_1 h) v_1
    let is ← lanes.mapM fun c_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I32) (Spec.lsizenn2 LaneType.I16) sx c_1
    let is_1 ← f_ (Spec.lsizenn2 LaneType.I16) is
    Spec.inv_lanes_ (Shape.X LaneType.I16 M_2 h_1) is_1
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.I32 M_2 h_1, sx, v_1 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I64 M_1 h) v_1
    let is ← lanes.mapM fun c_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I64) (Spec.lsizenn2 LaneType.I32) sx c_1
    let is_1 ← f_ (Spec.lsizenn2 LaneType.I32) is
    Spec.inv_lanes_ (Shape.X LaneType.I32 M_2 h_1) is_1
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.I64 M_2 h_1, sx, v_1 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I64 M_1 h) v_1
    let is ← lanes.mapM fun c_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I64) (Spec.lsizenn2 LaneType.I64) sx c_1
    let is_1 ← f_ (Spec.lsizenn2 LaneType.I64) is
    Spec.inv_lanes_ (Shape.X LaneType.I64 M_2 h_1) is_1
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.I8 M_2 h_1, sx, v_1 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I64 M_1 h) v_1
    let is ← lanes.mapM fun c_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I64) (Spec.lsizenn2 LaneType.I8) sx c_1
    let is_1 ← f_ (Spec.lsizenn2 LaneType.I8) is
    Spec.inv_lanes_ (Shape.X LaneType.I8 M_2 h_1) is_1
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.I16 M_2 h_1, sx, v_1 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I64 M_1 h) v_1
    let is ← lanes.mapM fun c_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I64) (Spec.lsizenn2 LaneType.I16) sx c_1
    let is_1 ← f_ (Spec.lsizenn2 LaneType.I16) is
    Spec.inv_lanes_ (Shape.X LaneType.I16 M_2 h_1) is_1
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.I32 M_2 h_1, sx, v_1 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I8 M_1 h) v_1
    let is ← lanes.mapM fun c_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I8) (Spec.lsizenn2 LaneType.I32) sx c_1
    let is_1 ← f_ (Spec.lsizenn2 LaneType.I32) is
    Spec.inv_lanes_ (Shape.X LaneType.I32 M_2 h_1) is_1
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.I64 M_2 h_1, sx, v_1 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I8 M_1 h) v_1
    let is ← lanes.mapM fun c_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I8) (Spec.lsizenn2 LaneType.I64) sx c_1
    let is_1 ← f_ (Spec.lsizenn2 LaneType.I64) is
    Spec.inv_lanes_ (Shape.X LaneType.I64 M_2 h_1) is_1
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.I8 M_2 h_1, sx, v_1 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I8 M_1 h) v_1
    let is ← lanes.mapM fun c_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I8) (Spec.lsizenn2 LaneType.I8) sx c_1
    let is_1 ← f_ (Spec.lsizenn2 LaneType.I8) is
    Spec.inv_lanes_ (Shape.X LaneType.I8 M_2 h_1) is_1
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.I16 M_2 h_1, sx, v_1 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I8 M_1 h) v_1
    let is ← lanes.mapM fun c_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I8) (Spec.lsizenn2 LaneType.I16) sx c_1
    let is_1 ← f_ (Spec.lsizenn2 LaneType.I16) is
    Spec.inv_lanes_ (Shape.X LaneType.I16 M_2 h_1) is_1
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.I32 M_2 h_1, sx, v_1 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I16 M_1 h) v_1
    let is ← lanes.mapM fun c_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I16) (Spec.lsizenn2 LaneType.I32) sx c_1
    let is_1 ← f_ (Spec.lsizenn2 LaneType.I32) is
    Spec.inv_lanes_ (Shape.X LaneType.I32 M_2 h_1) is_1
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.I64 M_2 h_1, sx, v_1 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I16 M_1 h) v_1
    let is ← lanes.mapM fun c_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I16) (Spec.lsizenn2 LaneType.I64) sx c_1
    let is_1 ← f_ (Spec.lsizenn2 LaneType.I64) is
    Spec.inv_lanes_ (Shape.X LaneType.I64 M_2 h_1) is_1
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.I8 M_2 h_1, sx, v_1 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I16 M_1 h) v_1
    let is ← lanes.mapM fun c_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I16) (Spec.lsizenn2 LaneType.I8) sx c_1
    let is_1 ← f_ (Spec.lsizenn2 LaneType.I8) is
    Spec.inv_lanes_ (Shape.X LaneType.I8 M_2 h_1) is_1
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.I16 M_2 h_1, sx, v_1 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I16 M_1 h) v_1
    let is ← lanes.mapM fun c_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I16) (Spec.lsizenn2 LaneType.I16) sx c_1
    let is_1 ← f_ (Spec.lsizenn2 LaneType.I16) is
    Spec.inv_lanes_ (Shape.X LaneType.I16 M_2 h_1) is_1
  | _, _, _, _ => none

def Spec.vextunop__ : (ishape_1 : IShape) → (ishape_2 : IShape) → VExtUnOp ishape_1 ishape_2 → Vec_ VecType.V128 → Option (Vec_ VecType.V128)
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3, VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE sx h_4, v_1 => Spec.ivextunop__ Spec.ivadd_pairwise_ (Shape.X LaneType.I32 M_1 h) (Shape.X LaneType.I32 M_2 h_2) sx v_1
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3, VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE sx h_4, v_1 => Spec.ivextunop__ Spec.ivadd_pairwise_ (Shape.X LaneType.I32 M_1 h) (Shape.X LaneType.I64 M_2 h_2) sx v_1
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3, VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE sx h_4, v_1 => Spec.ivextunop__ Spec.ivadd_pairwise_ (Shape.X LaneType.I32 M_1 h) (Shape.X LaneType.I8 M_2 h_2) sx v_1
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3, VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE sx h_4, v_1 => Spec.ivextunop__ Spec.ivadd_pairwise_ (Shape.X LaneType.I32 M_1 h) (Shape.X LaneType.I16 M_2 h_2) sx v_1
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3, VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE sx h_4, v_1 => Spec.ivextunop__ Spec.ivadd_pairwise_ (Shape.X LaneType.I64 M_1 h) (Shape.X LaneType.I32 M_2 h_2) sx v_1
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3, VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE sx h_4, v_1 => Spec.ivextunop__ Spec.ivadd_pairwise_ (Shape.X LaneType.I64 M_1 h) (Shape.X LaneType.I64 M_2 h_2) sx v_1
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3, VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE sx h_4, v_1 => Spec.ivextunop__ Spec.ivadd_pairwise_ (Shape.X LaneType.I64 M_1 h) (Shape.X LaneType.I8 M_2 h_2) sx v_1
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3, VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE sx h_4, v_1 => Spec.ivextunop__ Spec.ivadd_pairwise_ (Shape.X LaneType.I64 M_1 h) (Shape.X LaneType.I16 M_2 h_2) sx v_1
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3, VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE sx h_4, v_1 => Spec.ivextunop__ Spec.ivadd_pairwise_ (Shape.X LaneType.I8 M_1 h) (Shape.X LaneType.I32 M_2 h_2) sx v_1
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3, VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE sx h_4, v_1 => Spec.ivextunop__ Spec.ivadd_pairwise_ (Shape.X LaneType.I8 M_1 h) (Shape.X LaneType.I64 M_2 h_2) sx v_1
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3, VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE sx h_4, v_1 => Spec.ivextunop__ Spec.ivadd_pairwise_ (Shape.X LaneType.I8 M_1 h) (Shape.X LaneType.I8 M_2 h_2) sx v_1
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3, VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE sx h_4, v_1 => Spec.ivextunop__ Spec.ivadd_pairwise_ (Shape.X LaneType.I8 M_1 h) (Shape.X LaneType.I16 M_2 h_2) sx v_1
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3, VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE sx h_4, v_1 => Spec.ivextunop__ Spec.ivadd_pairwise_ (Shape.X LaneType.I16 M_1 h) (Shape.X LaneType.I32 M_2 h_2) sx v_1
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3, VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE sx h_4, v_1 => Spec.ivextunop__ Spec.ivadd_pairwise_ (Shape.X LaneType.I16 M_1 h) (Shape.X LaneType.I64 M_2 h_2) sx v_1
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3, VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE sx h_4, v_1 => Spec.ivextunop__ Spec.ivadd_pairwise_ (Shape.X LaneType.I16 M_1 h) (Shape.X LaneType.I8 M_2 h_2) sx v_1
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3, VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE sx h_4, v_1 => Spec.ivextunop__ Spec.ivadd_pairwise_ (Shape.X LaneType.I16 M_1 h) (Shape.X LaneType.I16 M_2 h_2) sx v_1
  | _, _, _, _ => none

def Spec.ivdot_ (N : Nat) (i_1s : List (iN N)) (i_2s : List (iN N)) : Option (List (iN N)) := do
  if i_1s.length = i_2s.length then
    let chunks ← chunks? 2 ((List.zip i_1s i_2s).map fun (i_1, i_2) => Spec.imul_ N i_1 i_2)
    let is_1 ← chunks.mapM fun is => (match is with | [j_1, j_2] => some j_1 | _ => none)
    let is_2 ← chunks.mapM fun is => (match is with | [j_1, j_2] => some j_2 | _ => none)
    if is_1.length = is_2.length then some ((List.zip is_1 is_2).map fun (j_1_1, j_2_1) => Spec.iadd_ N j_1_1 j_2_1)
    else none
  else none

def Spec.ivextbinop__ (f_ : (N : Nat) → (List (iN N)) → (List (iN N)) → Option (List (iN N))) : Shape → Shape → Sx → Sx → LaneIdx → LaneIdx → Vec_ VecType.V128 → Vec_ VecType.V128 → Option (Vec_ VecType.V128)
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.I32 M_2 h_1, sx_1, sx_2, i, k, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I32 M_1 h) v_1
    if i.toNat + k.toNat ≤ lanes.length then
      let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I32 M_1 h) v_2
      if i.toNat + k.toNat ≤ lanes_1.length then
        let is ← ((lanes.drop i.toNat).take k.toNat).mapM fun c_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I32) (Spec.lsizenn2 LaneType.I32) sx_1 c_1
        let is_1 ← ((lanes_1.drop i.toNat).take k.toNat).mapM fun c_2 => Spec.extend__ (Spec.lsizenn1 LaneType.I32) (Spec.lsizenn2 LaneType.I32) sx_2 c_2
        let is_2 ← f_ (Spec.lsizenn2 LaneType.I32) is is_1
        Spec.inv_lanes_ (Shape.X LaneType.I32 M_2 h_1) is_2
      else none
    else none
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.I64 M_2 h_1, sx_1, sx_2, i, k, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I32 M_1 h) v_1
    if i.toNat + k.toNat ≤ lanes.length then
      let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I32 M_1 h) v_2
      if i.toNat + k.toNat ≤ lanes_1.length then
        let is ← ((lanes.drop i.toNat).take k.toNat).mapM fun c_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I32) (Spec.lsizenn2 LaneType.I64) sx_1 c_1
        let is_1 ← ((lanes_1.drop i.toNat).take k.toNat).mapM fun c_2 => Spec.extend__ (Spec.lsizenn1 LaneType.I32) (Spec.lsizenn2 LaneType.I64) sx_2 c_2
        let is_2 ← f_ (Spec.lsizenn2 LaneType.I64) is is_1
        Spec.inv_lanes_ (Shape.X LaneType.I64 M_2 h_1) is_2
      else none
    else none
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.I8 M_2 h_1, sx_1, sx_2, i, k, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I32 M_1 h) v_1
    if i.toNat + k.toNat ≤ lanes.length then
      let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I32 M_1 h) v_2
      if i.toNat + k.toNat ≤ lanes_1.length then
        let is ← ((lanes.drop i.toNat).take k.toNat).mapM fun c_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I32) (Spec.lsizenn2 LaneType.I8) sx_1 c_1
        let is_1 ← ((lanes_1.drop i.toNat).take k.toNat).mapM fun c_2 => Spec.extend__ (Spec.lsizenn1 LaneType.I32) (Spec.lsizenn2 LaneType.I8) sx_2 c_2
        let is_2 ← f_ (Spec.lsizenn2 LaneType.I8) is is_1
        Spec.inv_lanes_ (Shape.X LaneType.I8 M_2 h_1) is_2
      else none
    else none
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.I16 M_2 h_1, sx_1, sx_2, i, k, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I32 M_1 h) v_1
    if i.toNat + k.toNat ≤ lanes.length then
      let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I32 M_1 h) v_2
      if i.toNat + k.toNat ≤ lanes_1.length then
        let is ← ((lanes.drop i.toNat).take k.toNat).mapM fun c_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I32) (Spec.lsizenn2 LaneType.I16) sx_1 c_1
        let is_1 ← ((lanes_1.drop i.toNat).take k.toNat).mapM fun c_2 => Spec.extend__ (Spec.lsizenn1 LaneType.I32) (Spec.lsizenn2 LaneType.I16) sx_2 c_2
        let is_2 ← f_ (Spec.lsizenn2 LaneType.I16) is is_1
        Spec.inv_lanes_ (Shape.X LaneType.I16 M_2 h_1) is_2
      else none
    else none
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.I32 M_2 h_1, sx_1, sx_2, i, k, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I64 M_1 h) v_1
    if i.toNat + k.toNat ≤ lanes.length then
      let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I64 M_1 h) v_2
      if i.toNat + k.toNat ≤ lanes_1.length then
        let is ← ((lanes.drop i.toNat).take k.toNat).mapM fun c_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I64) (Spec.lsizenn2 LaneType.I32) sx_1 c_1
        let is_1 ← ((lanes_1.drop i.toNat).take k.toNat).mapM fun c_2 => Spec.extend__ (Spec.lsizenn1 LaneType.I64) (Spec.lsizenn2 LaneType.I32) sx_2 c_2
        let is_2 ← f_ (Spec.lsizenn2 LaneType.I32) is is_1
        Spec.inv_lanes_ (Shape.X LaneType.I32 M_2 h_1) is_2
      else none
    else none
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.I64 M_2 h_1, sx_1, sx_2, i, k, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I64 M_1 h) v_1
    if i.toNat + k.toNat ≤ lanes.length then
      let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I64 M_1 h) v_2
      if i.toNat + k.toNat ≤ lanes_1.length then
        let is ← ((lanes.drop i.toNat).take k.toNat).mapM fun c_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I64) (Spec.lsizenn2 LaneType.I64) sx_1 c_1
        let is_1 ← ((lanes_1.drop i.toNat).take k.toNat).mapM fun c_2 => Spec.extend__ (Spec.lsizenn1 LaneType.I64) (Spec.lsizenn2 LaneType.I64) sx_2 c_2
        let is_2 ← f_ (Spec.lsizenn2 LaneType.I64) is is_1
        Spec.inv_lanes_ (Shape.X LaneType.I64 M_2 h_1) is_2
      else none
    else none
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.I8 M_2 h_1, sx_1, sx_2, i, k, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I64 M_1 h) v_1
    if i.toNat + k.toNat ≤ lanes.length then
      let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I64 M_1 h) v_2
      if i.toNat + k.toNat ≤ lanes_1.length then
        let is ← ((lanes.drop i.toNat).take k.toNat).mapM fun c_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I64) (Spec.lsizenn2 LaneType.I8) sx_1 c_1
        let is_1 ← ((lanes_1.drop i.toNat).take k.toNat).mapM fun c_2 => Spec.extend__ (Spec.lsizenn1 LaneType.I64) (Spec.lsizenn2 LaneType.I8) sx_2 c_2
        let is_2 ← f_ (Spec.lsizenn2 LaneType.I8) is is_1
        Spec.inv_lanes_ (Shape.X LaneType.I8 M_2 h_1) is_2
      else none
    else none
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.I16 M_2 h_1, sx_1, sx_2, i, k, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I64 M_1 h) v_1
    if i.toNat + k.toNat ≤ lanes.length then
      let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I64 M_1 h) v_2
      if i.toNat + k.toNat ≤ lanes_1.length then
        let is ← ((lanes.drop i.toNat).take k.toNat).mapM fun c_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I64) (Spec.lsizenn2 LaneType.I16) sx_1 c_1
        let is_1 ← ((lanes_1.drop i.toNat).take k.toNat).mapM fun c_2 => Spec.extend__ (Spec.lsizenn1 LaneType.I64) (Spec.lsizenn2 LaneType.I16) sx_2 c_2
        let is_2 ← f_ (Spec.lsizenn2 LaneType.I16) is is_1
        Spec.inv_lanes_ (Shape.X LaneType.I16 M_2 h_1) is_2
      else none
    else none
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.I32 M_2 h_1, sx_1, sx_2, i, k, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I8 M_1 h) v_1
    if i.toNat + k.toNat ≤ lanes.length then
      let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I8 M_1 h) v_2
      if i.toNat + k.toNat ≤ lanes_1.length then
        let is ← ((lanes.drop i.toNat).take k.toNat).mapM fun c_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I8) (Spec.lsizenn2 LaneType.I32) sx_1 c_1
        let is_1 ← ((lanes_1.drop i.toNat).take k.toNat).mapM fun c_2 => Spec.extend__ (Spec.lsizenn1 LaneType.I8) (Spec.lsizenn2 LaneType.I32) sx_2 c_2
        let is_2 ← f_ (Spec.lsizenn2 LaneType.I32) is is_1
        Spec.inv_lanes_ (Shape.X LaneType.I32 M_2 h_1) is_2
      else none
    else none
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.I64 M_2 h_1, sx_1, sx_2, i, k, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I8 M_1 h) v_1
    if i.toNat + k.toNat ≤ lanes.length then
      let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I8 M_1 h) v_2
      if i.toNat + k.toNat ≤ lanes_1.length then
        let is ← ((lanes.drop i.toNat).take k.toNat).mapM fun c_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I8) (Spec.lsizenn2 LaneType.I64) sx_1 c_1
        let is_1 ← ((lanes_1.drop i.toNat).take k.toNat).mapM fun c_2 => Spec.extend__ (Spec.lsizenn1 LaneType.I8) (Spec.lsizenn2 LaneType.I64) sx_2 c_2
        let is_2 ← f_ (Spec.lsizenn2 LaneType.I64) is is_1
        Spec.inv_lanes_ (Shape.X LaneType.I64 M_2 h_1) is_2
      else none
    else none
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.I8 M_2 h_1, sx_1, sx_2, i, k, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I8 M_1 h) v_1
    if i.toNat + k.toNat ≤ lanes.length then
      let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I8 M_1 h) v_2
      if i.toNat + k.toNat ≤ lanes_1.length then
        let is ← ((lanes.drop i.toNat).take k.toNat).mapM fun c_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I8) (Spec.lsizenn2 LaneType.I8) sx_1 c_1
        let is_1 ← ((lanes_1.drop i.toNat).take k.toNat).mapM fun c_2 => Spec.extend__ (Spec.lsizenn1 LaneType.I8) (Spec.lsizenn2 LaneType.I8) sx_2 c_2
        let is_2 ← f_ (Spec.lsizenn2 LaneType.I8) is is_1
        Spec.inv_lanes_ (Shape.X LaneType.I8 M_2 h_1) is_2
      else none
    else none
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.I16 M_2 h_1, sx_1, sx_2, i, k, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I8 M_1 h) v_1
    if i.toNat + k.toNat ≤ lanes.length then
      let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I8 M_1 h) v_2
      if i.toNat + k.toNat ≤ lanes_1.length then
        let is ← ((lanes.drop i.toNat).take k.toNat).mapM fun c_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I8) (Spec.lsizenn2 LaneType.I16) sx_1 c_1
        let is_1 ← ((lanes_1.drop i.toNat).take k.toNat).mapM fun c_2 => Spec.extend__ (Spec.lsizenn1 LaneType.I8) (Spec.lsizenn2 LaneType.I16) sx_2 c_2
        let is_2 ← f_ (Spec.lsizenn2 LaneType.I16) is is_1
        Spec.inv_lanes_ (Shape.X LaneType.I16 M_2 h_1) is_2
      else none
    else none
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.I32 M_2 h_1, sx_1, sx_2, i, k, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I16 M_1 h) v_1
    if i.toNat + k.toNat ≤ lanes.length then
      let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I16 M_1 h) v_2
      if i.toNat + k.toNat ≤ lanes_1.length then
        let is ← ((lanes.drop i.toNat).take k.toNat).mapM fun c_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I16) (Spec.lsizenn2 LaneType.I32) sx_1 c_1
        let is_1 ← ((lanes_1.drop i.toNat).take k.toNat).mapM fun c_2 => Spec.extend__ (Spec.lsizenn1 LaneType.I16) (Spec.lsizenn2 LaneType.I32) sx_2 c_2
        let is_2 ← f_ (Spec.lsizenn2 LaneType.I32) is is_1
        Spec.inv_lanes_ (Shape.X LaneType.I32 M_2 h_1) is_2
      else none
    else none
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.I64 M_2 h_1, sx_1, sx_2, i, k, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I16 M_1 h) v_1
    if i.toNat + k.toNat ≤ lanes.length then
      let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I16 M_1 h) v_2
      if i.toNat + k.toNat ≤ lanes_1.length then
        let is ← ((lanes.drop i.toNat).take k.toNat).mapM fun c_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I16) (Spec.lsizenn2 LaneType.I64) sx_1 c_1
        let is_1 ← ((lanes_1.drop i.toNat).take k.toNat).mapM fun c_2 => Spec.extend__ (Spec.lsizenn1 LaneType.I16) (Spec.lsizenn2 LaneType.I64) sx_2 c_2
        let is_2 ← f_ (Spec.lsizenn2 LaneType.I64) is is_1
        Spec.inv_lanes_ (Shape.X LaneType.I64 M_2 h_1) is_2
      else none
    else none
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.I8 M_2 h_1, sx_1, sx_2, i, k, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I16 M_1 h) v_1
    if i.toNat + k.toNat ≤ lanes.length then
      let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I16 M_1 h) v_2
      if i.toNat + k.toNat ≤ lanes_1.length then
        let is ← ((lanes.drop i.toNat).take k.toNat).mapM fun c_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I16) (Spec.lsizenn2 LaneType.I8) sx_1 c_1
        let is_1 ← ((lanes_1.drop i.toNat).take k.toNat).mapM fun c_2 => Spec.extend__ (Spec.lsizenn1 LaneType.I16) (Spec.lsizenn2 LaneType.I8) sx_2 c_2
        let is_2 ← f_ (Spec.lsizenn2 LaneType.I8) is is_1
        Spec.inv_lanes_ (Shape.X LaneType.I8 M_2 h_1) is_2
      else none
    else none
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.I16 M_2 h_1, sx_1, sx_2, i, k, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I16 M_1 h) v_1
    if i.toNat + k.toNat ≤ lanes.length then
      let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I16 M_1 h) v_2
      if i.toNat + k.toNat ≤ lanes_1.length then
        let is ← ((lanes.drop i.toNat).take k.toNat).mapM fun c_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I16) (Spec.lsizenn2 LaneType.I16) sx_1 c_1
        let is_1 ← ((lanes_1.drop i.toNat).take k.toNat).mapM fun c_2 => Spec.extend__ (Spec.lsizenn1 LaneType.I16) (Spec.lsizenn2 LaneType.I16) sx_2 c_2
        let is_2 ← f_ (Spec.lsizenn2 LaneType.I16) is is_1
        Spec.inv_lanes_ (Shape.X LaneType.I16 M_2 h_1) is_2
      else none
    else none
  | _, _, _, _, _, _, _, _ => none

def Spec.ivmul_ (N : Nat) (i_1s : List (iN N)) (i_2s : List (iN N)) : Option (List (iN N)) :=
  if i_1s.length = i_2s.length then some ((List.zip i_1s i_2s).map fun (i_1, i_2) => Spec.imul_ N i_1 i_2)
  else none

def Spec.ivdot_sat_ (N : Nat) (i_1s : List (iN N)) (i_2s : List (iN N)) : Option (List (iN N)) := do
  if i_1s.length = i_2s.length then
    let chunks ← chunks? 2 ((List.zip i_1s i_2s).map fun (i_1, i_2) => Spec.imul_ N i_1 i_2)
    let is_1 ← chunks.mapM fun is => (match is with | [j_1, j_2] => some j_1 | _ => none)
    let is_2 ← chunks.mapM fun is => (match is with | [j_1, j_2] => some j_2 | _ => none)
    if is_1.length = is_2.length then (List.zip is_1 is_2).mapM fun (j_1_1, j_2_1) => Spec.iadd_sat_ N Sx.S j_1_1 j_2_1
    else none
  else none

def Spec.ivrelaxed_dot_ (P : Choices) (N : Nat) (i_1s : List (iN N)) (i_2s : List (iN N)) : Option (List (iN N)) := do
  let is ← Spec.ivdot_ N i_1s i_2s
  let is_1 ← Spec.ivdot_sat_ N i_1s i_2s
  Spec.relaxed2 P P.R_idot is is_1

def Spec.vextbinop__ (P : Choices) : (ishape_1 : IShape) → (ishape_2 : IShape) → VExtBinOp ishape_1 ishape_2 → Vec_ VecType.V128 → Vec_ VecType.V128 → Option (Vec_ VecType.V128)
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.EXTMUL half sx h_4, v_1, v_2 => do
    let c ← uN.mk? 8 (Spec.half half 0 M_2.i)
    let c_1 ← uN.mk? 8 M_2.i
    Spec.ivextbinop__ Spec.ivmul_ (Shape.X LaneType.I32 M_1 h) (Shape.X LaneType.I32 M_2 h_2) sx sx c c_1 v_1 v_2
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.EXTMUL half sx h_4, v_1, v_2 => do
    let c ← uN.mk? 8 (Spec.half half 0 M_2.i)
    let c_1 ← uN.mk? 8 M_2.i
    Spec.ivextbinop__ Spec.ivmul_ (Shape.X LaneType.I32 M_1 h) (Shape.X LaneType.I64 M_2 h_2) sx sx c c_1 v_1 v_2
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.EXTMUL half sx h_4, v_1, v_2 => do
    let c ← uN.mk? 8 (Spec.half half 0 M_2.i)
    let c_1 ← uN.mk? 8 M_2.i
    Spec.ivextbinop__ Spec.ivmul_ (Shape.X LaneType.I32 M_1 h) (Shape.X LaneType.I8 M_2 h_2) sx sx c c_1 v_1 v_2
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.EXTMUL half sx h_4, v_1, v_2 => do
    let c ← uN.mk? 8 (Spec.half half 0 M_2.i)
    let c_1 ← uN.mk? 8 M_2.i
    Spec.ivextbinop__ Spec.ivmul_ (Shape.X LaneType.I32 M_1 h) (Shape.X LaneType.I16 M_2 h_2) sx sx c c_1 v_1 v_2
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.EXTMUL half sx h_4, v_1, v_2 => do
    let c ← uN.mk? 8 (Spec.half half 0 M_2.i)
    let c_1 ← uN.mk? 8 M_2.i
    Spec.ivextbinop__ Spec.ivmul_ (Shape.X LaneType.I64 M_1 h) (Shape.X LaneType.I32 M_2 h_2) sx sx c c_1 v_1 v_2
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.EXTMUL half sx h_4, v_1, v_2 => do
    let c ← uN.mk? 8 (Spec.half half 0 M_2.i)
    let c_1 ← uN.mk? 8 M_2.i
    Spec.ivextbinop__ Spec.ivmul_ (Shape.X LaneType.I64 M_1 h) (Shape.X LaneType.I64 M_2 h_2) sx sx c c_1 v_1 v_2
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.EXTMUL half sx h_4, v_1, v_2 => do
    let c ← uN.mk? 8 (Spec.half half 0 M_2.i)
    let c_1 ← uN.mk? 8 M_2.i
    Spec.ivextbinop__ Spec.ivmul_ (Shape.X LaneType.I64 M_1 h) (Shape.X LaneType.I8 M_2 h_2) sx sx c c_1 v_1 v_2
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.EXTMUL half sx h_4, v_1, v_2 => do
    let c ← uN.mk? 8 (Spec.half half 0 M_2.i)
    let c_1 ← uN.mk? 8 M_2.i
    Spec.ivextbinop__ Spec.ivmul_ (Shape.X LaneType.I64 M_1 h) (Shape.X LaneType.I16 M_2 h_2) sx sx c c_1 v_1 v_2
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.EXTMUL half sx h_4, v_1, v_2 => do
    let c ← uN.mk? 8 (Spec.half half 0 M_2.i)
    let c_1 ← uN.mk? 8 M_2.i
    Spec.ivextbinop__ Spec.ivmul_ (Shape.X LaneType.I8 M_1 h) (Shape.X LaneType.I32 M_2 h_2) sx sx c c_1 v_1 v_2
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.EXTMUL half sx h_4, v_1, v_2 => do
    let c ← uN.mk? 8 (Spec.half half 0 M_2.i)
    let c_1 ← uN.mk? 8 M_2.i
    Spec.ivextbinop__ Spec.ivmul_ (Shape.X LaneType.I8 M_1 h) (Shape.X LaneType.I64 M_2 h_2) sx sx c c_1 v_1 v_2
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.EXTMUL half sx h_4, v_1, v_2 => do
    let c ← uN.mk? 8 (Spec.half half 0 M_2.i)
    let c_1 ← uN.mk? 8 M_2.i
    Spec.ivextbinop__ Spec.ivmul_ (Shape.X LaneType.I8 M_1 h) (Shape.X LaneType.I8 M_2 h_2) sx sx c c_1 v_1 v_2
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.EXTMUL half sx h_4, v_1, v_2 => do
    let c ← uN.mk? 8 (Spec.half half 0 M_2.i)
    let c_1 ← uN.mk? 8 M_2.i
    Spec.ivextbinop__ Spec.ivmul_ (Shape.X LaneType.I8 M_1 h) (Shape.X LaneType.I16 M_2 h_2) sx sx c c_1 v_1 v_2
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.EXTMUL half sx h_4, v_1, v_2 => do
    let c ← uN.mk? 8 (Spec.half half 0 M_2.i)
    let c_1 ← uN.mk? 8 M_2.i
    Spec.ivextbinop__ Spec.ivmul_ (Shape.X LaneType.I16 M_1 h) (Shape.X LaneType.I32 M_2 h_2) sx sx c c_1 v_1 v_2
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.EXTMUL half sx h_4, v_1, v_2 => do
    let c ← uN.mk? 8 (Spec.half half 0 M_2.i)
    let c_1 ← uN.mk? 8 M_2.i
    Spec.ivextbinop__ Spec.ivmul_ (Shape.X LaneType.I16 M_1 h) (Shape.X LaneType.I64 M_2 h_2) sx sx c c_1 v_1 v_2
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.EXTMUL half sx h_4, v_1, v_2 => do
    let c ← uN.mk? 8 (Spec.half half 0 M_2.i)
    let c_1 ← uN.mk? 8 M_2.i
    Spec.ivextbinop__ Spec.ivmul_ (Shape.X LaneType.I16 M_1 h) (Shape.X LaneType.I8 M_2 h_2) sx sx c c_1 v_1 v_2
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.EXTMUL half sx h_4, v_1, v_2 => do
    let c ← uN.mk? 8 (Spec.half half 0 M_2.i)
    let c_1 ← uN.mk? 8 M_2.i
    Spec.ivextbinop__ Spec.ivmul_ (Shape.X LaneType.I16 M_1 h) (Shape.X LaneType.I16 M_2 h_2) sx sx c c_1 v_1 v_2
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.DOT_S h_4, v_1, v_2 => do
    let c ← uN.mk? 8 M_1.i
    Spec.ivextbinop__ Spec.ivdot_ (Shape.X LaneType.I32 M_1 h) (Shape.X LaneType.I32 M_2 h_2) Sx.S Sx.S (BitVec.ofNat 8 0) c v_1 v_2
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.DOT_S h_4, v_1, v_2 => do
    let c ← uN.mk? 8 M_1.i
    Spec.ivextbinop__ Spec.ivdot_ (Shape.X LaneType.I32 M_1 h) (Shape.X LaneType.I64 M_2 h_2) Sx.S Sx.S (BitVec.ofNat 8 0) c v_1 v_2
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.DOT_S h_4, v_1, v_2 => do
    let c ← uN.mk? 8 M_1.i
    Spec.ivextbinop__ Spec.ivdot_ (Shape.X LaneType.I32 M_1 h) (Shape.X LaneType.I8 M_2 h_2) Sx.S Sx.S (BitVec.ofNat 8 0) c v_1 v_2
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.DOT_S h_4, v_1, v_2 => do
    let c ← uN.mk? 8 M_1.i
    Spec.ivextbinop__ Spec.ivdot_ (Shape.X LaneType.I32 M_1 h) (Shape.X LaneType.I16 M_2 h_2) Sx.S Sx.S (BitVec.ofNat 8 0) c v_1 v_2
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.DOT_S h_4, v_1, v_2 => do
    let c ← uN.mk? 8 M_1.i
    Spec.ivextbinop__ Spec.ivdot_ (Shape.X LaneType.I64 M_1 h) (Shape.X LaneType.I32 M_2 h_2) Sx.S Sx.S (BitVec.ofNat 8 0) c v_1 v_2
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.DOT_S h_4, v_1, v_2 => do
    let c ← uN.mk? 8 M_1.i
    Spec.ivextbinop__ Spec.ivdot_ (Shape.X LaneType.I64 M_1 h) (Shape.X LaneType.I64 M_2 h_2) Sx.S Sx.S (BitVec.ofNat 8 0) c v_1 v_2
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.DOT_S h_4, v_1, v_2 => do
    let c ← uN.mk? 8 M_1.i
    Spec.ivextbinop__ Spec.ivdot_ (Shape.X LaneType.I64 M_1 h) (Shape.X LaneType.I8 M_2 h_2) Sx.S Sx.S (BitVec.ofNat 8 0) c v_1 v_2
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.DOT_S h_4, v_1, v_2 => do
    let c ← uN.mk? 8 M_1.i
    Spec.ivextbinop__ Spec.ivdot_ (Shape.X LaneType.I64 M_1 h) (Shape.X LaneType.I16 M_2 h_2) Sx.S Sx.S (BitVec.ofNat 8 0) c v_1 v_2
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.DOT_S h_4, v_1, v_2 => do
    let c ← uN.mk? 8 M_1.i
    Spec.ivextbinop__ Spec.ivdot_ (Shape.X LaneType.I8 M_1 h) (Shape.X LaneType.I32 M_2 h_2) Sx.S Sx.S (BitVec.ofNat 8 0) c v_1 v_2
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.DOT_S h_4, v_1, v_2 => do
    let c ← uN.mk? 8 M_1.i
    Spec.ivextbinop__ Spec.ivdot_ (Shape.X LaneType.I8 M_1 h) (Shape.X LaneType.I64 M_2 h_2) Sx.S Sx.S (BitVec.ofNat 8 0) c v_1 v_2
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.DOT_S h_4, v_1, v_2 => do
    let c ← uN.mk? 8 M_1.i
    Spec.ivextbinop__ Spec.ivdot_ (Shape.X LaneType.I8 M_1 h) (Shape.X LaneType.I8 M_2 h_2) Sx.S Sx.S (BitVec.ofNat 8 0) c v_1 v_2
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.DOT_S h_4, v_1, v_2 => do
    let c ← uN.mk? 8 M_1.i
    Spec.ivextbinop__ Spec.ivdot_ (Shape.X LaneType.I8 M_1 h) (Shape.X LaneType.I16 M_2 h_2) Sx.S Sx.S (BitVec.ofNat 8 0) c v_1 v_2
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.DOT_S h_4, v_1, v_2 => do
    let c ← uN.mk? 8 M_1.i
    Spec.ivextbinop__ Spec.ivdot_ (Shape.X LaneType.I16 M_1 h) (Shape.X LaneType.I32 M_2 h_2) Sx.S Sx.S (BitVec.ofNat 8 0) c v_1 v_2
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.DOT_S h_4, v_1, v_2 => do
    let c ← uN.mk? 8 M_1.i
    Spec.ivextbinop__ Spec.ivdot_ (Shape.X LaneType.I16 M_1 h) (Shape.X LaneType.I64 M_2 h_2) Sx.S Sx.S (BitVec.ofNat 8 0) c v_1 v_2
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.DOT_S h_4, v_1, v_2 => do
    let c ← uN.mk? 8 M_1.i
    Spec.ivextbinop__ Spec.ivdot_ (Shape.X LaneType.I16 M_1 h) (Shape.X LaneType.I8 M_2 h_2) Sx.S Sx.S (BitVec.ofNat 8 0) c v_1 v_2
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.DOT_S h_4, v_1, v_2 => do
    let c ← uN.mk? 8 M_1.i
    Spec.ivextbinop__ Spec.ivdot_ (Shape.X LaneType.I16 M_1 h) (Shape.X LaneType.I16 M_2 h_2) Sx.S Sx.S (BitVec.ofNat 8 0) c v_1 v_2
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.RELAXED_DOT_S h_4, v_1, v_2 => do
    let sx ← Spec.relaxed2 P P.R_idot Sx.S Sx.U
    let c ← uN.mk? 8 M_1.i
    Spec.ivextbinop__ (Spec.ivrelaxed_dot_ P) (Shape.X LaneType.I32 M_1 h) (Shape.X LaneType.I32 M_2 h_2) Sx.S sx (BitVec.ofNat 8 0) c v_1 v_2
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.RELAXED_DOT_S h_4, v_1, v_2 => do
    let sx ← Spec.relaxed2 P P.R_idot Sx.S Sx.U
    let c ← uN.mk? 8 M_1.i
    Spec.ivextbinop__ (Spec.ivrelaxed_dot_ P) (Shape.X LaneType.I32 M_1 h) (Shape.X LaneType.I64 M_2 h_2) Sx.S sx (BitVec.ofNat 8 0) c v_1 v_2
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.RELAXED_DOT_S h_4, v_1, v_2 => do
    let sx ← Spec.relaxed2 P P.R_idot Sx.S Sx.U
    let c ← uN.mk? 8 M_1.i
    Spec.ivextbinop__ (Spec.ivrelaxed_dot_ P) (Shape.X LaneType.I32 M_1 h) (Shape.X LaneType.I8 M_2 h_2) Sx.S sx (BitVec.ofNat 8 0) c v_1 v_2
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.RELAXED_DOT_S h_4, v_1, v_2 => do
    let sx ← Spec.relaxed2 P P.R_idot Sx.S Sx.U
    let c ← uN.mk? 8 M_1.i
    Spec.ivextbinop__ (Spec.ivrelaxed_dot_ P) (Shape.X LaneType.I32 M_1 h) (Shape.X LaneType.I16 M_2 h_2) Sx.S sx (BitVec.ofNat 8 0) c v_1 v_2
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.RELAXED_DOT_S h_4, v_1, v_2 => do
    let sx ← Spec.relaxed2 P P.R_idot Sx.S Sx.U
    let c ← uN.mk? 8 M_1.i
    Spec.ivextbinop__ (Spec.ivrelaxed_dot_ P) (Shape.X LaneType.I64 M_1 h) (Shape.X LaneType.I32 M_2 h_2) Sx.S sx (BitVec.ofNat 8 0) c v_1 v_2
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.RELAXED_DOT_S h_4, v_1, v_2 => do
    let sx ← Spec.relaxed2 P P.R_idot Sx.S Sx.U
    let c ← uN.mk? 8 M_1.i
    Spec.ivextbinop__ (Spec.ivrelaxed_dot_ P) (Shape.X LaneType.I64 M_1 h) (Shape.X LaneType.I64 M_2 h_2) Sx.S sx (BitVec.ofNat 8 0) c v_1 v_2
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.RELAXED_DOT_S h_4, v_1, v_2 => do
    let sx ← Spec.relaxed2 P P.R_idot Sx.S Sx.U
    let c ← uN.mk? 8 M_1.i
    Spec.ivextbinop__ (Spec.ivrelaxed_dot_ P) (Shape.X LaneType.I64 M_1 h) (Shape.X LaneType.I8 M_2 h_2) Sx.S sx (BitVec.ofNat 8 0) c v_1 v_2
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.RELAXED_DOT_S h_4, v_1, v_2 => do
    let sx ← Spec.relaxed2 P P.R_idot Sx.S Sx.U
    let c ← uN.mk? 8 M_1.i
    Spec.ivextbinop__ (Spec.ivrelaxed_dot_ P) (Shape.X LaneType.I64 M_1 h) (Shape.X LaneType.I16 M_2 h_2) Sx.S sx (BitVec.ofNat 8 0) c v_1 v_2
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.RELAXED_DOT_S h_4, v_1, v_2 => do
    let sx ← Spec.relaxed2 P P.R_idot Sx.S Sx.U
    let c ← uN.mk? 8 M_1.i
    Spec.ivextbinop__ (Spec.ivrelaxed_dot_ P) (Shape.X LaneType.I8 M_1 h) (Shape.X LaneType.I32 M_2 h_2) Sx.S sx (BitVec.ofNat 8 0) c v_1 v_2
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.RELAXED_DOT_S h_4, v_1, v_2 => do
    let sx ← Spec.relaxed2 P P.R_idot Sx.S Sx.U
    let c ← uN.mk? 8 M_1.i
    Spec.ivextbinop__ (Spec.ivrelaxed_dot_ P) (Shape.X LaneType.I8 M_1 h) (Shape.X LaneType.I64 M_2 h_2) Sx.S sx (BitVec.ofNat 8 0) c v_1 v_2
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.RELAXED_DOT_S h_4, v_1, v_2 => do
    let sx ← Spec.relaxed2 P P.R_idot Sx.S Sx.U
    let c ← uN.mk? 8 M_1.i
    Spec.ivextbinop__ (Spec.ivrelaxed_dot_ P) (Shape.X LaneType.I8 M_1 h) (Shape.X LaneType.I8 M_2 h_2) Sx.S sx (BitVec.ofNat 8 0) c v_1 v_2
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.RELAXED_DOT_S h_4, v_1, v_2 => do
    let sx ← Spec.relaxed2 P P.R_idot Sx.S Sx.U
    let c ← uN.mk? 8 M_1.i
    Spec.ivextbinop__ (Spec.ivrelaxed_dot_ P) (Shape.X LaneType.I8 M_1 h) (Shape.X LaneType.I16 M_2 h_2) Sx.S sx (BitVec.ofNat 8 0) c v_1 v_2
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.RELAXED_DOT_S h_4, v_1, v_2 => do
    let sx ← Spec.relaxed2 P P.R_idot Sx.S Sx.U
    let c ← uN.mk? 8 M_1.i
    Spec.ivextbinop__ (Spec.ivrelaxed_dot_ P) (Shape.X LaneType.I16 M_1 h) (Shape.X LaneType.I32 M_2 h_2) Sx.S sx (BitVec.ofNat 8 0) c v_1 v_2
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.RELAXED_DOT_S h_4, v_1, v_2 => do
    let sx ← Spec.relaxed2 P P.R_idot Sx.S Sx.U
    let c ← uN.mk? 8 M_1.i
    Spec.ivextbinop__ (Spec.ivrelaxed_dot_ P) (Shape.X LaneType.I16 M_1 h) (Shape.X LaneType.I64 M_2 h_2) Sx.S sx (BitVec.ofNat 8 0) c v_1 v_2
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.RELAXED_DOT_S h_4, v_1, v_2 => do
    let sx ← Spec.relaxed2 P P.R_idot Sx.S Sx.U
    let c ← uN.mk? 8 M_1.i
    Spec.ivextbinop__ (Spec.ivrelaxed_dot_ P) (Shape.X LaneType.I16 M_1 h) (Shape.X LaneType.I8 M_2 h_2) Sx.S sx (BitVec.ofNat 8 0) c v_1 v_2
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.RELAXED_DOT_S h_4, v_1, v_2 => do
    let sx ← Spec.relaxed2 P P.R_idot Sx.S Sx.U
    let c ← uN.mk? 8 M_1.i
    Spec.ivextbinop__ (Spec.ivrelaxed_dot_ P) (Shape.X LaneType.I16 M_1 h) (Shape.X LaneType.I16 M_2 h_2) Sx.S sx (BitVec.ofNat 8 0) c v_1 v_2
  | _, _, _, _, _ => none

/-- `$vextternop__ = …` -/
inductive Spec.vextternop__ (P : Choices) : (ishape_1 : IShape) → (ishape_2 : IShape) → VExtTernOp ishape_1 ishape_2 → Vec_ VecType.V128 → Vec_ VecType.V128 → Vec_ VecType.V128 → Vec_ VecType.V128 → Prop where
  | clause_1 {M_1 M_2 : Dim} {c_1 c_2 c_3 c : Vec_ VecType.V128} {N : Nat} (h : Shape.X_ok LaneType.I8 M_1)
      {ci_1s ci_2s : List (Lane_ (Spec.lanetype (Shape.X LaneType.I8 M_1 h)))} {ci'_1s ci'_2s cis : List (iN N)}
      {ci's : List (iN (Spec.lsizenn2 LaneType.I32))} {c' : Vec_ VecType.V128}
      (h_1 : IShape.mk_ok (Shape.X LaneType.I8 M_1 h)) (h_2 : Shape.X_ok LaneType.I32 M_2)
      (h_3 : IShape.mk_ok (Shape.X LaneType.I32 M_2 h_2))
      (h_4 : VExtTernOp.Jnn_Jnn.RELAXED_DOT_ADD_S_ok Jnn.I8 M_1 Jnn.I32 M_2) {n : Nat}
      {is_4 : List (iN (Spec.lsizenn2 LaneType.I32))} {vecs : List (Vec_ VecType.V128)} :
      Spec.relaxed2 P P.R_idot_add (2 * Spec.lsizenn1 LaneType.I8) (Spec.lsizenn2 LaneType.I32) = some n →
      N = n →
      Spec.lanes_ (Shape.X LaneType.I8 M_1 h) c_1 = some ci_1s →
      Spec.lanes_ (Shape.X LaneType.I8 M_1 h) c_2 = some ci_2s →
      (ci_1s.mapM fun ci_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I8) N Sx.S ci_1) = some ci'_1s →
      (ci_2s.mapM fun ci_2 => do let sx ← Spec.relaxed2 P P.R_idot Sx.S Sx.U; Spec.extend__ (Spec.lsizenn1 LaneType.I8) N sx ci_2) = some ci'_2s →
      Spec.ivrelaxed_dot_ P N ci'_1s ci'_2s = some cis →
      (cis.mapM fun ci => Spec.extend__ N (Spec.lsizenn2 LaneType.I32) Sx.S ci) = some ci's →
      Spec.ivadd_pairwise_ (Spec.lsizenn2 LaneType.I32) ci's = some is_4 →
      Spec.inv_lanes_ (Shape.X LaneType.I32 M_2 h_2) is_4 = some c' →
      Spec.vbinop_ P (Shape.X LaneType.I32 M_2 h_2) VBinOp.Jnn.ADD c' c_3 = some vecs →
      c ∈ vecs →
      Spec.vextternop__ P (IShape.mk (Shape.X LaneType.I8 M_1 h) h_1) (IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3) (VExtTernOp.Jnn_Jnn.RELAXED_DOT_ADD_S h_4) c_1 c_2 c_3 c

end Wasm
