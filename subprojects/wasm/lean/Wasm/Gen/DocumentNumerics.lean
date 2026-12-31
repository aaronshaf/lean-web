import Wasm.Gen.SoundnessConfigurations

/-!
Generated from `document/core/exec/document.numerics.spectec` of the WebAssembly specification. Do not edit.
-/

set_option linter.unusedVariables false

namespace Wasm

def Spec.document_bool (cond : Bool) : Nat :=
  if cond = true then 1
  else 0

def Spec.document_iabs_ (N : Nat) (i : iN N) : Option (iN N) := do
  if ∃ n ∈ Spec.signed_ N i.toNat, n ≥ (0 : Int) then some i
  else
    let n ← Spec.signed_ N i.toNat
    let n_1 ← Int.toNat? (Int.tmod (-n) ((2 ^ N : Nat) : Int))
    uN.mk? N n_1

def Spec.document_iadd_ (N : Nat) (i_1 : iN N) (i_2 : iN N) : iN N :=
  BitVec.ofNat N (i_1.toNat + i_2.toNat)

def Spec.document_iadd_sat_ : (N : Nat) → Sx → iN N → iN N → Option (iN N)
  | N, Sx.U, i_1, i_2 => do
    let n ← Spec.sat_u_ N ((i_1.toNat + i_2.toNat : Nat) : Int)
    uN.mk? N n
  | N, Sx.S, i_1, i_2 => do
    let n ← Spec.signed_ N i_1.toNat
    let n_1 ← Spec.signed_ N i_2.toNat
    let n_2 ← Spec.inv_signed_ N (Spec.sat_s_ N (n + n_1))
    uN.mk? N n_2

def Spec.document_idiv_ : (N : Nat) → Sx → iN N → iN N → Option (Option (iN N))
  | N, Sx.U, i_1, i => do
    if i.toNat = 0 then some none
    else if i.toNat ≠ 0 then
      let n ← Int.toNat? (Spec.truncz ((i_1.toNat : Rat) / (i.toNat : Rat)))
      let c ← uN.mk? N n
      some (some c)
    else none
  | N, Sx.S, i_1, i => do
    if i.toNat = 0 then some none
    else if ∃ n ∈ Spec.signed_ N i_1.toNat, ∃ n_1 ∈ Spec.signed_ N i.toNat, n_1 ≠ 0 ∧ (1 ≤ N ∧ (n : Rat) / (n_1 : Rat) = ((2 ^ (N - 1) : Nat) : Rat)) then some none
    else
      let n ← Spec.signed_ N i_1.toNat
      let n_1 ← Spec.signed_ N i.toNat
      if n_1 ≠ 0 then
        let n_2 ← Spec.inv_signed_ N (Spec.truncz ((n : Rat) / (n_1 : Rat)))
        let c ← uN.mk? N n_2
        some (some c)
      else none

def Spec.document_ieq_ (N : Nat) (i_1 : iN N) (i_2 : iN N) : U32 :=
  BitVec.ofNat 32 (Spec.bool (decide (i_1 = i_2)))

def Spec.document_ieqz_ (N : Nat) (i : iN N) : U32 :=
  BitVec.ofNat 32 (Spec.bool (decide (i.toNat = 0)))

def Spec.document_iextend_ : (N : Nat) → Nat → Sx → iN N → Option (iN N)
  | N, K, Sx.S, i => Spec.extend__ K N Sx.S (Spec.wrap__ N K i)
  | _, _, _, _ => none

def Spec.document_ige_ : (N : Nat) → Sx → iN N → iN N → Option U32
  | N, Sx.U, i_1, i_2 => some (BitVec.ofNat 32 (Spec.bool (decide (i_1.toNat ≥ i_2.toNat))))
  | N, Sx.S, i_1, i_2 => do
    let n ← Spec.signed_ N i_1.toNat
    let n_1 ← Spec.signed_ N i_2.toNat
    some (BitVec.ofNat 32 (Spec.bool (decide (n ≥ n_1))))

def Spec.document_igt_ : (N : Nat) → Sx → iN N → iN N → Option U32
  | N, Sx.U, i_1, i_2 => some (BitVec.ofNat 32 (Spec.bool (decide (i_1.toNat > i_2.toNat))))
  | N, Sx.S, i_1, i_2 => do
    let n ← Spec.signed_ N i_1.toNat
    let n_1 ← Spec.signed_ N i_2.toNat
    some (BitVec.ofNat 32 (Spec.bool (decide (n > n_1))))

def Spec.document_ile_ : (N : Nat) → Sx → iN N → iN N → Option U32
  | N, Sx.U, i_1, i_2 => some (BitVec.ofNat 32 (Spec.bool (decide (i_1.toNat ≤ i_2.toNat))))
  | N, Sx.S, i_1, i_2 => do
    let n ← Spec.signed_ N i_1.toNat
    let n_1 ← Spec.signed_ N i_2.toNat
    some (BitVec.ofNat 32 (Spec.bool (decide (n ≤ n_1))))

def Spec.document_ilt_ : (N : Nat) → Sx → iN N → iN N → Option U32
  | N, Sx.U, i_1, i_2 => some (BitVec.ofNat 32 (Spec.bool (decide (i_1.toNat < i_2.toNat))))
  | N, Sx.S, i_1, i_2 => do
    let n ← Spec.signed_ N i_1.toNat
    let n_1 ← Spec.signed_ N i_2.toNat
    some (BitVec.ofNat 32 (Spec.bool (decide (n < n_1))))

def Spec.document_imax_ : (N : Nat) → Sx → iN N → iN N → Option (iN N)
  | N, Sx.U, i_1, i_2 =>
    if ∃ u32 ∈ Spec.igt_ N Sx.U i_1 i_2, u32.toNat = 1 then some i_1
    else some i_2
  | N, Sx.S, i_1, i_2 =>
    if ∃ u32 ∈ Spec.igt_ N Sx.S i_1 i_2, u32.toNat = 1 then some i_1
    else some i_2

def Spec.document_imin_ : (N : Nat) → Sx → iN N → iN N → Option (iN N)
  | N, Sx.U, i_1, i_2 =>
    if ∃ u32 ∈ Spec.ilt_ N Sx.U i_1 i_2, u32.toNat = 1 then some i_1
    else some i_2
  | N, Sx.S, i_1, i_2 =>
    if ∃ u32 ∈ Spec.ilt_ N Sx.S i_1 i_2, u32.toNat = 1 then some i_1
    else some i_2

def Spec.document_imul_ (N : Nat) (i_1 : iN N) (i_2 : iN N) : iN N :=
  BitVec.ofNat N (i_1.toNat * i_2.toNat)

def Spec.document_ine_ (N : Nat) (i_1 : iN N) (i_2 : iN N) : U32 :=
  BitVec.ofNat 32 (Spec.bool (decide (i_1 ≠ i_2)))

def Spec.document_ineg_ (N : Nat) (i : iN N) : Option (iN N) := do
  let n ← Int.toNat? (Int.tmod (((2 ^ N : Nat) : Int) - (i.toNat : Int)) ((2 ^ N : Nat) : Int))
  uN.mk? N n

def Spec.document_inez_ (N : Nat) (i : iN N) : U32 :=
  BitVec.ofNat 32 (Spec.bool (decide (i.toNat ≠ 0)))

def Spec.document_irem_ : (N : Nat) → Sx → iN N → iN N → Option (Option (iN N))
  | N, Sx.U, i_1, i => do
    if i.toNat = 0 then some none
    else if i.toNat ≠ 0 then
      let n ← Int.toNat? ((i_1.toNat : Int) - (i.toNat : Int) * Spec.truncz ((i_1.toNat : Rat) / (i.toNat : Rat)))
      let c ← uN.mk? N n
      some (some c)
    else none
  | N, Sx.S, i_1, i => do
    if i.toNat = 0 then some none
    else
      let n ← Spec.signed_ N i_1.toNat
      let n_1 ← Spec.signed_ N i.toNat
      if n_1 ≠ 0 then
        let n_2 ← Spec.inv_signed_ N (n - n_1 * Spec.truncz ((n : Rat) / (n_1 : Rat)))
        let c ← uN.mk? N n_2
        some (some c)
      else none

def Spec.document_isub_ (N : Nat) (i_1 : iN N) (i_2 : iN N) : Option (iN N) := do
  let n ← Int.toNat? (Int.tmod (((i_1.toNat : Int) - (i_2.toNat : Int)) + ((2 ^ N : Nat) : Int)) ((2 ^ N : Nat) : Int))
  uN.mk? N n

def Spec.document_isub_sat_ : (N : Nat) → Sx → iN N → iN N → Option (iN N)
  | N, Sx.U, i_1, i_2 => do
    let n ← Spec.sat_u_ N ((i_1.toNat : Int) - (i_2.toNat : Int))
    uN.mk? N n
  | N, Sx.S, i_1, i_2 => do
    let n ← Spec.signed_ N i_1.toNat
    let n_1 ← Spec.signed_ N i_2.toNat
    let n_2 ← Spec.inv_signed_ N (Spec.sat_s_ N (n - n_1))
    uN.mk? N n_2

def Spec.document_sat_s_ (N : Nat) (i : Int) : Int :=
  if 1 ≤ N ∧ i < -((2 ^ (N - 1) : Nat) : Int) then -((2 ^ (N - 1) : Nat) : Int)
  else if 1 ≤ N ∧ i > ((2 ^ (N - 1) : Nat) : Int) - (1 : Int) then ((2 ^ (N - 1) : Nat) : Int) - (1 : Int)
  else i

def Spec.document_sat_u_ (N : Nat) (i : Int) : Option Nat :=
  if i < (0 : Int) then some 0
  else if i > ((2 ^ N : Nat) : Int) - (1 : Int) then
    if 1 ≤ 2 ^ N then some (2 ^ N - 1)
    else none
  else Int.toNat? i

def Spec.document_signed_ (N : Nat) (i : Nat) : Option Int :=
  if 0 ≤ i ∧ (1 ≤ N ∧ i < 2 ^ (N - 1)) then some (i : Int)
  else if 1 ≤ N ∧ 2 ^ (N - 1) ≤ i ∧ i < 2 ^ N then some ((i : Int) - ((2 ^ N : Nat) : Int))
  else none

def Spec.document_ivbitmask_ (N : Nat) (is : List (iN N)) : Option U32 := do
  let bits ← is.mapM fun i => do let c ← uN.mk? N 0; let u32 ← Spec.ilt_ N Sx.S i c; Bit.mk? u32.toNat
  if is.length ≤ 32 then
    let i_1 ← Spec.inv_ibits_ 32 (bits ++ List.replicate (32 - is.length) (BitVec.ofNat 1 0))
    Spec.irev_ 32 i_1
  else none

def Spec.document_iswizzle_lane_ (N : Nat) (cs : List (iN N)) (i : iN N) : Option (iN N) :=
  if i.toNat < cs.length then cs[i.toNat]?
  else uN.mk? N 0

def Spec.document_ivswizzle_ (N : Nat) (cs : List (iN N)) (is : List (iN N)) : Option (List (iN N)) :=
  if cs.length = is.length then is.mapM fun i => Spec.document_iswizzle_lane_ N cs i
  else none

def Spec.document_ivshuffle_ (N : Nat) (is : List LaneIdx) (c_1s : List (iN N)) (c_2s : List (iN N)) : Option (List (iN N)) :=
  if is.length = c_1s.length ∧ c_1s.length = c_2s.length ∧ (∀ i ∈ is, i.toNat < 2 * c_1s.length) then is.mapM fun i_1 => (c_1s ++ c_2s)[i_1.toNat]?
  else none

def Spec.document_ivadd_pairwise_ (N : Nat) (is : List (iN N)) : Option (List (iN N)) := do
  let chunks ← chunks? 2 is
  let is_2 ← chunks.mapM fun is_1 => (match is_1 with | [i_1, i_2] => some i_1 | _ => none)
  let is_3 ← chunks.mapM fun is_1 => (match is_1 with | [i_1, i_2] => some i_2 | _ => none)
  if is_2.length = is_3.length then some ((List.zip is_2 is_3).map fun (i_1_1, i_2_1) => Spec.iadd_ N i_1_1 i_2_1)
  else none

def Spec.document_ivmul_ (N : Nat) (i_1s : List (iN N)) (i_2s : List (iN N)) : Option (List (iN N)) :=
  if i_1s.length = i_2s.length then some ((List.zip i_1s i_2s).map fun (i_1, i_2) => Spec.imul_ N i_1 i_2)
  else none

def Spec.document_ivdot_ (N : Nat) (i_1s : List (iN N)) (i_2s : List (iN N)) : Option (List (iN N)) := do
  if i_1s.length = i_2s.length then
    let chunks ← chunks? 2 ((List.zip i_1s i_2s).map fun (i_1, i_2) => Spec.imul_ N i_1 i_2)
    let is_1 ← chunks.mapM fun is => (match is with | [j_1, j_2] => some j_1 | _ => none)
    let is_2 ← chunks.mapM fun is => (match is with | [j_1, j_2] => some j_2 | _ => none)
    if is_1.length = is_2.length then some ((List.zip is_1 is_2).map fun (j_1_1, j_2_1) => Spec.iadd_ N j_1_1 j_2_1)
    else none
  else none

def Spec.document_ivdot_sat_ (N : Nat) (i_1s : List (iN N)) (i_2s : List (iN N)) : Option (List (iN N)) := do
  if i_1s.length = i_2s.length then
    let chunks ← chunks? 2 ((List.zip i_1s i_2s).map fun (i_1, i_2) => Spec.imul_ N i_1 i_2)
    let is_1 ← chunks.mapM fun is => (match is with | [j_1, j_2] => some j_1 | _ => none)
    let is_2 ← chunks.mapM fun is => (match is with | [j_1, j_2] => some j_2 | _ => none)
    if is_1.length = is_2.length then (List.zip is_1 is_2).mapM fun (j_1_1, j_2_1) => Spec.iadd_sat_ N Sx.S j_1_1 j_2_1
    else none
  else none

def Spec.document_ivrelaxed_dot_ (P : Choices) (N : Nat) (i_1s : List (iN N)) (i_2s : List (iN N)) : Option (List (iN N)) := do
  let is ← Spec.document_ivdot_ N i_1s i_2s
  let is_1 ← Spec.document_ivdot_sat_ N i_1s i_2s
  Spec.relaxed2 P P.R_idot is is_1

def Spec.document_vextunop__ : (ishape_1 : IShape) → (ishape_2 : IShape) → VExtUnOp ishape_1 ishape_2 → Vec_ VecType.V128 → Option (Vec_ VecType.V128)
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3, VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE sx h_4, v => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I32 M_1 h) v
    let is ← lanes.mapM fun ci => Spec.extend__ (Spec.lsizenn1 LaneType.I32) (Spec.lsizenn2 LaneType.I32) sx ci
    let is_1 ← Spec.document_ivadd_pairwise_ (Spec.lsizenn2 LaneType.I32) is
    Spec.inv_lanes_ (Shape.X LaneType.I32 M_2 h_2) is_1
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3, VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE sx h_4, v => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I32 M_1 h) v
    let is ← lanes.mapM fun ci => Spec.extend__ (Spec.lsizenn1 LaneType.I32) (Spec.lsizenn2 LaneType.I64) sx ci
    let is_1 ← Spec.document_ivadd_pairwise_ (Spec.lsizenn2 LaneType.I64) is
    Spec.inv_lanes_ (Shape.X LaneType.I64 M_2 h_2) is_1
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3, VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE sx h_4, v => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I32 M_1 h) v
    let is ← lanes.mapM fun ci => Spec.extend__ (Spec.lsizenn1 LaneType.I32) (Spec.lsizenn2 LaneType.I8) sx ci
    let is_1 ← Spec.document_ivadd_pairwise_ (Spec.lsizenn2 LaneType.I8) is
    Spec.inv_lanes_ (Shape.X LaneType.I8 M_2 h_2) is_1
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3, VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE sx h_4, v => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I32 M_1 h) v
    let is ← lanes.mapM fun ci => Spec.extend__ (Spec.lsizenn1 LaneType.I32) (Spec.lsizenn2 LaneType.I16) sx ci
    let is_1 ← Spec.document_ivadd_pairwise_ (Spec.lsizenn2 LaneType.I16) is
    Spec.inv_lanes_ (Shape.X LaneType.I16 M_2 h_2) is_1
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3, VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE sx h_4, v => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I64 M_1 h) v
    let is ← lanes.mapM fun ci => Spec.extend__ (Spec.lsizenn1 LaneType.I64) (Spec.lsizenn2 LaneType.I32) sx ci
    let is_1 ← Spec.document_ivadd_pairwise_ (Spec.lsizenn2 LaneType.I32) is
    Spec.inv_lanes_ (Shape.X LaneType.I32 M_2 h_2) is_1
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3, VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE sx h_4, v => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I64 M_1 h) v
    let is ← lanes.mapM fun ci => Spec.extend__ (Spec.lsizenn1 LaneType.I64) (Spec.lsizenn2 LaneType.I64) sx ci
    let is_1 ← Spec.document_ivadd_pairwise_ (Spec.lsizenn2 LaneType.I64) is
    Spec.inv_lanes_ (Shape.X LaneType.I64 M_2 h_2) is_1
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3, VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE sx h_4, v => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I64 M_1 h) v
    let is ← lanes.mapM fun ci => Spec.extend__ (Spec.lsizenn1 LaneType.I64) (Spec.lsizenn2 LaneType.I8) sx ci
    let is_1 ← Spec.document_ivadd_pairwise_ (Spec.lsizenn2 LaneType.I8) is
    Spec.inv_lanes_ (Shape.X LaneType.I8 M_2 h_2) is_1
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3, VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE sx h_4, v => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I64 M_1 h) v
    let is ← lanes.mapM fun ci => Spec.extend__ (Spec.lsizenn1 LaneType.I64) (Spec.lsizenn2 LaneType.I16) sx ci
    let is_1 ← Spec.document_ivadd_pairwise_ (Spec.lsizenn2 LaneType.I16) is
    Spec.inv_lanes_ (Shape.X LaneType.I16 M_2 h_2) is_1
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3, VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE sx h_4, v => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I8 M_1 h) v
    let is ← lanes.mapM fun ci => Spec.extend__ (Spec.lsizenn1 LaneType.I8) (Spec.lsizenn2 LaneType.I32) sx ci
    let is_1 ← Spec.document_ivadd_pairwise_ (Spec.lsizenn2 LaneType.I32) is
    Spec.inv_lanes_ (Shape.X LaneType.I32 M_2 h_2) is_1
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3, VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE sx h_4, v => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I8 M_1 h) v
    let is ← lanes.mapM fun ci => Spec.extend__ (Spec.lsizenn1 LaneType.I8) (Spec.lsizenn2 LaneType.I64) sx ci
    let is_1 ← Spec.document_ivadd_pairwise_ (Spec.lsizenn2 LaneType.I64) is
    Spec.inv_lanes_ (Shape.X LaneType.I64 M_2 h_2) is_1
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3, VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE sx h_4, v => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I8 M_1 h) v
    let is ← lanes.mapM fun ci => Spec.extend__ (Spec.lsizenn1 LaneType.I8) (Spec.lsizenn2 LaneType.I8) sx ci
    let is_1 ← Spec.document_ivadd_pairwise_ (Spec.lsizenn2 LaneType.I8) is
    Spec.inv_lanes_ (Shape.X LaneType.I8 M_2 h_2) is_1
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3, VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE sx h_4, v => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I8 M_1 h) v
    let is ← lanes.mapM fun ci => Spec.extend__ (Spec.lsizenn1 LaneType.I8) (Spec.lsizenn2 LaneType.I16) sx ci
    let is_1 ← Spec.document_ivadd_pairwise_ (Spec.lsizenn2 LaneType.I16) is
    Spec.inv_lanes_ (Shape.X LaneType.I16 M_2 h_2) is_1
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3, VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE sx h_4, v => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I16 M_1 h) v
    let is ← lanes.mapM fun ci => Spec.extend__ (Spec.lsizenn1 LaneType.I16) (Spec.lsizenn2 LaneType.I32) sx ci
    let is_1 ← Spec.document_ivadd_pairwise_ (Spec.lsizenn2 LaneType.I32) is
    Spec.inv_lanes_ (Shape.X LaneType.I32 M_2 h_2) is_1
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3, VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE sx h_4, v => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I16 M_1 h) v
    let is ← lanes.mapM fun ci => Spec.extend__ (Spec.lsizenn1 LaneType.I16) (Spec.lsizenn2 LaneType.I64) sx ci
    let is_1 ← Spec.document_ivadd_pairwise_ (Spec.lsizenn2 LaneType.I64) is
    Spec.inv_lanes_ (Shape.X LaneType.I64 M_2 h_2) is_1
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3, VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE sx h_4, v => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I16 M_1 h) v
    let is ← lanes.mapM fun ci => Spec.extend__ (Spec.lsizenn1 LaneType.I16) (Spec.lsizenn2 LaneType.I8) sx ci
    let is_1 ← Spec.document_ivadd_pairwise_ (Spec.lsizenn2 LaneType.I8) is
    Spec.inv_lanes_ (Shape.X LaneType.I8 M_2 h_2) is_1
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3, VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE sx h_4, v => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I16 M_1 h) v
    let is ← lanes.mapM fun ci => Spec.extend__ (Spec.lsizenn1 LaneType.I16) (Spec.lsizenn2 LaneType.I16) sx ci
    let is_1 ← Spec.document_ivadd_pairwise_ (Spec.lsizenn2 LaneType.I16) is
    Spec.inv_lanes_ (Shape.X LaneType.I16 M_2 h_2) is_1
  | _, _, _, _ => none

def Spec.document_ivextbinop__ (f_ : (N : Nat) → (List (iN N)) → (List (iN N)) → Option (List (iN N))) : Shape → Shape → Sx → Sx → Nat → Nat → Vec_ VecType.V128 → Vec_ VecType.V128 → Option (Vec_ VecType.V128)
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.I32 M_2 h_1, sx_1, sx_2, i, k, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I32 M_1 h) v_1
    if i + k ≤ lanes.length then
      let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I32 M_1 h) v_2
      if i + k ≤ lanes_1.length then
        let is ← ((lanes.drop i).take k).mapM fun ci_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I32) (Spec.lsizenn2 LaneType.I32) sx_1 ci_1
        let is_1 ← ((lanes_1.drop i).take k).mapM fun ci_2 => Spec.extend__ (Spec.lsizenn1 LaneType.I32) (Spec.lsizenn2 LaneType.I32) sx_2 ci_2
        let is_2 ← f_ (Spec.lsizenn2 LaneType.I32) is is_1
        Spec.inv_lanes_ (Shape.X LaneType.I32 M_2 h_1) is_2
      else none
    else none
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.I64 M_2 h_1, sx_1, sx_2, i, k, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I32 M_1 h) v_1
    if i + k ≤ lanes.length then
      let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I32 M_1 h) v_2
      if i + k ≤ lanes_1.length then
        let is ← ((lanes.drop i).take k).mapM fun ci_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I32) (Spec.lsizenn2 LaneType.I64) sx_1 ci_1
        let is_1 ← ((lanes_1.drop i).take k).mapM fun ci_2 => Spec.extend__ (Spec.lsizenn1 LaneType.I32) (Spec.lsizenn2 LaneType.I64) sx_2 ci_2
        let is_2 ← f_ (Spec.lsizenn2 LaneType.I64) is is_1
        Spec.inv_lanes_ (Shape.X LaneType.I64 M_2 h_1) is_2
      else none
    else none
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.I8 M_2 h_1, sx_1, sx_2, i, k, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I32 M_1 h) v_1
    if i + k ≤ lanes.length then
      let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I32 M_1 h) v_2
      if i + k ≤ lanes_1.length then
        let is ← ((lanes.drop i).take k).mapM fun ci_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I32) (Spec.lsizenn2 LaneType.I8) sx_1 ci_1
        let is_1 ← ((lanes_1.drop i).take k).mapM fun ci_2 => Spec.extend__ (Spec.lsizenn1 LaneType.I32) (Spec.lsizenn2 LaneType.I8) sx_2 ci_2
        let is_2 ← f_ (Spec.lsizenn2 LaneType.I8) is is_1
        Spec.inv_lanes_ (Shape.X LaneType.I8 M_2 h_1) is_2
      else none
    else none
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.I16 M_2 h_1, sx_1, sx_2, i, k, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I32 M_1 h) v_1
    if i + k ≤ lanes.length then
      let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I32 M_1 h) v_2
      if i + k ≤ lanes_1.length then
        let is ← ((lanes.drop i).take k).mapM fun ci_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I32) (Spec.lsizenn2 LaneType.I16) sx_1 ci_1
        let is_1 ← ((lanes_1.drop i).take k).mapM fun ci_2 => Spec.extend__ (Spec.lsizenn1 LaneType.I32) (Spec.lsizenn2 LaneType.I16) sx_2 ci_2
        let is_2 ← f_ (Spec.lsizenn2 LaneType.I16) is is_1
        Spec.inv_lanes_ (Shape.X LaneType.I16 M_2 h_1) is_2
      else none
    else none
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.I32 M_2 h_1, sx_1, sx_2, i, k, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I64 M_1 h) v_1
    if i + k ≤ lanes.length then
      let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I64 M_1 h) v_2
      if i + k ≤ lanes_1.length then
        let is ← ((lanes.drop i).take k).mapM fun ci_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I64) (Spec.lsizenn2 LaneType.I32) sx_1 ci_1
        let is_1 ← ((lanes_1.drop i).take k).mapM fun ci_2 => Spec.extend__ (Spec.lsizenn1 LaneType.I64) (Spec.lsizenn2 LaneType.I32) sx_2 ci_2
        let is_2 ← f_ (Spec.lsizenn2 LaneType.I32) is is_1
        Spec.inv_lanes_ (Shape.X LaneType.I32 M_2 h_1) is_2
      else none
    else none
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.I64 M_2 h_1, sx_1, sx_2, i, k, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I64 M_1 h) v_1
    if i + k ≤ lanes.length then
      let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I64 M_1 h) v_2
      if i + k ≤ lanes_1.length then
        let is ← ((lanes.drop i).take k).mapM fun ci_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I64) (Spec.lsizenn2 LaneType.I64) sx_1 ci_1
        let is_1 ← ((lanes_1.drop i).take k).mapM fun ci_2 => Spec.extend__ (Spec.lsizenn1 LaneType.I64) (Spec.lsizenn2 LaneType.I64) sx_2 ci_2
        let is_2 ← f_ (Spec.lsizenn2 LaneType.I64) is is_1
        Spec.inv_lanes_ (Shape.X LaneType.I64 M_2 h_1) is_2
      else none
    else none
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.I8 M_2 h_1, sx_1, sx_2, i, k, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I64 M_1 h) v_1
    if i + k ≤ lanes.length then
      let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I64 M_1 h) v_2
      if i + k ≤ lanes_1.length then
        let is ← ((lanes.drop i).take k).mapM fun ci_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I64) (Spec.lsizenn2 LaneType.I8) sx_1 ci_1
        let is_1 ← ((lanes_1.drop i).take k).mapM fun ci_2 => Spec.extend__ (Spec.lsizenn1 LaneType.I64) (Spec.lsizenn2 LaneType.I8) sx_2 ci_2
        let is_2 ← f_ (Spec.lsizenn2 LaneType.I8) is is_1
        Spec.inv_lanes_ (Shape.X LaneType.I8 M_2 h_1) is_2
      else none
    else none
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.I16 M_2 h_1, sx_1, sx_2, i, k, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I64 M_1 h) v_1
    if i + k ≤ lanes.length then
      let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I64 M_1 h) v_2
      if i + k ≤ lanes_1.length then
        let is ← ((lanes.drop i).take k).mapM fun ci_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I64) (Spec.lsizenn2 LaneType.I16) sx_1 ci_1
        let is_1 ← ((lanes_1.drop i).take k).mapM fun ci_2 => Spec.extend__ (Spec.lsizenn1 LaneType.I64) (Spec.lsizenn2 LaneType.I16) sx_2 ci_2
        let is_2 ← f_ (Spec.lsizenn2 LaneType.I16) is is_1
        Spec.inv_lanes_ (Shape.X LaneType.I16 M_2 h_1) is_2
      else none
    else none
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.I32 M_2 h_1, sx_1, sx_2, i, k, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I8 M_1 h) v_1
    if i + k ≤ lanes.length then
      let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I8 M_1 h) v_2
      if i + k ≤ lanes_1.length then
        let is ← ((lanes.drop i).take k).mapM fun ci_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I8) (Spec.lsizenn2 LaneType.I32) sx_1 ci_1
        let is_1 ← ((lanes_1.drop i).take k).mapM fun ci_2 => Spec.extend__ (Spec.lsizenn1 LaneType.I8) (Spec.lsizenn2 LaneType.I32) sx_2 ci_2
        let is_2 ← f_ (Spec.lsizenn2 LaneType.I32) is is_1
        Spec.inv_lanes_ (Shape.X LaneType.I32 M_2 h_1) is_2
      else none
    else none
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.I64 M_2 h_1, sx_1, sx_2, i, k, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I8 M_1 h) v_1
    if i + k ≤ lanes.length then
      let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I8 M_1 h) v_2
      if i + k ≤ lanes_1.length then
        let is ← ((lanes.drop i).take k).mapM fun ci_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I8) (Spec.lsizenn2 LaneType.I64) sx_1 ci_1
        let is_1 ← ((lanes_1.drop i).take k).mapM fun ci_2 => Spec.extend__ (Spec.lsizenn1 LaneType.I8) (Spec.lsizenn2 LaneType.I64) sx_2 ci_2
        let is_2 ← f_ (Spec.lsizenn2 LaneType.I64) is is_1
        Spec.inv_lanes_ (Shape.X LaneType.I64 M_2 h_1) is_2
      else none
    else none
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.I8 M_2 h_1, sx_1, sx_2, i, k, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I8 M_1 h) v_1
    if i + k ≤ lanes.length then
      let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I8 M_1 h) v_2
      if i + k ≤ lanes_1.length then
        let is ← ((lanes.drop i).take k).mapM fun ci_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I8) (Spec.lsizenn2 LaneType.I8) sx_1 ci_1
        let is_1 ← ((lanes_1.drop i).take k).mapM fun ci_2 => Spec.extend__ (Spec.lsizenn1 LaneType.I8) (Spec.lsizenn2 LaneType.I8) sx_2 ci_2
        let is_2 ← f_ (Spec.lsizenn2 LaneType.I8) is is_1
        Spec.inv_lanes_ (Shape.X LaneType.I8 M_2 h_1) is_2
      else none
    else none
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.I16 M_2 h_1, sx_1, sx_2, i, k, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I8 M_1 h) v_1
    if i + k ≤ lanes.length then
      let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I8 M_1 h) v_2
      if i + k ≤ lanes_1.length then
        let is ← ((lanes.drop i).take k).mapM fun ci_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I8) (Spec.lsizenn2 LaneType.I16) sx_1 ci_1
        let is_1 ← ((lanes_1.drop i).take k).mapM fun ci_2 => Spec.extend__ (Spec.lsizenn1 LaneType.I8) (Spec.lsizenn2 LaneType.I16) sx_2 ci_2
        let is_2 ← f_ (Spec.lsizenn2 LaneType.I16) is is_1
        Spec.inv_lanes_ (Shape.X LaneType.I16 M_2 h_1) is_2
      else none
    else none
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.I32 M_2 h_1, sx_1, sx_2, i, k, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I16 M_1 h) v_1
    if i + k ≤ lanes.length then
      let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I16 M_1 h) v_2
      if i + k ≤ lanes_1.length then
        let is ← ((lanes.drop i).take k).mapM fun ci_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I16) (Spec.lsizenn2 LaneType.I32) sx_1 ci_1
        let is_1 ← ((lanes_1.drop i).take k).mapM fun ci_2 => Spec.extend__ (Spec.lsizenn1 LaneType.I16) (Spec.lsizenn2 LaneType.I32) sx_2 ci_2
        let is_2 ← f_ (Spec.lsizenn2 LaneType.I32) is is_1
        Spec.inv_lanes_ (Shape.X LaneType.I32 M_2 h_1) is_2
      else none
    else none
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.I64 M_2 h_1, sx_1, sx_2, i, k, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I16 M_1 h) v_1
    if i + k ≤ lanes.length then
      let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I16 M_1 h) v_2
      if i + k ≤ lanes_1.length then
        let is ← ((lanes.drop i).take k).mapM fun ci_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I16) (Spec.lsizenn2 LaneType.I64) sx_1 ci_1
        let is_1 ← ((lanes_1.drop i).take k).mapM fun ci_2 => Spec.extend__ (Spec.lsizenn1 LaneType.I16) (Spec.lsizenn2 LaneType.I64) sx_2 ci_2
        let is_2 ← f_ (Spec.lsizenn2 LaneType.I64) is is_1
        Spec.inv_lanes_ (Shape.X LaneType.I64 M_2 h_1) is_2
      else none
    else none
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.I8 M_2 h_1, sx_1, sx_2, i, k, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I16 M_1 h) v_1
    if i + k ≤ lanes.length then
      let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I16 M_1 h) v_2
      if i + k ≤ lanes_1.length then
        let is ← ((lanes.drop i).take k).mapM fun ci_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I16) (Spec.lsizenn2 LaneType.I8) sx_1 ci_1
        let is_1 ← ((lanes_1.drop i).take k).mapM fun ci_2 => Spec.extend__ (Spec.lsizenn1 LaneType.I16) (Spec.lsizenn2 LaneType.I8) sx_2 ci_2
        let is_2 ← f_ (Spec.lsizenn2 LaneType.I8) is is_1
        Spec.inv_lanes_ (Shape.X LaneType.I8 M_2 h_1) is_2
      else none
    else none
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.I16 M_2 h_1, sx_1, sx_2, i, k, v_1, v_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I16 M_1 h) v_1
    if i + k ≤ lanes.length then
      let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I16 M_1 h) v_2
      if i + k ≤ lanes_1.length then
        let is ← ((lanes.drop i).take k).mapM fun ci_1 => Spec.extend__ (Spec.lsizenn1 LaneType.I16) (Spec.lsizenn2 LaneType.I16) sx_1 ci_1
        let is_1 ← ((lanes_1.drop i).take k).mapM fun ci_2 => Spec.extend__ (Spec.lsizenn1 LaneType.I16) (Spec.lsizenn2 LaneType.I16) sx_2 ci_2
        let is_2 ← f_ (Spec.lsizenn2 LaneType.I16) is is_1
        Spec.inv_lanes_ (Shape.X LaneType.I16 M_2 h_1) is_2
      else none
    else none
  | _, _, _, _, _, _, _, _ => none

def Spec.document_vextbinop__ (P : Choices) : (ishape_1 : IShape) → (ishape_2 : IShape) → VExtBinOp ishape_1 ishape_2 → Vec_ VecType.V128 → Vec_ VecType.V128 → Option (Vec_ VecType.V128)
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.LOW sx h_4, v_1, v_2 => Spec.document_ivextbinop__ Spec.document_ivmul_ (Shape.X LaneType.I32 M_1 h) (Shape.X LaneType.I32 M_2 h_2) sx sx 0 M_2.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.LOW sx h_4, v_1, v_2 => Spec.document_ivextbinop__ Spec.document_ivmul_ (Shape.X LaneType.I32 M_1 h) (Shape.X LaneType.I64 M_2 h_2) sx sx 0 M_2.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.LOW sx h_4, v_1, v_2 => Spec.document_ivextbinop__ Spec.document_ivmul_ (Shape.X LaneType.I32 M_1 h) (Shape.X LaneType.I8 M_2 h_2) sx sx 0 M_2.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.LOW sx h_4, v_1, v_2 => Spec.document_ivextbinop__ Spec.document_ivmul_ (Shape.X LaneType.I32 M_1 h) (Shape.X LaneType.I16 M_2 h_2) sx sx 0 M_2.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.LOW sx h_4, v_1, v_2 => Spec.document_ivextbinop__ Spec.document_ivmul_ (Shape.X LaneType.I64 M_1 h) (Shape.X LaneType.I32 M_2 h_2) sx sx 0 M_2.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.LOW sx h_4, v_1, v_2 => Spec.document_ivextbinop__ Spec.document_ivmul_ (Shape.X LaneType.I64 M_1 h) (Shape.X LaneType.I64 M_2 h_2) sx sx 0 M_2.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.LOW sx h_4, v_1, v_2 => Spec.document_ivextbinop__ Spec.document_ivmul_ (Shape.X LaneType.I64 M_1 h) (Shape.X LaneType.I8 M_2 h_2) sx sx 0 M_2.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.LOW sx h_4, v_1, v_2 => Spec.document_ivextbinop__ Spec.document_ivmul_ (Shape.X LaneType.I64 M_1 h) (Shape.X LaneType.I16 M_2 h_2) sx sx 0 M_2.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.LOW sx h_4, v_1, v_2 => Spec.document_ivextbinop__ Spec.document_ivmul_ (Shape.X LaneType.I8 M_1 h) (Shape.X LaneType.I32 M_2 h_2) sx sx 0 M_2.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.LOW sx h_4, v_1, v_2 => Spec.document_ivextbinop__ Spec.document_ivmul_ (Shape.X LaneType.I8 M_1 h) (Shape.X LaneType.I64 M_2 h_2) sx sx 0 M_2.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.LOW sx h_4, v_1, v_2 => Spec.document_ivextbinop__ Spec.document_ivmul_ (Shape.X LaneType.I8 M_1 h) (Shape.X LaneType.I8 M_2 h_2) sx sx 0 M_2.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.LOW sx h_4, v_1, v_2 => Spec.document_ivextbinop__ Spec.document_ivmul_ (Shape.X LaneType.I8 M_1 h) (Shape.X LaneType.I16 M_2 h_2) sx sx 0 M_2.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.LOW sx h_4, v_1, v_2 => Spec.document_ivextbinop__ Spec.document_ivmul_ (Shape.X LaneType.I16 M_1 h) (Shape.X LaneType.I32 M_2 h_2) sx sx 0 M_2.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.LOW sx h_4, v_1, v_2 => Spec.document_ivextbinop__ Spec.document_ivmul_ (Shape.X LaneType.I16 M_1 h) (Shape.X LaneType.I64 M_2 h_2) sx sx 0 M_2.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.LOW sx h_4, v_1, v_2 => Spec.document_ivextbinop__ Spec.document_ivmul_ (Shape.X LaneType.I16 M_1 h) (Shape.X LaneType.I8 M_2 h_2) sx sx 0 M_2.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.LOW sx h_4, v_1, v_2 => Spec.document_ivextbinop__ Spec.document_ivmul_ (Shape.X LaneType.I16 M_1 h) (Shape.X LaneType.I16 M_2 h_2) sx sx 0 M_2.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.HIGH sx h_4, v_1, v_2 => Spec.document_ivextbinop__ Spec.document_ivmul_ (Shape.X LaneType.I32 M_1 h) (Shape.X LaneType.I32 M_2 h_2) sx sx M_2.i M_2.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.HIGH sx h_4, v_1, v_2 => Spec.document_ivextbinop__ Spec.document_ivmul_ (Shape.X LaneType.I32 M_1 h) (Shape.X LaneType.I64 M_2 h_2) sx sx M_2.i M_2.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.HIGH sx h_4, v_1, v_2 => Spec.document_ivextbinop__ Spec.document_ivmul_ (Shape.X LaneType.I32 M_1 h) (Shape.X LaneType.I8 M_2 h_2) sx sx M_2.i M_2.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.HIGH sx h_4, v_1, v_2 => Spec.document_ivextbinop__ Spec.document_ivmul_ (Shape.X LaneType.I32 M_1 h) (Shape.X LaneType.I16 M_2 h_2) sx sx M_2.i M_2.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.HIGH sx h_4, v_1, v_2 => Spec.document_ivextbinop__ Spec.document_ivmul_ (Shape.X LaneType.I64 M_1 h) (Shape.X LaneType.I32 M_2 h_2) sx sx M_2.i M_2.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.HIGH sx h_4, v_1, v_2 => Spec.document_ivextbinop__ Spec.document_ivmul_ (Shape.X LaneType.I64 M_1 h) (Shape.X LaneType.I64 M_2 h_2) sx sx M_2.i M_2.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.HIGH sx h_4, v_1, v_2 => Spec.document_ivextbinop__ Spec.document_ivmul_ (Shape.X LaneType.I64 M_1 h) (Shape.X LaneType.I8 M_2 h_2) sx sx M_2.i M_2.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.HIGH sx h_4, v_1, v_2 => Spec.document_ivextbinop__ Spec.document_ivmul_ (Shape.X LaneType.I64 M_1 h) (Shape.X LaneType.I16 M_2 h_2) sx sx M_2.i M_2.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.HIGH sx h_4, v_1, v_2 => Spec.document_ivextbinop__ Spec.document_ivmul_ (Shape.X LaneType.I8 M_1 h) (Shape.X LaneType.I32 M_2 h_2) sx sx M_2.i M_2.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.HIGH sx h_4, v_1, v_2 => Spec.document_ivextbinop__ Spec.document_ivmul_ (Shape.X LaneType.I8 M_1 h) (Shape.X LaneType.I64 M_2 h_2) sx sx M_2.i M_2.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.HIGH sx h_4, v_1, v_2 => Spec.document_ivextbinop__ Spec.document_ivmul_ (Shape.X LaneType.I8 M_1 h) (Shape.X LaneType.I8 M_2 h_2) sx sx M_2.i M_2.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.HIGH sx h_4, v_1, v_2 => Spec.document_ivextbinop__ Spec.document_ivmul_ (Shape.X LaneType.I8 M_1 h) (Shape.X LaneType.I16 M_2 h_2) sx sx M_2.i M_2.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.HIGH sx h_4, v_1, v_2 => Spec.document_ivextbinop__ Spec.document_ivmul_ (Shape.X LaneType.I16 M_1 h) (Shape.X LaneType.I32 M_2 h_2) sx sx M_2.i M_2.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.HIGH sx h_4, v_1, v_2 => Spec.document_ivextbinop__ Spec.document_ivmul_ (Shape.X LaneType.I16 M_1 h) (Shape.X LaneType.I64 M_2 h_2) sx sx M_2.i M_2.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.HIGH sx h_4, v_1, v_2 => Spec.document_ivextbinop__ Spec.document_ivmul_ (Shape.X LaneType.I16 M_1 h) (Shape.X LaneType.I8 M_2 h_2) sx sx M_2.i M_2.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.HIGH sx h_4, v_1, v_2 => Spec.document_ivextbinop__ Spec.document_ivmul_ (Shape.X LaneType.I16 M_1 h) (Shape.X LaneType.I16 M_2 h_2) sx sx M_2.i M_2.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.DOT_S h_4, v_1, v_2 => Spec.document_ivextbinop__ Spec.document_ivdot_ (Shape.X LaneType.I32 M_1 h) (Shape.X LaneType.I32 M_2 h_2) Sx.S Sx.S 0 M_1.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.DOT_S h_4, v_1, v_2 => Spec.document_ivextbinop__ Spec.document_ivdot_ (Shape.X LaneType.I32 M_1 h) (Shape.X LaneType.I64 M_2 h_2) Sx.S Sx.S 0 M_1.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.DOT_S h_4, v_1, v_2 => Spec.document_ivextbinop__ Spec.document_ivdot_ (Shape.X LaneType.I32 M_1 h) (Shape.X LaneType.I8 M_2 h_2) Sx.S Sx.S 0 M_1.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.DOT_S h_4, v_1, v_2 => Spec.document_ivextbinop__ Spec.document_ivdot_ (Shape.X LaneType.I32 M_1 h) (Shape.X LaneType.I16 M_2 h_2) Sx.S Sx.S 0 M_1.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.DOT_S h_4, v_1, v_2 => Spec.document_ivextbinop__ Spec.document_ivdot_ (Shape.X LaneType.I64 M_1 h) (Shape.X LaneType.I32 M_2 h_2) Sx.S Sx.S 0 M_1.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.DOT_S h_4, v_1, v_2 => Spec.document_ivextbinop__ Spec.document_ivdot_ (Shape.X LaneType.I64 M_1 h) (Shape.X LaneType.I64 M_2 h_2) Sx.S Sx.S 0 M_1.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.DOT_S h_4, v_1, v_2 => Spec.document_ivextbinop__ Spec.document_ivdot_ (Shape.X LaneType.I64 M_1 h) (Shape.X LaneType.I8 M_2 h_2) Sx.S Sx.S 0 M_1.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.DOT_S h_4, v_1, v_2 => Spec.document_ivextbinop__ Spec.document_ivdot_ (Shape.X LaneType.I64 M_1 h) (Shape.X LaneType.I16 M_2 h_2) Sx.S Sx.S 0 M_1.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.DOT_S h_4, v_1, v_2 => Spec.document_ivextbinop__ Spec.document_ivdot_ (Shape.X LaneType.I8 M_1 h) (Shape.X LaneType.I32 M_2 h_2) Sx.S Sx.S 0 M_1.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.DOT_S h_4, v_1, v_2 => Spec.document_ivextbinop__ Spec.document_ivdot_ (Shape.X LaneType.I8 M_1 h) (Shape.X LaneType.I64 M_2 h_2) Sx.S Sx.S 0 M_1.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.DOT_S h_4, v_1, v_2 => Spec.document_ivextbinop__ Spec.document_ivdot_ (Shape.X LaneType.I8 M_1 h) (Shape.X LaneType.I8 M_2 h_2) Sx.S Sx.S 0 M_1.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.DOT_S h_4, v_1, v_2 => Spec.document_ivextbinop__ Spec.document_ivdot_ (Shape.X LaneType.I8 M_1 h) (Shape.X LaneType.I16 M_2 h_2) Sx.S Sx.S 0 M_1.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.DOT_S h_4, v_1, v_2 => Spec.document_ivextbinop__ Spec.document_ivdot_ (Shape.X LaneType.I16 M_1 h) (Shape.X LaneType.I32 M_2 h_2) Sx.S Sx.S 0 M_1.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.DOT_S h_4, v_1, v_2 => Spec.document_ivextbinop__ Spec.document_ivdot_ (Shape.X LaneType.I16 M_1 h) (Shape.X LaneType.I64 M_2 h_2) Sx.S Sx.S 0 M_1.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.DOT_S h_4, v_1, v_2 => Spec.document_ivextbinop__ Spec.document_ivdot_ (Shape.X LaneType.I16 M_1 h) (Shape.X LaneType.I8 M_2 h_2) Sx.S Sx.S 0 M_1.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.DOT_S h_4, v_1, v_2 => Spec.document_ivextbinop__ Spec.document_ivdot_ (Shape.X LaneType.I16 M_1 h) (Shape.X LaneType.I16 M_2 h_2) Sx.S Sx.S 0 M_1.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.RELAXED_DOT_S h_4, v_1, v_2 => do
    let sx ← Spec.relaxed2 P P.R_idot Sx.S Sx.U
    Spec.document_ivextbinop__ (Spec.document_ivrelaxed_dot_ P) (Shape.X LaneType.I32 M_1 h) (Shape.X LaneType.I32 M_2 h_2) Sx.S sx 0 M_1.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.RELAXED_DOT_S h_4, v_1, v_2 => do
    let sx ← Spec.relaxed2 P P.R_idot Sx.S Sx.U
    Spec.document_ivextbinop__ (Spec.document_ivrelaxed_dot_ P) (Shape.X LaneType.I32 M_1 h) (Shape.X LaneType.I64 M_2 h_2) Sx.S sx 0 M_1.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.RELAXED_DOT_S h_4, v_1, v_2 => do
    let sx ← Spec.relaxed2 P P.R_idot Sx.S Sx.U
    Spec.document_ivextbinop__ (Spec.document_ivrelaxed_dot_ P) (Shape.X LaneType.I32 M_1 h) (Shape.X LaneType.I8 M_2 h_2) Sx.S sx 0 M_1.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I32 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.RELAXED_DOT_S h_4, v_1, v_2 => do
    let sx ← Spec.relaxed2 P P.R_idot Sx.S Sx.U
    Spec.document_ivextbinop__ (Spec.document_ivrelaxed_dot_ P) (Shape.X LaneType.I32 M_1 h) (Shape.X LaneType.I16 M_2 h_2) Sx.S sx 0 M_1.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.RELAXED_DOT_S h_4, v_1, v_2 => do
    let sx ← Spec.relaxed2 P P.R_idot Sx.S Sx.U
    Spec.document_ivextbinop__ (Spec.document_ivrelaxed_dot_ P) (Shape.X LaneType.I64 M_1 h) (Shape.X LaneType.I32 M_2 h_2) Sx.S sx 0 M_1.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.RELAXED_DOT_S h_4, v_1, v_2 => do
    let sx ← Spec.relaxed2 P P.R_idot Sx.S Sx.U
    Spec.document_ivextbinop__ (Spec.document_ivrelaxed_dot_ P) (Shape.X LaneType.I64 M_1 h) (Shape.X LaneType.I64 M_2 h_2) Sx.S sx 0 M_1.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.RELAXED_DOT_S h_4, v_1, v_2 => do
    let sx ← Spec.relaxed2 P P.R_idot Sx.S Sx.U
    Spec.document_ivextbinop__ (Spec.document_ivrelaxed_dot_ P) (Shape.X LaneType.I64 M_1 h) (Shape.X LaneType.I8 M_2 h_2) Sx.S sx 0 M_1.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I64 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.RELAXED_DOT_S h_4, v_1, v_2 => do
    let sx ← Spec.relaxed2 P P.R_idot Sx.S Sx.U
    Spec.document_ivextbinop__ (Spec.document_ivrelaxed_dot_ P) (Shape.X LaneType.I64 M_1 h) (Shape.X LaneType.I16 M_2 h_2) Sx.S sx 0 M_1.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.RELAXED_DOT_S h_4, v_1, v_2 => do
    let sx ← Spec.relaxed2 P P.R_idot Sx.S Sx.U
    Spec.document_ivextbinop__ (Spec.document_ivrelaxed_dot_ P) (Shape.X LaneType.I8 M_1 h) (Shape.X LaneType.I32 M_2 h_2) Sx.S sx 0 M_1.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.RELAXED_DOT_S h_4, v_1, v_2 => do
    let sx ← Spec.relaxed2 P P.R_idot Sx.S Sx.U
    Spec.document_ivextbinop__ (Spec.document_ivrelaxed_dot_ P) (Shape.X LaneType.I8 M_1 h) (Shape.X LaneType.I64 M_2 h_2) Sx.S sx 0 M_1.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.RELAXED_DOT_S h_4, v_1, v_2 => do
    let sx ← Spec.relaxed2 P P.R_idot Sx.S Sx.U
    Spec.document_ivextbinop__ (Spec.document_ivrelaxed_dot_ P) (Shape.X LaneType.I8 M_1 h) (Shape.X LaneType.I8 M_2 h_2) Sx.S sx 0 M_1.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I8 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.RELAXED_DOT_S h_4, v_1, v_2 => do
    let sx ← Spec.relaxed2 P P.R_idot Sx.S Sx.U
    Spec.document_ivextbinop__ (Spec.document_ivrelaxed_dot_ P) (Shape.X LaneType.I8 M_1 h) (Shape.X LaneType.I16 M_2 h_2) Sx.S sx 0 M_1.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.RELAXED_DOT_S h_4, v_1, v_2 => do
    let sx ← Spec.relaxed2 P P.R_idot Sx.S Sx.U
    Spec.document_ivextbinop__ (Spec.document_ivrelaxed_dot_ P) (Shape.X LaneType.I16 M_1 h) (Shape.X LaneType.I32 M_2 h_2) Sx.S sx 0 M_1.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I64 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.RELAXED_DOT_S h_4, v_1, v_2 => do
    let sx ← Spec.relaxed2 P P.R_idot Sx.S Sx.U
    Spec.document_ivextbinop__ (Spec.document_ivrelaxed_dot_ P) (Shape.X LaneType.I16 M_1 h) (Shape.X LaneType.I64 M_2 h_2) Sx.S sx 0 M_1.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I8 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.RELAXED_DOT_S h_4, v_1, v_2 => do
    let sx ← Spec.relaxed2 P P.R_idot Sx.S Sx.U
    Spec.document_ivextbinop__ (Spec.document_ivrelaxed_dot_ P) (Shape.X LaneType.I16 M_1 h) (Shape.X LaneType.I8 M_2 h_2) Sx.S sx 0 M_1.i v_1 v_2
  | IShape.mk (Shape.X LaneType.I16 M_1 h) h_1, IShape.mk (Shape.X LaneType.I16 M_2 h_2) h_3, VExtBinOp.Jnn_Jnn.RELAXED_DOT_S h_4, v_1, v_2 => do
    let sx ← Spec.relaxed2 P P.R_idot Sx.S Sx.U
    Spec.document_ivextbinop__ (Spec.document_ivrelaxed_dot_ P) (Shape.X LaneType.I16 M_1 h) (Shape.X LaneType.I16 M_2 h_2) Sx.S sx 0 M_1.i v_1 v_2
  | _, _, _, _, _ => none

/-- `$document_vextternop__ = …` -/
inductive Spec.document_vextternop__ (P : Choices) : (ishape_1 : IShape) → (ishape_2 : IShape) → VExtTernOp ishape_1 ishape_2 → Vec_ VecType.V128 → Vec_ VecType.V128 → Vec_ VecType.V128 → Vec_ VecType.V128 → Prop where
  | clause_1 {M_1 M_2 : Dim} {c_1 c_2 c_3 c : Vec_ VecType.V128} {N : Nat} (h : Shape.X_ok LaneType.I8 M_1)
      {ci_1s ci_2s : List (Lane_ (Spec.lanetype (Shape.X LaneType.I8 M_1 h)))} {ci'_1s ci'_2s cjs : List (iN N)}
      {cj's : List (iN (Spec.lsizenn2 LaneType.I32))} {c' : Vec_ VecType.V128}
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
      Spec.document_ivrelaxed_dot_ P N ci'_1s ci'_2s = some cjs →
      (cjs.mapM fun cj => Spec.extend__ N (Spec.lsizenn2 LaneType.I32) Sx.S cj) = some cj's →
      Spec.document_ivadd_pairwise_ (Spec.lsizenn2 LaneType.I32) cj's = some is_4 →
      Spec.inv_lanes_ (Shape.X LaneType.I32 M_2 h_2) is_4 = some c' →
      Spec.vbinop_ P (Shape.X LaneType.I32 M_2 h_2) VBinOp.Jnn.ADD c' c_3 = some vecs →
      c ∈ vecs →
      Spec.document_vextternop__ P (IShape.mk (Shape.X LaneType.I8 M_1 h) h_1) (IShape.mk (Shape.X LaneType.I32 M_2 h_2) h_3) (VExtTernOp.Jnn_Jnn.RELAXED_DOT_ADD_S h_4) c_1 c_2 c_3 c

def Spec.document_vnarrowop__ : Shape → Shape → Sx → Vec_ VecType.V128 → Vec_ VecType.V128 → Option (Vec_ VecType.V128)
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.I32 M_2 h_1, sx, c_1, c_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I32 M_1 h) c_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I32 M_1 h) c_2
    let is ← lanes.mapM fun ci_1 => Spec.narrow__ (Spec.lsize LaneType.I32) (Spec.lsize LaneType.I32) sx ci_1
    let is_1 ← lanes_1.mapM fun ci_2 => Spec.narrow__ (Spec.lsize LaneType.I32) (Spec.lsize LaneType.I32) sx ci_2
    Spec.inv_lanes_ (Shape.X LaneType.I32 M_2 h_1) (is ++ is_1)
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.I64 M_2 h_1, sx, c_1, c_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I32 M_1 h) c_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I32 M_1 h) c_2
    let is ← lanes.mapM fun ci_1 => Spec.narrow__ (Spec.lsize LaneType.I32) (Spec.lsize LaneType.I64) sx ci_1
    let is_1 ← lanes_1.mapM fun ci_2 => Spec.narrow__ (Spec.lsize LaneType.I32) (Spec.lsize LaneType.I64) sx ci_2
    Spec.inv_lanes_ (Shape.X LaneType.I64 M_2 h_1) (is ++ is_1)
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.I8 M_2 h_1, sx, c_1, c_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I32 M_1 h) c_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I32 M_1 h) c_2
    let is ← lanes.mapM fun ci_1 => Spec.narrow__ (Spec.lsize LaneType.I32) (Spec.lsize LaneType.I8) sx ci_1
    let is_1 ← lanes_1.mapM fun ci_2 => Spec.narrow__ (Spec.lsize LaneType.I32) (Spec.lsize LaneType.I8) sx ci_2
    Spec.inv_lanes_ (Shape.X LaneType.I8 M_2 h_1) (is ++ is_1)
  | Shape.X LaneType.I32 M_1 h, Shape.X LaneType.I16 M_2 h_1, sx, c_1, c_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I32 M_1 h) c_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I32 M_1 h) c_2
    let is ← lanes.mapM fun ci_1 => Spec.narrow__ (Spec.lsize LaneType.I32) (Spec.lsize LaneType.I16) sx ci_1
    let is_1 ← lanes_1.mapM fun ci_2 => Spec.narrow__ (Spec.lsize LaneType.I32) (Spec.lsize LaneType.I16) sx ci_2
    Spec.inv_lanes_ (Shape.X LaneType.I16 M_2 h_1) (is ++ is_1)
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.I32 M_2 h_1, sx, c_1, c_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I64 M_1 h) c_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I64 M_1 h) c_2
    let is ← lanes.mapM fun ci_1 => Spec.narrow__ (Spec.lsize LaneType.I64) (Spec.lsize LaneType.I32) sx ci_1
    let is_1 ← lanes_1.mapM fun ci_2 => Spec.narrow__ (Spec.lsize LaneType.I64) (Spec.lsize LaneType.I32) sx ci_2
    Spec.inv_lanes_ (Shape.X LaneType.I32 M_2 h_1) (is ++ is_1)
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.I64 M_2 h_1, sx, c_1, c_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I64 M_1 h) c_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I64 M_1 h) c_2
    let is ← lanes.mapM fun ci_1 => Spec.narrow__ (Spec.lsize LaneType.I64) (Spec.lsize LaneType.I64) sx ci_1
    let is_1 ← lanes_1.mapM fun ci_2 => Spec.narrow__ (Spec.lsize LaneType.I64) (Spec.lsize LaneType.I64) sx ci_2
    Spec.inv_lanes_ (Shape.X LaneType.I64 M_2 h_1) (is ++ is_1)
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.I8 M_2 h_1, sx, c_1, c_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I64 M_1 h) c_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I64 M_1 h) c_2
    let is ← lanes.mapM fun ci_1 => Spec.narrow__ (Spec.lsize LaneType.I64) (Spec.lsize LaneType.I8) sx ci_1
    let is_1 ← lanes_1.mapM fun ci_2 => Spec.narrow__ (Spec.lsize LaneType.I64) (Spec.lsize LaneType.I8) sx ci_2
    Spec.inv_lanes_ (Shape.X LaneType.I8 M_2 h_1) (is ++ is_1)
  | Shape.X LaneType.I64 M_1 h, Shape.X LaneType.I16 M_2 h_1, sx, c_1, c_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I64 M_1 h) c_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I64 M_1 h) c_2
    let is ← lanes.mapM fun ci_1 => Spec.narrow__ (Spec.lsize LaneType.I64) (Spec.lsize LaneType.I16) sx ci_1
    let is_1 ← lanes_1.mapM fun ci_2 => Spec.narrow__ (Spec.lsize LaneType.I64) (Spec.lsize LaneType.I16) sx ci_2
    Spec.inv_lanes_ (Shape.X LaneType.I16 M_2 h_1) (is ++ is_1)
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.I32 M_2 h_1, sx, c_1, c_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I8 M_1 h) c_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I8 M_1 h) c_2
    let is ← lanes.mapM fun ci_1 => Spec.narrow__ (Spec.lsize LaneType.I8) (Spec.lsize LaneType.I32) sx ci_1
    let is_1 ← lanes_1.mapM fun ci_2 => Spec.narrow__ (Spec.lsize LaneType.I8) (Spec.lsize LaneType.I32) sx ci_2
    Spec.inv_lanes_ (Shape.X LaneType.I32 M_2 h_1) (is ++ is_1)
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.I64 M_2 h_1, sx, c_1, c_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I8 M_1 h) c_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I8 M_1 h) c_2
    let is ← lanes.mapM fun ci_1 => Spec.narrow__ (Spec.lsize LaneType.I8) (Spec.lsize LaneType.I64) sx ci_1
    let is_1 ← lanes_1.mapM fun ci_2 => Spec.narrow__ (Spec.lsize LaneType.I8) (Spec.lsize LaneType.I64) sx ci_2
    Spec.inv_lanes_ (Shape.X LaneType.I64 M_2 h_1) (is ++ is_1)
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.I8 M_2 h_1, sx, c_1, c_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I8 M_1 h) c_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I8 M_1 h) c_2
    let is ← lanes.mapM fun ci_1 => Spec.narrow__ (Spec.lsize LaneType.I8) (Spec.lsize LaneType.I8) sx ci_1
    let is_1 ← lanes_1.mapM fun ci_2 => Spec.narrow__ (Spec.lsize LaneType.I8) (Spec.lsize LaneType.I8) sx ci_2
    Spec.inv_lanes_ (Shape.X LaneType.I8 M_2 h_1) (is ++ is_1)
  | Shape.X LaneType.I8 M_1 h, Shape.X LaneType.I16 M_2 h_1, sx, c_1, c_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I8 M_1 h) c_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I8 M_1 h) c_2
    let is ← lanes.mapM fun ci_1 => Spec.narrow__ (Spec.lsize LaneType.I8) (Spec.lsize LaneType.I16) sx ci_1
    let is_1 ← lanes_1.mapM fun ci_2 => Spec.narrow__ (Spec.lsize LaneType.I8) (Spec.lsize LaneType.I16) sx ci_2
    Spec.inv_lanes_ (Shape.X LaneType.I16 M_2 h_1) (is ++ is_1)
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.I32 M_2 h_1, sx, c_1, c_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I16 M_1 h) c_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I16 M_1 h) c_2
    let is ← lanes.mapM fun ci_1 => Spec.narrow__ (Spec.lsize LaneType.I16) (Spec.lsize LaneType.I32) sx ci_1
    let is_1 ← lanes_1.mapM fun ci_2 => Spec.narrow__ (Spec.lsize LaneType.I16) (Spec.lsize LaneType.I32) sx ci_2
    Spec.inv_lanes_ (Shape.X LaneType.I32 M_2 h_1) (is ++ is_1)
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.I64 M_2 h_1, sx, c_1, c_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I16 M_1 h) c_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I16 M_1 h) c_2
    let is ← lanes.mapM fun ci_1 => Spec.narrow__ (Spec.lsize LaneType.I16) (Spec.lsize LaneType.I64) sx ci_1
    let is_1 ← lanes_1.mapM fun ci_2 => Spec.narrow__ (Spec.lsize LaneType.I16) (Spec.lsize LaneType.I64) sx ci_2
    Spec.inv_lanes_ (Shape.X LaneType.I64 M_2 h_1) (is ++ is_1)
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.I8 M_2 h_1, sx, c_1, c_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I16 M_1 h) c_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I16 M_1 h) c_2
    let is ← lanes.mapM fun ci_1 => Spec.narrow__ (Spec.lsize LaneType.I16) (Spec.lsize LaneType.I8) sx ci_1
    let is_1 ← lanes_1.mapM fun ci_2 => Spec.narrow__ (Spec.lsize LaneType.I16) (Spec.lsize LaneType.I8) sx ci_2
    Spec.inv_lanes_ (Shape.X LaneType.I8 M_2 h_1) (is ++ is_1)
  | Shape.X LaneType.I16 M_1 h, Shape.X LaneType.I16 M_2 h_1, sx, c_1, c_2 => do
    let lanes ← Spec.lanes_ (Shape.X LaneType.I16 M_1 h) c_1
    let lanes_1 ← Spec.lanes_ (Shape.X LaneType.I16 M_1 h) c_2
    let is ← lanes.mapM fun ci_1 => Spec.narrow__ (Spec.lsize LaneType.I16) (Spec.lsize LaneType.I16) sx ci_1
    let is_1 ← lanes_1.mapM fun ci_2 => Spec.narrow__ (Spec.lsize LaneType.I16) (Spec.lsize LaneType.I16) sx ci_2
    Spec.inv_lanes_ (Shape.X LaneType.I16 M_2 h_1) (is ++ is_1)
  | _, _, _, _, _ => none

def Spec.document_convert_h : Option HalfOp → Option ZeroOp → Dim → Dim → Option Nat
  | none, none, M_1, M_2 => some 0
  | some HalfOp.LOW, none, M_1, M_2 => some 0
  | some HalfOp.HIGH, none, M_1, M_2 => some M_2.i
  | none, some ZeroOp.ZERO, M_1, M_2 => some 0
  | _, _, _, _ => none

def Spec.document_convert_k : Option HalfOp → Option ZeroOp → Dim → Dim → Option Nat
  | none, none, M_1, M_2 => some M_1.i
  | some HalfOp.LOW, none, M_1, M_2 => some M_2.i
  | some HalfOp.HIGH, none, M_1, M_2 => some M_2.i
  | none, some ZeroOp.ZERO, M_1, M_2 => some M_1.i
  | _, _, _, _ => none

def Spec.document_convert_n : Option HalfOp → Option ZeroOp → Dim → Dim → Option Nat
  | none, none, M_1, M_2 => some 0
  | some HalfOp.LOW, none, M_1, M_2 => some 0
  | some HalfOp.HIGH, none, M_1, M_2 => some 0
  | none, some ZeroOp.ZERO, M_1, M_2 => some M_1.i
  | _, _, _, _ => none

def Spec.document_convert_if : Option HalfOp → Option ZeroOp → Dim → Dim → Option Bool
  | none, none, M_1, M_2 => some (decide (M_1 = M_2))
  | some HalfOp.LOW, none, M_1, M_2 => some (decide (M_1.i = 2 * M_2.i))
  | some HalfOp.HIGH, none, M_1, M_2 => some (decide (M_1.i = 2 * M_2.i))
  | none, some ZeroOp.ZERO, M_1, M_2 =>
    if h : Dim.mk_ok (2 * M_1.i) then some (decide (Dim.mk (2 * M_1.i) h = M_2))
    else none
  | _, _, _, _ => none

/-- `$document_vcvtop__ = …` -/
inductive Spec.document_vcvtop__ (P : Choices) : (shape_1 : Shape) → (shape_2 : Shape) → VCvtOp shape_1 shape_2 → Vec_ VecType.V128 → Vec_ VecType.V128 → Prop where
  | clause_1 {lnn_1 : Lnn} {M_1 : Dim} {lnn_2 : Lnn} {M_2 : Dim} (h : Shape.X_ok lnn_1 M_1) (h_1 : Shape.X_ok lnn_2 M_2)
      {vcvtop : VCvtOp (Shape.X lnn_1 M_1 h) (Shape.X lnn_2 M_2 h_1)} {v_1 v : Vec_ VecType.V128} {half? : Option HalfOp}
      {zero? : Option ZeroOp} {cs : List (Lane_ (Spec.lanetype (Shape.X lnn_1 M_1 h)))}
      {c'ss : List (List (Lane_ lnn_2))} {b : Bool} {lanes : List (Lane_ (Spec.lanetype (Shape.X lnn_1 M_1 h)))}
      {n n_1 : Nat} {laness : List (List (Lane_ (Spec.lanetype (Shape.X lnn_2 M_2 h_1))))} {lane : Lane_ lnn_2}
      {n_2 : Nat} {vecs : List (Vec_ VecType.V128)} :
      Spec.halfop (Shape.X lnn_1 M_1 h) (Shape.X lnn_2 M_2 h_1) vcvtop = some half? →
      Spec.zeroop (Shape.X lnn_1 M_1 h) (Shape.X lnn_2 M_2 h_1) vcvtop = some zero? →
      Spec.document_convert_if half? zero? M_1 M_2 = some b →
      b = true →
      Spec.lanes_ (Shape.X lnn_1 M_1 h) v_1 = some lanes →
      Spec.document_convert_h half? zero? M_1 M_2 = some n →
      Spec.document_convert_k half? zero? M_1 M_2 = some n_1 →
      n + n_1 ≤ lanes.length →
      cs = (lanes.drop n).take n_1 →
      (cs.mapM fun c => Spec.lcvtop__ P (Shape.X lnn_1 M_1 h) (Shape.X lnn_2 M_2 h_1) vcvtop c) = some laness →
      Spec.zero lnn_2 = some lane →
      Spec.document_convert_n half? zero? M_1 M_2 = some n_2 →
      c'ss = Spec.setproduct_ (List.append laness (List.replicate n_2 [lane])) →
      (c'ss.mapM fun c's => Spec.inv_lanes_ (Shape.X lnn_2 M_2 h_1) c's) = some vecs →
      v ∈ vecs →
      Spec.document_vcvtop__ P (Shape.X lnn_1 M_1 h) (Shape.X lnn_2 M_2 h_1) vcvtop v_1 v

def Spec.document_irelaxed_swizzle_lane_ (P : Choices) (cs : List (iN 8)) (i : iN 8) : Option (iN 8) := do
  if i.toNat < 16 then cs[i.toNat]?
  else if ∃ n ∈ Spec.signed_ 8 i.toNat, n < (0 : Int) then some (BitVec.ofNat 8 0)
  else if cs.length ≠ 0 then
    let i_1 ← cs[i.toNat % cs.length]?
    Spec.relaxed2 P P.R_swizzle (BitVec.ofNat 8 0) i_1
  else none

def Spec.document_ivrelaxed_swizzle_ (P : Choices) (cs : List (iN 8)) (is : List (iN 8)) : Option (List (iN 8)) :=
  if cs.length = is.length then is.mapM fun i => Spec.document_irelaxed_swizzle_lane_ P cs i
  else none

end Wasm
