import Wasm.Machine.Config

/-!
# The instructions on vectors

What a vector instruction makes of the values on the stack, without the store. The operators are those of the source; where one of them is open, the answer has every value that it can be (spec 016 FR3, FR10).
-/

namespace Wasm.Machine

/-- The values that an operator can give, or why there is none. `none` is an operator that is not defined there. -/
abbrev Computed := Option (Except Trap (List Val))

def vectors : Option (List V128) → Computed
  | none | some [] => none
  | some cs => some (.ok (cs.map (.VCONST .V128)))

def oneVector (c : Option V128) : Computed := c.map fun c => .ok [.VCONST .V128 c]

/-- The number in a lane of integers. -/
def laneNat : (lt : LaneType) → Lane_ lt → Nat
  | .I8, c => c.toNat
  | .I16, c => c.toNat
  | .I32, c => c.toNat
  | .I64, c => c.toNat
  | .F32, _ | .F64, _ => 0

/-- `$relaxed_trunc__`. Out of its range a truncation has every number as its second choice, and the source makes a list of them, 2^32 or more. With the first choice, which is what `$trunc_sat__` gives, none is made here. -/
def relaxedTrunc (P : Choices) (N N' : Nat) (sx : Sx) (z : fN N) : Option (List (iN N')) :=
  let choice := match sx with
    | .U => P.R_trunc_u.i
    | .S => P.R_trunc_s.i
  if P.ND = true ∧ choice ≠ 0 then Spec.relaxed_trunc__ P N N' sx z else (Spec.trunc_sat__ N N' sx z).map Option.toList

/-- `$lcvtop__`, with `relaxedTrunc` for the relaxed truncations. -/
def convertLane (P : Choices) : (sh_1 sh_2 : Shape) → VCvtOp sh_1 sh_2 → Lane_ (Spec.lanetype sh_1) → Option (List (Lane_ (Spec.lanetype sh_2)))
  | .X .F32 _ _, .X .I32 _ _, VCvtOp.Fnn_Inn.RELAXED_TRUNC sx _ _, c => relaxedTrunc P (Spec.lsizenn1 .F32) (Spec.lsizenn2 .I32) sx c
  | .X .F32 _ _, .X .I64 _ _, VCvtOp.Fnn_Inn.RELAXED_TRUNC sx _ _, c => relaxedTrunc P (Spec.lsizenn1 .F32) (Spec.lsizenn2 .I64) sx c
  | .X .F64 _ _, .X .I32 _ _, VCvtOp.Fnn_Inn.RELAXED_TRUNC sx _ _, c => relaxedTrunc P (Spec.lsizenn1 .F64) (Spec.lsizenn2 .I32) sx c
  | .X .F64 _ _, .X .I64 _ _, VCvtOp.Fnn_Inn.RELAXED_TRUNC sx _ _, c => relaxedTrunc P (Spec.lsizenn1 .F64) (Spec.lsizenn2 .I64) sx c
  | sh_1, sh_2, op, c => Spec.lcvtop__ P sh_1 sh_2 op c

/-- `$vcvtop__`, as a function: the lanes of a half, or all of them, with zeros behind them where the operator says so. -/
def convertLanes (P : Choices) (sh_1 sh_2 : Shape) (op : VCvtOp sh_1 sh_2) (v : V128) : Option (List V128) := do
  let half ← Spec.halfop sh_1 sh_2 op
  let zero ← Spec.zeroop sh_1 sh_2 op
  let cs ← Spec.lanes_ sh_1 v
  let M_1 := (Spec.dim sh_1).i
  let M_2 := (Spec.dim sh_2).i
  let cs := match half with
    | some h => (cs.drop (Spec.half h 0 M_2)).take M_2
    | none => cs
  let out ← cs.mapM (convertLane P sh_1 sh_2 op)
  let out ← match zero with
    | some _ => do let z ← Spec.zero (Spec.lanetype sh_2); some (out ++ List.replicate M_1 [z])
    | none => some out
  (Spec.setproduct_ out).mapM (Spec.inv_lanes_ sh_2)

/-- `$vextternop__`, as a function: the relaxed dot product with its sum. -/
def dotAdd (P : Choices) : (sh_1 sh_2 : IShape) → VExtTernOp sh_1 sh_2 → V128 → V128 → V128 → Option (List V128)
  | ⟨.X .I8 M_1 h, _⟩, ⟨.X .I32 M_2 h_2, _⟩, _, c_1, c_2, c_3 => do
    let N ← Spec.relaxed2 P P.R_idot_add 16 32
    let is_1 ← Spec.lanes_ (.X .I8 M_1 h) c_1
    let is_2 ← Spec.lanes_ (.X .I8 M_1 h) c_2
    let is_1 ← is_1.mapM fun i => Spec.extend__ 8 N .S i
    let sx ← Spec.relaxed2 P P.R_idot Sx.S Sx.U
    let is_2 ← is_2.mapM fun i => Spec.extend__ 8 N sx i
    let sums ← Spec.ivrelaxed_dot_ P N is_1 is_2
    let sums ← sums.mapM fun i => Spec.extend__ N 32 .S i
    let sums ← Spec.ivadd_pairwise_ 32 sums
    let c ← Spec.inv_lanes_ (.X .I32 M_2 h_2) sums
    Spec.vbinop_ P (.X .I32 M_2 h_2) .ADD c c_3
  | _, _, _, _, _, _ => none

/-- What a vector instruction makes of the values on the stack: the results, and the values that stay. -/
def vectorial (P : Choices) (i : Instr) (vs : List Val) : Option (Except Trap (List Val) × List Val) :=
  match i, vs with
  | .VCONST vt c, vs => some (.ok [.VCONST vt c], vs)
  | .VVUNOP _ op, .VCONST _ c :: vs => (vectors (Spec.vvunop_ .V128 op c)).map (·, vs)
  | .VVBINOP _ op, .VCONST _ c_2 :: .VCONST _ c_1 :: vs => (vectors (Spec.vvbinop_ .V128 op c_1 c_2)).map (·, vs)
  | .VVTERNOP _ op, .VCONST _ c_3 :: .VCONST _ c_2 :: .VCONST _ c_1 :: vs => (vectors (Spec.vvternop_ .V128 op c_1 c_2 c_3)).map (·, vs)
  | .VVTESTOP _ _, .VCONST _ c :: vs => some (.ok [bool (c.toNat != 0)], vs)
  | .VUNOP sh op, .VCONST _ c :: vs => (vectors (Spec.vunop_ P sh op c)).map (·, vs)
  | .VBINOP sh op, .VCONST _ c_2 :: .VCONST _ c_1 :: vs => (vectors (Spec.vbinop_ P sh op c_1 c_2)).map (·, vs)
  | .VTERNOP sh op, .VCONST _ c_3 :: .VCONST _ c_2 :: .VCONST _ c_1 :: vs => (vectors (Spec.vternop_ P sh op c_1 c_2 c_3)).map (·, vs)
  | .VTESTOP sh _, .VCONST _ c :: vs => (Spec.lanes_ sh c).map fun cs => (.ok [bool (cs.all fun l => laneNat _ l != 0)], vs)
  | .VRELOP sh op, .VCONST _ c_2 :: .VCONST _ c_1 :: vs => (oneVector (Spec.vrelop_ sh op c_1 c_2)).map (·, vs)
  | .VSHIFTOP sh op, .CONST .I32 n :: .VCONST _ c :: vs => (oneVector (Spec.vshiftop_ sh op c n)).map (·, vs)
  | .VBITMASK sh, .VCONST _ c :: vs => (Spec.vbitmaskop_ sh c).map fun n => (.ok [.CONST .I32 n], vs)
  | .VSWIZZLOP sh op, .VCONST _ c_2 :: .VCONST _ c_1 :: vs => (oneVector (Spec.vswizzlop_ P sh op c_1 c_2)).map (·, vs)
  | .VSHUFFLE sh is _, .VCONST _ c_2 :: .VCONST _ c_1 :: vs => (oneVector (Spec.vshufflop_ sh is c_1 c_2)).map (·, vs)
  | .VEXTUNOP sh_2 sh_1 op, .VCONST _ c :: vs => (oneVector (Spec.vextunop__ sh_1 sh_2 op c)).map (·, vs)
  | .VEXTBINOP sh_2 sh_1 op, .VCONST _ c_2 :: .VCONST _ c_1 :: vs => (oneVector (Spec.vextbinop__ P sh_1 sh_2 op c_1 c_2)).map (·, vs)
  | .VEXTTERNOP sh_2 sh_1 op, .VCONST _ c_3 :: .VCONST _ c_2 :: .VCONST _ c_1 :: vs => (vectors (dotAdd P sh_1 sh_2 op c_1 c_2 c_3)).map (·, vs)
  | .VNARROW sh_2 sh_1 sx _, .VCONST _ c_2 :: .VCONST _ c_1 :: vs => (oneVector (Spec.vnarrowop__ sh_1.shape sh_2.shape sx c_1 c_2)).map (·, vs)
  | .VCVTOP sh_2 sh_1 op, .VCONST _ c :: vs => (vectors (convertLanes P sh_1 sh_2 op c)).map (·, vs)
  | .VSPLAT sh, v :: vs => do
    let c ← num? (Spec.lunpack (Spec.lanetype sh)) v
    let out ← oneVector (Spec.inv_lanes_ sh (List.replicate (Spec.dim sh).i (Spec.lpacknum_ (Spec.lanetype sh) c)))
    some (out, vs)
  | .VEXTRACT_LANE sh sx? i _, .VCONST _ c :: vs => do
    let l ← (← Spec.lanes_ sh c)[i.toNat]?
    match sx? with
    | none => do let c ← Spec.lunpacknum_ (Spec.lanetype sh) l; some (.ok [.CONST _ c], vs)
    | some sx => some (.ok [i32 (extendNat (Spec.lsize (Spec.lanetype sh)) 32 sx (laneNat _ l))], vs)
  | .VREPLACE_LANE sh i, v :: .VCONST _ c :: vs => do
    let n ← num? (Spec.lunpack (Spec.lanetype sh)) v
    let ls ← Spec.lanes_ sh c
    let out ← oneVector (Spec.inv_lanes_ sh (ls.set i.toNat (Spec.lpacknum_ (Spec.lanetype sh) n)))
    some (out, vs)
  | _, _ => none

end Wasm.Machine
