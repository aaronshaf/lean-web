import Wasm.Gen.NumericsVector

/-!
Generated from `specification/wasm-latest/4.0-execution.configurations.spectec` of the WebAssembly specification. Do not edit.
-/

set_option linter.unusedVariables false

namespace Wasm

abbrev Addr := Nat

abbrev MemAddr := Addr

/-- `region` -/
inductive Region : Type where
  | LEN (memaddr : MemAddr)
  | DATA (memaddr : MemAddr)
deriving DecidableEq

/-- `location` -/
structure Location : Type where
  LOC ::
  region : Region
  nat : Nat
deriving DecidableEq

/-- `notears` -/
structure Notears : Type where
  NOTEARS ::
deriving DecidableEq

/-- `ord` -/
inductive Ord : Type where
  | UNORD
  | SEQCST
  | INIT
deriving DecidableEq

/-- `storeval` -/
inductive StoreVal : Type where
  | LENGTH (a : Nat)
  | CONTENT (bytes : List Byte)
deriving DecidableEq

/-- `act` -/
inductive Act : Type where
  | ARD (ord : Ord) (location : Location) (storeval : StoreVal) (notears? : Option Notears)
  | AWR (ord : Ord) (location : Location) (storeval : StoreVal) (notears? : Option Notears)
  | ARMW (location : Location) (storeval : StoreVal) (storeval_2 : StoreVal)
  | AWAIT (location : Location) (int : Int)
  | AWOKEN (location : Location)
  | ATIMEOUT (location : Location)
  | ANOTIFY (location : Location) (nat : Nat) (nat_2 : Nat)
  | AFENCE
  | ASPAWN
  | AHOST (a : String)
deriving DecidableEq

abbrev ArrayAddr := Addr

abbrev ExnAddr := Addr

abbrev DataAddr := Addr

abbrev ElemAddr := Addr

abbrev FuncAddr := Addr

abbrev GlobalAddr := Addr

abbrev TableAddr := Addr

abbrev TagAddr := Addr

/-- `externaddr` -/
inductive ExternAddr : Type where
  | TAG (tagaddr : TagAddr)
  | GLOBAL (globaladdr : GlobalAddr)
  | MEM (memaddr : MemAddr)
  | TABLE (tableaddr : TableAddr)
  | FUNC (funcaddr : FuncAddr)
deriving DecidableEq

/-- `exportinst` -/
structure ExportInst : Type where
  NAME : Name
  ADDR : ExternAddr
deriving DecidableEq

/-- `moduleinst` -/
structure ModuleInst : Type where
  TYPES : List DefType
  TAGS : List TagAddr
  GLOBALS : List GlobalAddr
  MEMS : List MemAddr
  TABLES : List TableAddr
  FUNCS : List FuncAddr
  DATAS : List DataAddr
  ELEMS : List ElemAddr
  EXPORTS : List ExportInst
deriving DecidableEq

abbrev HostAddr := Addr

abbrev StructAddr := Addr

/-- `ref` -/
inductive Ref : Type where
  | REF_I31_NUM (u31 : U31)
  | REF_NULL_ADDR
  | REF_STRUCT_ADDR (structaddr : StructAddr)
  | REF_ARRAY_ADDR (arrayaddr : ArrayAddr)
  | REF_FUNC_ADDR (funcaddr : FuncAddr)
  | REF_EXN_ADDR (exnaddr : ExnAddr)
  | REF_HOST_ADDR (hostaddr : HostAddr)
  | REF_EXTERN (ref : Ref)

def Ref.beq : Ref → Ref → Bool
  | Ref.REF_I31_NUM a1, Ref.REF_I31_NUM b1 => a1 == b1
  | Ref.REF_NULL_ADDR, Ref.REF_NULL_ADDR => true
  | Ref.REF_STRUCT_ADDR a1, Ref.REF_STRUCT_ADDR b1 => a1 == b1
  | Ref.REF_ARRAY_ADDR a1, Ref.REF_ARRAY_ADDR b1 => a1 == b1
  | Ref.REF_FUNC_ADDR a1, Ref.REF_FUNC_ADDR b1 => a1 == b1
  | Ref.REF_EXN_ADDR a1, Ref.REF_EXN_ADDR b1 => a1 == b1
  | Ref.REF_HOST_ADDR a1, Ref.REF_HOST_ADDR b1 => a1 == b1
  | Ref.REF_EXTERN a1, Ref.REF_EXTERN b1 => Ref.beq a1 b1
  | _, _ => false
termination_by structural x => x

theorem Ref.beq_iff : (a b : Ref) → (Ref.beq a b = true ↔ a = b)
  | Ref.REF_I31_NUM a1, b => by cases b <;> simp [Ref.beq]
  | Ref.REF_NULL_ADDR, b => by cases b <;> simp [Ref.beq]
  | Ref.REF_STRUCT_ADDR a1, b => by cases b <;> simp [Ref.beq]
  | Ref.REF_ARRAY_ADDR a1, b => by cases b <;> simp [Ref.beq]
  | Ref.REF_FUNC_ADDR a1, b => by cases b <;> simp [Ref.beq]
  | Ref.REF_EXN_ADDR a1, b => by cases b <;> simp [Ref.beq]
  | Ref.REF_HOST_ADDR a1, b => by cases b <;> simp [Ref.beq]
  | Ref.REF_EXTERN a1, b => by cases b <;> simp [Ref.beq, Ref.beq_iff a1]

instance : DecidableEq Ref := fun a b => decidable_of_iff _ (Ref.beq_iff a b)

/-- `val` -/
inductive Val : Type where
  | CONST (numtype : NumType) (num : Num_ numtype)
  | VCONST (vectype : VecType) (vec : Vec_ vectype)
  | REF_I31_NUM (u31 : U31)
  | REF_NULL_ADDR
  | REF_STRUCT_ADDR (structaddr : StructAddr)
  | REF_ARRAY_ADDR (arrayaddr : ArrayAddr)
  | REF_FUNC_ADDR (funcaddr : FuncAddr)
  | REF_EXN_ADDR (exnaddr : ExnAddr)
  | REF_HOST_ADDR (hostaddr : HostAddr)
  | REF_EXTERN (ref : Ref)
deriving DecidableEq

def Ref.toVal : Ref → Val
  | Ref.REF_I31_NUM u31 => Val.REF_I31_NUM u31
  | Ref.REF_NULL_ADDR => Val.REF_NULL_ADDR
  | Ref.REF_STRUCT_ADDR structaddr => Val.REF_STRUCT_ADDR structaddr
  | Ref.REF_ARRAY_ADDR arrayaddr => Val.REF_ARRAY_ADDR arrayaddr
  | Ref.REF_FUNC_ADDR funcaddr => Val.REF_FUNC_ADDR funcaddr
  | Ref.REF_EXN_ADDR exnaddr => Val.REF_EXN_ADDR exnaddr
  | Ref.REF_HOST_ADDR hostaddr => Val.REF_HOST_ADDR hostaddr
  | Ref.REF_EXTERN ref => Val.REF_EXTERN ref

/-- `frame` -/
structure Frame : Type where
  LOCALS : List (Option Val)
  MODULE : ModuleInst
deriving DecidableEq

abbrev Instr.VSHUFFLE_ok (bshape : BShape) (laneidxs : List LaneIdx) : Prop :=
  ∃ h : Dim.mk_ok laneidxs.length, Dim.mk laneidxs.length h = Spec.dim bshape.shape

abbrev Instr.VNARROW_ok (ishape_1 : IShape) (ishape_2 : IShape) (sx : Sx) : Prop :=
  Spec.lsize (Spec.lanetype ishape_2.shape) = 2 * Spec.lsize (Spec.lanetype ishape_1.shape) ∧ 2 * Spec.lsize (Spec.lanetype ishape_1.shape) ≤ 32

abbrev Instr.VEXTRACT_LANE_ok (shape : Shape) (sx? : Option Sx) (laneidx : LaneIdx) : Prop :=
  sx? ≠ none ↔ Spec.lanetype shape ≠ (Spec.lunpack (Spec.lanetype shape)).toLaneType

mutual
/-- `clause` -/
inductive Clause : Type where
  | CATCH (tagidx : TagIdx) (instrs : List Instr)
  | CATCH_ALL (instrs : List Instr)

/-- `instr` -/
inductive Instr : Type where
  | NOP
  | UNREACHABLE
  | DROP
  | SELECT (valtypes? : Option (List ValType))
  | BLOCK (blocktype : BlockType) (instrs : List Instr)
  | LOOP (blocktype : BlockType) (instrs : List Instr)
  | IF_ELSE (blocktype : BlockType) (instrs : List Instr) (instrs_2 : List Instr)
  | BR (labelidx : LabelIdx)
  | BR_IF (labelidx : LabelIdx)
  | BR_TABLE (labelidxs : List LabelIdx) (labelidx : LabelIdx)
  | BR_ON_NULL (labelidx : LabelIdx)
  | BR_ON_NON_NULL (labelidx : LabelIdx)
  | BR_ON_CAST (labelidx : LabelIdx) (reftype : RefType) (reftype_2 : RefType)
  | BR_ON_CAST_FAIL (labelidx : LabelIdx) (reftype : RefType) (reftype_2 : RefType)
  | CALL (funcidx : FuncIdx)
  | CALL_REF (typeuse : TypeUse)
  | CALL_INDIRECT (tableidx : TableIdx) (typeuse : TypeUse)
  | RETURN
  | RETURN_CALL (funcidx : FuncIdx)
  | RETURN_CALL_REF (typeuse : TypeUse)
  | RETURN_CALL_INDIRECT (tableidx : TableIdx) (typeuse : TypeUse)
  | THROW (tagidx : TagIdx)
  | THROW_REF
  | TRY_TABLE (blocktype : BlockType) (catchs : List Catch) (instrs : List Instr)
  | TRY (blocktype : BlockType) (instrs : List Instr) (clauses : List Clause)
  | TRY_DELEGATE (blocktype : BlockType) (instrs : List Instr) (labelidx : LabelIdx)
  | RETHROW (labelidx : LabelIdx)
  | LOCAL_GET (localidx : LocalIdx)
  | LOCAL_SET (localidx : LocalIdx)
  | LOCAL_TEE (localidx : LocalIdx)
  | GLOBAL_GET (globalidx : GlobalIdx)
  | GLOBAL_SET (globalidx : GlobalIdx)
  | TABLE_GET (tableidx : TableIdx)
  | TABLE_SET (tableidx : TableIdx)
  | TABLE_SIZE (tableidx : TableIdx)
  | TABLE_GROW (tableidx : TableIdx)
  | TABLE_FILL (tableidx : TableIdx)
  | TABLE_COPY (tableidx : TableIdx) (tableidx_2 : TableIdx)
  | TABLE_INIT (tableidx : TableIdx) (elemidx : ElemIdx)
  | ELEM_DROP (elemidx : ElemIdx)
  | LOAD (numtype : NumType) (loadop? : Option (LoadOp numtype)) (memidx : MemIdx) (memarg : MemArg)
  | STORE (numtype : NumType) (storeop? : Option (StoreOp numtype)) (memidx : MemIdx) (memarg : MemArg)
  | VLOAD (vectype : VecType) (vloadop? : Option (VLoadOp vectype)) (memidx : MemIdx) (memarg : MemArg)
  | VLOAD_LANE (vectype : VecType) (sz : Sz) (memidx : MemIdx) (memarg : MemArg) (laneidx : LaneIdx)
  | VSTORE (vectype : VecType) (memidx : MemIdx) (memarg : MemArg)
  | VSTORE_LANE (vectype : VecType) (sz : Sz) (memidx : MemIdx) (memarg : MemArg) (laneidx : LaneIdx)
  | MEMORY_SIZE (memidx : MemIdx)
  | MEMORY_GROW (memidx : MemIdx)
  | MEMORY_FILL (memidx : MemIdx)
  | MEMORY_COPY (memidx : MemIdx) (memidx_2 : MemIdx)
  | MEMORY_INIT (memidx : MemIdx) (dataidx : DataIdx)
  | ATOMIC_LOAD (numtype : NumType) (storeop? : Option (StoreOp numtype)) (memidx : MemIdx) (memarg : MemArg)
  | ATOMIC_STORE (numtype : NumType) (storeop? : Option (StoreOp numtype)) (memidx : MemIdx) (memarg : MemArg)
  | ATOMIC_RMW (numtype : NumType) (storeop? : Option (StoreOp numtype)) (atop : Atop) (memidx : MemIdx) (memarg : MemArg)
  | ATOMIC_CMPXCHG (numtype : NumType) (storeop? : Option (StoreOp numtype)) (memidx : MemIdx) (memarg : MemArg)
  | MEMORY_NOTIFY (memidx : MemIdx) (memarg : MemArg)
  | MEMORY_WAIT (numtype : NumType) (memidx : MemIdx) (memarg : MemArg)
  | ATOMIC_FENCE
  | DATA_DROP (dataidx : DataIdx)
  | REF_NULL (heaptype : HeapType)
  | REF_IS_NULL
  | REF_AS_NON_NULL
  | REF_EQ
  | REF_TEST (reftype : RefType)
  | REF_CAST (reftype : RefType)
  | REF_FUNC (funcidx : FuncIdx)
  | REF_I31
  | I31_GET (sx : Sx)
  | STRUCT_NEW (typeidx : TypeIdx)
  | STRUCT_NEW_DEFAULT (typeidx : TypeIdx)
  | STRUCT_GET (sx? : Option Sx) (typeidx : TypeIdx) (fieldidx : FieldIdx)
  | STRUCT_SET (typeidx : TypeIdx) (fieldidx : FieldIdx)
  | ARRAY_NEW (typeidx : TypeIdx)
  | ARRAY_NEW_DEFAULT (typeidx : TypeIdx)
  | ARRAY_NEW_FIXED (typeidx : TypeIdx) (u32 : U32)
  | ARRAY_NEW_DATA (typeidx : TypeIdx) (dataidx : DataIdx)
  | ARRAY_NEW_ELEM (typeidx : TypeIdx) (elemidx : ElemIdx)
  | ARRAY_GET (sx? : Option Sx) (typeidx : TypeIdx)
  | ARRAY_SET (typeidx : TypeIdx)
  | ARRAY_LEN
  | ARRAY_FILL (typeidx : TypeIdx)
  | ARRAY_COPY (typeidx : TypeIdx) (typeidx_2 : TypeIdx)
  | ARRAY_INIT_DATA (typeidx : TypeIdx) (dataidx : DataIdx)
  | ARRAY_INIT_ELEM (typeidx : TypeIdx) (elemidx : ElemIdx)
  | EXTERN_CONVERT_ANY
  | ANY_CONVERT_EXTERN
  | CONST (numtype : NumType) (num : Num_ numtype)
  | UNOP (numtype : NumType) (unop : UnOp numtype)
  | BINOP (numtype : NumType) (binop : BinOp numtype)
  | TESTOP (numtype : NumType) (testop : TestOp numtype)
  | RELOP (numtype : NumType) (relop : RelOp numtype)
  | CVTOP (numtype_1 : NumType) (numtype_2 : NumType) (cvtop : CvtOp numtype_2 numtype_1)
  | WIDEOP (numtype : NumType) (wideop : Wideop_ numtype)
  | EXTWIDEOP (numtype : NumType) (extwideop : ExtWideop_ numtype)
  | VCONST (vectype : VecType) (vec : Vec_ vectype)
  | VVUNOP (vectype : VecType) (vvunop : VVUnOp)
  | VVBINOP (vectype : VecType) (vvbinop : VVBinOp)
  | VVTERNOP (vectype : VecType) (vvternop : VVTernOp)
  | VVTESTOP (vectype : VecType) (vvtestop : VVTestOp)
  | VUNOP (shape : Shape) (vunop : VUnOp shape)
  | VBINOP (shape : Shape) (vbinop : VBinOp shape)
  | VTERNOP (shape : Shape) (vternop : VTernOp shape)
  | VTESTOP (shape : Shape) (vtestop : VTestOp shape)
  | VRELOP (shape : Shape) (vrelop : VRelOp shape)
  | VSHIFTOP (ishape : IShape) (vshiftop : VShiftOp ishape)
  | VBITMASK (ishape : IShape)
  | VSWIZZLOP (bshape : BShape) (vswizzlop : VSwizzleOp bshape)
  | VSHUFFLE (bshape : BShape) (laneidxs : List LaneIdx) (h : Instr.VSHUFFLE_ok bshape laneidxs)
  | VEXTUNOP (ishape_1 : IShape) (ishape_2 : IShape) (vextunop : VExtUnOp ishape_2 ishape_1)
  | VEXTBINOP (ishape_1 : IShape) (ishape_2 : IShape) (vextbinop : VExtBinOp ishape_2 ishape_1)
  | VEXTTERNOP (ishape_1 : IShape) (ishape_2 : IShape) (vextternop : VExtTernOp ishape_2 ishape_1)
  | VNARROW (ishape_1 : IShape) (ishape_2 : IShape) (sx : Sx) (h : Instr.VNARROW_ok ishape_1 ishape_2 sx)
  | VCVTOP (shape_1 : Shape) (shape_2 : Shape) (vcvtop : VCvtOp shape_2 shape_1)
  | VSPLAT (shape : Shape)
  | VEXTRACT_LANE (shape : Shape) (sx? : Option Sx) (laneidx : LaneIdx) (h : Instr.VEXTRACT_LANE_ok shape sx? laneidx)
  | VREPLACE_LANE (shape : Shape) (laneidx : LaneIdx)
  | REF_I31_NUM (u31 : U31)
  | REF_NULL_ADDR
  | REF_STRUCT_ADDR (structaddr : StructAddr)
  | REF_ARRAY_ADDR (arrayaddr : ArrayAddr)
  | REF_FUNC_ADDR (funcaddr : FuncAddr)
  | REF_EXN_ADDR (exnaddr : ExnAddr)
  | REF_HOST_ADDR (hostaddr : HostAddr)
  | REF_EXTERN (ref : Ref)
  | LABEL (n : Nat) (instrs : List Instr) (instrs_2 : List Instr)
  | FRAME (n : Nat) (frame : Frame) (instrs : List Instr)
  | HANDLER (n : Nat) (catchs : List Catch) (instrs : List Instr)
  | LEGACY (n : Nat) (clauses : List Clause) (instrs : List Instr)
  | DELEGATE (n : Nat) (labelidx : LabelIdx) (instrs : List Instr)
  | CAUGHT (n : Nat) (exnaddr : ExnAddr) (instrs : List Instr)
  | DELEGATING (a : Nat)
  | WAITX (location : Location) (u64 : U64)
  | PERFORM (acts : List Act)
  | HOSTE (resulttype : ResultType)
  | TRAP
end

def Val.toInstr : Val → Instr
  | Val.CONST numtype num => Instr.CONST numtype num
  | Val.VCONST vectype vec => Instr.VCONST vectype vec
  | Val.REF_I31_NUM u31 => Instr.REF_I31_NUM u31
  | Val.REF_NULL_ADDR => Instr.REF_NULL_ADDR
  | Val.REF_STRUCT_ADDR structaddr => Instr.REF_STRUCT_ADDR structaddr
  | Val.REF_ARRAY_ADDR arrayaddr => Instr.REF_ARRAY_ADDR arrayaddr
  | Val.REF_FUNC_ADDR funcaddr => Instr.REF_FUNC_ADDR funcaddr
  | Val.REF_EXN_ADDR exnaddr => Instr.REF_EXN_ADDR exnaddr
  | Val.REF_HOST_ADDR hostaddr => Instr.REF_HOST_ADDR hostaddr
  | Val.REF_EXTERN ref => Instr.REF_EXTERN ref

def Ref.toInstr : Ref → Instr
  | Ref.REF_I31_NUM u31 => Instr.REF_I31_NUM u31
  | Ref.REF_NULL_ADDR => Instr.REF_NULL_ADDR
  | Ref.REF_STRUCT_ADDR structaddr => Instr.REF_STRUCT_ADDR structaddr
  | Ref.REF_ARRAY_ADDR arrayaddr => Instr.REF_ARRAY_ADDR arrayaddr
  | Ref.REF_FUNC_ADDR funcaddr => Instr.REF_FUNC_ADDR funcaddr
  | Ref.REF_EXN_ADDR exnaddr => Instr.REF_EXN_ADDR exnaddr
  | Ref.REF_HOST_ADDR hostaddr => Instr.REF_HOST_ADDR hostaddr
  | Ref.REF_EXTERN ref => Instr.REF_EXTERN ref

abbrev Expr := List Instr

def Spec.const : (consttype : ConstType) → Lit_ consttype.toStorageType → Instr
  | ConstType.I32, c => Instr.CONST NumType.I32 c
  | ConstType.I64, c => Instr.CONST NumType.I64 c
  | ConstType.F32, c => Instr.CONST NumType.F32 c
  | ConstType.F64, c => Instr.CONST NumType.F64 c
  | ConstType.V128, c => Instr.VCONST VecType.V128 c

mutual
def Spec.free_clause : Clause → Option Free
  | Clause.CATCH tagidx instrs => do
    let frees ← Spec.free_instr_each instrs
    let labelidxs ← Spec.shift_labelidxs (Spec.free_list frees).LABELS
    some (Spec.free_tagidx tagidx ++ { (Spec.free_list frees) with LABELS := labelidxs })
  | Clause.CATCH_ALL instrs => do
    let frees ← Spec.free_instr_each instrs
    let labelidxs ← Spec.shift_labelidxs (Spec.free_list frees).LABELS
    some { (Spec.free_list frees) with LABELS := labelidxs }
termination_by structural x => x

def Spec.free_instr : Instr → Option Free
  | Instr.NOP => some { TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] : Free }
  | Instr.UNREACHABLE => some { TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] : Free }
  | Instr.DROP => some { TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] : Free }
  | Instr.SELECT valtypes? => some (Spec.free_opt (valtypes?.map fun valtypes => Spec.free_list (valtypes.map Spec.free_valtype)))
  | Instr.BLOCK blocktype instrs => do
    let frees ← Spec.free_instr_each instrs
    let labelidxs ← Spec.shift_labelidxs (Spec.free_list frees).LABELS
    some (Spec.free_blocktype blocktype ++ { (Spec.free_list frees) with LABELS := labelidxs })
  | Instr.LOOP blocktype instrs => do
    let frees ← Spec.free_instr_each instrs
    let labelidxs ← Spec.shift_labelidxs (Spec.free_list frees).LABELS
    some (Spec.free_blocktype blocktype ++ { (Spec.free_list frees) with LABELS := labelidxs })
  | Instr.IF_ELSE blocktype instr_1s instr_2s => do
    let frees ← Spec.free_instr_each instr_1s
    let labelidxs ← Spec.shift_labelidxs (Spec.free_list frees).LABELS
    let frees_1 ← Spec.free_instr_each instr_2s
    let labelidxs_1 ← Spec.shift_labelidxs (Spec.free_list frees_1).LABELS
    some (Spec.free_blocktype blocktype ++ { (Spec.free_list frees) with LABELS := labelidxs } ++ { (Spec.free_list frees_1) with LABELS := labelidxs_1 })
  | Instr.BR labelidx => some (Spec.free_labelidx labelidx)
  | Instr.BR_IF labelidx => some (Spec.free_labelidx labelidx)
  | Instr.BR_TABLE labelidxs labelidx' => some (Spec.free_list (labelidxs.map Spec.free_labelidx) ++ Spec.free_labelidx labelidx')
  | Instr.BR_ON_NULL labelidx => some (Spec.free_labelidx labelidx)
  | Instr.BR_ON_NON_NULL labelidx => some (Spec.free_labelidx labelidx)
  | Instr.BR_ON_CAST labelidx reftype_1 reftype_2 => some (Spec.free_labelidx labelidx ++ Spec.free_reftype reftype_1 ++ Spec.free_reftype reftype_2)
  | Instr.BR_ON_CAST_FAIL labelidx reftype_1 reftype_2 => some (Spec.free_labelidx labelidx ++ Spec.free_reftype reftype_1 ++ Spec.free_reftype reftype_2)
  | Instr.CALL funcidx => some (Spec.free_funcidx funcidx)
  | Instr.CALL_REF typeuse => some (Spec.free_typeuse typeuse)
  | Instr.CALL_INDIRECT tableidx typeuse => some (Spec.free_tableidx tableidx ++ Spec.free_typeuse typeuse)
  | Instr.RETURN => some { TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] : Free }
  | Instr.RETURN_CALL funcidx => some (Spec.free_funcidx funcidx)
  | Instr.RETURN_CALL_REF typeuse => some (Spec.free_typeuse typeuse)
  | Instr.RETURN_CALL_INDIRECT tableidx typeuse => some (Spec.free_tableidx tableidx ++ Spec.free_typeuse typeuse)
  | Instr.THROW tagidx => some (Spec.free_tagidx tagidx)
  | Instr.THROW_REF => some { TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] : Free }
  | Instr.TRY_TABLE blocktype catchs instrs => do
    let frees ← Spec.free_instr_each instrs
    let labelidxs ← Spec.shift_labelidxs (Spec.free_list frees).LABELS
    some (Spec.free_blocktype blocktype ++ Spec.free_list (catchs.map Spec.free_catch) ++ { (Spec.free_list frees) with LABELS := labelidxs })
  | Instr.CONST numtype numlit => some (Spec.free_numtype numtype)
  | Instr.UNOP numtype unop => some (Spec.free_numtype numtype)
  | Instr.BINOP numtype binop => some (Spec.free_numtype numtype)
  | Instr.TESTOP numtype testop => some (Spec.free_numtype numtype)
  | Instr.RELOP numtype relop => some (Spec.free_numtype numtype)
  | Instr.CVTOP numtype_1 numtype_2 cvtop => some (Spec.free_numtype numtype_1 ++ Spec.free_numtype numtype_2)
  | Instr.VCONST vectype veclit => some (Spec.free_vectype vectype)
  | Instr.VVUNOP vectype vvunop => some (Spec.free_vectype vectype)
  | Instr.VVBINOP vectype vvbinop => some (Spec.free_vectype vectype)
  | Instr.VVTERNOP vectype vvternop => some (Spec.free_vectype vectype)
  | Instr.VVTESTOP vectype vvtestop => some (Spec.free_vectype vectype)
  | Instr.VUNOP shape vunop => some (Spec.free_shape shape)
  | Instr.VBINOP shape vbinop => some (Spec.free_shape shape)
  | Instr.VTERNOP shape vternop => some (Spec.free_shape shape)
  | Instr.VTESTOP shape vtestop => some (Spec.free_shape shape)
  | Instr.VRELOP shape vrelop => some (Spec.free_shape shape)
  | Instr.VSHIFTOP ishape vshiftop => some (Spec.free_shape ishape.shape)
  | Instr.VBITMASK ishape => some (Spec.free_shape ishape.shape)
  | Instr.VSWIZZLOP bshape vswizzlop => some (Spec.free_shape bshape.shape)
  | Instr.VSHUFFLE bshape laneidxs h => some (Spec.free_shape bshape.shape)
  | Instr.VEXTUNOP ishape_1 ishape_2 vextunop => some (Spec.free_shape ishape_1.shape ++ Spec.free_shape ishape_2.shape)
  | Instr.VEXTBINOP ishape_1 ishape_2 vextbinop => some (Spec.free_shape ishape_1.shape ++ Spec.free_shape ishape_2.shape)
  | Instr.VEXTTERNOP ishape_1 ishape_2 vextternop => some (Spec.free_shape ishape_1.shape ++ Spec.free_shape ishape_2.shape)
  | Instr.VNARROW ishape_1 ishape_2 sx h => some (Spec.free_shape ishape_1.shape ++ Spec.free_shape ishape_2.shape)
  | Instr.VCVTOP shape_1 shape_2 vcvtop => some (Spec.free_shape shape_1 ++ Spec.free_shape shape_2)
  | Instr.VSPLAT shape => some (Spec.free_shape shape)
  | Instr.VEXTRACT_LANE shape sx? laneidx h => some (Spec.free_shape shape)
  | Instr.VREPLACE_LANE shape laneidx => some (Spec.free_shape shape)
  | Instr.REF_NULL heaptype => some (Spec.free_heaptype heaptype)
  | Instr.REF_IS_NULL => some { TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] : Free }
  | Instr.REF_AS_NON_NULL => some { TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] : Free }
  | Instr.REF_EQ => some { TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] : Free }
  | Instr.REF_TEST reftype => some (Spec.free_reftype reftype)
  | Instr.REF_CAST reftype => some (Spec.free_reftype reftype)
  | Instr.REF_FUNC funcidx => some (Spec.free_funcidx funcidx)
  | Instr.REF_I31 => some { TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] : Free }
  | Instr.I31_GET sx => some { TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] : Free }
  | Instr.STRUCT_NEW typeidx => some (Spec.free_typeidx typeidx)
  | Instr.STRUCT_NEW_DEFAULT typeidx => some (Spec.free_typeidx typeidx)
  | Instr.STRUCT_GET sx? typeidx u32 => some (Spec.free_typeidx typeidx)
  | Instr.STRUCT_SET typeidx u32 => some (Spec.free_typeidx typeidx)
  | Instr.ARRAY_NEW typeidx => some (Spec.free_typeidx typeidx)
  | Instr.ARRAY_NEW_DEFAULT typeidx => some (Spec.free_typeidx typeidx)
  | Instr.ARRAY_NEW_FIXED typeidx u32 => some (Spec.free_typeidx typeidx)
  | Instr.ARRAY_NEW_DATA typeidx dataidx => some (Spec.free_typeidx typeidx ++ Spec.free_dataidx dataidx)
  | Instr.ARRAY_NEW_ELEM typeidx elemidx => some (Spec.free_typeidx typeidx ++ Spec.free_elemidx elemidx)
  | Instr.ARRAY_GET sx? typeidx => some (Spec.free_typeidx typeidx)
  | Instr.ARRAY_SET typeidx => some (Spec.free_typeidx typeidx)
  | Instr.ARRAY_LEN => some { TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] : Free }
  | Instr.ARRAY_FILL typeidx => some (Spec.free_typeidx typeidx)
  | Instr.ARRAY_COPY typeidx_1 typeidx_2 => some (Spec.free_typeidx typeidx_1 ++ Spec.free_typeidx typeidx_2)
  | Instr.ARRAY_INIT_DATA typeidx dataidx => some (Spec.free_typeidx typeidx ++ Spec.free_dataidx dataidx)
  | Instr.ARRAY_INIT_ELEM typeidx elemidx => some (Spec.free_typeidx typeidx ++ Spec.free_elemidx elemidx)
  | Instr.EXTERN_CONVERT_ANY => some { TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] : Free }
  | Instr.ANY_CONVERT_EXTERN => some { TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] : Free }
  | Instr.LOCAL_GET localidx => some (Spec.free_localidx localidx)
  | Instr.LOCAL_SET localidx => some (Spec.free_localidx localidx)
  | Instr.LOCAL_TEE localidx => some (Spec.free_localidx localidx)
  | Instr.GLOBAL_GET globalidx => some (Spec.free_globalidx globalidx)
  | Instr.GLOBAL_SET globalidx => some (Spec.free_globalidx globalidx)
  | Instr.TABLE_GET tableidx => some (Spec.free_tableidx tableidx)
  | Instr.TABLE_SET tableidx => some (Spec.free_tableidx tableidx)
  | Instr.TABLE_SIZE tableidx => some (Spec.free_tableidx tableidx)
  | Instr.TABLE_GROW tableidx => some (Spec.free_tableidx tableidx)
  | Instr.TABLE_FILL tableidx => some (Spec.free_tableidx tableidx)
  | Instr.TABLE_COPY tableidx_1 tableidx_2 => some (Spec.free_tableidx tableidx_1 ++ Spec.free_tableidx tableidx_2)
  | Instr.TABLE_INIT tableidx elemidx => some (Spec.free_tableidx tableidx ++ Spec.free_elemidx elemidx)
  | Instr.ELEM_DROP elemidx => some (Spec.free_elemidx elemidx)
  | Instr.LOAD numtype loadop? memidx memarg => some (Spec.free_numtype numtype ++ Spec.free_memidx memidx)
  | Instr.STORE numtype storeop? memidx memarg => some (Spec.free_numtype numtype ++ Spec.free_memidx memidx)
  | Instr.VLOAD vectype vloadop? memidx memarg => some (Spec.free_vectype vectype ++ Spec.free_memidx memidx)
  | Instr.VLOAD_LANE vectype sz memidx memarg laneidx => some (Spec.free_vectype vectype ++ Spec.free_memidx memidx)
  | Instr.VSTORE vectype memidx memarg => some (Spec.free_vectype vectype ++ Spec.free_memidx memidx)
  | Instr.VSTORE_LANE vectype sz memidx memarg laneidx => some (Spec.free_vectype vectype ++ Spec.free_memidx memidx)
  | Instr.MEMORY_SIZE memidx => some (Spec.free_memidx memidx)
  | Instr.MEMORY_GROW memidx => some (Spec.free_memidx memidx)
  | Instr.MEMORY_FILL memidx => some (Spec.free_memidx memidx)
  | Instr.MEMORY_COPY memidx_1 memidx_2 => some (Spec.free_memidx memidx_1 ++ Spec.free_memidx memidx_2)
  | Instr.MEMORY_INIT memidx dataidx => some (Spec.free_memidx memidx ++ Spec.free_dataidx dataidx)
  | Instr.DATA_DROP dataidx => some (Spec.free_dataidx dataidx)
  | Instr.WIDEOP numtype wideop => some (Spec.free_numtype numtype)
  | Instr.EXTWIDEOP numtype extwideop => some (Spec.free_numtype numtype)
  | Instr.TRY blocktype instrs clauses => do
    let frees ← Spec.free_instr_each instrs
    let labelidxs ← Spec.shift_labelidxs (Spec.free_list frees).LABELS
    let frees_1 ← Spec.free_clause_each clauses
    some (Spec.free_blocktype blocktype ++ { (Spec.free_list frees) with LABELS := labelidxs } ++ Spec.free_list frees_1)
  | Instr.TRY_DELEGATE blocktype instrs labelidx => do
    let frees ← Spec.free_instr_each instrs
    let labelidxs ← Spec.shift_labelidxs (Spec.free_list frees).LABELS
    some (Spec.free_blocktype blocktype ++ { (Spec.free_list frees) with LABELS := labelidxs } ++ Spec.free_labelidx labelidx)
  | Instr.RETHROW labelidx => some (Spec.free_labelidx labelidx)
  | Instr.ATOMIC_LOAD numtype storeop? memidx memarg => some (Spec.free_numtype numtype ++ Spec.free_memidx memidx)
  | Instr.ATOMIC_STORE numtype storeop? memidx memarg => some (Spec.free_numtype numtype ++ Spec.free_memidx memidx)
  | Instr.ATOMIC_RMW numtype storeop? atop memidx memarg => some (Spec.free_numtype numtype ++ Spec.free_memidx memidx)
  | Instr.ATOMIC_CMPXCHG numtype storeop? memidx memarg => some (Spec.free_numtype numtype ++ Spec.free_memidx memidx)
  | Instr.MEMORY_NOTIFY memidx memarg => some (Spec.free_memidx memidx)
  | Instr.MEMORY_WAIT numtype memidx memarg => some (Spec.free_numtype numtype ++ Spec.free_memidx memidx)
  | Instr.ATOMIC_FENCE => some { TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] : Free }
  | _ => none
termination_by structural x => x

/-- `$free_clause` of each element. -/
def Spec.free_clause_each : List Clause → Option (List Free)
  | [] => some []
  | x :: xs => (Spec.free_clause x).bind fun y => (Spec.free_clause_each xs).bind fun ys => some (y :: ys)
termination_by structural x => x

/-- `$free_instr` of each element. -/
def Spec.free_instr_each : List Instr → Option (List Free)
  | [] => some []
  | x :: xs => (Spec.free_instr x).bind fun y => (Spec.free_instr_each xs).bind fun ys => some (y :: ys)
termination_by structural x => x
end

def Spec.free_block (instrs : List Instr) : Option Free := do
  let frees ← instrs.mapM fun instr => Spec.free_instr instr
  let labelidxs ← Spec.shift_labelidxs (Spec.free_list frees).LABELS
  some { (Spec.free_list frees) with LABELS := labelidxs }

def Spec.free_expr (instrs : Expr) : Option Free := do
  let frees ← instrs.mapM fun instr => Spec.free_instr instr
  some (Spec.free_list frees)

/-- `elemmode` -/
inductive ElemMode : Type where
  | ACTIVE (tableidx : TableIdx) (expr : Expr)
  | PASSIVE
  | DECLARE

/-- `datamode` -/
inductive DataMode : Type where
  | ACTIVE (memidx : MemIdx) (expr : Expr)
  | PASSIVE

/-- `global` -/
structure Global : Type where
  GLOBAL ::
  globaltype : GlobalType
  expr : Expr

/-- `table` -/
structure Table : Type where
  TABLE ::
  tabletype : TableType
  expr : Expr

/-- `data` -/
structure Data : Type where
  DATA ::
  bytes : List Byte
  datamode : DataMode

/-- `func` -/
structure Func : Type where
  FUNC ::
  typeidx : TypeIdx
  locals : List Local
  expr : Expr

/-- `elem` -/
structure Elem : Type where
  ELEM ::
  reftype : RefType
  exprs : List Expr
  elemmode : ElemMode

/-- `module` -/
structure Module : Type where
  MODULE ::
  types : List TypeDef
  imports : List Import
  tags : List Tag
  globals : List Global
  mems : List Mem
  tables : List Table
  funcs : List Func
  datas : List Data
  elems : List Elem
  start? : Option Start
  exports : List Export

def Spec.free_global : Global → Option Free
  | Global.GLOBAL globaltype expr => do
    let free ← Spec.free_expr expr
    some (Spec.free_globaltype globaltype ++ free)

def Spec.free_table : Table → Option Free
  | Table.TABLE tabletype expr => do
    let free ← Spec.free_expr expr
    some (Spec.free_tabletype tabletype ++ free)

def Spec.free_func : Func → Option Free
  | Func.FUNC typeidx locals expr => do
    let free ← Spec.free_block expr
    some (Spec.free_typeidx typeidx ++ Spec.free_list (locals.map Spec.free_local) ++ { free with LOCALS := [] })

def Spec.free_datamode : DataMode → Option Free
  | DataMode.ACTIVE memidx expr => do
    let free ← Spec.free_expr expr
    some (Spec.free_memidx memidx ++ free)
  | DataMode.PASSIVE => some { TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] : Free }

def Spec.free_data : Data → Option Free
  | Data.DATA bytes datamode => Spec.free_datamode datamode

def Spec.free_elemmode : ElemMode → Option Free
  | ElemMode.ACTIVE tableidx expr => do
    let free ← Spec.free_expr expr
    some (Spec.free_tableidx tableidx ++ free)
  | ElemMode.PASSIVE => some { TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] : Free }
  | ElemMode.DECLARE => some { TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] : Free }

def Spec.free_elem : Elem → Option Free
  | Elem.ELEM reftype exprs elemmode => do
    let frees ← exprs.mapM fun expr => Spec.free_expr expr
    let free_1 ← Spec.free_elemmode elemmode
    some (Spec.free_reftype reftype ++ Spec.free_list frees ++ free_1)

def Spec.free_module : Module → Option Free
  | Module.MODULE types imports tags globals mems tables funcs datas elems start? exports => do
    let frees ← globals.mapM fun global_ => Spec.free_global global_
    let frees_1 ← tables.mapM fun table => Spec.free_table table
    let frees_2 ← funcs.mapM fun func => Spec.free_func func
    let frees_3 ← datas.mapM fun data => Spec.free_data data
    let frees_4 ← elems.mapM fun elem => Spec.free_elem elem
    some (Spec.free_list (types.map Spec.free_type) ++ Spec.free_list (tags.map Spec.free_tag) ++ Spec.free_list frees ++ Spec.free_list (mems.map Spec.free_mem) ++ Spec.free_list frees_1 ++ Spec.free_list frees_2 ++ Spec.free_list frees_3 ++ Spec.free_list frees_4 ++ Spec.free_opt (start?.map Spec.free_start) ++ Spec.free_list (imports.map Spec.free_import) ++ Spec.free_list (exports.map Spec.free_export))

def Spec.funcidx_module (module_ : Module) : Option (List FuncIdx) := do
  let free ← Spec.free_module module_
  some free.FUNCS

def Spec.dataidx_funcs (funcs : List Func) : Option (List DataIdx) := do
  let frees ← funcs.mapM fun func => Spec.free_func func
  some (Spec.free_list frees).DATAS

theorem BinOp_of_Inn (v : Inn) : BinOp.Inn v = BinOp v.toNumType := by cases v <;> rfl

/-- `%|-%CONST` -/
inductive Spec.Instr_const : Context → Instr → Prop where
  | const {C : Context} {nt : NumType} {c_nt : Num_ nt} :
      Spec.Instr_const C (Instr.CONST nt c_nt)
  | vconst {C : Context} {vt : VecType} {c_vt : Vec_ vt} :
      Spec.Instr_const C (Instr.VCONST vt c_vt)
  | ref_null {C : Context} {ht : HeapType} :
      Spec.Instr_const C (Instr.REF_NULL ht)
  | ref_i31 {C : Context} :
      Spec.Instr_const C Instr.REF_I31
  | ref_func {C : Context} {x : Idx} :
      Spec.Instr_const C (Instr.REF_FUNC x)
  | struct_new {C : Context} {x : Idx} :
      Spec.Instr_const C (Instr.STRUCT_NEW x)
  | struct_new_default {C : Context} {x : Idx} :
      Spec.Instr_const C (Instr.STRUCT_NEW_DEFAULT x)
  | array_new {C : Context} {x : Idx} :
      Spec.Instr_const C (Instr.ARRAY_NEW x)
  | array_new_default {C : Context} {x : Idx} :
      Spec.Instr_const C (Instr.ARRAY_NEW_DEFAULT x)
  | array_new_fixed {C : Context} {x : Idx} {n : uN 32} :
      Spec.Instr_const C (Instr.ARRAY_NEW_FIXED x n)
  | any_convert_extern {C : Context} :
      Spec.Instr_const C Instr.ANY_CONVERT_EXTERN
  | extern_convert_any {C : Context} :
      Spec.Instr_const C Instr.EXTERN_CONVERT_ANY
  | global_get {C : Context} {x : Idx} {t : ValType} :
      C.GLOBALS[x.toNat]? = some (GlobalType.mk none t) →
      Spec.Instr_const C (Instr.GLOBAL_GET x)
  | binop {C : Context} {inn : Inn} {binop : BinOp inn.toNumType} :
      inn ∈ [AddrType.I32, AddrType.I64] →
      binop ∈ [cast (BinOp_of_Inn inn) BinOp.Inn.ADD, cast (BinOp_of_Inn inn) BinOp.Inn.SUB, cast (BinOp_of_Inn inn) BinOp.Inn.MUL] →
      Spec.Instr_const C (Instr.BINOP inn.toNumType binop)

/-- `%|-%CONST` -/
inductive Spec.Expr_const : Context → Expr → Prop where
  | mk {C : Context} {instrs : List Instr} :
      (∀ instr ∈ instrs, Spec.Instr_const C instr) →
      Spec.Expr_const C instrs

/-- `nonfuncs` -/
structure NonFuncs : Type where
  mk ::
  globals : List Global
  mems : List Mem
  tables : List Table
  elems : List Elem
  exports : List Export

def Spec.funcidx_nonfuncs : NonFuncs → Option (List FuncIdx)
  | NonFuncs.mk globals mems tables elems exports => Spec.funcidx_module (Module.MODULE [] [] [] globals mems tables [] [] elems none exports)

/-- `num` -/
structure Num : Type where
  CONST ::
  numtype : NumType
  num : Num_ numtype
deriving DecidableEq

def Num.toVal : Num → Val
  | Num.CONST numtype num => Val.CONST numtype num

/-- `vec` -/
structure Vec : Type where
  VCONST ::
  vectype : VecType
  vec : Vec_ vectype
deriving DecidableEq

def Vec.toVal : Vec → Val
  | Vec.VCONST vectype vec => Val.VCONST vectype vec

/-- `result` -/
inductive Result : Type where
  | VALS (vals : List Val)
  | REF_EXN_ADDR_THROW_REF (exnaddr : ExnAddr)
  | TRAP
deriving DecidableEq

/-- `hostfunc` -/
structure HostFunc : Type where
  HOSTFUNC ::
  a : String
deriving DecidableEq

/-- `funccode` -/
inductive FuncCode : Type where
  | FUNC (typeidx : TypeIdx) (locals : List Local) (expr : Expr)
  | HOSTFUNC (a : String)

def Func.toFuncCode : Func → FuncCode
  | Func.FUNC typeidx locals expr => FuncCode.FUNC typeidx locals expr

/-- `taginst` -/
structure TagInst : Type where
  TYPE : TagType
deriving DecidableEq

/-- `globalinst` -/
structure GlobalInst : Type where
  TYPE : GlobalType
  VALUE : Val
deriving DecidableEq

/-- `meminst` -/
structure MemInst : Type where
  TYPE : MemType
  BYTES : List Byte
deriving DecidableEq

/-- `tableinst` -/
structure TableInst : Type where
  TYPE : TableType
  REFS : List Ref
deriving DecidableEq

/-- `funcinst` -/
structure FuncInst : Type where
  TYPE : DefType
  MODULE : ModuleInst
  CODE : FuncCode

/-- `datainst` -/
structure DataInst : Type where
  BYTES : List Byte
deriving DecidableEq

/-- `eleminst` -/
structure ElemInst : Type where
  TYPE : ElemType
  REFS : List Ref
deriving DecidableEq

/-- `packval` -/
structure PackVal : Type where
  PACK ::
  packtype : PackType
  i : iN (Spec.psizenn packtype)
deriving DecidableEq

/-- `fieldval` -/
inductive FieldVal : Type where
  | CONST (numtype : NumType) (num : Num_ numtype)
  | VCONST (vectype : VecType) (vec : Vec_ vectype)
  | REF_I31_NUM (u31 : U31)
  | REF_NULL_ADDR
  | REF_STRUCT_ADDR (structaddr : StructAddr)
  | REF_ARRAY_ADDR (arrayaddr : ArrayAddr)
  | REF_FUNC_ADDR (funcaddr : FuncAddr)
  | REF_EXN_ADDR (exnaddr : ExnAddr)
  | REF_HOST_ADDR (hostaddr : HostAddr)
  | REF_EXTERN (ref : Ref)
  | PACK (packtype : PackType) (i : iN (Spec.psizenn packtype))
deriving DecidableEq

def Val.toFieldVal : Val → FieldVal
  | Val.CONST numtype num => FieldVal.CONST numtype num
  | Val.VCONST vectype vec => FieldVal.VCONST vectype vec
  | Val.REF_I31_NUM u31 => FieldVal.REF_I31_NUM u31
  | Val.REF_NULL_ADDR => FieldVal.REF_NULL_ADDR
  | Val.REF_STRUCT_ADDR structaddr => FieldVal.REF_STRUCT_ADDR structaddr
  | Val.REF_ARRAY_ADDR arrayaddr => FieldVal.REF_ARRAY_ADDR arrayaddr
  | Val.REF_FUNC_ADDR funcaddr => FieldVal.REF_FUNC_ADDR funcaddr
  | Val.REF_EXN_ADDR exnaddr => FieldVal.REF_EXN_ADDR exnaddr
  | Val.REF_HOST_ADDR hostaddr => FieldVal.REF_HOST_ADDR hostaddr
  | Val.REF_EXTERN ref => FieldVal.REF_EXTERN ref

def PackVal.toFieldVal : PackVal → FieldVal
  | PackVal.PACK packtype i => FieldVal.PACK packtype i

def Ref.toFieldVal : Ref → FieldVal
  | Ref.REF_I31_NUM u31 => FieldVal.REF_I31_NUM u31
  | Ref.REF_NULL_ADDR => FieldVal.REF_NULL_ADDR
  | Ref.REF_STRUCT_ADDR structaddr => FieldVal.REF_STRUCT_ADDR structaddr
  | Ref.REF_ARRAY_ADDR arrayaddr => FieldVal.REF_ARRAY_ADDR arrayaddr
  | Ref.REF_FUNC_ADDR funcaddr => FieldVal.REF_FUNC_ADDR funcaddr
  | Ref.REF_EXN_ADDR exnaddr => FieldVal.REF_EXN_ADDR exnaddr
  | Ref.REF_HOST_ADDR hostaddr => FieldVal.REF_HOST_ADDR hostaddr
  | Ref.REF_EXTERN ref => FieldVal.REF_EXTERN ref

/-- `structinst` -/
structure StructInst : Type where
  TYPE : DefType
  FIELDS : List FieldVal
deriving DecidableEq

/-- `arrayinst` -/
structure ArrayInst : Type where
  TYPE : DefType
  FIELDS : List FieldVal
deriving DecidableEq

/-- `exninst` -/
structure ExnInst : Type where
  TAG : TagAddr
  FIELDS : List Val
deriving DecidableEq

/-- `store` -/
structure Store : Type where
  TAGS : List TagInst
  GLOBALS : List GlobalInst
  MEMS : List MemInst
  TABLES : List TableInst
  FUNCS : List FuncInst
  DATAS : List DataInst
  ELEMS : List ElemInst
  STRUCTS : List StructInst
  ARRAYS : List ArrayInst
  EXNS : List ExnInst

/-- `state` -/
structure State : Type where
  mk ::
  store : Store
  frame : Frame

/-- `config` -/
structure Config : Type where
  mk ::
  state : State
  instrs : List Instr

def Spec.Ki : Nat :=
  1024

def Spec.packfield_ : StorageType → Val → Option FieldVal
  | StorageType.I32, val => some val.toFieldVal
  | StorageType.I64, val => some val.toFieldVal
  | StorageType.F32, val => some val.toFieldVal
  | StorageType.F64, val => some val.toFieldVal
  | StorageType.V128, val => some val.toFieldVal
  | StorageType.REF null?_valtype heaptype_valtype, val => some val.toFieldVal
  | StorageType.BOT, val => some val.toFieldVal
  | StorageType.I8, Val.CONST NumType.I32 i => some (FieldVal.PACK PackType.I8 (Spec.wrap__ 32 (Spec.psize PackType.I8) i))
  | StorageType.I16, Val.CONST NumType.I32 i => some (FieldVal.PACK PackType.I16 (Spec.wrap__ 32 (Spec.psize PackType.I16) i))
  | _, _ => none

def Spec.unpackfield_ : StorageType → Option Sx → FieldVal → Option Val
  | StorageType.I32, none, FieldVal.CONST numtype_val num_val => some (Val.CONST numtype_val num_val)
  | StorageType.I32, none, FieldVal.VCONST vectype_val vec_val => some (Val.VCONST vectype_val vec_val)
  | StorageType.I32, none, FieldVal.REF_I31_NUM u31_val => some (Val.REF_I31_NUM u31_val)
  | StorageType.I32, none, FieldVal.REF_NULL_ADDR => some Val.REF_NULL_ADDR
  | StorageType.I32, none, FieldVal.REF_STRUCT_ADDR structaddr_val => some (Val.REF_STRUCT_ADDR structaddr_val)
  | StorageType.I32, none, FieldVal.REF_ARRAY_ADDR arrayaddr_val => some (Val.REF_ARRAY_ADDR arrayaddr_val)
  | StorageType.I32, none, FieldVal.REF_FUNC_ADDR funcaddr_val => some (Val.REF_FUNC_ADDR funcaddr_val)
  | StorageType.I32, none, FieldVal.REF_EXN_ADDR exnaddr_val => some (Val.REF_EXN_ADDR exnaddr_val)
  | StorageType.I32, none, FieldVal.REF_HOST_ADDR hostaddr_val => some (Val.REF_HOST_ADDR hostaddr_val)
  | StorageType.I32, none, FieldVal.REF_EXTERN ref_val => some (Val.REF_EXTERN ref_val)
  | StorageType.I64, none, FieldVal.CONST numtype_val num_val => some (Val.CONST numtype_val num_val)
  | StorageType.I64, none, FieldVal.VCONST vectype_val vec_val => some (Val.VCONST vectype_val vec_val)
  | StorageType.I64, none, FieldVal.REF_I31_NUM u31_val => some (Val.REF_I31_NUM u31_val)
  | StorageType.I64, none, FieldVal.REF_NULL_ADDR => some Val.REF_NULL_ADDR
  | StorageType.I64, none, FieldVal.REF_STRUCT_ADDR structaddr_val => some (Val.REF_STRUCT_ADDR structaddr_val)
  | StorageType.I64, none, FieldVal.REF_ARRAY_ADDR arrayaddr_val => some (Val.REF_ARRAY_ADDR arrayaddr_val)
  | StorageType.I64, none, FieldVal.REF_FUNC_ADDR funcaddr_val => some (Val.REF_FUNC_ADDR funcaddr_val)
  | StorageType.I64, none, FieldVal.REF_EXN_ADDR exnaddr_val => some (Val.REF_EXN_ADDR exnaddr_val)
  | StorageType.I64, none, FieldVal.REF_HOST_ADDR hostaddr_val => some (Val.REF_HOST_ADDR hostaddr_val)
  | StorageType.I64, none, FieldVal.REF_EXTERN ref_val => some (Val.REF_EXTERN ref_val)
  | StorageType.F32, none, FieldVal.CONST numtype_val num_val => some (Val.CONST numtype_val num_val)
  | StorageType.F32, none, FieldVal.VCONST vectype_val vec_val => some (Val.VCONST vectype_val vec_val)
  | StorageType.F32, none, FieldVal.REF_I31_NUM u31_val => some (Val.REF_I31_NUM u31_val)
  | StorageType.F32, none, FieldVal.REF_NULL_ADDR => some Val.REF_NULL_ADDR
  | StorageType.F32, none, FieldVal.REF_STRUCT_ADDR structaddr_val => some (Val.REF_STRUCT_ADDR structaddr_val)
  | StorageType.F32, none, FieldVal.REF_ARRAY_ADDR arrayaddr_val => some (Val.REF_ARRAY_ADDR arrayaddr_val)
  | StorageType.F32, none, FieldVal.REF_FUNC_ADDR funcaddr_val => some (Val.REF_FUNC_ADDR funcaddr_val)
  | StorageType.F32, none, FieldVal.REF_EXN_ADDR exnaddr_val => some (Val.REF_EXN_ADDR exnaddr_val)
  | StorageType.F32, none, FieldVal.REF_HOST_ADDR hostaddr_val => some (Val.REF_HOST_ADDR hostaddr_val)
  | StorageType.F32, none, FieldVal.REF_EXTERN ref_val => some (Val.REF_EXTERN ref_val)
  | StorageType.F64, none, FieldVal.CONST numtype_val num_val => some (Val.CONST numtype_val num_val)
  | StorageType.F64, none, FieldVal.VCONST vectype_val vec_val => some (Val.VCONST vectype_val vec_val)
  | StorageType.F64, none, FieldVal.REF_I31_NUM u31_val => some (Val.REF_I31_NUM u31_val)
  | StorageType.F64, none, FieldVal.REF_NULL_ADDR => some Val.REF_NULL_ADDR
  | StorageType.F64, none, FieldVal.REF_STRUCT_ADDR structaddr_val => some (Val.REF_STRUCT_ADDR structaddr_val)
  | StorageType.F64, none, FieldVal.REF_ARRAY_ADDR arrayaddr_val => some (Val.REF_ARRAY_ADDR arrayaddr_val)
  | StorageType.F64, none, FieldVal.REF_FUNC_ADDR funcaddr_val => some (Val.REF_FUNC_ADDR funcaddr_val)
  | StorageType.F64, none, FieldVal.REF_EXN_ADDR exnaddr_val => some (Val.REF_EXN_ADDR exnaddr_val)
  | StorageType.F64, none, FieldVal.REF_HOST_ADDR hostaddr_val => some (Val.REF_HOST_ADDR hostaddr_val)
  | StorageType.F64, none, FieldVal.REF_EXTERN ref_val => some (Val.REF_EXTERN ref_val)
  | StorageType.V128, none, FieldVal.CONST numtype_val num_val => some (Val.CONST numtype_val num_val)
  | StorageType.V128, none, FieldVal.VCONST vectype_val vec_val => some (Val.VCONST vectype_val vec_val)
  | StorageType.V128, none, FieldVal.REF_I31_NUM u31_val => some (Val.REF_I31_NUM u31_val)
  | StorageType.V128, none, FieldVal.REF_NULL_ADDR => some Val.REF_NULL_ADDR
  | StorageType.V128, none, FieldVal.REF_STRUCT_ADDR structaddr_val => some (Val.REF_STRUCT_ADDR structaddr_val)
  | StorageType.V128, none, FieldVal.REF_ARRAY_ADDR arrayaddr_val => some (Val.REF_ARRAY_ADDR arrayaddr_val)
  | StorageType.V128, none, FieldVal.REF_FUNC_ADDR funcaddr_val => some (Val.REF_FUNC_ADDR funcaddr_val)
  | StorageType.V128, none, FieldVal.REF_EXN_ADDR exnaddr_val => some (Val.REF_EXN_ADDR exnaddr_val)
  | StorageType.V128, none, FieldVal.REF_HOST_ADDR hostaddr_val => some (Val.REF_HOST_ADDR hostaddr_val)
  | StorageType.V128, none, FieldVal.REF_EXTERN ref_val => some (Val.REF_EXTERN ref_val)
  | StorageType.REF null?_valtype heaptype_valtype, none, FieldVal.CONST numtype_val num_val => some (Val.CONST numtype_val num_val)
  | StorageType.REF null?_valtype heaptype_valtype, none, FieldVal.VCONST vectype_val vec_val => some (Val.VCONST vectype_val vec_val)
  | StorageType.REF null?_valtype heaptype_valtype, none, FieldVal.REF_I31_NUM u31_val => some (Val.REF_I31_NUM u31_val)
  | StorageType.REF null?_valtype heaptype_valtype, none, FieldVal.REF_NULL_ADDR => some Val.REF_NULL_ADDR
  | StorageType.REF null?_valtype heaptype_valtype, none, FieldVal.REF_STRUCT_ADDR structaddr_val => some (Val.REF_STRUCT_ADDR structaddr_val)
  | StorageType.REF null?_valtype heaptype_valtype, none, FieldVal.REF_ARRAY_ADDR arrayaddr_val => some (Val.REF_ARRAY_ADDR arrayaddr_val)
  | StorageType.REF null?_valtype heaptype_valtype, none, FieldVal.REF_FUNC_ADDR funcaddr_val => some (Val.REF_FUNC_ADDR funcaddr_val)
  | StorageType.REF null?_valtype heaptype_valtype, none, FieldVal.REF_EXN_ADDR exnaddr_val => some (Val.REF_EXN_ADDR exnaddr_val)
  | StorageType.REF null?_valtype heaptype_valtype, none, FieldVal.REF_HOST_ADDR hostaddr_val => some (Val.REF_HOST_ADDR hostaddr_val)
  | StorageType.REF null?_valtype heaptype_valtype, none, FieldVal.REF_EXTERN ref_val => some (Val.REF_EXTERN ref_val)
  | StorageType.BOT, none, FieldVal.CONST numtype_val num_val => some (Val.CONST numtype_val num_val)
  | StorageType.BOT, none, FieldVal.VCONST vectype_val vec_val => some (Val.VCONST vectype_val vec_val)
  | StorageType.BOT, none, FieldVal.REF_I31_NUM u31_val => some (Val.REF_I31_NUM u31_val)
  | StorageType.BOT, none, FieldVal.REF_NULL_ADDR => some Val.REF_NULL_ADDR
  | StorageType.BOT, none, FieldVal.REF_STRUCT_ADDR structaddr_val => some (Val.REF_STRUCT_ADDR structaddr_val)
  | StorageType.BOT, none, FieldVal.REF_ARRAY_ADDR arrayaddr_val => some (Val.REF_ARRAY_ADDR arrayaddr_val)
  | StorageType.BOT, none, FieldVal.REF_FUNC_ADDR funcaddr_val => some (Val.REF_FUNC_ADDR funcaddr_val)
  | StorageType.BOT, none, FieldVal.REF_EXN_ADDR exnaddr_val => some (Val.REF_EXN_ADDR exnaddr_val)
  | StorageType.BOT, none, FieldVal.REF_HOST_ADDR hostaddr_val => some (Val.REF_HOST_ADDR hostaddr_val)
  | StorageType.BOT, none, FieldVal.REF_EXTERN ref_val => some (Val.REF_EXTERN ref_val)
  | StorageType.I8, some sx, FieldVal.PACK PackType.I8 i => do
    let i_1 ← Spec.extend__ (Spec.psize PackType.I8) 32 sx i
    some (Val.CONST NumType.I32 i_1)
  | StorageType.I16, some sx, FieldVal.PACK PackType.I16 i => do
    let i_1 ← Spec.extend__ (Spec.psize PackType.I16) 32 sx i
    some (Val.CONST NumType.I32 i_1)
  | _, _, _ => none

def Spec.tagsxa : List ExternAddr → List TagAddr
  | [] => []
  | (ExternAddr.TAG a) :: xas => [a] ++ Spec.tagsxa xas
  | externaddr :: xas => Spec.tagsxa xas
termination_by structural x => x

def Spec.globalsxa : List ExternAddr → List GlobalAddr
  | [] => []
  | (ExternAddr.GLOBAL a) :: xas => [a] ++ Spec.globalsxa xas
  | externaddr :: xas => Spec.globalsxa xas
termination_by structural x => x

def Spec.memsxa : List ExternAddr → List MemAddr
  | [] => []
  | (ExternAddr.MEM a) :: xas => [a] ++ Spec.memsxa xas
  | externaddr :: xas => Spec.memsxa xas
termination_by structural x => x

def Spec.tablesxa : List ExternAddr → List TableAddr
  | [] => []
  | (ExternAddr.TABLE a) :: xas => [a] ++ Spec.tablesxa xas
  | externaddr :: xas => Spec.tablesxa xas
termination_by structural x => x

def Spec.funcsxa : List ExternAddr → List FuncAddr
  | [] => []
  | (ExternAddr.FUNC a) :: xas => [a] ++ Spec.funcsxa xas
  | externaddr :: xas => Spec.funcsxa xas
termination_by structural x => x

def Spec.store : State → Store
  | State.mk s f => s

def Spec.frame : State → Frame
  | State.mk s f => f

def Spec.s (z : State) : Store :=
  Spec.store z

def Spec.f (z : State) : Frame :=
  Spec.frame z

def Spec.sof (z : State) : Store :=
  Spec.store z

def Spec.fof (z : State) : Frame :=
  Spec.frame z

def Spec.moduleinst (z : State) : ModuleInst :=
  (Spec.fof z).MODULE

def Spec.funcinst (z : State) (a : FuncAddr) : Option FuncInst :=
  (Spec.sof z).FUNCS[a]?

def Spec.structinst (z : State) (a : StructAddr) : Option StructInst :=
  (Spec.sof z).STRUCTS[a]?

def Spec.arrayinst (z : State) (a : ArrayAddr) : Option ArrayInst :=
  (Spec.sof z).ARRAYS[a]?

def Spec.exninst (z : State) (a : ExnAddr) : Option ExnInst :=
  (Spec.sof z).EXNS[a]?

def Spec.type (z : State) (x : TypeIdx) : Option DefType :=
  (Spec.fof z).MODULE.TYPES[x.toNat]?

def Spec.tag (z : State) (x : TagIdx) : Option TagInst := do
  let tagaddr ← (Spec.fof z).MODULE.TAGS[x.toNat]?
  (Spec.sof z).TAGS[tagaddr]?

def Spec.global_ (z : State) (x : GlobalIdx) : Option GlobalInst := do
  let globaladdr ← (Spec.fof z).MODULE.GLOBALS[x.toNat]?
  (Spec.sof z).GLOBALS[globaladdr]?

def Spec.is_shared (z : State) (x : MemIdx) : Option Bool :=
  if ∃ memaddr ∈ (Spec.fof z).MODULE.MEMS[x.toNat]?, ∃ meminst ∈ (Spec.sof z).MEMS[memaddr]?, meminst.TYPE.share? = some Share.SHARED then some true
  else some false

def Spec.mem (z : State) (x : MemIdx) : Option MemInst := do
  let b ← Spec.is_shared z x
  if ¬ b = true then
    let memaddr ← (Spec.fof z).MODULE.MEMS[x.toNat]?
    (Spec.sof z).MEMS[memaddr]?
  else none

def Spec.table (z : State) (x : TableIdx) : Option TableInst := do
  let tableaddr ← (Spec.fof z).MODULE.TABLES[x.toNat]?
  (Spec.sof z).TABLES[tableaddr]?

def Spec.func (z : State) (x : FuncIdx) : Option FuncInst := do
  let funcaddr ← (Spec.fof z).MODULE.FUNCS[x.toNat]?
  (Spec.sof z).FUNCS[funcaddr]?

def Spec.data (z : State) (x : DataIdx) : Option DataInst := do
  let dataaddr ← (Spec.fof z).MODULE.DATAS[x.toNat]?
  (Spec.sof z).DATAS[dataaddr]?

def Spec.elem (z : State) (x : TableIdx) : Option ElemInst := do
  let elemaddr ← (Spec.fof z).MODULE.ELEMS[x.toNat]?
  (Spec.sof z).ELEMS[elemaddr]?

def Spec.local_ (z : State) (x : LocalIdx) : Option (Option Val) :=
  (Spec.fof z).LOCALS[x.toNat]?

def Spec.sharedmem (z : State) (x : MemIdx) : Option MemAddr := do
  let b ← Spec.is_shared z x
  if b = true then (Spec.fof z).MODULE.MEMS[x.toNat]?
  else none

def Spec.with_local (z : State) (x : LocalIdx) (v : Val) : Option State :=
  if x.toNat < (Spec.fof z).LOCALS.length then some (State.mk (Spec.sof z) { (Spec.fof z) with LOCALS := (Spec.fof z).LOCALS.set x.toNat (some v) })
  else none

def Spec.with_global (z : State) (x : GlobalIdx) (v : Val) : Option State := do
  let globaladdr ← (Spec.fof z).MODULE.GLOBALS[x.toNat]?
  let globalinst ← (Spec.sof z).GLOBALS[globaladdr]?
  some (State.mk { (Spec.sof z) with GLOBALS := (Spec.sof z).GLOBALS.set globaladdr { globalinst with VALUE := v } } (Spec.fof z))

def Spec.with_table (z : State) (x : TableIdx) (i : Nat) (r : Ref) : Option State := do
  let tableaddr ← (Spec.fof z).MODULE.TABLES[x.toNat]?
  let tableinst ← (Spec.sof z).TABLES[tableaddr]?
  if i < tableinst.REFS.length then some (State.mk { (Spec.sof z) with TABLES := (Spec.sof z).TABLES.set tableaddr { tableinst with REFS := tableinst.REFS.set i r } } (Spec.fof z))
  else none

def Spec.with_tableinst (z : State) (x : TableIdx) (ti : TableInst) : Option State := do
  let tableaddr ← (Spec.fof z).MODULE.TABLES[x.toNat]?
  if tableaddr < (Spec.sof z).TABLES.length then some (State.mk { (Spec.sof z) with TABLES := (Spec.sof z).TABLES.set tableaddr ti } (Spec.fof z))
  else none

def Spec.with_mem (z : State) (x : MemIdx) (i : Nat) (j : Nat) (bs : List Byte) : Option State := do
  let b ← Spec.is_shared z x
  if ¬ b = true then
    let memaddr ← (Spec.fof z).MODULE.MEMS[x.toNat]?
    let meminst ← (Spec.sof z).MEMS[memaddr]?
    if i + j ≤ meminst.BYTES.length then some (State.mk { (Spec.sof z) with MEMS := (Spec.sof z).MEMS.set memaddr { meminst with BYTES := meminst.BYTES.take i ++ bs ++ meminst.BYTES.drop (i + j) } } (Spec.fof z))
    else none
  else none

def Spec.with_meminst (z : State) (x : MemIdx) (mi : MemInst) : Option State := do
  let memaddr ← (Spec.fof z).MODULE.MEMS[x.toNat]?
  if memaddr < (Spec.sof z).MEMS.length then some (State.mk { (Spec.sof z) with MEMS := (Spec.sof z).MEMS.set memaddr mi } (Spec.fof z))
  else none

def Spec.with_elem (z : State) (x : ElemIdx) (rs : List Ref) : Option State := do
  let elemaddr ← (Spec.fof z).MODULE.ELEMS[x.toNat]?
  let eleminst ← (Spec.sof z).ELEMS[elemaddr]?
  some (State.mk { (Spec.sof z) with ELEMS := (Spec.sof z).ELEMS.set elemaddr { eleminst with REFS := rs } } (Spec.fof z))

def Spec.with_data (z : State) (x : DataIdx) (bs : List Byte) : Option State := do
  let dataaddr ← (Spec.fof z).MODULE.DATAS[x.toNat]?
  let datainst ← (Spec.sof z).DATAS[dataaddr]?
  some (State.mk { (Spec.sof z) with DATAS := (Spec.sof z).DATAS.set dataaddr { datainst with BYTES := bs } } (Spec.fof z))

def Spec.with_struct (z : State) (a : StructAddr) (i : Nat) (fv : FieldVal) : Option State := do
  let structinst ← (Spec.sof z).STRUCTS[a]?
  if i < structinst.FIELDS.length then some (State.mk { (Spec.sof z) with STRUCTS := (Spec.sof z).STRUCTS.set a { structinst with FIELDS := structinst.FIELDS.set i fv } } (Spec.fof z))
  else none

def Spec.with_array (z : State) (a : ArrayAddr) (i : Nat) (fv : FieldVal) : Option State := do
  let arrayinst ← (Spec.sof z).ARRAYS[a]?
  if i < arrayinst.FIELDS.length then some (State.mk { (Spec.sof z) with ARRAYS := (Spec.sof z).ARRAYS.set a { arrayinst with FIELDS := arrayinst.FIELDS.set i fv } } (Spec.fof z))
  else none

def Spec.add_structinst (z : State) (si : StructInst) : State :=
  State.mk { (Spec.sof z) with STRUCTS := (Spec.sof z).STRUCTS ++ [si] } (Spec.fof z)

def Spec.add_arrayinst (z : State) (ai : ArrayInst) : State :=
  State.mk { (Spec.sof z) with ARRAYS := (Spec.sof z).ARRAYS ++ [ai] } (Spec.fof z)

def Spec.add_exninst (z : State) (exn : ExnInst) : State :=
  State.mk { (Spec.sof z) with EXNS := (Spec.sof z).EXNS ++ [exn] } (Spec.fof z)

def Spec.growtable (tableinst : TableInst) (n : Nat) (r : Ref) : Option TableInst := do
  let c ← uN.mk? 64 (tableinst.REFS.length + n)
  if (∀ j ∈ tableinst.TYPE.limits.u64?, c.toNat ≤ j.toNat) ∧ (c.toNat : Int) ≤ ((2 ^ Spec.size tableinst.TYPE.addrtype.toNumType : Nat) : Int) - (1 : Int) then some { TYPE := TableType.mk tableinst.TYPE.addrtype (Limits.mk c tableinst.TYPE.limits.u64?) tableinst.TYPE.reftype, REFS := tableinst.REFS ++ List.replicate n r : TableInst }
  else none

def Spec.growmem (meminst : MemInst) (n : Nat) : Option MemInst := do
  if meminst.TYPE.share? = none ∧ 64 * Spec.Ki ≠ 0 then
    let n_1 ← Rat.toNat? ((meminst.BYTES.length : Rat) / ((64 * Spec.Ki : Nat) : Rat) + (n : Rat))
    let c ← uN.mk? 64 n_1
    if (∀ j ∈ meminst.TYPE.limits.u64?, c.toNat ≤ j.toNat) ∧ 16 ≤ Spec.size meminst.TYPE.addrtype.toNumType ∧ c.toNat ≤ 2 ^ (Spec.size meminst.TYPE.addrtype.toNumType - 16) then some { TYPE := MemType.PAGE meminst.TYPE.addrtype (Limits.mk c meminst.TYPE.limits.u64?) none, BYTES := meminst.BYTES ++ List.replicate (n * (64 * Spec.Ki)) (UInt8.ofNat 0) : MemInst }
    else none
  else none

/-- `hostcallresult` -/
inductive HostCallResult : Type where
  | RES (store : Store) (result : Result)
  | BOT

/-- What host functions do: `hostcall f s args r` if a call of `f` in the store `s` may have the result `r`. -/
structure Host where
  hostcall : HostFunc → Store → List Val → HostCallResult → Prop

def Spec.lift_result : Result → List Instr
  | Result.VALS vals => vals.map Val.toInstr
  | Result.REF_EXN_ADDR_THROW_REF a => [Instr.REF_EXN_ADDR a, Instr.THROW_REF]
  | Result.TRAP => [Instr.TRAP]

end Wasm
