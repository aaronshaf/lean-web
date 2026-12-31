import Wasm.Validation.Types

/-!
# Validation of instructions

The algorithm of the document's appendix for every instruction: a stack of types, which is open below once the code behind a branch cannot be reached. A block is checked with a stack of its own that begins with its
parameters, so what is below a block is out of its reach (spec 016 FR16).
-/

namespace Wasm.Validation

open Types

/-- The types on the stack, the last one first, whether there can be any others below them, and which locals have a value. -/
structure Stack where
  vals : List ValType := []
  unreachable : Bool := false
  inits : Array Bool := #[]

namespace Stack

/-- Without these types, the last one on top. -/
def take (st : Stack) (ts : List ValType) : V Stack :=
  let there := (st.vals.take ts.length).reverse
  let absent := ts.length - there.length
  if (absent = 0 ∨ st.unreachable) ∧ matchesAll there (ts.drop absent) then .ok { st with vals := st.vals.drop ts.length } else .error (.operands ts there)

def give (st : Stack) (ts : List ValType) : Stack := { st with vals := ts.reverseAux st.vals }

/-- The type on top, whatever it is. -/
def top (st : Stack) : V (ValType × Stack) := match st.vals with
  | t :: ts => .ok (t, { st with vals := ts })
  | [] => if st.unreachable then .ok (.BOT, st) else .error .nothing

/-- The reference type on top. One that nobody knows is below all others. -/
def topRef (st : Stack) : V (RefType × Stack) := do
  match ← st.top with
  | (.REF n ht, st) => pure (.REF n ht, st)
  | (.BOT, st) => pure (.REF none .BOT, st)
  | (t, _) => throw (.mismatch s!"a reference is needed, and {listText [t]} is there")

/-- Behind a branch: nothing is known of what is there. -/
def cut (st : Stack) : Stack := { st with vals := [], unreachable := true }

/-- At its end a block has its results and nothing else. -/
def finish (st : Stack) (ts : List ValType) : V Unit := do
  let rest ← st.take ts
  if rest.vals.isEmpty then pure () else throw (.leftOver ts st.vals.reverse)

end Stack

/-! ## Instructions with fixed types -/

/-- The type at the top of the hierarchy of a heap type. -/
def topOf (ht : HeapType) : HeapType :=
  if isAny ht then .ANY else if isFunc ht then .FUNC else match ht with
    | .EXN | .NOEXN => .EXN
    | .EXTERN | .NOEXTERN => .EXTERN
    | ht => ht

def label (C : Context) (l : LabelIdx) : V (List ValType) := match C.labels[l.toNat]? with
  | some ts => .ok ts
  | none => .error (.unknown "label" l.toNat)

/-- `Memarg_ok`: the type of addresses of the memory. -/
def access (C : Context) (x : MemIdx) (ao : MemArg) (bits : Nat) : V ValType := do
  let mt ← look "memory" C.mems x
  if 2 ^ ao.ALIGN.toNat > bits / 8 then throw .alignment
  if ao.OFFSET.toNat ≥ 2 ^ Spec.size mt.addrtype.toNumType then throw .offset
  pure mt.addrtype.toValType

/-- `Memarg_ok_atomic`: an atomic access has the alignment of its width, and only integers are accessed so. -/
def atomic (C : Context) (x : MemIdx) (ao : MemArg) (nt : NumType) (bits : Nat) : V ValType := do
  let mt ← look "memory" C.mems x
  if nt = .F32 ∨ nt = .F64 then throw (.mismatch "an atomic access is one of integers")
  if 2 ^ ao.ALIGN.toNat ≠ bits / 8 then throw .atomicAlignment
  if ao.OFFSET.toNat ≥ 2 ^ Spec.size mt.addrtype.toNumType then throw .offset
  pure mt.addrtype.toValType

/-- Whether a value of this type is there without anybody giving one. -/
def defaultable : ValType → Bool
  | .REF none _ => false
  | _ => true

/-- A storage type that is numbers or vectors. -/
def isNumeric (zt : StorageType) : Bool := match Spec.unpack zt with
  | .REF _ _ | .BOT => false
  | _ => true

def lane (i n : Nat) : V Unit := if i < n then pure () else throw .lane

/-- A field is read with a sign if it is packed, and without one if it is not. -/
def signed (sx? : Option Sx) (zt : StorageType) : V ValType :=
  let packed := match zt with
    | .I8 | .I16 => true
    | _ => false
  if sx?.isSome = packed then .ok (Spec.unpack zt) else .error (.mismatch (if packed then "field is packed" else "field is unpacked"))

/-- The bits that a load of a vector reads. -/
def vloadBits {vt : VecType} : Option (VLoadOp vt) → Nat
  | none => 128
  | some (.SHAPE_X sz M _ _) => sz.i * M.i
  | some (.SPLAT sz) | some (.ZERO sz _) => sz.i

def loadBits : (nt : NumType) → Option (LoadOp nt) → Nat
  | nt, none => Spec.size nt
  | .I32, some (op : LoadOp.Inn .I32) => op.sz.i
  | .I64, some (op : LoadOp.Inn .I64) => op.sz.i
  | .F32, some op => nomatch op
  | .F64, some op => nomatch op

def storeBits : (nt : NumType) → Option (StoreOp nt) → Nat
  | nt, none => Spec.size nt
  | .I32, some (op : StoreOp.Inn .I32) => op.sz.i
  | .I64, some (op : StoreOp.Inn .I64) => op.sz.i
  | .F32, some op => nomatch op
  | .F64, some op => nomatch op

def data (C : Context) (y : DataIdx) : V Unit := if y.toNat < C.datas then pure () else throw (.unknown "data segment" y.toNat)

/-- What an instruction takes and gives, where that does not depend on the stack. -/
def plain (C : Context) : Instr → V (List ValType × List ValType)
  | .NOP => pure ([], [])
  | .CALL x => do let (_, ts, us) ← look "function" C.funcs x; pure (ts, us)
  | .CALL_REF tu => do let (ts, us) ← functype C (useIndex tu); pure (ts ++ [← refTo C (useIndex tu) (some .NULL)], us)
  | .CALL_INDIRECT x tu => do
    let tt ← look "table" C.tables x
    let (ts, us) ← functype C (useIndex tu)
    if matchesRef tt.reftype (.REF (some .NULL) .FUNC) then pure (ts ++ [tt.addrtype.toValType], us) else throw (.mismatch "table has no functions")
  | .GLOBAL_GET x => do pure ([], [(← look "global" C.globals x).valtype])
  | .GLOBAL_SET x => do
    let gt ← look "global" C.globals x
    if gt.mut?.isSome then pure ([gt.valtype], []) else throw (.immutable "global")
  | .TABLE_GET x => do let tt ← look "table" C.tables x; pure ([tt.addrtype.toValType], [tt.reftype.toValType])
  | .TABLE_SET x => do let tt ← look "table" C.tables x; pure ([tt.addrtype.toValType, tt.reftype.toValType], [])
  | .TABLE_SIZE x => do pure ([], [(← look "table" C.tables x).addrtype.toValType])
  | .TABLE_GROW x => do let tt ← look "table" C.tables x; pure ([tt.reftype.toValType, tt.addrtype.toValType], [tt.addrtype.toValType])
  | .TABLE_FILL x => do let tt ← look "table" C.tables x; pure ([tt.addrtype.toValType, tt.reftype.toValType, tt.addrtype.toValType], [])
  | .TABLE_COPY x_1 x_2 => do
    let tt_1 ← look "table" C.tables x_1
    let tt_2 ← look "table" C.tables x_2
    if matchesRef tt_2.reftype tt_1.reftype then pure ([tt_1.addrtype.toValType, tt_2.addrtype.toValType, (Spec.minat tt_1.addrtype tt_2.addrtype).toValType], [])
    else throw (.mismatch "tables of other types")
  | .TABLE_INIT x y => do
    let tt ← look "table" C.tables x
    let rt ← look "element segment" C.elems y
    if matchesRef rt tt.reftype then pure ([tt.addrtype.toValType, .I32, .I32], []) else throw (.mismatch "element segment of another type")
  | .ELEM_DROP y => do let _ ← look "element segment" C.elems y; pure ([], [])
  | .MEMORY_SIZE x => do pure ([], [(← look "memory" C.mems x).addrtype.toValType])
  | .MEMORY_GROW x => do let mt ← look "memory" C.mems x; pure ([mt.addrtype.toValType], [mt.addrtype.toValType])
  | .MEMORY_FILL x => do let mt ← look "memory" C.mems x; pure ([mt.addrtype.toValType, .I32, mt.addrtype.toValType], [])
  | .MEMORY_COPY x_1 x_2 => do
    let a_1 := (← look "memory" C.mems x_1).addrtype
    let a_2 := (← look "memory" C.mems x_2).addrtype
    pure ([a_1.toValType, a_2.toValType, (Spec.minat a_1 a_2).toValType], [])
  | .MEMORY_INIT x y => do let mt ← look "memory" C.mems x; data C y; pure ([mt.addrtype.toValType, .I32, .I32], [])
  | .DATA_DROP y => do data C y; pure ([], [])
  | .ATOMIC_LOAD nt op x ao => do pure ([← atomic C x ao nt (storeBits nt op)], [nt.toValType])
  | .ATOMIC_STORE nt op x ao => do pure ([← atomic C x ao nt (storeBits nt op), nt.toValType], [])
  | .ATOMIC_RMW nt op _ x ao => do pure ([← atomic C x ao nt (storeBits nt op), nt.toValType], [nt.toValType])
  | .ATOMIC_CMPXCHG nt op x ao => do pure ([← atomic C x ao nt (storeBits nt op), nt.toValType, nt.toValType], [nt.toValType])
  | .MEMORY_NOTIFY x ao => do pure ([← atomic C x ao .I32 32, .I32], [.I32])
  | .MEMORY_WAIT nt x ao => do pure ([← atomic C x ao nt (Spec.size nt), nt.toValType, .I64], [.I32])
  | .ATOMIC_FENCE => pure ([], [])
  | .WIDEOP nt _ => pure (List.replicate 4 nt.toValType, [nt.toValType, nt.toValType])
  | .EXTWIDEOP nt _ => pure ([nt.toValType, nt.toValType], [nt.toValType, nt.toValType])
  | .LOAD nt op x ao => do pure ([← access C x ao (loadBits nt op)], [nt.toValType])
  | .STORE nt op x ao => do pure ([← access C x ao (storeBits nt op), nt.toValType], [])
  | .VLOAD _ op x ao => do pure ([← access C x ao (vloadBits op)], [.V128])
  | .VLOAD_LANE _ sz x ao i => do let a ← access C x ao sz.i; lane i.toNat (128 / sz.i); pure ([a, .V128], [.V128])
  | .VSTORE _ x ao => do pure ([← access C x ao 128, .V128], [])
  | .VSTORE_LANE _ sz x ao i => do let a ← access C x ao sz.i; lane i.toNat (128 / sz.i); pure ([a, .V128], [])
  | .REF_NULL ht => do pure ([], [.REF (some .NULL) (← heaptype C ht)])
  | .REF_FUNC x => do
    let (dt, _) ← look "function" C.funcs x
    if C.refs.contains x.toNat then pure ([], [.REF none dt.toHeapType]) else throw (.undeclared x.toNat)
  | .REF_EQ => pure ([.REF (some .NULL) .EQ, .REF (some .NULL) .EQ], [.I32])
  | .REF_TEST rt => do let rt ← reftype C rt; pure ([.REF (some .NULL) (topOf rt.heaptype)], [.I32])
  | .REF_CAST rt => do let rt ← reftype C rt; pure ([.REF (some .NULL) (topOf rt.heaptype)], [rt.toValType])
  | .REF_I31 => pure ([.I32], [.REF none .I31])
  | .I31_GET _ => pure ([.REF (some .NULL) .I31], [.I32])
  | .STRUCT_NEW x => do pure ((← structtype C x).map fun | .mk _ zt => Spec.unpack zt, [← refTo C x none])
  | .STRUCT_NEW_DEFAULT x => do
    if (← structtype C x).all fun | .mk _ zt => defaultable (Spec.unpack zt) then pure ([], [← refTo C x none]) else throw (.mismatch "field type is not defaultable")
  | .STRUCT_GET sx? x i => do
    match (← structtype C x)[i.toNat]? with
    | some (.mk _ zt) => do pure ([← refTo C x (some .NULL)], [← signed sx? zt])
    | none => throw (.unknown "field" i.toNat)
  | .STRUCT_SET x i => do
    match (← structtype C x)[i.toNat]? with
    | some (.mk (some _) zt) => do pure ([← refTo C x (some .NULL), Spec.unpack zt], [])
    | some _ => throw (.immutable "field")
    | none => throw (.unknown "field" i.toNat)
  | .ARRAY_NEW x => do let .mk _ zt ← arraytype C x; pure ([Spec.unpack zt, .I32], [← refTo C x none])
  | .ARRAY_NEW_DEFAULT x => do
    let .mk _ zt ← arraytype C x
    if defaultable (Spec.unpack zt) then pure ([.I32], [← refTo C x none]) else throw (.mismatch "array type is not defaultable")
  | .ARRAY_NEW_FIXED x n => do let .mk _ zt ← arraytype C x; pure (List.replicate n.toNat (Spec.unpack zt), [← refTo C x none])
  | .ARRAY_NEW_ELEM x y => do
    let .mk _ zt ← arraytype C x
    let rt ← look "element segment" C.elems y
    if matchesStorage rt.toStorageType zt then pure ([.I32, .I32], [← refTo C x none]) else throw (.mismatch "element segment of another type")
  | .ARRAY_NEW_DATA x y => do
    let .mk _ zt ← arraytype C x
    data C y
    if isNumeric zt then pure ([.I32, .I32], [← refTo C x none]) else throw .arrayContent
  | .ARRAY_GET sx? x => do let .mk _ zt ← arraytype C x; pure ([← refTo C x (some .NULL), .I32], [← signed sx? zt])
  | .ARRAY_SET x => do
    match ← arraytype C x with
    | .mk (some _) zt => do pure ([← refTo C x (some .NULL), .I32, Spec.unpack zt], [])
    | _ => throw (.immutable "array")
  | .ARRAY_LEN => pure ([.REF (some .NULL) .ARRAY], [.I32])
  | .ARRAY_FILL x => do
    match ← arraytype C x with
    | .mk (some _) zt => do pure ([← refTo C x (some .NULL), .I32, Spec.unpack zt, .I32], [])
    | _ => throw (.immutable "array")
  | .ARRAY_COPY x_1 x_2 => do
    let ft ← arraytype C x_1
    let .mk _ zt_2 ← arraytype C x_2
    match ft with
    | .mk (some _) zt_1 => if matchesStorage zt_2 zt_1 then do pure ([← refTo C x_1 (some .NULL), .I32, ← refTo C x_2 (some .NULL), .I32, .I32], []) else throw .arrayTypes
    | _ => throw (.immutable "array")
  | .ARRAY_INIT_DATA x y => do
    let ft ← arraytype C x
    data C y
    match ft with
    | .mk (some _) zt => if isNumeric zt then do pure ([← refTo C x (some .NULL), .I32, .I32, .I32], []) else throw .arrayContent
    | _ => throw (.immutable "array")
  | .ARRAY_INIT_ELEM x y => do
    let ft ← arraytype C x
    let rt ← look "element segment" C.elems y
    match ft with
    | .mk (some _) zt => if matchesStorage rt.toStorageType zt then do pure ([← refTo C x (some .NULL), .I32, .I32, .I32], []) else throw (.mismatch "element segment of another type")
    | _ => throw (.immutable "array")
  | .CONST nt _ => pure ([], [nt.toValType])
  | .UNOP nt _ => pure ([nt.toValType], [nt.toValType])
  | .BINOP nt _ => pure ([nt.toValType, nt.toValType], [nt.toValType])
  | .TESTOP nt _ => pure ([nt.toValType], [.I32])
  | .RELOP nt _ => pure ([nt.toValType, nt.toValType], [.I32])
  | .CVTOP nt_1 nt_2 _ => pure ([nt_2.toValType], [nt_1.toValType])
  | .VCONST _ _ => pure ([], [.V128])
  | .VVUNOP _ _ | .VUNOP _ _ | .VEXTUNOP _ _ _ | .VCVTOP _ _ _ => pure ([.V128], [.V128])
  | .VVBINOP _ _ | .VBINOP _ _ | .VRELOP _ _ | .VSWIZZLOP _ _ | .VEXTBINOP _ _ _ | .VNARROW _ _ _ _ => pure ([.V128, .V128], [.V128])
  | .VVTERNOP _ _ | .VTERNOP _ _ | .VEXTTERNOP _ _ _ => pure ([.V128, .V128, .V128], [.V128])
  | .VVTESTOP _ _ | .VTESTOP _ _ | .VBITMASK _ => pure ([.V128], [.I32])
  | .VSHIFTOP _ _ => pure ([.V128, .I32], [.V128])
  | .VSHUFFLE sh is _ => do is.forM fun i => lane i.toNat (2 * (Spec.dim sh.shape).i); pure ([.V128, .V128], [.V128])
  | .VSPLAT sh => pure ([(Spec.unpackshape sh).toValType], [.V128])
  | .VEXTRACT_LANE sh _ i _ => do lane i.toNat (Spec.dim sh).i; pure ([.V128], [(Spec.unpackshape sh).toValType])
  | .VREPLACE_LANE sh i => do lane i.toNat (Spec.dim sh).i; pure ([.V128, (Spec.unpackshape sh).toValType], [.V128])
  | _ => throw (.mismatch "an instruction that no module has")

/-! ## The others -/

/-- `Blocktype_ok` -/
def blocktype (C : Context) : BlockType → V (List ValType × List ValType)
  | .RESULT none => pure ([], [])
  | .RESULT (some t) => do pure ([], [← valtype C t])
  | .IDX x => functype C x

/-- `Catch_ok` -/
def catching (C : Context) (c : Catch) : V Unit := do
  let (ts, l) ← match c with
    | .CATCH x l => do pure (← look "tag" C.tags x, l)
    | .CATCH_REF x l => do pure ((← look "tag" C.tags x) ++ [.REF none .EXN], l)
    | .CATCH_ALL l => pure ([], l)
    | .CATCH_ALL_REF l => pure ([.REF none .EXN], l)
  let us ← label C l
  if matchesAll ts us then pure () else throw (.mismatch s!"the clause gives {listText ts}, and its label takes {listText us}")

/-- The results of a function that is called in the place of this one have to be its own. -/
def tail (C : Context) (us : List ValType) : V Unit := match C.results with
  | some rs => if matchesAll us rs then pure () else throw (.mismatch s!"the function that is called returns {listText us}, and this one {listText rs}")
  | none => throw (.mismatch "no function to return from")

/-- The types of a label without the last one, which has to be a reference for this instruction. -/
def refLabel (C : Context) (l : LabelIdx) (word : String) : V (List ValType × RefType) := do
  match (← label C l).reverse with
  | .REF n ht :: ts => pure (ts.reverse, .REF n ht)
  | _ => throw (.mismatch s!"{word} needs a label that takes a reference")

def setLocal (C : Context) (x : LocalIdx) (st : Stack) : V (ValType × Stack) := do
  let t ← look "local" C.locals x
  let st ← st.take [t]
  pure (t, { st with inits := st.inits.setIfInBounds x.toNat true })

/-- An instruction without instructions in it. -/
def simple (C : Context) (i : Instr) (st : Stack) : V Stack := do
  match i with
  | .UNREACHABLE => pure st.cut
  | .DROP => pure (← st.top).2
  | .SELECT (some ts) => match ts with
    | [t] => do let t ← valtype C t; pure ((← st.take [t, t, .I32]).give [t])
    | _ => throw .arity
  | .SELECT none => do
    let (t_2, st) ← (← st.take [.I32]).top
    let (t_1, st) ← st.top
    let isValue : ValType → Bool := fun
      | .REF _ _ => false
      | _ => true
    if isValue t_1 ∧ isValue t_2 ∧ (t_1 = t_2 ∨ t_1 = .BOT ∨ t_2 = .BOT) then pure (st.give [if t_1 = .BOT then t_2 else t_1])
    else throw (.mismatch s!"two numbers or vectors of one type are needed, and {listText [t_1, t_2]} is there")
  | .BR l => do let _ ← st.take (← label C l); pure st.cut
  | .BR_IF l => do let ts ← label C l; pure ((← st.take (ts ++ [.I32])).give ts)
  | .BR_TABLE ls l => do
    let ts ← label C l
    let st ← st.take [.I32]
    (l :: ls).forM fun l => do
      let us ← label C l
      if us.length ≠ ts.length then throw (.mismatch s!"labels take {listText ts} and {listText us}")
      let _ ← st.take us
    pure st.cut
  | .BR_ON_NULL l => do
    let ts ← label C l
    let (.REF _ ht, st) ← st.topRef
    pure ((← st.take ts).give (ts ++ [.REF none ht]))
  | .BR_ON_NON_NULL l => do
    let (ts, .REF _ ht) ← refLabel C l "br_on_non_null"
    pure ((← st.take (ts ++ [.REF (some .NULL) ht])).give ts)
  | .BR_ON_CAST l rt_1 rt_2 => do
    let (ts, rt) ← refLabel C l "br_on_cast"
    let rt_1 ← reftype C rt_1
    let rt_2 ← reftype C rt_2
    if ¬matchesRef rt_2 rt_1 then throw (.mismatch "cast to a type that is not below the one before")
    if ¬matchesRef rt_2 rt then throw (.mismatch "label takes another type")
    pure ((← st.take (ts ++ [rt_1.toValType])).give (ts ++ [(Spec.diffrt rt_1 rt_2).toValType]))
  | .BR_ON_CAST_FAIL l rt_1 rt_2 => do
    let (ts, rt) ← refLabel C l "br_on_cast_fail"
    let rt_1 ← reftype C rt_1
    let rt_2 ← reftype C rt_2
    if ¬matchesRef rt_2 rt_1 then throw (.mismatch "cast to a type that is not below the one before")
    if ¬matchesRef (Spec.diffrt rt_1 rt_2) rt then throw (.mismatch "label takes another type")
    pure ((← st.take (ts ++ [rt_1.toValType])).give (ts ++ [rt_2.toValType]))
  | .RETURN => match C.results with
    | some ts => do let _ ← st.take ts; pure st.cut
    | none => throw (.mismatch "no function to return from")
  | .RETURN_CALL x => do let (ts, us) ← plain C (.CALL x); tail C us; let _ ← st.take ts; pure st.cut
  | .RETURN_CALL_REF tu => do let (ts, us) ← plain C (.CALL_REF tu); tail C us; let _ ← st.take ts; pure st.cut
  | .RETURN_CALL_INDIRECT x tu => do let (ts, us) ← plain C (.CALL_INDIRECT x tu); tail C us; let _ ← st.take ts; pure st.cut
  | .THROW x => do let _ ← st.take (← look "tag" C.tags x); pure st.cut
  | .THROW_REF => do let _ ← st.take [.REF (some .NULL) .EXN]; pure st.cut
  | .RETHROW l => do
    let _ ← label C l
    if C.catches.contains (C.labels.length - 1 - l.toNat) then pure st.cut else throw (.noCatch l.toNat)
  | .LOCAL_GET x => do
    let t ← look "local" C.locals x
    if (st.inits[x.toNat]?).getD false then pure (st.give [t]) else throw (.uninitialized x.toNat)
  | .LOCAL_SET x => do pure (← setLocal C x st).2
  | .LOCAL_TEE x => do let (t, st) ← setLocal C x st; pure (st.give [t])
  | .REF_IS_NULL => do pure ((← st.topRef).2.give [.I32])
  | .REF_AS_NON_NULL => do let (.REF _ ht, st) ← st.topRef; pure (st.give [.REF none ht])
  | .EXTERN_CONVERT_ANY => convert .ANY .EXTERN
  | .ANY_CONVERT_EXTERN => convert .EXTERN .ANY
  | i => do let (ts, us) ← plain C i; pure ((← st.take ts).give us)
where
  /-- A reference that keeps whether it can be null. -/
  convert (a b : HeapType) : V Stack := do
    let (.REF n _, _) ← st.topRef
    pure ((← st.take [.REF n a]).give [.REF n b])

mutual
/-- `Instrs_ok`, from a stack on. -/
def instrs (C : Context) : List Instr → Stack → V Stack
  | [], st => pure st
  | i :: is, st => do let st ← instr C i st; instrs C is st
termination_by structural is => is

def instr (C : Context) : Instr → Stack → V Stack
  | .BLOCK bt is, st => do
    let (ts, us) ← blocktype C bt
    let st ← st.take ts
    let inner ← instrs { C with labels := us :: C.labels } is { vals := ts.reverse, inits := st.inits }
    inner.finish us
    pure (st.give us)
  | .LOOP bt is, st => do
    let (ts, us) ← blocktype C bt
    let st ← st.take ts
    let inner ← instrs { C with labels := ts :: C.labels } is { vals := ts.reverse, inits := st.inits }
    inner.finish us
    pure (st.give us)
  | .IF_ELSE bt is_1 is_2, st => do
    let (ts, us) ← blocktype C bt
    let st ← st.take (ts ++ [.I32])
    let first ← instrs { C with labels := us :: C.labels } is_1 { vals := ts.reverse, inits := st.inits }
    first.finish us
    let second ← instrs { C with labels := us :: C.labels } is_2 { vals := ts.reverse, inits := st.inits }
    second.finish us
    pure (st.give us)
  | .TRY_TABLE bt cs is, st => do
    let (ts, us) ← blocktype C bt
    let st ← st.take ts
    cs.forM (catching C)
    let inner ← instrs { C with labels := us :: C.labels } is { vals := ts.reverse, inits := st.inits }
    inner.finish us
    pure (st.give us)
  | .TRY bt is cs, st => do
    let (ts, us) ← blocktype C bt
    let st ← st.take ts
    let inner ← instrs { C with labels := us :: C.labels } is { vals := ts.reverse, inits := st.inits }
    inner.finish us
    clauses C us st.inits cs
    pure (st.give us)
  | .TRY_DELEGATE bt is l, st => do
    let (ts, us) ← blocktype C bt
    let st ← st.take ts
    let inner ← instrs { C with labels := us :: C.labels } is { vals := ts.reverse, inits := st.inits }
    inner.finish us
    let _ ← label C l
    pure (st.give us)
  | i, st => simple C i st
termination_by structural i => i

/-- `Clause_ok` for each: its instructions begin with the fields of the exception, and `rethrow` can name its label. -/
def clauses (C : Context) (us : List ValType) (inits : Array Bool) : List Clause → V Unit
  | [] => pure ()
  | c :: cs => do clause C us inits c; clauses C us inits cs
termination_by structural cs => cs

def clause (C : Context) (us : List ValType) (inits : Array Bool) : Clause → V Unit
  | .CATCH x is => do
    let ts ← look "tag" C.tags x
    let inner ← instrs { C with labels := us :: C.labels, catches := C.labels.length :: C.catches } is { vals := ts.reverse, inits := inits }
    inner.finish us
  | .CATCH_ALL is => do
    let inner ← instrs { C with labels := us :: C.labels, catches := C.labels.length :: C.catches } is { inits := inits }
    inner.finish us
termination_by structural c => c
end

/-- `Expr_ok` -/
def expr (C : Context) (e : Expr) (ts : List ValType) (inits : Array Bool := #[]) : V Unit := do (← instrs C e { inits := inits }).finish ts

/-- `Instr_const` -/
def constant (C : Context) : Instr → V Unit
  | .CONST _ _ | .VCONST _ _ | .REF_NULL _ | .REF_I31 | .REF_FUNC _ | .STRUCT_NEW _ | .STRUCT_NEW_DEFAULT _ | .ARRAY_NEW _ | .ARRAY_NEW_DEFAULT _ | .ARRAY_NEW_FIXED _ _ | .ANY_CONVERT_EXTERN | .EXTERN_CONVERT_ANY => pure ()
  | .GLOBAL_GET x => do if (← look "global" C.globals x).mut?.isNone then pure () else throw .constant
  | .BINOP .I32 (op : BinOp.Inn .I32) => if op = .ADD ∨ op = .SUB ∨ op = .MUL then pure () else throw .constant
  | .BINOP .I64 (op : BinOp.Inn .I64) => if op = .ADD ∨ op = .SUB ∨ op = .MUL then pure () else throw .constant
  | _ => throw .constant

/-- `Expr_ok_const` -/
def constantExpr (C : Context) (e : Expr) (t : ValType) : V Unit := do
  e.forM (constant C)
  expr C e [t]

end Wasm.Validation
