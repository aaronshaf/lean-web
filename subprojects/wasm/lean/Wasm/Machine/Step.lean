import Wasm.Machine.Heap

/-!
# A step of the machine

One step does the next instruction of the innermost block of the innermost function. A branch leaves the blocks up to its label, a return the function, and an exception goes out block by block until a handler has a
clause for it. A tail call takes the place of its frame, so a run of them needs no more room than one (spec 016 FR11, FR14).
-/

namespace Wasm.Machine

/-- The types of a block, as numbers of parameters and results. -/
def blockShape (home : Instance) : BlockType → Option (Nat × Nat)
  | .RESULT t? => some (0, if t?.isSome then 1 else 0)
  | .IDX x => match home.shapes[x.toNat]? with
    | some (.FUNC t_1s t_2s) => some (t_1s.length, t_2s.length)
    | _ => none

/-- Into a block whose label takes `arity` values, with `params` values of the stack in it. -/
def enter (c : Config) (params arity : Nat) (again body : List Instr) (handler : Handler := .none) : Next :=
  let f := c.frame
  .step { c with frame := { f with blocks := ⟨arity, again, f.vals.drop params, f.code, handler⟩ :: f.blocks, vals := f.vals.take params, code := body } }

/-- The end of a function: its results are on the stack of the one that called it. -/
def leave (c : Config) (results : List Val) : Next :=
  match c.callers with
  | [] => .done c.store (.values results.reverse)
  | f :: callers => .step { c with frame := { f with vals := results ++ f.vals }, callers := callers, depth := c.depth - 1 }

/-- To the label `l`. The label behind the last one is the function itself. -/
def branch (c : Config) (l : Nat) (vals : List Val) : Option Next :=
  let f := c.frame
  match f.blocks.drop l with
  | b :: blocks => some (.step { c with frame := { f with blocks := blocks, vals := vals.take b.arity ++ b.below, code := b.again ++ b.rest } })
  | [] => if l = f.blocks.length then some (leave c (vals.take f.arity)) else none

/-- A call of the function at an address, whose arguments are on the stack. `tail` is a call in the place of the function that makes it. -/
def call (P : Profile) (c : Config) (a : FuncAddr) (vals : List Val) (tail : Bool) : Option Next := do
  let f ← c.store.funcs[a]?
  let arguments := vals.take f.params
  let below := vals.drop f.params
  match f.code with
  | .HOSTFUNC name =>
    let c := c.put below
    -- What a tail call to the host gives is what the function gives.
    some (.host name arguments.reverse (if tail then { c with frame := { c.frame with vals := [], blocks := [], code := [.RETURN] } } else c))
  | .FUNC _ locals body =>
    let home ← c.store.instances[f.home]?
    let more ← locals.mapM fun l => Spec.default_ l.valtype
    let frame : Frame := { arity := f.results, locals := arguments.reverse.toArray.map some ++ more.toArray, home := home, code := body }
    if tail then some (.step { c with frame := frame })
    else if exceeds (c.depth + 1) P.frames then some (.done c.store .exhausted)
    else some (.step { c with frame := frame, callers := { c.frame with vals := below } :: c.callers, depth := c.depth + 1 })

/-- The clause of a handler that takes an exception: its label, and what a branch there takes along. -/
def clauseFor (tags : Array TagAddr) (a : ExnAddr) (e : Exn) : List Catch → Option (Nat × List Val)
  | [] => none
  | .CATCH x l :: cs => if tags[x.toNat]? = some e.tag then some (l.toNat, e.fields.reverse) else clauseFor tags a e cs
  | .CATCH_REF x l :: cs => if tags[x.toNat]? = some e.tag then some (l.toNat, .REF_EXN_ADDR a :: e.fields.reverse) else clauseFor tags a e cs
  | .CATCH_ALL l :: _ => some (l.toNat, [])
  | .CATCH_ALL_REF l :: _ => some (l.toNat, [.REF_EXN_ADDR a])

/-- The clause of a legacy `try` that takes an exception: the values that it begins with, and its instructions. -/
def legacyFor (tags : Array TagAddr) (e : Exn) : List Clause → Option (List Val × List Instr)
  | [] => none
  | .CATCH x body :: cs => if tags[x.toNat]? = some e.tag then some (e.fields.reverse, body) else legacyFor tags e cs
  | .CATCH_ALL body :: _ => some ([], body)

/-- Out of the innermost block or function with an exception, or to the clause of its handler. The label of a clause of a `try_table` is one outside of the block. A clause of a legacy `try` runs inside of the
block, whose handler from then on is the exception that was caught; and `delegate` leaves so many blocks more. -/
def throwing (c : Config) (a : ExnAddr) : Option Next := do
  let e ← c.store.exns[a]?
  let f := c.frame
  let again : List Instr := [.REF_EXN_ADDR a, .THROW_REF]
  match f.blocks with
  | b :: blocks =>
    let on (blocks : List Block) : Option Next := some (.step { c with frame := { f with blocks := blocks, vals := [], code := again } })
    match b.handler with
    | .none | .caught _ => on blocks
    | .table cs => match clauseFor f.home.tags a e cs with
      | some (l, vals) => branch { c with frame := { f with blocks := blocks, vals := b.below, code := b.rest } } l vals
      | none => on blocks
    | .legacy cs => match legacyFor f.home.tags e cs with
      | some (vals, body) => some (.step { c with frame := { f with blocks := { b with handler := .caught a } :: blocks, vals := vals, code := body } })
      | none => on blocks
    | .delegate l => on (blocks.drop l)
  | [] => match c.callers with
    | [] => some (.done c.store (.exception a))
    | g :: callers => some (.step { c with frame := { g with vals := [], code := again }, callers := callers, depth := c.depth - 1 })

/-- What an instruction does that only computes. -/
def compute (P : Profile) (i : Instr) (c : Config) : Option Next := do
  let (out, vs) ← numeric P.choices i c.frame.vals
  match out with
  | .error why => c.trap why
  | .ok r => if r.count = 1 then do some (.step (c.put ((← r.get 0) :: vs))) else some (.ask (r.map fun v => c.put (v :: vs)))

/-- The entry of a table that is called: it has to be a function of this type. -/
def callee (c : Config) (x : Idx) (tu : TypeUse) (v : Val) : Option (Except Trap FuncAddr) := do
  let (a, _) ← c.table? x
  let i ← nat? v
  match (← c.store.tables[a]?).refs[i]? with
  | none => some (.error (.undefinedElement i))
  | some .REF_NULL_ADDR => some (.error (.uninitializedElement i))
  | some r => do
    let dt ← Types.closeUse c.frame.home.types tu
    match r with
    | .REF_FUNC_ADDR a => some (if hasRefType c.store r (.REF none dt.toHeapType) then .ok a else .error .signature)
    | _ => some (.error .signature)

/-- Which function has the rules of an instruction. -/
inductive Family where
  | memory | table | heap | atomic | other

def family : Instr → Family
  | .ATOMIC_LOAD .. | .ATOMIC_STORE .. | .ATOMIC_RMW .. | .ATOMIC_CMPXCHG .. | .MEMORY_NOTIFY .. | .MEMORY_WAIT .. | .ATOMIC_FENCE => .atomic
  | .LOAD .. | .STORE .. | .VLOAD .. | .VLOAD_LANE .. | .VSTORE .. | .VSTORE_LANE .. | .MEMORY_SIZE _ | .MEMORY_GROW _ | .MEMORY_FILL _ | .MEMORY_COPY .. | .MEMORY_INIT .. | .DATA_DROP _ => .memory
  | .TABLE_GET _ | .TABLE_SET _ | .TABLE_SIZE _ | .TABLE_GROW _ | .TABLE_FILL _ | .TABLE_COPY .. | .TABLE_INIT .. | .ELEM_DROP _ => .table
  | .REF_NULL _ | .REF_FUNC _ | .REF_IS_NULL | .REF_AS_NON_NULL | .REF_EQ | .REF_TEST _ | .REF_CAST _ | .REF_I31 | .I31_GET _ | .EXTERN_CONVERT_ANY | .ANY_CONVERT_EXTERN | .STRUCT_NEW _ | .STRUCT_NEW_DEFAULT _
  | .STRUCT_GET .. | .STRUCT_SET .. | .ARRAY_NEW _ | .ARRAY_NEW_DEFAULT _ | .ARRAY_NEW_FIXED .. | .ARRAY_NEW_DATA .. | .ARRAY_NEW_ELEM .. | .ARRAY_GET .. | .ARRAY_SET _ | .ARRAY_LEN | .ARRAY_FILL _ | .ARRAY_COPY ..
  | .ARRAY_INIT_DATA .. | .ARRAY_INIT_ELEM .. => .heap
  | _ => .other

/-- What the instruction `i` does, once it is taken from the code. -/
def exec (P : Profile) (i : Instr) (c : Config) : Option Next := do
  let f := c.frame
  match i, f.vals with
  | .NOP, _ => some (.step c)
  | .UNREACHABLE, _ => c.trap .unreachable
  | .DROP, _ :: vs => some (.step (c.put vs))
  | .SELECT _, .CONST .I32 n :: v_2 :: v_1 :: vs => some (.step (c.put ((if n.toNat ≠ 0 then v_1 else v_2) :: vs)))
  | .BLOCK bt body, _ => do let (m, n) ← blockShape f.home bt; some (enter c m n [] body)
  | .LOOP bt body, _ => do let (m, _) ← blockShape f.home bt; some (enter c m m [.LOOP bt body] body)
  | .IF_ELSE bt first second, .CONST .I32 n :: vs => do let (m, k) ← blockShape f.home bt; some (enter (c.put vs) m k [] (if n.toNat ≠ 0 then first else second))
  | .TRY_TABLE bt cs body, _ => do let (m, n) ← blockShape f.home bt; some (enter c m n [] body (.table cs))
  | .TRY bt body cs, _ => do let (m, n) ← blockShape f.home bt; some (enter c m n [] body (.legacy cs))
  | .TRY_DELEGATE bt body l, _ => do let (m, n) ← blockShape f.home bt; some (enter c m n [] body (.delegate l.toNat))
  | .BR l, vs => branch c l.toNat vs
  | .BR_IF l, .CONST .I32 n :: vs => if n.toNat ≠ 0 then branch c l.toNat vs else some (.step (c.put vs))
  | .BR_TABLE ls l, .CONST .I32 n :: vs => branch c ((ls[n.toNat]?).getD l).toNat vs
  | .BR_ON_NULL l, v :: vs => if v = .REF_NULL_ADDR then branch c l.toNat vs else some (.step c)
  | .BR_ON_NON_NULL l, v :: vs => if v = .REF_NULL_ADDR then some (.step (c.put vs)) else branch c l.toNat (v :: vs)
  | .BR_ON_CAST l _ rt, v :: _ => do if hasRefType c.store (← ref? v) (← Types.closeRef f.home.types rt) then branch c l.toNat f.vals else some (.step c)
  | .BR_ON_CAST_FAIL l _ rt, v :: _ => do if hasRefType c.store (← ref? v) (← Types.closeRef f.home.types rt) then some (.step c) else branch c l.toNat f.vals
  | .RETURN, vs => some (leave c (vs.take f.arity))
  | .CALL x, vs => do call P c (← f.home.funcs[x.toNat]?) vs false
  | .RETURN_CALL x, vs => do call P c (← f.home.funcs[x.toNat]?) vs true
  | .CALL_REF _, .REF_NULL_ADDR :: _ | .RETURN_CALL_REF _, .REF_NULL_ADDR :: _ => c.trap .nullFunction
  | .CALL_REF _, .REF_FUNC_ADDR a :: vs => call P c a vs false
  | .RETURN_CALL_REF _, .REF_FUNC_ADDR a :: vs => call P c a vs true
  | .CALL_INDIRECT x tu, v :: vs => do match ← callee c x tu v with
    | .ok a => call P c a vs false
    | .error why => c.trap why
  | .RETURN_CALL_INDIRECT x tu, v :: vs => do match ← callee c x tu v with
    | .ok a => call P c a vs true
    | .error why => c.trap why
  | .THROW x, vs => do
    let tag ← f.home.tags[x.toNat]?
    let n ← match Types.expand (← c.store.tags[tag]?) with
      | some (.FUNC ts _) => some ts.length
      | _ => none
    let c' := { c with store := { c.store with exns := c.store.exns.push ⟨tag, (vs.take n).reverse⟩ } }
    throwing c' c.store.exns.size
  | .THROW_REF, .REF_NULL_ADDR :: _ => c.trap .nullException
  | .THROW_REF, .REF_EXN_ADDR a :: _ => throwing c a
  | .RETHROW l, _ => do match (← f.blocks[l.toNat]?).handler with
    | .caught a => throwing c a
    | _ => none
  | .WIDEOP nt op, v_4 :: v_3 :: v_2 :: v_1 :: vs => do
    let (low, high) ← Spec.wideop__ nt op (← num? nt v_1) (← num? nt v_2) (← num? nt v_3) (← num? nt v_4)
    some (.step (c.put (.CONST nt high :: .CONST nt low :: vs)))
  | .EXTWIDEOP nt op, v_2 :: v_1 :: vs => do
    let (low, high) ← Spec.extwideop__ nt op (← num? nt v_1) (← num? nt v_2)
    some (.step (c.put (.CONST nt high :: .CONST nt low :: vs)))
  -- An address is a value, which an exception on its way and the call of a function from outside have in the code.
  | .REF_EXN_ADDR a, vs => some (.step (c.put (.REF_EXN_ADDR a :: vs)))
  | .REF_FUNC_ADDR a, vs => some (.step (c.put (.REF_FUNC_ADDR a :: vs)))
  | .LOCAL_GET x, vs => do some (.step (c.put ((← (← f.locals[x.toNat]?)) :: vs)))
  | .LOCAL_SET x, v :: vs => some (.step { c with frame := { f with vals := vs, locals := f.locals.set! x.toNat (some v) } })
  | .LOCAL_TEE x, v :: vs => some (.step { c with frame := { f with vals := v :: vs, locals := f.locals.set! x.toNat (some v) } })
  | .GLOBAL_GET x, vs => do some (.step (c.put ((← c.store.globals[← f.home.globals[x.toNat]?]?).VALUE :: vs)))
  | .GLOBAL_SET x, v :: vs => do
    let a ← f.home.globals[x.toNat]?
    some (.step ((c.put vs).mapGlobals (·.modify a fun ⟨type, _⟩ => ⟨type, v⟩)))
  | i, _ => match family i with
    | .memory => memory P i c
    | .table => tables P i c
    | .heap => heap i c
    | .atomic => atomics i c
    | .other => compute P i c

/-- The keyword of an instruction that no rule applies to. -/
def nameOf : Instr → String
  | .LOAD .. => "load" | .STORE .. => "store" | .CALL _ => "call" | .CALL_REF _ => "call_ref" | .CALL_INDIRECT .. => "call_indirect" | .BR _ => "br" | .BLOCK .. => "block"
  | .CONST .. => "const" | .UNOP .. => "unop" | .BINOP .. => "binop" | .TESTOP .. => "testop" | .RELOP .. => "relop" | .CVTOP .. => "cvtop" | .LOCAL_GET _ => "local.get" | .THROW _ => "throw"
  | .VCVTOP .. => "vcvtop" | .VBINOP .. => "vbinop" | .VUNOP .. => "vunop" | .VTERNOP .. => "vternop" | .VRELOP .. => "vrelop" | .VEXTRACT_LANE .. => "extract_lane" | .VREPLACE_LANE .. => "replace_lane"
  | .VSWIZZLOP .. => "vswizzlop" | .VSHIFTOP .. => "vshiftop" | .VEXTTERNOP .. => "vextternop" | .VEXTBINOP .. => "vextbinop" | .VEXTUNOP .. => "vextunop" | .VNARROW .. => "vnarrow" | .VSPLAT _ => "splat"
  | _ => "an instruction"

/-- What comes next (spec 016 FR14). -/
def next (P : Profile) (c : Config) : Next :=
  let f := c.frame
  match f.code with
  | i :: code => match exec P i { c with frame := { f with code := code } } with
    | some n => n
    | none => .stuck (nameOf i)
  | [] => match f.blocks with
    | b :: blocks => .step { c with frame := { f with blocks := blocks, vals := f.vals ++ b.below, code := b.rest } }
    | [] => leave c f.vals

end Wasm.Machine
