import Wasm.Validation.Instructions

/-!
# Validation of modules

In the order of `Module_ok`: types, imports, then everything that is defined. A global sees the globals before it, a table only those that are imported, and all others see everything (spec 016 FR16).
-/

namespace Wasm.Validation

open Types

/-- `Global_ok`, one after the other. -/
def addGlobal (C : Context) (g : Global) : V Context := do
  let gt ← globaltype C g.globaltype
  constantExpr C g.expr gt.valtype
  pure { C with globals := C.globals.push gt }

/-- `Table_ok` -/
def table (C : Context) (t : Table) : V TableType := do
  let tt ← tabletype C t.tabletype
  constantExpr C t.expr tt.reftype.toValType
  pure tt

/-- `Func_ok` -/
def function (C : Context) (f : Func) : V Unit := do
  let (ts, us) ← functype C f.typeidx
  let more ← f.locals.mapM fun l => valtype C l.valtype
  let C := { C with locals := (ts ++ more).toArray, labels := [us], results := some us }
  expr C f.expr us (ts.map (fun _ => true) ++ more.map defaultable).toArray

/-- `Data_ok` -/
def dataSegment (C : Context) (d : Data) : V Unit := match d.datamode with
  | .PASSIVE => pure ()
  | .ACTIVE x e => do constantExpr C e (← look "memory" C.mems x).addrtype.toValType

/-- `Elem_ok` -/
def elemSegment (C : Context) (e : Elem) : V Unit := do
  let rt ← reftype C e.reftype
  e.exprs.forM (constantExpr C · rt.toValType)
  match e.elemmode with
  | .PASSIVE | .DECLARE => pure ()
  | .ACTIVE x o => do
    let tt ← look "table" C.tables x
    if ¬matchesRef rt tt.reftype then throw (.mismatch "element segment of another type than its table")
    constantExpr C o tt.addrtype.toValType

/-- `Start_ok` -/
def startFunction (C : Context) (s : Start) : V Unit := do
  let (_, ts, us) ← look "function" C.funcs s.funcidx
  if ts.isEmpty ∧ us.isEmpty then pure () else throw .start

/-- `Externidx_ok`; `tags` has the types of the tags. -/
def exportType (C : Context) (tags : Array DefType) : ExternIdx → V ExternType
  | .TAG x => do pure (.TAG (← look "tag" tags x).toTypeUse)
  | .GLOBAL x => do pure (.GLOBAL (← look "global" C.globals x))
  | .MEM x => do pure (.MEM (← look "memory" C.mems x))
  | .TABLE x => do pure (.TABLE (← look "table" C.tables x))
  | .FUNC x => do pure (.FUNC (← look "function" C.funcs x).1.toTypeUse)

/-- The name that is there twice. -/
def repeated : (seen : Std.HashSet String) → List Export → Option Name
  | _, [] => none
  | seen, e :: es => let name := String.ofList e.name; if seen.contains name then some e.name else repeated (seen.insert name) es

/-- The type of a module, or the condition that it does not meet (spec 016 FR12, FR16). -/
def validate (m : Module) : V ModuleType := do
  let C ← m.types.foldlM (fun C t => addTypes C t.rectype) ({} : Context)
  let (C, imports) ← m.imports.foldlM (init := (C, #[])) fun (C, xts) i => do let (C, xt) ← addExtern C i.externtype; pure (C, xts.push xt)
  let imported : Array DefType := imports.filterMap fun
    | .TAG tu => Spec.as_deftype tu
    | _ => none
  -- The functions come first, since every expression can name them.
  let funcs ← m.funcs.mapM fun f => do let (ts, us) ← functype C f.typeidx; pure (← look "type" C.types f.typeidx, ts, us)
  let refs := (Spec.funcidx_nonfuncs (.mk m.globals m.mems m.tables m.elems m.exports)).getD []
  let C := { C with funcs := C.funcs ++ funcs.toArray, refs := Std.HashSet.ofList (refs.map (·.toNat)) }
  let tags ← m.tags.mapM fun t => tagtype C t.tagtype
  let all ← m.globals.foldlM addGlobal C
  let mems ← m.mems.mapM fun mem => memtype mem.memtype
  let tables ← m.tables.mapM (table C)
  let elems ← m.elems.mapM fun e => reftype C e.reftype
  let C := { all with tags := C.tags ++ (tags.map (·.2)).toArray, mems := C.mems ++ mems.toArray, tables := C.tables ++ tables.toArray, datas := m.datas.length, elems := elems.toArray }
  m.funcs.forM (function C)
  m.datas.forM (dataSegment C)
  m.elems.forM (elemSegment C)
  match m.start? with
  | some s => startFunction C s
  | none => pure ()
  let exports ← m.exports.mapM fun e => exportType C (imported ++ (tags.map (·.1)).toArray) e.externidx
  match repeated {} m.exports with
  | some name => throw (.exported name)
  | none => pure (.mk imports.toList exports)

end Wasm.Validation

namespace Wasm

/-- Whether a module is valid: its type, or the condition that failed. With a proposal off, a module that has something of it is not (spec 016 FR4); and one with legacy instructions for
exceptions has nothing that came after release 3.0, nor what release 3.0 has in their place. -/
def validate (m : Module) (f : Features := {}) : Except Validation.Invalid ModuleType := do
  match f.missing m with
  | some p => throw (.needs p)
  | none => match m.legacyBeside with
    | some what => throw (.legacyBeside what)
    | none => Validation.validate m

end Wasm
