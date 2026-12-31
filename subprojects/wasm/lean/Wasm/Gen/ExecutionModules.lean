import Wasm.Gen.ExecutionInstructions

/-!
Generated from `specification/wasm-latest/4.4-execution.modules.spectec` of the WebAssembly specification. Do not edit.
-/

set_option linter.unusedVariables false

namespace Wasm

def Spec.alloctypes_rev : List TypeDef → Option (List DefType)
  | [] => some []
  | type :: type's => do
    let deftypes ← Spec.alloctypes_rev type's
    let c ← uN.mk? 32 deftypes.length
    let deftypes_1 ← Spec.rolldt c type.rectype
    let deftypes_2 ← Spec.subst_all_deftypes deftypes_1 (deftypes.map DefType.toTypeUse)
    some (deftypes ++ deftypes_2)
termination_by structural x => x

def Spec.alloctypes (xs : List TypeDef) : Option (List DefType) := Spec.alloctypes_rev xs.reverse

def Spec.alloctag (s : Store) (tagtype : TagType) : Store × TagAddr :=
  ({ s with TAGS := s.TAGS ++ [{ TYPE := tagtype : TagInst }] }, s.TAGS.length)

def Spec.alloctags : Store → List TagType → Store × (List TagAddr)
  | s, [] => (s, [])
  | s, tagtype :: tagtype's =>
    let v := Spec.alloctag s tagtype
    let v_1 := Spec.alloctags v.1 tagtype's
    (v_1.1, [v.2] ++ v_1.2)
termination_by structural _ x => x

def Spec.allocglobal (s : Store) (globaltype : GlobalType) (val : Val) : Store × GlobalAddr :=
  ({ s with GLOBALS := s.GLOBALS ++ [{ TYPE := globaltype, VALUE := val : GlobalInst }] }, s.GLOBALS.length)

def Spec.allocglobals : Store → List GlobalType → List Val → Option (Store × (List GlobalAddr))
  | s, [], [] => some (s, [])
  | s, globaltype :: globaltype's, val :: val's => do
    let v := Spec.allocglobal s globaltype val
    let v_1 ← Spec.allocglobals v.1 globaltype's val's
    some (v_1.1, [v.2] ++ v_1.2)
  | _, _, _ => none
termination_by structural _ x => x

def Spec.allocmem : Store → MemType → Store × MemAddr
  | s, MemType.PAGE at_ (Limits.mk i j?) none => ({ s with MEMS := s.MEMS ++ [{ TYPE := MemType.PAGE at_ (Limits.mk i j?) none, BYTES := List.replicate (i.toNat * (64 * Spec.Ki)) (UInt8.ofNat 0) : MemInst }] }, s.MEMS.length)
  | s, MemType.PAGE at_ (Limits.mk i j?) (some Share.SHARED) => ({ s with MEMS := s.MEMS ++ [{ TYPE := MemType.PAGE at_ (Limits.mk i j?) (some Share.SHARED), BYTES := [] : MemInst }] }, s.MEMS.length)

def Spec.memacts : MemAddr → MemType → List Act
  | a, MemType.PAGE at_ (Limits.mk i j?) none => []
  | a, MemType.PAGE at_ (Limits.mk i j?) (some Share.SHARED) => [Act.AWR Ord.SEQCST (Location.LOC (Region.LEN a) 0) (StoreVal.LENGTH (i.toNat * (64 * Spec.Ki))) none, Act.AWR Ord.INIT (Location.LOC (Region.DATA a) 0) (StoreVal.CONTENT (List.replicate (i.toNat * (64 * Spec.Ki)) (UInt8.ofNat 0))) none]

def Spec.perform : List Act → List Instr
  | [] => []
  | act :: act's => [Instr.PERFORM ([act] ++ act's)]

def Spec.allocmems : Store → List MemType → Store × (List MemAddr)
  | s, [] => (s, [])
  | s, memtype :: memtype's =>
    let v := Spec.allocmem s memtype
    let v_1 := Spec.allocmems v.1 memtype's
    (v_1.1, [v.2] ++ v_1.2)
termination_by structural _ x => x

def Spec.alloctable : Store → TableType → Ref → Store × TableAddr
  | s, TableType.mk at_ (Limits.mk i j?) rt, ref => ({ s with TABLES := s.TABLES ++ [{ TYPE := TableType.mk at_ (Limits.mk i j?) rt, REFS := List.replicate i.toNat ref : TableInst }] }, s.TABLES.length)

def Spec.alloctables : Store → List TableType → List Ref → Option (Store × (List TableAddr))
  | s, [], [] => some (s, [])
  | s, tabletype :: tabletype's, ref :: ref's => do
    let v := Spec.alloctable s tabletype ref
    let v_1 ← Spec.alloctables v.1 tabletype's ref's
    some (v_1.1, [v.2] ++ v_1.2)
  | _, _, _ => none
termination_by structural _ x => x

def Spec.allocfunc (s : Store) (deftype : DefType) (funccode : FuncCode) (moduleinst : ModuleInst) : Store × FuncAddr :=
  ({ s with FUNCS := s.FUNCS ++ [{ TYPE := deftype, MODULE := moduleinst, CODE := funccode : FuncInst }] }, s.FUNCS.length)

def Spec.allocfuncs : Store → List DefType → List FuncCode → List ModuleInst → Option (Store × (List FuncAddr))
  | s, [], [], [] => some (s, [])
  | s, dt :: dt's, funccode :: funccode's, moduleinst :: moduleinst's => do
    let v := Spec.allocfunc s dt funccode moduleinst
    let v_1 ← Spec.allocfuncs v.1 dt's funccode's moduleinst's
    some (v_1.1, [v.2] ++ v_1.2)
  | _, _, _, _ => none
termination_by structural _ x => x

def Spec.allocdata : Store → DataType → List Byte → Store × DataAddr
  | s, DataType.OK, bytes => ({ s with DATAS := s.DATAS ++ [{ BYTES := bytes : DataInst }] }, s.DATAS.length)

def Spec.allocdatas : Store → List DataType → List (List Byte) → Option (Store × (List DataAddr))
  | s, [], [] => some (s, [])
  | s, ok :: ok's, bs :: b'ss => do
    let v := Spec.allocdata s ok bs
    let v_1 ← Spec.allocdatas v.1 ok's b'ss
    some (v_1.1, [v.2] ++ v_1.2)
  | _, _, _ => none
termination_by structural _ x => x

def Spec.allocelem (s : Store) (elemtype : ElemType) (refs : List Ref) : Store × ElemAddr :=
  ({ s with ELEMS := s.ELEMS ++ [{ TYPE := elemtype, REFS := refs : ElemInst }] }, s.ELEMS.length)

def Spec.allocelems : Store → List ElemType → List (List Ref) → Option (Store × (List ElemAddr))
  | s, [], [] => some (s, [])
  | s, rt :: rt's, refs :: ref'ss => do
    let v := Spec.allocelem s rt refs
    let v_1 ← Spec.allocelems v.1 rt's ref'ss
    some (v_1.1, [v.2] ++ v_1.2)
  | _, _, _ => none
termination_by structural _ x => x

def Spec.allocexport : ModuleInst → Export → Option ExportInst
  | moduleinst, Export.EXPORT name (ExternIdx.TAG x) => do
    let tagaddr ← moduleinst.TAGS[x.toNat]?
    some { NAME := name, ADDR := ExternAddr.TAG tagaddr : ExportInst }
  | moduleinst, Export.EXPORT name (ExternIdx.GLOBAL x) => do
    let globaladdr ← moduleinst.GLOBALS[x.toNat]?
    some { NAME := name, ADDR := ExternAddr.GLOBAL globaladdr : ExportInst }
  | moduleinst, Export.EXPORT name (ExternIdx.MEM x) => do
    let memaddr ← moduleinst.MEMS[x.toNat]?
    some { NAME := name, ADDR := ExternAddr.MEM memaddr : ExportInst }
  | moduleinst, Export.EXPORT name (ExternIdx.TABLE x) => do
    let tableaddr ← moduleinst.TABLES[x.toNat]?
    some { NAME := name, ADDR := ExternAddr.TABLE tableaddr : ExportInst }
  | moduleinst, Export.EXPORT name (ExternIdx.FUNC x) => do
    let funcaddr ← moduleinst.FUNCS[x.toNat]?
    some { NAME := name, ADDR := ExternAddr.FUNC funcaddr : ExportInst }

def Spec.allocexports (moduleinst : ModuleInst) (exports : List Export) : Option (List ExportInst) :=
  exports.mapM fun export_ => Spec.allocexport moduleinst export_

def Spec.allocmodule (s : Store) (module_ : Module) (externaddrs : List ExternAddr) (val_Gs : List Val) (ref_Ts : List Ref) (ref_Ess : List (List Ref)) : Option (Store × ModuleInst) := do
  let deftypes ← Spec.alloctypes module_.types
  let tagtypes ← (module_.tags.map fun tag => tag.tagtype).mapM fun tagtype => Spec.subst_all_tagtype tagtype (deftypes.map DefType.toTypeUse)
  let v := Spec.alloctags s tagtypes
  let globaltypes ← (module_.globals.map fun global_ => global_.globaltype).mapM fun globaltype => Spec.subst_all_globaltype globaltype (deftypes.map DefType.toTypeUse)
  let v_1 ← Spec.allocglobals v.1 globaltypes val_Gs
  let memtypes ← (module_.mems.map fun mem => mem.memtype).mapM fun memtype => Spec.subst_all_memtype memtype (deftypes.map DefType.toTypeUse)
  let v_2 := Spec.allocmems v_1.1 memtypes
  let tabletypes ← (module_.tables.map fun table => table.tabletype).mapM fun tabletype => Spec.subst_all_tabletype tabletype (deftypes.map DefType.toTypeUse)
  let v_3 ← Spec.alloctables v_2.1 tabletypes ref_Ts
  let v_4 ← Spec.allocdatas v_3.1 (List.replicate module_.datas.length DataType.OK) (module_.datas.map fun data => data.bytes)
  let reftypes ← (module_.elems.map fun elem => elem.reftype).mapM fun elemtype => Spec.subst_all_reftype elemtype (deftypes.map DefType.toTypeUse)
  let v_5 ← Spec.allocelems v_4.1 reftypes ref_Ess
  let exportinsts ← Spec.allocexports { TYPES := [], TAGS := Spec.tagsxa externaddrs ++ v.2, GLOBALS := Spec.globalsxa externaddrs ++ v_1.2, MEMS := Spec.memsxa externaddrs ++ v_2.2, TABLES := Spec.tablesxa externaddrs ++ v_3.2, FUNCS := List.append (Spec.funcsxa externaddrs) ((List.range module_.funcs.length).map fun i_F => s.FUNCS.length + i_F), DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } module_.exports
  let deftypes_1 ← (module_.funcs.map fun func => func.typeidx).mapM fun x => deftypes[x.toNat]?
  if (module_.funcs.map fun func => func.expr).length = (module_.funcs.map fun func => func.locals).length ∧ (module_.funcs.map fun func => func.expr).length = (module_.funcs.map fun func => func.typeidx).length then
    let v_6 ← Spec.allocfuncs v_5.1 deftypes_1 ((List.zip (module_.funcs.map fun func => func.expr) (List.zip (module_.funcs.map fun func => func.locals) (module_.funcs.map fun func => func.typeidx))).map fun (expr_F, locals, x_1) => FuncCode.FUNC x_1 locals expr_F) (List.replicate module_.funcs.length { TYPES := deftypes, TAGS := Spec.tagsxa externaddrs ++ v.2, GLOBALS := Spec.globalsxa externaddrs ++ v_1.2, MEMS := Spec.memsxa externaddrs ++ v_2.2, TABLES := Spec.tablesxa externaddrs ++ v_3.2, FUNCS := List.append (Spec.funcsxa externaddrs) ((List.range module_.funcs.length).map fun i_F => s.FUNCS.length + i_F), DATAS := v_4.2, ELEMS := v_5.2, EXPORTS := exportinsts : ModuleInst })
    if v_6.2 = ((List.range module_.funcs.length).map fun i_F => s.FUNCS.length + i_F) then some (v_6.1, { TYPES := deftypes, TAGS := Spec.tagsxa externaddrs ++ v.2, GLOBALS := Spec.globalsxa externaddrs ++ v_1.2, MEMS := Spec.memsxa externaddrs ++ v_2.2, TABLES := Spec.tablesxa externaddrs ++ v_3.2, FUNCS := List.append (Spec.funcsxa externaddrs) ((List.range module_.funcs.length).map fun i_F => s.FUNCS.length + i_F), DATAS := v_4.2, ELEMS := v_5.2, EXPORTS := exportinsts : ModuleInst })
    else none
  else none

def Spec.rundata_ : DataIdx → Data → Option (List Instr)
  | x, Data.DATA bs DataMode.PASSIVE => some []
  | x, Data.DATA bs (DataMode.ACTIVE y instrs) => do
    let c ← uN.mk? 32 bs.length
    some (instrs ++ [Instr.CONST NumType.I32 (BitVec.ofNat 32 0), Instr.CONST NumType.I32 c, Instr.MEMORY_INIT y x, Instr.DATA_DROP x])

def Spec.runelem_ : ElemIdx → Elem → Option (List Instr)
  | x, Elem.ELEM rt es ElemMode.PASSIVE => some []
  | x, Elem.ELEM rt es ElemMode.DECLARE => some [Instr.ELEM_DROP x]
  | x, Elem.ELEM rt es (ElemMode.ACTIVE y instrs) => do
    let c ← uN.mk? 32 es.length
    some (instrs ++ [Instr.CONST NumType.I32 (BitVec.ofNat 32 0), Instr.CONST NumType.I32 c, Instr.TABLE_INIT y x, Instr.ELEM_DROP x])

/-- `$evalexprs = …` -/
inductive Spec.evalexprs (H : Host) (P : Choices) : State → List Expr → State × (List Ref) → Prop where
  | clause_1 {z : State} :
      Spec.evalexprs H P z [] (z, [])
  | clause_2 {z : State} {expr : Expr} {expr's : List Expr} {z'' : State} {ref : Ref} {ref's : List Ref} {z' : State}
      {v : State × (List Ref)} :
      Spec.Eval_expr H P z expr z' [ref.toVal] →
      Spec.evalexprs H P z' expr's v →
      (z'', ref's) = v →
      Spec.evalexprs H P z ([expr] ++ expr's) (z'', [ref] ++ ref's)

/-- `$evalexprss = …` -/
inductive Spec.evalexprss (H : Host) (P : Choices) : State → List (List Expr) → State × (List (List Ref)) → Prop where
  | clause_1 {z : State} :
      Spec.evalexprss H P z [] (z, [])
  | clause_2 {z : State} {exprs : List Expr} {expr'ss : List (List Expr)} {z'' : State} {refs : List Ref}
      {ref'ss : List (List Ref)} {z' : State} {v : State × (List Ref)} {v_1 : State × (List (List Ref))} :
      Spec.evalexprs H P z exprs v →
      (z', refs) = v →
      Spec.evalexprss H P z' expr'ss v_1 →
      (z'', ref'ss) = v_1 →
      Spec.evalexprss H P z ([exprs] ++ expr'ss) (z'', [refs] ++ ref'ss)

/-- `$evalglobals = …` -/
inductive Spec.evalglobals (H : Host) (P : Choices) : State → List GlobalType → List Expr → State × (List Val) → Prop where
  | clause_1 {z : State} :
      Spec.evalglobals H P z [] [] (z, [])
  | clause_2 {z : State} {gt : GlobalType} {gt's : List GlobalType} {expr : Expr} {expr's : List Expr} {z'' : State}
      {val : Val} {val's : List Val} {z' : State} {s : Store} {f : Frame} {s' : Store} {a : Addr}
      {v : State × (List Val)} :
      Spec.Eval_expr H P z expr z' [val] →
      z' = State.mk s f →
      (s', a) = Spec.allocglobal s gt val →
      Spec.evalglobals H P (State.mk s' { f with MODULE := { f.MODULE with GLOBALS := f.MODULE.GLOBALS ++ [a] } }) gt's expr's v →
      (z'', val's) = v →
      Spec.evalglobals H P z ([gt] ++ gt's) ([expr] ++ expr's) (z'', [val] ++ val's)

/-- `$instantiate = …` -/
inductive Spec.instantiate (H : Host) (P : Choices) : Store → Module → List ExternAddr → Config → Prop where
  | clause_1 {s : Store} {module_ : Module} {externaddrs : List ExternAddr} {s'''' : Store} {moduleinst : ModuleInst}
      {instr_Is instr_Ms instr_Es instr_Ds : List Instr} {instr_S? : Option Instr} {xt_Is xt_Es : List ExternType}
      {actss : List (List Act)} {types : List TypeDef} {imports : List Import} {tags : List Tag} {globals : List Global}
      {mems : List Mem} {tables : List Table} {funcs : List Func} {datas : List Data} {elems : List Elem}
      {start? : Option Start} {exports : List Export} {expr_Gs : List Expr} {globaltypes : List GlobalType}
      {expr_Ts : List Expr} {tabletypes : List TableType} {bytess : List (List Byte)} {datamodes : List DataMode}
      {elemmodes : List ElemMode} {expr_Ess : List (List Expr)} {reftypes : List RefType} {x? : Option Idx}
      {moduleinst_0 : ModuleInst} {z z' : State} {val_Gs : List Val} {z'' : State} {ref_Ts : List Ref} {z''' : State}
      {ref_Ess : List (List Ref)} {s''' : Store} {f : Frame} {i_D i_E : Nat} {memtypes : List MemType} {i_M : Nat}
      {deftypes : List DefType} {v : State × (List Val)} {v_1 : State × (List Ref)} {v_2 : State × (List (List Ref))}
      {instrss instrss_1 : List (List Instr)} {actss_1 : List (List Act)} :
      Spec.Module_ok module_ (ModuleType.mk xt_Is xt_Es) →
      actss.length = externaddrs.length →
      actss.length = xt_Is.length →
      (∀ acts externaddr xt_I, (acts, externaddr, xt_I) ∈ List.zip actss (List.zip externaddrs xt_Is) → Spec.Externaddr_act s acts externaddr xt_I) →
      module_ = Module.MODULE types imports tags globals mems tables funcs datas elems start? exports →
      expr_Gs.length = globaltypes.length →
      globals = ((List.zip expr_Gs globaltypes).map fun (expr_G, globaltype) => Global.GLOBAL globaltype expr_G) →
      expr_Ts.length = tabletypes.length →
      tables = ((List.zip expr_Ts tabletypes).map fun (expr_T, tabletype) => Table.TABLE tabletype expr_T) →
      bytess.length = datamodes.length →
      datas = ((List.zip bytess datamodes).map fun (bytes, datamode) => Data.DATA bytes datamode) →
      elemmodes.length = expr_Ess.length →
      elemmodes.length = reftypes.length →
      elems = ((List.zip elemmodes (List.zip expr_Ess reftypes)).map fun (elemmode, expr_Es, reftype) => Elem.ELEM reftype expr_Es elemmode) →
      start? = x?.map Start.START →
      Spec.alloctypes types = some deftypes →
      moduleinst_0 = { TYPES := deftypes, TAGS := [], GLOBALS := Spec.globalsxa externaddrs, MEMS := [], TABLES := [], FUNCS := List.append (Spec.funcsxa externaddrs) ((List.range funcs.length).map fun i_F => s.FUNCS.length + i_F), DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } →
      z = State.mk s { LOCALS := [], MODULE := moduleinst_0 : Frame } →
      Spec.evalglobals H P z globaltypes expr_Gs v →
      (z', val_Gs) = v →
      Spec.evalexprs H P z' expr_Ts v_1 →
      (z'', ref_Ts) = v_1 →
      Spec.evalexprss H P z'' expr_Ess v_2 →
      (z''', ref_Ess) = v_2 →
      z''' = State.mk s''' f →
      Spec.allocmodule s''' module_ externaddrs val_Gs ref_Ts ref_Ess = some (s'''', moduleinst) →
      ((List.range datas.length).mapM fun i_D_1 => do let c ← uN.mk? 32 i_D_1; let data ← datas[i_D_1]?; Spec.rundata_ c data) = some instrss →
      instr_Ds = Spec.concat_ instrss →
      ((List.range elems.length).mapM fun i_E_1 => do let c_1 ← uN.mk? 32 i_E_1; let elem ← elems[i_E_1]?; Spec.runelem_ c_1 elem) = some instrss_1 →
      instr_Es = Spec.concat_ instrss_1 →
      instr_S? = x?.map Instr.CALL →
      mems = memtypes.map Mem.MEMORY →
      instr_Is = Spec.concat_ (actss.map Spec.perform) →
      ((List.range mems.length).mapM fun i_M_1 => do let memtype_1 ← memtypes[i_M_1]?; some (Spec.memacts (s'''.MEMS.length + i_M_1) memtype_1)) = some actss_1 →
      instr_Ms = Spec.perform (Spec.concat_ actss_1) →
      Spec.instantiate H P s module_ externaddrs (Config.mk (State.mk s'''' { LOCALS := [], MODULE := moduleinst : Frame }) (instr_Is ++ (instr_Ms ++ (instr_Es ++ (instr_Ds ++ instr_S?.toList)))))

/-- `$invoke = …` -/
inductive Spec.invoke : Store → FuncAddr → List Val → Config → Prop where
  | clause_1 {s : Store} {funcaddr : FuncAddr} {vals : List Val} {t_1s t_2s : List ValType} {funcinst : FuncInst} :
      s.FUNCS[funcaddr]? = some funcinst →
      Spec.Expand funcinst.TYPE (CompType.FUNC t_1s t_2s) →
      t_1s.length = vals.length →
      (∀ t_1 val, (t_1, val) ∈ List.zip t_1s vals → Spec.Val_ok s val t_1) →
      Spec.invoke s funcaddr vals (Config.mk (State.mk s { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }) (vals.map Val.toInstr ++ [Instr.REF_FUNC_ADDR funcaddr, Instr.CALL_REF funcinst.TYPE.toTypeUse]))

end Wasm
