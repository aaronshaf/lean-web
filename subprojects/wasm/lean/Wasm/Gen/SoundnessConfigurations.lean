import Wasm.Gen.SoundnessContexts

/-!
Generated from `specification/wasm-latest/7.1-soundness.configurations.spectec` of the WebAssembly specification. Do not edit.
-/

set_option linter.unusedVariables false

namespace Wasm

/-- `%|-%:%` -/
inductive Spec.Localval_ok : Store → Option Val → LocalType → Prop where
  | set {s : Store} {val : Val} {t : ValType} :
      Spec.Val_ok s val t →
      Spec.Localval_ok s (some val) (LocalType.mk Init.SET t)
  | unset {s : Store} {t : ValType} :
      Spec.Valtype_ok { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], CATCHES := [], RECS := [] : Context } t →
      Spec.Localval_ok s none (LocalType.mk Init.UNSET t)

/-- `%|-%:%` -/
inductive Spec.Datainst_ok : Store → DataInst → DataType → Prop where
  | mk {s : Store} {bs : List Byte} :
      bs.length < 2 ^ 32 →
      Spec.Datainst_ok s { BYTES := bs : DataInst } DataType.OK

/-- `%|-%:%` -/
inductive Spec.Eleminst_ok : Store → ElemInst → ElemType → Prop where
  | mk {s : Store} {rt : RefType} {refs : List Ref} :
      Spec.Reftype_ok { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], CATCHES := [], RECS := [] : Context } rt →
      (∀ ref ∈ refs, Spec.Ref_ok s ref rt) →
      refs.length < 2 ^ 32 →
      Spec.Eleminst_ok s { TYPE := rt, REFS := refs : ElemInst } rt

/-- `%|-%:OK` -/
inductive Spec.Exportinst_ok : Store → ExportInst → Prop where
  | mk {s : Store} {nm : Name} {xa : ExternAddr} {acts : List Act} {xt : ExternType} :
      Spec.Externaddr_act s acts xa xt →
      Spec.Exportinst_ok s { NAME := nm, ADDR := xa : ExportInst }

/-- `%|-%:%` -/
inductive Spec.Moduleinst_ok : Store → ModuleInst → Context → Prop where
  | mk {s : Store} {deftypes : List DefType} {tagaddrs : List TagAddr} {globaladdrs : List GlobalAddr}
      {memaddrs : List MemAddr} {tableaddrs : List TableAddr} {funcaddrs : List FuncAddr} {dataaddrs : List DataAddr}
      {elemaddrs : List ElemAddr} {exportinsts : List ExportInst} {tagtypes : List TagType}
      {globaltypes : List GlobalType} {memtypes : List MemType} {tabletypes : List TableType} {deftype_Fs : List DefType}
      {datatypes : List DataType} {elemtypes : List ElemType} {k : Nat} {subtypes : List SubType}
      {actss : List (List Act)} {us : List (uN 32)} :
      ((List.range k).mapM fun i => uN.mk? 32 i) = some us →
      (∀ deftype ∈ deftypes, Spec.Deftype_ok { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], CATCHES := [], RECS := [] : Context } deftype) →
      tagaddrs.length = tagtypes.length →
      (∀ tagaddr tagtype, (tagaddr, tagtype) ∈ List.zip tagaddrs tagtypes → Spec.Externaddr_ok s (ExternAddr.TAG tagaddr) (ExternType.TAG tagtype)) →
      globaladdrs.length = globaltypes.length →
      (∀ globaladdr globaltype, (globaladdr, globaltype) ∈ List.zip globaladdrs globaltypes → Spec.Externaddr_ok s (ExternAddr.GLOBAL globaladdr) (ExternType.GLOBAL globaltype)) →
      deftype_Fs.length = funcaddrs.length →
      (∀ deftype_F funcaddr, (deftype_F, funcaddr) ∈ List.zip deftype_Fs funcaddrs → Spec.Externaddr_ok s (ExternAddr.FUNC funcaddr) (ExternType.FUNC deftype_F.toTypeUse)) →
      actss.length = memaddrs.length →
      actss.length = memtypes.length →
      (∀ acts memaddr memtype, (acts, memaddr, memtype) ∈ List.zip actss (List.zip memaddrs memtypes) → Spec.Externaddr_act s acts (ExternAddr.MEM memaddr) (ExternType.MEM memtype)) →
      tableaddrs.length = tabletypes.length →
      (∀ tableaddr tabletype, (tableaddr, tabletype) ∈ List.zip tableaddrs tabletypes → Spec.Externaddr_ok s (ExternAddr.TABLE tableaddr) (ExternType.TABLE tabletype)) →
      dataaddrs.length = datatypes.length →
      (∀ dataaddr datatype, (dataaddr, datatype) ∈ List.zip dataaddrs datatypes → s.DATAS[dataaddr]?.isSome = true) →
      (∀ dataaddr datatype, (dataaddr, datatype) ∈ List.zip dataaddrs datatypes → ∀ datainst, s.DATAS[dataaddr]? = some datainst → Spec.Datainst_ok s datainst datatype) →
      elemaddrs.length = elemtypes.length →
      (∀ elemaddr elemtype, (elemaddr, elemtype) ∈ List.zip elemaddrs elemtypes → s.ELEMS[elemaddr]?.isSome = true) →
      (∀ elemaddr elemtype, (elemaddr, elemtype) ∈ List.zip elemaddrs elemtypes → ∀ eleminst, s.ELEMS[elemaddr]? = some eleminst → Spec.Eleminst_ok s eleminst elemtype) →
      (∀ exportinst ∈ exportinsts, Spec.Exportinst_ok s exportinst) →
      Spec.disjoint_ (exportinsts.map fun exportinst_1 => exportinst_1.NAME) = true →
      (∀ exportinst_2 ∈ exportinsts, exportinst_2.ADDR ∈ tagaddrs.map ExternAddr.TAG ++ (globaladdrs.map ExternAddr.GLOBAL ++ (memaddrs.map ExternAddr.MEM ++ (tableaddrs.map ExternAddr.TABLE ++ funcaddrs.map ExternAddr.FUNC)))) →
      k ≤ funcaddrs.length →
      Spec.Moduleinst_ok s { TYPES := deftypes, TAGS := tagaddrs, GLOBALS := globaladdrs, MEMS := memaddrs, TABLES := tableaddrs, FUNCS := funcaddrs, DATAS := dataaddrs, ELEMS := elemaddrs, EXPORTS := exportinsts : ModuleInst } { TYPES := deftypes, TAGS := tagtypes, GLOBALS := globaltypes, MEMS := memtypes, TABLES := tabletypes, FUNCS := deftype_Fs, DATAS := datatypes, ELEMS := elemtypes, LOCALS := [], LABELS := [], RETURN := none, REFS := us, CATCHES := [], RECS := subtypes : Context }

/-- `%|-%:%` -/
inductive Spec.Frame_ok : Store → Frame → Context → Prop where
  | mk {s : Store} {val?s : List (Option Val)} {moduleinst : ModuleInst} {C : Context} {lcts : List LocalType} :
      Spec.Moduleinst_ok s moduleinst C →
      lcts.length = val?s.length →
      (∀ lct val?, (lct, val?) ∈ List.zip lcts val?s → Spec.Localval_ok s val? lct) →
      Spec.Frame_ok s { LOCALS := val?s, MODULE := moduleinst : Frame } { C with LOCALS := C.LOCALS ++ lcts }

mutual
/-- `%;%|-%:%` -/
inductive Spec.Instr_ok2 : Store → Context → Instr → InstrType → Prop where
  | plain {s : Store} {C : Context} {instr : Instr} {t_1s : List ValType} {xs : List Idx} {t_2s : List ValType} :
      Spec.Instr_ok C instr (InstrType.mk t_1s xs t_2s) →
      Spec.Instr_ok2 s C instr (InstrType.mk t_1s xs t_2s)
  | call_ref {s : Store} {C : Context} {yy : TypeUse} {t_1s t_2s : List ValType} :
      Spec.Typeuse_ok C yy →
      Spec.Expand_use yy C (CompType.FUNC t_1s t_2s) →
      Spec.Instr_ok2 s C (Instr.CALL_REF yy) (InstrType.mk (t_1s ++ [ValType.REF (some Null.NULL) yy.toHeapType]) [] t_2s)
  | return_call_ref {s : Store} {C : Context} {yy : TypeUse} {t_3s t_1s t_4s t_2s t'_2s : List ValType} :
      Spec.Typeuse_ok C yy →
      Spec.Expand_use yy C (CompType.FUNC t_1s t_2s) →
      C.RETURN = some t'_2s →
      Spec.Resulttype_sub C t_2s t'_2s →
      Spec.Instrtype_ok C (InstrType.mk t_3s [] t_4s) →
      Spec.Instr_ok2 s C (Instr.RETURN_CALL_REF yy) (InstrType.mk (t_3s ++ (t_1s ++ [ValType.REF (some Null.NULL) yy.toHeapType])) [] t_4s)
  | ref {s : Store} {C : Context} {ref : Ref} {rt : RefType} :
      Spec.Ref_ok s ref rt →
      Spec.Instr_ok2 s C ref.toInstr (InstrType.mk [] [] [rt.toValType])
  | label {s : Store} {C : Context} {n : Nat} {instr's instrs : List Instr} {ts t's : List ValType} {x's xs : List Idx} :
      t's.length = n →
      Spec.Instrs_ok2 s C instr's (InstrType.mk t's x's ts) →
      Spec.Instrs_ok2 s { C with LABELS := [t's] ++ C.LABELS } instrs (InstrType.mk [] xs ts) →
      Spec.Instr_ok2 s C (Instr.LABEL n instr's instrs) (InstrType.mk [] [] ts)
  | frame {s : Store} {C : Context} {n : Nat} {f : Frame} {instrs : List Instr} {ts : List ValType} {C' : Context} :
      ts.length = n →
      Spec.Frame_ok s f C' →
      C'.RETURN = none →
      Spec.Expr_ok2 s { C' with RETURN := some ts } instrs ts →
      Spec.Resulttype_ok { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], CATCHES := [], RECS := [] : Context } ts →
      Spec.Instr_ok2 s C (Instr.FRAME n f instrs) (InstrType.mk [] [] ts)
  | handler {s : Store} {C : Context} {n : Nat} {catchs : List Catch} {instrs : List Instr} {ts : List ValType}
      {xs : List Idx} :
      (∀ catch_ ∈ catchs, Spec.Catch_ok C catch_) →
      Spec.Instrs_ok2 s C instrs (InstrType.mk [] xs ts) →
      Spec.Instr_ok2 s C (Instr.HANDLER n catchs instrs) (InstrType.mk [] [] ts)
  | trap {s : Store} {C : Context} {t_1s t_2s : List ValType} :
      Spec.Instrtype_ok C (InstrType.mk t_1s [] t_2s) →
      Spec.Instr_ok2 s C Instr.TRAP (InstrType.mk t_1s [] t_2s)
  | waitx {s : Store} {C : Context} {a : Addr} {i : Nat} {n : uN 64} {acts : List Act} {at_ : AddrType} {lim : Limits} :
      Spec.Externaddr_act s acts (ExternAddr.MEM a) (ExternType.MEM (MemType.PAGE at_ lim (some Share.SHARED))) →
      Spec.Instr_ok2 s C (Instr.WAITX (Location.LOC (Region.DATA a) i) n) (InstrType.mk [] [] [ValType.I32])
  | perform {s : Store} {C : Context} {acts : List Act} :
      Spec.Instr_ok2 s C (Instr.PERFORM acts) (InstrType.mk [] [] [])
  | hoste {s : Store} {C : Context} {ts : List ValType} :
      Spec.Resulttype_ok { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], CATCHES := [], RECS := [] : Context } ts →
      Spec.Instr_ok2 s C (Instr.HOSTE ts) (InstrType.mk [] [] ts)

/-- `%;%|-%:%` -/
inductive Spec.Instrs_ok2 : Store → Context → List Instr → InstrType → Prop where
  | empty {s : Store} {C : Context} :
      Spec.Instrs_ok2 s C [] (InstrType.mk [] [] [])
  | instr {s : Store} {C : Context} {instr : Instr} {t_1s : List ValType} {xs : List Idx} {t_2s : List ValType} :
      Spec.Instr_ok2 s C instr (InstrType.mk t_1s xs t_2s) →
      Spec.Instrs_ok2 s C [instr] (InstrType.mk t_1s xs t_2s)
  | seq {s : Store} {C : Context} {instr_1s instr_2s : List Instr} {t_1s : List ValType} {x_1s x_2s : List Idx}
      {t_3s t_2s : List ValType} {inits : List Init} {ts : List ValType} {context : Context} :
      Spec.Instrs_ok2 s C instr_1s (InstrType.mk t_1s x_1s t_2s) →
      inits.length = ts.length →
      inits.length = x_1s.length →
      (∀ init t x_1, (init, t, x_1) ∈ List.zip inits (List.zip ts x_1s) → C.LOCALS[x_1.toNat]? = some (LocalType.mk init t)) →
      Spec.with_locals C x_1s (ts.map fun t_1 => LocalType.mk Init.SET t_1) = some context →
      Spec.Instrs_ok2 s context instr_2s (InstrType.mk t_2s x_2s t_3s) →
      Spec.Instrs_ok2 s C (instr_1s ++ instr_2s) (InstrType.mk t_1s (x_1s ++ x_2s) t_3s)
  | sub {s : Store} {C : Context} {instrs : List Instr} {it' it : InstrType} :
      Spec.Instrs_ok2 s C instrs it →
      Spec.Instrtype_sub C it it' →
      Spec.Instrtype_ok C it' →
      Spec.Instrs_ok2 s C instrs it'
  | frame {s : Store} {C : Context} {instrs : List Instr} {ts t_1s : List ValType} {xs : List Idx} {t_2s : List ValType} :
      Spec.Instrs_ok2 s C instrs (InstrType.mk t_1s xs t_2s) →
      Spec.Resulttype_ok C ts →
      Spec.Instrs_ok2 s C instrs (InstrType.mk (ts ++ t_1s) xs (ts ++ t_2s))

/-- `%;%|-%:%` -/
inductive Spec.Expr_ok2 : Store → Context → Expr → ResultType → Prop where
  | mk {s : Store} {C : Context} {instrs : List Instr} {ts : List ValType} :
      Spec.Instrs_ok2 s C instrs (InstrType.mk [] [] ts) →
      Spec.Expr_ok2 s C instrs ts
end

/-- `%|-%:%` -/
inductive Spec.Taginst_ok : Store → TagInst → TagType → Prop where
  | mk {s : Store} {jt : TagType} :
      Spec.Tagtype_ok { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], CATCHES := [], RECS := [] : Context } jt →
      Spec.Taginst_ok s { TYPE := jt : TagInst } jt

/-- `%|-%:%` -/
inductive Spec.Globalinst_ok : Store → GlobalInst → GlobalType → Prop where
  | mk {s : Store} {mut? : Option Mut} {t : ValType} {val : Val} :
      Spec.Globaltype_ok { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], CATCHES := [], RECS := [] : Context } (GlobalType.mk mut? t) →
      Spec.Val_ok s val t →
      Spec.Globalinst_ok s { TYPE := GlobalType.mk mut? t, VALUE := val : GlobalInst } (GlobalType.mk mut? t)

/-- `%|-%:%` -/
inductive Spec.Meminst_ok : Store → MemInst → MemType → Prop where
  | shared {s : Store} {at_ : AddrType} {lim : Limits} :
      Spec.Memtype_ok { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], CATCHES := [], RECS := [] : Context } (MemType.PAGE at_ lim (some Share.SHARED)) →
      Spec.Meminst_ok s { TYPE := MemType.PAGE at_ lim (some Share.SHARED), BYTES := [] : MemInst } (MemType.PAGE at_ lim (some Share.SHARED))
  | unshared {s : Store} {at_ : AddrType} {n : uN 64} {m? : Option Nat} {bs : List Byte} {u? u?_1 u?_2 : Option (uN 64)} :
      (m?.mapM fun m => uN.mk? 64 m) = some u? →
      (m?.mapM fun m_1 => uN.mk? 64 m_1) = some u?_1 →
      (m?.mapM fun m_2 => uN.mk? 64 m_2) = some u?_2 →
      Spec.Memtype_ok { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], CATCHES := [], RECS := [] : Context } (MemType.PAGE at_ (Limits.mk n u?_2) none) →
      bs.length = n.toNat * (64 * Spec.Ki) →
      Spec.Meminst_ok s { TYPE := MemType.PAGE at_ (Limits.mk n u?) none, BYTES := bs : MemInst } (MemType.PAGE at_ (Limits.mk n u?_1) none)

/-- `%|-%:%` -/
inductive Spec.Tableinst_ok : Store → TableInst → TableType → Prop where
  | mk {s : Store} {at_ : AddrType} {n : uN 64} {m? : Option Nat} {rt : RefType} {refs : List Ref}
      {u? u?_1 u?_2 : Option (uN 64)} :
      (m?.mapM fun m => uN.mk? 64 m) = some u? →
      (m?.mapM fun m_1 => uN.mk? 64 m_1) = some u?_1 →
      (m?.mapM fun m_2 => uN.mk? 64 m_2) = some u?_2 →
      Spec.Tabletype_ok { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], CATCHES := [], RECS := [] : Context } (TableType.mk at_ (Limits.mk n u?_2) rt) →
      refs.length = n.toNat →
      (∀ ref ∈ refs, Spec.Ref_ok s ref rt) →
      Spec.Tableinst_ok s { TYPE := TableType.mk at_ (Limits.mk n u?) rt, REFS := refs : TableInst } (TableType.mk at_ (Limits.mk n u?_1) rt)

/-- `%|-%:%` -/
inductive Spec.Funcinst_ok : Store → FuncInst → DefType → Prop where
  | mk {s : Store} {dt : DefType} {moduleinst : ModuleInst} {func : Func} {C : Context} {dt' : DefType} :
      Spec.Deftype_ok { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], CATCHES := [], RECS := [] : Context } dt →
      Spec.Moduleinst_ok s moduleinst C →
      Spec.Func_ok C func dt' →
      Spec.Deftype_sub C dt' dt →
      Spec.Funcinst_ok s { TYPE := dt, MODULE := moduleinst, CODE := func.toFuncCode : FuncInst } dt

/-- `%|-%:OK` -/
inductive Spec.Structinst_ok : Store → StructInst → Prop where
  | mk {s : Store} {dt : DefType} {fvs : List FieldVal} {mut?s : List (Option Mut)} {zts : List StorageType} :
      mut?s.length = zts.length →
      Spec.Expand dt (CompType.STRUCT ((List.zip mut?s zts).map fun (mut?, zt) => FieldType.mk mut? zt)) →
      fvs.length = zts.length →
      (∀ fv zt_1, (fv, zt_1) ∈ List.zip fvs zts → Spec.Fieldval_ok s fv zt_1) →
      Spec.Structinst_ok s { TYPE := dt, FIELDS := fvs : StructInst }

/-- `%|-%:OK` -/
inductive Spec.Arrayinst_ok : Store → ArrayInst → Prop where
  | mk {s : Store} {dt : DefType} {fvs : List FieldVal} {mut? : Option Mut} {zt : StorageType} :
      Spec.Expand dt (CompType.ARRAY (FieldType.mk mut? zt)) →
      (∀ fv ∈ fvs, Spec.Fieldval_ok s fv zt) →
      Spec.Arrayinst_ok s { TYPE := dt, FIELDS := fvs : ArrayInst }

/-- `%|-%:OK` -/
inductive Spec.Exninst_ok : Store → ExnInst → Prop where
  | mk {s : Store} {ta : TagAddr} {vals : List Val} {dt : DefType} {ts : List ValType} {taginst : TagInst} :
      s.TAGS[ta]? = some taginst →
      dt.toTypeUse = taginst.TYPE →
      Spec.Expand dt (CompType.FUNC ts []) →
      ts.length = vals.length →
      (∀ t val, (t, val) ∈ List.zip ts vals → Spec.Val_ok s val t) →
      Spec.Exninst_ok s { TAG := ta, FIELDS := vals : ExnInst }

/-- `%>>_%%` -/
inductive Spec.ImmutReachable : FieldVal → Store → FieldVal → Prop where
  | trans {fv_1 : FieldVal} {s : Store} {fv_2 fv' : FieldVal} :
      Spec.ImmutReachable fv_1 s fv' →
      Spec.ImmutReachable fv' s fv_2 →
      Spec.ImmutReachable fv_1 s fv_2
  | ref_struct {a : Addr} {s : Store} {i : Nat} {fts : List FieldType} {zt : StorageType} {structinst : StructInst}
      {fieldval : FieldVal} :
      s.STRUCTS[a]? = some structinst →
      structinst.FIELDS[i]? = some fieldval →
      Spec.Expand structinst.TYPE (CompType.STRUCT fts) →
      fts[i]? = some (FieldType.mk none zt) →
      Spec.ImmutReachable (FieldVal.REF_STRUCT_ADDR a) s fieldval
  | ref_array {a : Addr} {s : Store} {i : Nat} {zt : StorageType} {arrayinst : ArrayInst} {fieldval : FieldVal} :
      s.ARRAYS[a]? = some arrayinst →
      arrayinst.FIELDS[i]? = some fieldval →
      Spec.Expand arrayinst.TYPE (CompType.ARRAY (FieldType.mk none zt)) →
      Spec.ImmutReachable (FieldVal.REF_ARRAY_ADDR a) s fieldval
  | ref_exn {a : Addr} {s : Store} {i : Nat} {exninst : ExnInst} {val : Val} :
      s.EXNS[a]? = some exninst →
      exninst.FIELDS[i]? = some val →
      Spec.ImmutReachable (FieldVal.REF_EXN_ADDR a) s val.toFieldVal
  | ref_extern {ref : Ref} {s : Store} :
      Spec.ImmutReachable (FieldVal.REF_EXTERN ref) s ref.toFieldVal

/-- Something before `clause_2` applies. -/
inductive Spec.notImmutReachable.before_clause_2 : FieldVal → Store → FieldVal → Prop where
  | clause_1 {fv_1 : FieldVal} {s : Store} {fv_2 : FieldVal} :
      Spec.ImmutReachable fv_1 s fv_2 →
      Spec.notImmutReachable.before_clause_2 fv_1 s fv_2

/-- `$NotImmutReachable = …` -/
inductive Spec.notImmutReachable : FieldVal → Store → FieldVal → Bool → Prop where
  | clause_1 {fv_1 : FieldVal} {s : Store} {fv_2 : FieldVal} :
      Spec.ImmutReachable fv_1 s fv_2 →
      Spec.notImmutReachable fv_1 s fv_2 false
  | clause_2 {fv_1 : FieldVal} {s : Store} {fv_2 : FieldVal} :
      ¬ Spec.notImmutReachable.before_clause_2 fv_1 s fv_2 →
      Spec.notImmutReachable fv_1 s fv_2 true

/-- `~%>>_%%` -/
inductive Spec.NotImmutReachable : FieldVal → Store → FieldVal → Prop where
  | mk {fv_1 : FieldVal} {s : Store} {fv_2 : FieldVal} {b : Bool} :
      Spec.notImmutReachable fv_1 s fv_2 b →
      b = true →
      Spec.NotImmutReachable fv_1 s fv_2

/-- `|-%:OK` -/
inductive Spec.Store_ok : Store → Prop where
  | mk {s : Store} {taginsts : List TagInst} {tagtypes : List TagType} {globalinsts : List GlobalInst}
      {globaltypes : List GlobalType} {meminsts : List MemInst} {memtypes : List MemType} {tableinsts : List TableInst}
      {tabletypes : List TableType} {deftypes : List DefType} {funcinsts : List FuncInst} {datainsts : List DataInst}
      {datatypes : List DataType} {eleminsts : List ElemInst} {elemtypes : List ElemType} {structinsts : List StructInst}
      {arrayinsts : List ArrayInst} {exninsts : List ExnInst} :
      taginsts.length = tagtypes.length →
      (∀ taginst tagtype, (taginst, tagtype) ∈ List.zip taginsts tagtypes → Spec.Taginst_ok s taginst tagtype) →
      globalinsts.length = globaltypes.length →
      (∀ globalinst globaltype, (globalinst, globaltype) ∈ List.zip globalinsts globaltypes → Spec.Globalinst_ok s globalinst globaltype) →
      meminsts.length = memtypes.length →
      (∀ meminst memtype, (meminst, memtype) ∈ List.zip meminsts memtypes → Spec.Meminst_ok s meminst memtype) →
      tableinsts.length = tabletypes.length →
      (∀ tableinst tabletype, (tableinst, tabletype) ∈ List.zip tableinsts tabletypes → Spec.Tableinst_ok s tableinst tabletype) →
      deftypes.length = funcinsts.length →
      (∀ deftype funcinst, (deftype, funcinst) ∈ List.zip deftypes funcinsts → Spec.Funcinst_ok s funcinst deftype) →
      datainsts.length = datatypes.length →
      (∀ datainst datatype, (datainst, datatype) ∈ List.zip datainsts datatypes → Spec.Datainst_ok s datainst datatype) →
      eleminsts.length = elemtypes.length →
      (∀ eleminst elemtype, (eleminst, elemtype) ∈ List.zip eleminsts elemtypes → Spec.Eleminst_ok s eleminst elemtype) →
      (∀ structinst ∈ structinsts, Spec.Structinst_ok s structinst) →
      (∀ arrayinst ∈ arrayinsts, Spec.Arrayinst_ok s arrayinst) →
      (∀ exninst ∈ exninsts, Spec.Exninst_ok s exninst) →
      (∀ a < structinsts.length, Spec.NotImmutReachable (FieldVal.REF_STRUCT_ADDR a) s (FieldVal.REF_STRUCT_ADDR a)) →
      (∀ a_1 < arrayinsts.length, Spec.NotImmutReachable (FieldVal.REF_ARRAY_ADDR a_1) s (FieldVal.REF_ARRAY_ADDR a_1)) →
      (∀ a_2 < exninsts.length, Spec.NotImmutReachable (FieldVal.REF_EXN_ADDR a_2) s (FieldVal.REF_EXN_ADDR a_2)) →
      s = { TAGS := taginsts, GLOBALS := globalinsts, MEMS := meminsts, TABLES := tableinsts, FUNCS := funcinsts, DATAS := datainsts, ELEMS := eleminsts, STRUCTS := structinsts, ARRAYS := arrayinsts, EXNS := exninsts : Store } →
      Spec.Store_ok s

/-- `%<=%` -/
inductive Spec.Extend_taginst : TagInst → TagInst → Prop where
  | mk {jt : TagType} :
      Spec.Extend_taginst { TYPE := jt : TagInst } { TYPE := jt : TagInst }

/-- `%<=%` -/
inductive Spec.Extend_globalinst : GlobalInst → GlobalInst → Prop where
  | mk {mut? : Option Mut} {t : ValType} {val val' : Val} :
      mut? = some Mut.MUT ∨ val = val' →
      Spec.Extend_globalinst { TYPE := GlobalType.mk mut? t, VALUE := val : GlobalInst } { TYPE := GlobalType.mk mut? t, VALUE := val' : GlobalInst }

/-- `%<=%` -/
inductive Spec.Extend_meminst : MemInst → MemInst → Prop where
  | shared {at_ : AddrType} {lim : Limits} :
      Spec.Extend_meminst { TYPE := MemType.PAGE at_ lim (some Share.SHARED), BYTES := [] : MemInst } { TYPE := MemType.PAGE at_ lim (some Share.SHARED), BYTES := [] : MemInst }
  | unshared {at_ : AddrType} {n : uN 64} {m? : Option Nat} {bs : List Byte} {n' : uN 64} {b's : List Byte}
      {u? u?_1 : Option (uN 64)} :
      (m?.mapM fun m => uN.mk? 64 m) = some u? →
      (m?.mapM fun m_1 => uN.mk? 64 m_1) = some u?_1 →
      n.toNat ≤ n'.toNat →
      bs.length ≤ b's.length →
      Spec.Extend_meminst { TYPE := MemType.PAGE at_ (Limits.mk n u?) none, BYTES := bs : MemInst } { TYPE := MemType.PAGE at_ (Limits.mk n' u?_1) none, BYTES := b's : MemInst }

/-- `%<=%` -/
inductive Spec.Extend_tableinst : TableInst → TableInst → Prop where
  | mk {at_ : AddrType} {n : uN 64} {m? : Option Nat} {rt : RefType} {refs : List Ref} {n' : uN 64} {ref's : List Ref}
      {u? u?_1 : Option (uN 64)} :
      (m?.mapM fun m => uN.mk? 64 m) = some u? →
      (m?.mapM fun m_1 => uN.mk? 64 m_1) = some u?_1 →
      n.toNat ≤ n'.toNat →
      refs.length ≤ ref's.length →
      Spec.Extend_tableinst { TYPE := TableType.mk at_ (Limits.mk n u?) rt, REFS := refs : TableInst } { TYPE := TableType.mk at_ (Limits.mk n' u?_1) rt, REFS := ref's : TableInst }

/-- `%<=%` -/
inductive Spec.Extend_funcinst : FuncInst → FuncInst → Prop where
  | mk {dt : DefType} {mm : ModuleInst} {fc : FuncCode} :
      Spec.Extend_funcinst { TYPE := dt, MODULE := mm, CODE := fc : FuncInst } { TYPE := dt, MODULE := mm, CODE := fc : FuncInst }

/-- `%<=%` -/
inductive Spec.Extend_datainst : DataInst → DataInst → Prop where
  | mk {bs b's : List Byte} :
      bs = b's ∨ b's = [] →
      Spec.Extend_datainst { BYTES := bs : DataInst } { BYTES := b's : DataInst }

/-- `%<=%` -/
inductive Spec.Extend_eleminst : ElemInst → ElemInst → Prop where
  | mk {rt : RefType} {refs ref's : List Ref} :
      refs = ref's ∨ ref's = [] →
      Spec.Extend_eleminst { TYPE := rt, REFS := refs : ElemInst } { TYPE := rt, REFS := ref's : ElemInst }

/-- `%<=%` -/
inductive Spec.Extend_structinst : StructInst → StructInst → Prop where
  | mk {dt : DefType} {fvs fv's : List FieldVal} {mut?s : List (Option Mut)} {zts : List StorageType} :
      mut?s.length = zts.length →
      Spec.Expand dt (CompType.STRUCT ((List.zip mut?s zts).map fun (mut?, zt) => FieldType.mk mut? zt)) →
      fvs.length = fv's.length →
      fvs.length = mut?s.length →
      (∀ fv fv' mut?_1, (fv, fv', mut?_1) ∈ List.zip fvs (List.zip fv's mut?s) → mut?_1 = some Mut.MUT ∨ fv = fv') →
      Spec.Extend_structinst { TYPE := dt, FIELDS := fvs : StructInst } { TYPE := dt, FIELDS := fv's : StructInst }

/-- `%<=%` -/
inductive Spec.Extend_arrayinst : ArrayInst → ArrayInst → Prop where
  | mk {dt : DefType} {fvs fv's : List FieldVal} {mut? : Option Mut} {zt : StorageType} :
      Spec.Expand dt (CompType.ARRAY (FieldType.mk mut? zt)) →
      fvs.length = fv's.length →
      (∀ fv fv', (fv, fv') ∈ List.zip fvs fv's → mut? = some Mut.MUT ∨ fv = fv') →
      Spec.Extend_arrayinst { TYPE := dt, FIELDS := fvs : ArrayInst } { TYPE := dt, FIELDS := fv's : ArrayInst }

/-- `%<=%` -/
inductive Spec.Extend_exninst : ExnInst → ExnInst → Prop where
  | mk {ta : TagAddr} {vals : List Val} :
      Spec.Extend_exninst { TAG := ta, FIELDS := vals : ExnInst } { TAG := ta, FIELDS := vals : ExnInst }

/-- `%<=%` -/
inductive Spec.Extend_store : Store → Store → Prop where
  | mk {s s' : Store} :
      (∀ a < s.TAGS.length, ∃ taginst ∈ s.TAGS[a]?, s'.TAGS[a]?.isSome = true) →
      (∀ a < s.TAGS.length, ∀ taginst, s.TAGS[a]? = some taginst → ∀ taginst_1, s'.TAGS[a]? = some taginst_1 → Spec.Extend_taginst taginst taginst_1) →
      (∀ a_1 < s.GLOBALS.length, ∃ globalinst ∈ s.GLOBALS[a_1]?, s'.GLOBALS[a_1]?.isSome = true) →
      (∀ a_1 < s.GLOBALS.length, ∀ globalinst, s.GLOBALS[a_1]? = some globalinst → ∀ globalinst_1, s'.GLOBALS[a_1]? = some globalinst_1 → Spec.Extend_globalinst globalinst globalinst_1) →
      (∀ a_2 < s.MEMS.length, ∃ meminst ∈ s.MEMS[a_2]?, s'.MEMS[a_2]?.isSome = true) →
      (∀ a_2 < s.MEMS.length, ∀ meminst, s.MEMS[a_2]? = some meminst → ∀ meminst_1, s'.MEMS[a_2]? = some meminst_1 → Spec.Extend_meminst meminst meminst_1) →
      (∀ a_3 < s.TABLES.length, ∃ tableinst ∈ s.TABLES[a_3]?, s'.TABLES[a_3]?.isSome = true) →
      (∀ a_3 < s.TABLES.length, ∀ tableinst, s.TABLES[a_3]? = some tableinst → ∀ tableinst_1, s'.TABLES[a_3]? = some tableinst_1 → Spec.Extend_tableinst tableinst tableinst_1) →
      (∀ a_4 < s.FUNCS.length, ∃ funcinst ∈ s.FUNCS[a_4]?, s'.FUNCS[a_4]?.isSome = true) →
      (∀ a_4 < s.FUNCS.length, ∀ funcinst, s.FUNCS[a_4]? = some funcinst → ∀ funcinst_1, s'.FUNCS[a_4]? = some funcinst_1 → Spec.Extend_funcinst funcinst funcinst_1) →
      (∀ a_5 < s.DATAS.length, ∃ datainst ∈ s.DATAS[a_5]?, s'.DATAS[a_5]?.isSome = true) →
      (∀ a_5 < s.DATAS.length, ∀ datainst, s.DATAS[a_5]? = some datainst → ∀ datainst_1, s'.DATAS[a_5]? = some datainst_1 → Spec.Extend_datainst datainst datainst_1) →
      (∀ a_6 < s.ELEMS.length, ∃ eleminst ∈ s.ELEMS[a_6]?, s'.ELEMS[a_6]?.isSome = true) →
      (∀ a_6 < s.ELEMS.length, ∀ eleminst, s.ELEMS[a_6]? = some eleminst → ∀ eleminst_1, s'.ELEMS[a_6]? = some eleminst_1 → Spec.Extend_eleminst eleminst eleminst_1) →
      (∀ a_7 < s.STRUCTS.length, ∃ structinst ∈ s.STRUCTS[a_7]?, s'.STRUCTS[a_7]?.isSome = true) →
      (∀ a_7 < s.STRUCTS.length, ∀ structinst, s.STRUCTS[a_7]? = some structinst → ∀ structinst_1, s'.STRUCTS[a_7]? = some structinst_1 → Spec.Extend_structinst structinst structinst_1) →
      (∀ a_8 < s.ARRAYS.length, ∃ arrayinst ∈ s.ARRAYS[a_8]?, s'.ARRAYS[a_8]?.isSome = true) →
      (∀ a_8 < s.ARRAYS.length, ∀ arrayinst, s.ARRAYS[a_8]? = some arrayinst → ∀ arrayinst_1, s'.ARRAYS[a_8]? = some arrayinst_1 → Spec.Extend_arrayinst arrayinst arrayinst_1) →
      (∀ a_9 < s.EXNS.length, ∃ exninst ∈ s.EXNS[a_9]?, s'.EXNS[a_9]?.isSome = true) →
      (∀ a_9 < s.EXNS.length, ∀ exninst, s.EXNS[a_9]? = some exninst → ∀ exninst_1, s'.EXNS[a_9]? = some exninst_1 → Spec.Extend_exninst exninst exninst_1) →
      Spec.Extend_store s s'

/-- `|-%:%` -/
inductive Spec.State_ok : State → Context → Prop where
  | mk {s : Store} {f : Frame} {C : Context} :
      Spec.Store_ok s →
      Spec.Frame_ok s f C →
      Spec.State_ok (State.mk s f) C

/-- `|-%:%` -/
inductive Spec.Config_ok : Config → ResultType → Prop where
  | mk {s : Store} {f : Frame} {instrs : List Instr} {ts : List ValType} {C : Context} :
      Spec.State_ok (State.mk s f) C →
      Spec.Expr_ok2 s C instrs ts →
      Spec.Config_ok (Config.mk (State.mk s f) instrs) ts

end Wasm
