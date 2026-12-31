import Wasm.Gen.ValidationInstructions

/-!
Generated from `specification/wasm-latest/2.4-validation.modules.spectec` of the WebAssembly specification. Do not edit.
-/

set_option linter.unusedVariables false

namespace Wasm

/-- `%|-%:%` -/
inductive Spec.Type_ok : Context → TypeDef → List DefType → Prop where
  | mk {C : Context} {rectype : RecType} {dts : List DefType} {x : Idx} :
      x.toNat = C.TYPES.length →
      Spec.rolldt x rectype = some dts →
      Spec.Rectype_ok { C with TYPES := C.TYPES ++ dts } rectype (OkTypeIdx.OK x) →
      Spec.Type_ok C (TypeDef.TYPE rectype) dts

/-- `%|-%:%` -/
inductive Spec.Tag_ok : Context → Tag → TagType → Prop where
  | mk {C : Context} {tagtype tagtype_1 : TagType} :
      Spec.clos_tagtype C tagtype = some tagtype_1 →
      Spec.Tagtype_ok C tagtype →
      Spec.Tag_ok C (Tag.TAG tagtype) tagtype_1

/-- `%|-%:%` -/
inductive Spec.Mem_ok : Context → Mem → MemType → Prop where
  | mk {C : Context} {memtype : MemType} :
      Spec.Memtype_ok C memtype →
      Spec.Mem_ok C (Mem.MEMORY memtype) memtype

/-- `%|-%:OK` -/
inductive Spec.Start_ok : Context → Start → Prop where
  | mk {C : Context} {x : Idx} {deftype : DefType} :
      C.FUNCS[x.toNat]? = some deftype →
      Spec.Expand deftype (CompType.FUNC [] []) →
      Spec.Start_ok C (Start.START x)

/-- `%|-%:%` -/
inductive Spec.Import_ok : Context → Import → ExternType → Prop where
  | mk {C : Context} {name_1 name_2 : Name} {xt externtype : ExternType} :
      Spec.clos_externtype C xt = some externtype →
      Spec.Externtype_ok C xt →
      Spec.Import_ok C (Import.IMPORT name_1 name_2 xt) externtype

/-- `%|-%:%` -/
inductive Spec.Externidx_ok : Context → ExternIdx → ExternType → Prop where
  | tag {C : Context} {x : Idx} {jt : TagType} :
      C.TAGS[x.toNat]? = some jt →
      Spec.Externidx_ok C (ExternIdx.TAG x) (ExternType.TAG jt)
  | global_ {C : Context} {x : Idx} {gt : GlobalType} :
      C.GLOBALS[x.toNat]? = some gt →
      Spec.Externidx_ok C (ExternIdx.GLOBAL x) (ExternType.GLOBAL gt)
  | mem {C : Context} {x : Idx} {mt : MemType} :
      C.MEMS[x.toNat]? = some mt →
      Spec.Externidx_ok C (ExternIdx.MEM x) (ExternType.MEM mt)
  | table {C : Context} {x : Idx} {tt : TableType} :
      C.TABLES[x.toNat]? = some tt →
      Spec.Externidx_ok C (ExternIdx.TABLE x) (ExternType.TABLE tt)
  | func {C : Context} {x : Idx} {dt : DefType} :
      C.FUNCS[x.toNat]? = some dt →
      Spec.Externidx_ok C (ExternIdx.FUNC x) (ExternType.FUNC dt.toTypeUse)

/-- `%|-%:%%` -/
inductive Spec.Export_ok : Context → Export → Name → ExternType → Prop where
  | mk {C : Context} {name : Name} {externidx : ExternIdx} {xt : ExternType} :
      Spec.Externidx_ok C externidx xt →
      Spec.Export_ok C (Export.EXPORT name externidx) name xt

/-- `%|-%:%` -/
inductive Spec.Types_ok : Context → List TypeDef → List DefType → Prop where
  | empty {C : Context} :
      Spec.Types_ok C [] []
  | cons {C : Context} {type_1 : TypeDef} {types : List TypeDef} {dt_1s dts : List DefType} :
      Spec.Type_ok C type_1 dt_1s →
      Spec.Types_ok { C with TYPES := C.TYPES ++ dt_1s } types dts →
      Spec.Types_ok C ([type_1] ++ types) (dt_1s ++ dts)

end Wasm
