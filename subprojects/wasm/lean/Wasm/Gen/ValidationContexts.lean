import Wasm.Gen.SyntaxModules

/-!
Generated from `specification/wasm-latest/2.0-validation.contexts.spectec` of the WebAssembly specification. Do not edit.
-/

set_option linter.unusedVariables false

namespace Wasm

/-- `init` -/
inductive Init : Type where
  | SET
  | UNSET
deriving DecidableEq

/-- `localtype` -/
structure LocalType : Type where
  mk ::
  init : Init
  valtype : ValType
deriving DecidableEq

/-- `instrtype` -/
structure InstrType : Type where
  mk ::
  resulttype : ResultType
  localidxs : List LocalIdx
  resulttype_2 : ResultType
deriving DecidableEq

/-- `context` -/
structure Context : Type where
  TYPES : List DefType
  TAGS : List TagType
  GLOBALS : List GlobalType
  MEMS : List MemType
  TABLES : List TableType
  FUNCS : List DefType
  DATAS : List DataType
  ELEMS : List ElemType
  LOCALS : List LocalType
  LABELS : List ResultType
  RETURN : Option ResultType
  REFS : List FuncIdx
  CATCHES : List Nat
  RECS : List SubType
deriving DecidableEq

def Spec.with_locals : Context → List LocalIdx → List LocalType → Option Context
  | C, [], [] => some C
  | C, x_1 :: xs, lct_1 :: lcts =>
    if x_1.toNat < C.LOCALS.length then Spec.with_locals { C with LOCALS := C.LOCALS.set x_1.toNat lct_1 } xs lcts
    else none
  | _, _, _ => none
termination_by structural _ x => x

def Spec.clos_deftypes_rev : List DefType → Option (List DefType)
  | [] => some []
  | dt_n :: dts => do
    let deftypes ← Spec.clos_deftypes_rev dts
    let deftype ← Spec.subst_all_deftype dt_n (deftypes.map DefType.toTypeUse)
    some (deftypes ++ [deftype])
termination_by structural x => x

def Spec.clos_deftypes (xs : List DefType) : Option (List DefType) := Spec.clos_deftypes_rev xs.reverse

def Spec.clos_valtype (C : Context) (t : ValType) : Option ValType := do
  let deftypes ← Spec.clos_deftypes C.TYPES
  Spec.subst_all_valtype t (deftypes.map DefType.toTypeUse)

def Spec.clos_deftype (C : Context) (dt : DefType) : Option DefType := do
  let deftypes ← Spec.clos_deftypes C.TYPES
  Spec.subst_all_deftype dt (deftypes.map DefType.toTypeUse)

def Spec.clos_tagtype (C : Context) (jt : TagType) : Option TagType := do
  let deftypes ← Spec.clos_deftypes C.TYPES
  Spec.subst_all_tagtype jt (deftypes.map DefType.toTypeUse)

def Spec.clos_externtype (C : Context) (xt : ExternType) : Option ExternType := do
  let deftypes ← Spec.clos_deftypes C.TYPES
  Spec.subst_all_externtype xt (deftypes.map DefType.toTypeUse)

def Spec.clos_moduletype (C : Context) (mmt : ModuleType) : Option ModuleType := do
  let deftypes ← Spec.clos_deftypes C.TYPES
  Spec.subst_all_moduletype mmt (deftypes.map DefType.toTypeUse)

end Wasm
