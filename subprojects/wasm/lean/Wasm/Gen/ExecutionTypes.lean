import Wasm.Gen.ExecutionValues

/-!
Generated from `specification/wasm-latest/4.2-execution.types.spectec` of the WebAssembly specification. Do not edit.
-/

set_option linter.unusedVariables false

namespace Wasm

def Spec.inst_valtype (moduleinst : ModuleInst) (t : ValType) : Option ValType :=
  Spec.subst_all_valtype t (moduleinst.TYPES.map DefType.toTypeUse)

def Spec.inst_reftype (moduleinst : ModuleInst) (rt : RefType) : Option RefType :=
  Spec.subst_all_reftype rt (moduleinst.TYPES.map DefType.toTypeUse)

def Spec.inst_globaltype (moduleinst : ModuleInst) (gt : GlobalType) : Option GlobalType :=
  Spec.subst_all_globaltype gt (moduleinst.TYPES.map DefType.toTypeUse)

def Spec.inst_memtype (moduleinst : ModuleInst) (mt : MemType) : Option MemType :=
  Spec.subst_all_memtype mt (moduleinst.TYPES.map DefType.toTypeUse)

def Spec.inst_tabletype (moduleinst : ModuleInst) (tt : TableType) : Option TableType :=
  Spec.subst_all_tabletype tt (moduleinst.TYPES.map DefType.toTypeUse)

end Wasm
