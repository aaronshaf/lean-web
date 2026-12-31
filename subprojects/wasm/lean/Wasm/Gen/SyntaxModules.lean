import Wasm.Gen.SyntaxInstructions

/-!
Generated from `specification/wasm-latest/1.4-syntax.modules.spectec` of the WebAssembly specification. Do not edit.
-/

set_option linter.unusedVariables false

namespace Wasm

/-- `type` -/
structure TypeDef : Type where
  TYPE ::
  rectype : RecType
deriving DecidableEq

/-- `tag` -/
structure Tag : Type where
  TAG ::
  tagtype : TagType
deriving DecidableEq

/-- `mem` -/
structure Mem : Type where
  MEMORY ::
  memtype : MemType
deriving DecidableEq

/-- `local` -/
structure Local : Type where
  LOCAL ::
  valtype : ValType
deriving DecidableEq

/-- `start` -/
structure Start : Type where
  START ::
  funcidx : FuncIdx
deriving DecidableEq

/-- `import` -/
structure Import : Type where
  IMPORT ::
  name : Name
  name_2 : Name
  externtype : ExternType
deriving DecidableEq

/-- `export` -/
structure Export : Type where
  EXPORT ::
  name : Name
  externidx : ExternIdx
deriving DecidableEq

def Spec.free_type : TypeDef → Free
  | TypeDef.TYPE rectype => Spec.free_rectype rectype

def Spec.free_tag : Tag → Free
  | Tag.TAG tagtype => Spec.free_tagtype tagtype

def Spec.free_mem : Mem → Free
  | Mem.MEMORY memtype => Spec.free_memtype memtype

def Spec.free_local : Local → Free
  | Local.LOCAL t => Spec.free_valtype t

def Spec.free_start : Start → Free
  | Start.START funcidx => Spec.free_funcidx funcidx

def Spec.free_import : Import → Free
  | Import.IMPORT name_1 name_2 externtype => Spec.free_externtype externtype

def Spec.free_export : Export → Free
  | Export.EXPORT name externidx => Spec.free_externidx externidx

end Wasm
