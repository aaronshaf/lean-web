import Wasm.Gen.AuxSeq

/-!
Generated from `specification/wasm-latest/1.1-syntax.values.spectec` of the WebAssembly specification. Do not edit.
-/

set_option linter.unusedVariables false

namespace Wasm

abbrev iN (N : Nat) := uN N

abbrev U8 := uN 8

abbrev U16 := uN 16

abbrev U31 := uN 31

abbrev U32 := uN 32

abbrev U64 := uN 64

abbrev S33 := sN 33

abbrev I32 := iN 32

abbrev I64 := iN 64

abbrev I128 := iN 128

def Spec.signif : Nat → Option Nat
  | 32 => some 23
  | 64 => some 52
  | _ => none

def Spec.expon : Nat → Option Nat
  | 32 => some 8
  | 64 => some 11
  | _ => none

def Spec.M (N : Nat) : Option Nat :=
  Spec.signif N

def Spec.E (N : Nat) : Option Nat :=
  Spec.expon N

abbrev Exp := Int

abbrev FNMag.NORM_ok (N : Nat) (m : Nat) (exp : Exp) : Prop :=
  ∃ n ∈ Spec.M N, m < 2 ^ n ∧ (∃ n_1 ∈ Spec.E N, 1 ≤ n_1 ∧ ((2 : Int) - ((2 ^ (n_1 - 1) : Nat) : Int) ≤ exp ∧ exp ≤ ((2 ^ (n_1 - 1) : Nat) : Int) - (1 : Int)))

abbrev FNMag.SUBNORM_ok (N : Nat) (m : Nat) : Prop :=
  ∃ n ∈ Spec.M N, m < 2 ^ n ∧ (∃ n_1 ∈ Spec.E N, 1 ≤ n_1)

abbrev FNMag.NAN_ok (N : Nat) (m : Nat) : Prop :=
  1 ≤ m ∧ (∃ n ∈ Spec.M N, m < 2 ^ n)

/-- `fNmag` -/
inductive FNMag (N : Nat) : Type where
  | NORM (m : Nat) (exp : Exp) (h : FNMag.NORM_ok N m exp)
  | SUBNORM (m : Nat) (h : FNMag.SUBNORM_ok N m)
  | INF
  | NAN (m : Nat) (h : FNMag.NAN_ok N m)
deriving DecidableEq

/-- `fN` -/
inductive fN (N : Nat) : Type where
  | POS (fNmag : FNMag N)
  | NEG (fNmag : FNMag N)
deriving DecidableEq

abbrev F32 := fN 32

abbrev F64 := fN 64

def Spec.fzero (N : Nat) : Option (fN N) :=
  if h : FNMag.SUBNORM_ok N 0 then some (fN.POS (FNMag.SUBNORM 0 h))
  else none

def Spec.fnat (N : Nat) (n : Nat) : Option (fN N) :=
  if h : FNMag.NORM_ok N n (0 : Int) then some (fN.POS (FNMag.NORM n (0 : Int) h))
  else none

def Spec.fone (N : Nat) : Option (fN N) :=
  if h : FNMag.NORM_ok N 1 (0 : Int) then some (fN.POS (FNMag.NORM 1 (0 : Int) h))
  else none

def Spec.canon_ (N : Nat) : Option Nat := do
  let n ← Spec.signif N
  if 1 ≤ n then some (2 ^ (n - 1))
  else none

abbrev vN (N : Nat) := uN N

abbrev V128 := vN 128

def Spec.utf8 (chs : List Char) : List Byte :=
  Spec.concat_ (chs.map Spec.utf8single)

abbrev Idx := U32

abbrev LaneIdx := U8

abbrev TypeIdx := Idx

abbrev FuncIdx := Idx

abbrev GlobalIdx := Idx

abbrev TableIdx := Idx

abbrev MemIdx := Idx

abbrev TagIdx := Idx

abbrev ElemIdx := Idx

abbrev DataIdx := Idx

abbrev LabelIdx := Idx

abbrev LocalIdx := Idx

abbrev FieldIdx := Idx

/-- `externidx` -/
inductive ExternIdx : Type where
  | FUNC (funcidx : FuncIdx)
  | GLOBAL (globalidx : GlobalIdx)
  | TABLE (tableidx : TableIdx)
  | MEM (memidx : MemIdx)
  | TAG (tagidx : TagIdx)
deriving DecidableEq

def Spec.funcsxx : List ExternIdx → List TypeIdx
  | [] => []
  | (ExternIdx.FUNC x) :: xxs => List.append [x] (Spec.funcsxx xxs)
  | externidx :: xxs => Spec.funcsxx xxs
termination_by structural x => x

def Spec.globalsxx : List ExternIdx → List GlobalIdx
  | [] => []
  | (ExternIdx.GLOBAL x) :: xxs => [x] ++ Spec.globalsxx xxs
  | externidx :: xxs => Spec.globalsxx xxs
termination_by structural x => x

def Spec.tablesxx : List ExternIdx → List TableIdx
  | [] => []
  | (ExternIdx.TABLE x) :: xxs => [x] ++ Spec.tablesxx xxs
  | externidx :: xxs => Spec.tablesxx xxs
termination_by structural x => x

def Spec.memsxx : List ExternIdx → List MemIdx
  | [] => []
  | (ExternIdx.MEM x) :: xxs => [x] ++ Spec.memsxx xxs
  | externidx :: xxs => Spec.memsxx xxs
termination_by structural x => x

def Spec.tagsxx : List ExternIdx → List TagIdx
  | [] => []
  | (ExternIdx.TAG x) :: xxs => [x] ++ Spec.tagsxx xxs
  | externidx :: xxs => Spec.tagsxx xxs
termination_by structural x => x

/-- `free` -/
structure Free : Type where
  TYPES : List TypeIdx
  FUNCS : List FuncIdx
  GLOBALS : List GlobalIdx
  TABLES : List TableIdx
  MEMS : List MemIdx
  ELEMS : List ElemIdx
  DATAS : List DataIdx
  LOCALS : List LocalIdx
  LABELS : List LabelIdx
  TAGS : List TagIdx
deriving DecidableEq

/-- `+++` of two `free`: field by field. -/
instance : Append Free where
  append a b := { TYPES := a.TYPES ++ b.TYPES, FUNCS := a.FUNCS ++ b.FUNCS, GLOBALS := a.GLOBALS ++ b.GLOBALS, TABLES := a.TABLES ++ b.TABLES, MEMS := a.MEMS ++ b.MEMS, ELEMS := a.ELEMS ++ b.ELEMS, DATAS := a.DATAS ++ b.DATAS, LOCALS := a.LOCALS ++ b.LOCALS, LABELS := a.LABELS ++ b.LABELS, TAGS := a.TAGS ++ b.TAGS }

def Spec.free_opt : Option Free → Free
  | none => { TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] : Free }
  | some free => free

def Spec.free_list : List Free → Free
  | [] => { TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] : Free }
  | free :: free's => free ++ Spec.free_list free's
termination_by structural x => x

def Spec.free_typeidx (typeidx : TypeIdx) : Free :=
  { TYPES := [typeidx], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] : Free }

def Spec.free_funcidx (funcidx : FuncIdx) : Free :=
  { TYPES := [], FUNCS := [funcidx], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] : Free }

def Spec.free_globalidx (globalidx : GlobalIdx) : Free :=
  { TYPES := [], FUNCS := [], GLOBALS := [globalidx], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] : Free }

def Spec.free_tableidx (tableidx : TableIdx) : Free :=
  { TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [tableidx], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] : Free }

def Spec.free_memidx (memidx : MemIdx) : Free :=
  { TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [memidx], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] : Free }

def Spec.free_elemidx (elemidx : ElemIdx) : Free :=
  { TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [elemidx], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] : Free }

def Spec.free_dataidx (dataidx : DataIdx) : Free :=
  { TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [dataidx], LOCALS := [], LABELS := [], TAGS := [] : Free }

def Spec.free_localidx (localidx : LocalIdx) : Free :=
  { TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [localidx], LABELS := [], TAGS := [] : Free }

def Spec.free_labelidx (labelidx : LabelIdx) : Free :=
  { TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [labelidx], TAGS := [] : Free }

def Spec.free_tagidx (tagidx : TagIdx) : Free :=
  { TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [tagidx] : Free }

def Spec.free_externidx : ExternIdx → Free
  | ExternIdx.FUNC funcidx => Spec.free_funcidx funcidx
  | ExternIdx.GLOBAL globalidx => Spec.free_globalidx globalidx
  | ExternIdx.TABLE tableidx => Spec.free_tableidx tableidx
  | ExternIdx.MEM memidx => Spec.free_memidx memidx
  | ExternIdx.TAG tagidx => Spec.free_tagidx tagidx

end Wasm
