import Wasm.Gen.SyntaxValues

/-!
Generated from `specification/wasm-latest/1.2-syntax.types.spectec` of the WebAssembly specification. Do not edit.
-/

set_option linter.unusedVariables false

namespace Wasm

/-- `null` -/
structure Null : Type where
  NULL ::
deriving DecidableEq

/-- `addrtype` -/
inductive AddrType : Type where
  | I32
  | I64
deriving DecidableEq

/-- `numtype` -/
inductive NumType : Type where
  | I32
  | I64
  | F32
  | F64
deriving DecidableEq

def AddrType.toNumType : AddrType → NumType
  | AddrType.I32 => NumType.I32
  | AddrType.I64 => NumType.I64

/-- `vectype` -/
structure VecType : Type where
  V128 ::
deriving DecidableEq

/-- `consttype` -/
inductive ConstType : Type where
  | I32
  | I64
  | F32
  | F64
  | V128
deriving DecidableEq

def NumType.toConstType : NumType → ConstType
  | NumType.I32 => ConstType.I32
  | NumType.I64 => ConstType.I64
  | NumType.F32 => ConstType.F32
  | NumType.F64 => ConstType.F64

/-- `absheaptype` -/
inductive AbsHeapType : Type where
  | ANY
  | EQ
  | I31
  | STRUCT
  | ARRAY
  | NONE
  | FUNC
  | NOFUNC
  | EXN
  | NOEXN
  | EXTERN
  | NOEXTERN
  | BOT
deriving DecidableEq

/-- `mut` -/
structure Mut : Type where
  MUT ::
deriving DecidableEq

/-- `final` -/
structure Final : Type where
  FINAL ::
deriving DecidableEq

mutual
/-- `typeuse` -/
inductive TypeUse : Type where
  | IDX (typeidx : TypeIdx)
  | DEF (rectype : RecType) (n : Nat)
  | REC (n : Nat)

/-- `heaptype` -/
inductive HeapType : Type where
  | ANY
  | EQ
  | I31
  | STRUCT
  | ARRAY
  | NONE
  | FUNC
  | NOFUNC
  | EXN
  | NOEXN
  | EXTERN
  | NOEXTERN
  | BOT
  | IDX (typeidx : TypeIdx)
  | DEF (rectype : RecType) (n : Nat)
  | REC (n : Nat)

/-- `valtype` -/
inductive ValType : Type where
  | I32
  | I64
  | F32
  | F64
  | V128
  | REF (null? : Option Null) (heaptype : HeapType)
  | BOT

/-- `storagetype` -/
inductive StorageType : Type where
  | I32
  | I64
  | F32
  | F64
  | V128
  | REF (null? : Option Null) (heaptype : HeapType)
  | BOT
  | I8
  | I16

/-- `fieldtype` -/
inductive FieldType : Type where
  | mk (mut? : Option Mut) (storagetype : StorageType)

/-- `comptype` -/
inductive CompType : Type where
  | STRUCT (fieldtypes : List FieldType)
  | ARRAY (fieldtype : FieldType)
  | FUNC (resulttype : List ValType) (resulttype_2 : List ValType)

/-- `subtype` -/
inductive SubType : Type where
  | SUB (final? : Option Final) (typeuses : List TypeUse) (comptype : CompType)

/-- `rectype` -/
inductive RecType : Type where
  | REC (subtypes : List SubType)
end

abbrev ResultType := List ValType

mutual
def TypeUse.beq : TypeUse → TypeUse → Bool
  | TypeUse.IDX a1, TypeUse.IDX b1 => a1 == b1
  | TypeUse.DEF a1 a2, TypeUse.DEF b1 b2 => RecType.beq a1 b1 && a2 == b2
  | TypeUse.REC a1, TypeUse.REC b1 => a1 == b1
  | _, _ => false
termination_by structural x => x

def HeapType.beq : HeapType → HeapType → Bool
  | HeapType.ANY, HeapType.ANY => true
  | HeapType.EQ, HeapType.EQ => true
  | HeapType.I31, HeapType.I31 => true
  | HeapType.STRUCT, HeapType.STRUCT => true
  | HeapType.ARRAY, HeapType.ARRAY => true
  | HeapType.NONE, HeapType.NONE => true
  | HeapType.FUNC, HeapType.FUNC => true
  | HeapType.NOFUNC, HeapType.NOFUNC => true
  | HeapType.EXN, HeapType.EXN => true
  | HeapType.NOEXN, HeapType.NOEXN => true
  | HeapType.EXTERN, HeapType.EXTERN => true
  | HeapType.NOEXTERN, HeapType.NOEXTERN => true
  | HeapType.BOT, HeapType.BOT => true
  | HeapType.IDX a1, HeapType.IDX b1 => a1 == b1
  | HeapType.DEF a1 a2, HeapType.DEF b1 b2 => RecType.beq a1 b1 && a2 == b2
  | HeapType.REC a1, HeapType.REC b1 => a1 == b1
  | _, _ => false
termination_by structural x => x

def ValType.beq : ValType → ValType → Bool
  | ValType.I32, ValType.I32 => true
  | ValType.I64, ValType.I64 => true
  | ValType.F32, ValType.F32 => true
  | ValType.F64, ValType.F64 => true
  | ValType.V128, ValType.V128 => true
  | ValType.REF a1 a2, ValType.REF b1 b2 => a1 == b1 && HeapType.beq a2 b2
  | ValType.BOT, ValType.BOT => true
  | _, _ => false
termination_by structural x => x

def StorageType.beq : StorageType → StorageType → Bool
  | StorageType.I32, StorageType.I32 => true
  | StorageType.I64, StorageType.I64 => true
  | StorageType.F32, StorageType.F32 => true
  | StorageType.F64, StorageType.F64 => true
  | StorageType.V128, StorageType.V128 => true
  | StorageType.REF a1 a2, StorageType.REF b1 b2 => a1 == b1 && HeapType.beq a2 b2
  | StorageType.BOT, StorageType.BOT => true
  | StorageType.I8, StorageType.I8 => true
  | StorageType.I16, StorageType.I16 => true
  | _, _ => false
termination_by structural x => x

def FieldType.beq : FieldType → FieldType → Bool
  | FieldType.mk a1 a2, FieldType.mk b1 b2 => a1 == b1 && StorageType.beq a2 b2
termination_by structural x => x

def CompType.beq : CompType → CompType → Bool
  | CompType.STRUCT a1, CompType.STRUCT b1 => FieldType.beqs a1 b1
  | CompType.ARRAY a1, CompType.ARRAY b1 => FieldType.beq a1 b1
  | CompType.FUNC a1 a2, CompType.FUNC b1 b2 => ValType.beqs a1 b1 && ValType.beqs a2 b2
  | _, _ => false
termination_by structural x => x

def SubType.beq : SubType → SubType → Bool
  | SubType.SUB a1 a2 a3, SubType.SUB b1 b2 b3 => a1 == b1 && TypeUse.beqs a2 b2 && CompType.beq a3 b3
termination_by structural x => x

def RecType.beq : RecType → RecType → Bool
  | RecType.REC a1, RecType.REC b1 => SubType.beqs a1 b1
termination_by structural x => x

def FieldType.beqs : List FieldType → List FieldType → Bool
  | [], [] => true
  | a :: as, b :: bs => FieldType.beq a b && FieldType.beqs as bs
  | _, _ => false
termination_by structural x => x

def SubType.beqs : List SubType → List SubType → Bool
  | [], [] => true
  | a :: as, b :: bs => SubType.beq a b && SubType.beqs as bs
  | _, _ => false
termination_by structural x => x

def TypeUse.beqs : List TypeUse → List TypeUse → Bool
  | [], [] => true
  | a :: as, b :: bs => TypeUse.beq a b && TypeUse.beqs as bs
  | _, _ => false
termination_by structural x => x

def ValType.beqs : List ValType → List ValType → Bool
  | [], [] => true
  | a :: as, b :: bs => ValType.beq a b && ValType.beqs as bs
  | _, _ => false
termination_by structural x => x
end

mutual
theorem TypeUse.beq_iff : (a b : TypeUse) → (TypeUse.beq a b = true ↔ a = b)
  | TypeUse.IDX a1, b => by cases b <;> simp [TypeUse.beq]
  | TypeUse.DEF a1 a2, b => by cases b <;> simp [TypeUse.beq, RecType.beq_iff a1]
  | TypeUse.REC a1, b => by cases b <;> simp [TypeUse.beq]

theorem HeapType.beq_iff : (a b : HeapType) → (HeapType.beq a b = true ↔ a = b)
  | HeapType.ANY, b => by cases b <;> simp [HeapType.beq]
  | HeapType.EQ, b => by cases b <;> simp [HeapType.beq]
  | HeapType.I31, b => by cases b <;> simp [HeapType.beq]
  | HeapType.STRUCT, b => by cases b <;> simp [HeapType.beq]
  | HeapType.ARRAY, b => by cases b <;> simp [HeapType.beq]
  | HeapType.NONE, b => by cases b <;> simp [HeapType.beq]
  | HeapType.FUNC, b => by cases b <;> simp [HeapType.beq]
  | HeapType.NOFUNC, b => by cases b <;> simp [HeapType.beq]
  | HeapType.EXN, b => by cases b <;> simp [HeapType.beq]
  | HeapType.NOEXN, b => by cases b <;> simp [HeapType.beq]
  | HeapType.EXTERN, b => by cases b <;> simp [HeapType.beq]
  | HeapType.NOEXTERN, b => by cases b <;> simp [HeapType.beq]
  | HeapType.BOT, b => by cases b <;> simp [HeapType.beq]
  | HeapType.IDX a1, b => by cases b <;> simp [HeapType.beq]
  | HeapType.DEF a1 a2, b => by cases b <;> simp [HeapType.beq, RecType.beq_iff a1]
  | HeapType.REC a1, b => by cases b <;> simp [HeapType.beq]

theorem ValType.beq_iff : (a b : ValType) → (ValType.beq a b = true ↔ a = b)
  | ValType.I32, b => by cases b <;> simp [ValType.beq]
  | ValType.I64, b => by cases b <;> simp [ValType.beq]
  | ValType.F32, b => by cases b <;> simp [ValType.beq]
  | ValType.F64, b => by cases b <;> simp [ValType.beq]
  | ValType.V128, b => by cases b <;> simp [ValType.beq]
  | ValType.REF a1 a2, b => by cases b <;> simp [ValType.beq, HeapType.beq_iff a2]
  | ValType.BOT, b => by cases b <;> simp [ValType.beq]

theorem StorageType.beq_iff : (a b : StorageType) → (StorageType.beq a b = true ↔ a = b)
  | StorageType.I32, b => by cases b <;> simp [StorageType.beq]
  | StorageType.I64, b => by cases b <;> simp [StorageType.beq]
  | StorageType.F32, b => by cases b <;> simp [StorageType.beq]
  | StorageType.F64, b => by cases b <;> simp [StorageType.beq]
  | StorageType.V128, b => by cases b <;> simp [StorageType.beq]
  | StorageType.REF a1 a2, b => by cases b <;> simp [StorageType.beq, HeapType.beq_iff a2]
  | StorageType.BOT, b => by cases b <;> simp [StorageType.beq]
  | StorageType.I8, b => by cases b <;> simp [StorageType.beq]
  | StorageType.I16, b => by cases b <;> simp [StorageType.beq]

theorem FieldType.beq_iff : (a b : FieldType) → (FieldType.beq a b = true ↔ a = b)
  | FieldType.mk a1 a2, b => by cases b <;> simp [FieldType.beq, StorageType.beq_iff a2]

theorem CompType.beq_iff : (a b : CompType) → (CompType.beq a b = true ↔ a = b)
  | CompType.STRUCT a1, b => by cases b <;> simp [CompType.beq, FieldType.beqs_iff a1]
  | CompType.ARRAY a1, b => by cases b <;> simp [CompType.beq, FieldType.beq_iff a1]
  | CompType.FUNC a1 a2, b => by cases b <;> simp [CompType.beq, ValType.beqs_iff a1, ValType.beqs_iff a2]

theorem SubType.beq_iff : (a b : SubType) → (SubType.beq a b = true ↔ a = b)
  | SubType.SUB a1 a2 a3, b => by cases b <;> simp [SubType.beq, TypeUse.beqs_iff a2, CompType.beq_iff a3, and_assoc]

theorem RecType.beq_iff : (a b : RecType) → (RecType.beq a b = true ↔ a = b)
  | RecType.REC a1, b => by cases b <;> simp [RecType.beq, SubType.beqs_iff a1]

theorem FieldType.beqs_iff : (as bs : List FieldType) → (FieldType.beqs as bs = true ↔ as = bs)
  | [], bs => by cases bs <;> simp [FieldType.beqs]
  | a :: as, bs => by cases bs <;> simp [FieldType.beqs, FieldType.beq_iff a, FieldType.beqs_iff as]

theorem SubType.beqs_iff : (as bs : List SubType) → (SubType.beqs as bs = true ↔ as = bs)
  | [], bs => by cases bs <;> simp [SubType.beqs]
  | a :: as, bs => by cases bs <;> simp [SubType.beqs, SubType.beq_iff a, SubType.beqs_iff as]

theorem TypeUse.beqs_iff : (as bs : List TypeUse) → (TypeUse.beqs as bs = true ↔ as = bs)
  | [], bs => by cases bs <;> simp [TypeUse.beqs]
  | a :: as, bs => by cases bs <;> simp [TypeUse.beqs, TypeUse.beq_iff a, TypeUse.beqs_iff as]

theorem ValType.beqs_iff : (as bs : List ValType) → (ValType.beqs as bs = true ↔ as = bs)
  | [], bs => by cases bs <;> simp [ValType.beqs]
  | a :: as, bs => by cases bs <;> simp [ValType.beqs, ValType.beq_iff a, ValType.beqs_iff as]
end

instance : DecidableEq TypeUse := fun a b => decidable_of_iff _ (TypeUse.beq_iff a b)

instance : DecidableEq HeapType := fun a b => decidable_of_iff _ (HeapType.beq_iff a b)

instance : DecidableEq ValType := fun a b => decidable_of_iff _ (ValType.beq_iff a b)

instance : DecidableEq StorageType := fun a b => decidable_of_iff _ (StorageType.beq_iff a b)

instance : DecidableEq FieldType := fun a b => decidable_of_iff _ (FieldType.beq_iff a b)

instance : DecidableEq CompType := fun a b => decidable_of_iff _ (CompType.beq_iff a b)

instance : DecidableEq SubType := fun a b => decidable_of_iff _ (SubType.beq_iff a b)

instance : DecidableEq RecType := fun a b => decidable_of_iff _ (RecType.beq_iff a b)

def TypeUse.toHeapType : TypeUse → HeapType
  | TypeUse.IDX typeidx => HeapType.IDX typeidx
  | TypeUse.DEF rectype n => HeapType.DEF rectype n
  | TypeUse.REC n => HeapType.REC n

def NumType.toValType : NumType → ValType
  | NumType.I32 => ValType.I32
  | NumType.I64 => ValType.I64
  | NumType.F32 => ValType.F32
  | NumType.F64 => ValType.F64

def VecType.toValType : VecType → ValType
  | VecType.V128 => ValType.V128

def ValType.toStorageType : ValType → StorageType
  | ValType.I32 => StorageType.I32
  | ValType.I64 => StorageType.I64
  | ValType.F32 => StorageType.F32
  | ValType.F64 => StorageType.F64
  | ValType.V128 => StorageType.V128
  | ValType.REF null? heaptype => StorageType.REF null? heaptype
  | ValType.BOT => StorageType.BOT

def ConstType.toStorageType : ConstType → StorageType
  | ConstType.I32 => StorageType.I32
  | ConstType.I64 => StorageType.I64
  | ConstType.F32 => StorageType.F32
  | ConstType.F64 => StorageType.F64
  | ConstType.V128 => StorageType.V128

def AbsHeapType.toHeapType : AbsHeapType → HeapType
  | AbsHeapType.ANY => HeapType.ANY
  | AbsHeapType.EQ => HeapType.EQ
  | AbsHeapType.I31 => HeapType.I31
  | AbsHeapType.STRUCT => HeapType.STRUCT
  | AbsHeapType.ARRAY => HeapType.ARRAY
  | AbsHeapType.NONE => HeapType.NONE
  | AbsHeapType.FUNC => HeapType.FUNC
  | AbsHeapType.NOFUNC => HeapType.NOFUNC
  | AbsHeapType.EXN => HeapType.EXN
  | AbsHeapType.NOEXN => HeapType.NOEXN
  | AbsHeapType.EXTERN => HeapType.EXTERN
  | AbsHeapType.NOEXTERN => HeapType.NOEXTERN
  | AbsHeapType.BOT => HeapType.BOT

def AddrType.toValType : AddrType → ValType
  | AddrType.I32 => ValType.I32
  | AddrType.I64 => ValType.I64

/-- `deftype` -/
structure DefType : Type where
  DEF ::
  rectype : RecType
  n : Nat
deriving DecidableEq

def DefType.toTypeUse : DefType → TypeUse
  | DefType.DEF rectype n => TypeUse.DEF rectype n

def DefType.toHeapType : DefType → HeapType
  | DefType.DEF rectype n => HeapType.DEF rectype n

/-- `typevar` -/
inductive TypeVar : Type where
  | IDX (typeidx : TypeIdx)
  | REC (n : Nat)
deriving DecidableEq

def TypeVar.toTypeUse : TypeVar → TypeUse
  | TypeVar.IDX typeidx => TypeUse.IDX typeidx
  | TypeVar.REC n => TypeUse.REC n

/-- `reftype` -/
structure RefType : Type where
  REF ::
  null? : Option Null
  heaptype : HeapType
deriving DecidableEq

def RefType.toValType : RefType → ValType
  | RefType.REF null? heaptype => ValType.REF null? heaptype

def RefType.toStorageType : RefType → StorageType
  | RefType.REF null? heaptype => StorageType.REF null? heaptype

abbrev Inn := AddrType

/-- `Fnn` -/
inductive Fnn : Type where
  | F32
  | F64
deriving DecidableEq

def Fnn.toNumType : Fnn → NumType
  | Fnn.F32 => NumType.F32
  | Fnn.F64 => NumType.F64

abbrev Vnn := VecType

abbrev Cnn := ConstType

def Spec.ANYREF : RefType :=
  RefType.REF (some Null.NULL) HeapType.ANY

def Spec.EQREF : RefType :=
  RefType.REF (some Null.NULL) HeapType.EQ

def Spec.I31REF : RefType :=
  RefType.REF (some Null.NULL) HeapType.I31

def Spec.STRUCTREF : RefType :=
  RefType.REF (some Null.NULL) HeapType.STRUCT

def Spec.ARRAYREF : RefType :=
  RefType.REF (some Null.NULL) HeapType.ARRAY

def Spec.FUNCREF : RefType :=
  RefType.REF (some Null.NULL) HeapType.FUNC

def Spec.EXNREF : RefType :=
  RefType.REF (some Null.NULL) HeapType.EXN

def Spec.EXTERNREF : RefType :=
  RefType.REF (some Null.NULL) HeapType.EXTERN

def Spec.NULLREF : RefType :=
  RefType.REF (some Null.NULL) HeapType.NONE

def Spec.NULLFUNCREF : RefType :=
  RefType.REF (some Null.NULL) HeapType.NOFUNC

def Spec.NULLEXNREF : RefType :=
  RefType.REF (some Null.NULL) HeapType.NOEXN

def Spec.NULLEXTERNREF : RefType :=
  RefType.REF (some Null.NULL) HeapType.NOEXTERN

/-- `packtype` -/
inductive PackType : Type where
  | I8
  | I16
deriving DecidableEq

def PackType.toStorageType : PackType → StorageType
  | PackType.I8 => StorageType.I8
  | PackType.I16 => StorageType.I16

/-- `lanetype` -/
inductive LaneType : Type where
  | I32
  | I64
  | F32
  | F64
  | I8
  | I16
deriving DecidableEq

def AddrType.toLaneType : AddrType → LaneType
  | AddrType.I32 => LaneType.I32
  | AddrType.I64 => LaneType.I64

def NumType.toLaneType : NumType → LaneType
  | NumType.I32 => LaneType.I32
  | NumType.I64 => LaneType.I64
  | NumType.F32 => LaneType.F32
  | NumType.F64 => LaneType.F64

def PackType.toLaneType : PackType → LaneType
  | PackType.I8 => LaneType.I8
  | PackType.I16 => LaneType.I16

abbrev Pnn := PackType

/-- `Jnn` -/
inductive Jnn : Type where
  | I32
  | I64
  | I8
  | I16
deriving DecidableEq

def Jnn.toLaneType : Jnn → LaneType
  | Jnn.I32 => LaneType.I32
  | Jnn.I64 => LaneType.I64
  | Jnn.I8 => LaneType.I8
  | Jnn.I16 => LaneType.I16

def AddrType.toJnn : AddrType → Jnn
  | AddrType.I32 => Jnn.I32
  | AddrType.I64 => Jnn.I64

def LaneType.toJnn? : LaneType → Option Jnn
  | LaneType.I32 => some Jnn.I32
  | LaneType.I64 => some Jnn.I64
  | LaneType.I8 => some Jnn.I8
  | LaneType.I16 => some Jnn.I16
  | _ => none

abbrev Lnn := LaneType

/-- `limits` -/
structure Limits : Type where
  mk ::
  u64 : U64
  u64? : Option U64
deriving DecidableEq

abbrev TagType := TypeUse

/-- `globaltype` -/
structure GlobalType : Type where
  mk ::
  mut? : Option Mut
  valtype : ValType
deriving DecidableEq

/-- `share` -/
structure Share : Type where
  SHARED ::
deriving DecidableEq

/-- `memtype` -/
structure MemType : Type where
  PAGE ::
  addrtype : AddrType
  limits : Limits
  share? : Option Share
deriving DecidableEq

/-- `tabletype` -/
structure TableType : Type where
  mk ::
  addrtype : AddrType
  limits : Limits
  reftype : RefType
deriving DecidableEq

/-- `datatype` -/
structure DataType : Type where
  OK ::
deriving DecidableEq

abbrev ElemType := RefType

/-- `externtype` -/
inductive ExternType : Type where
  | TAG (tagtype : TagType)
  | GLOBAL (globaltype : GlobalType)
  | MEM (memtype : MemType)
  | TABLE (tabletype : TableType)
  | FUNC (typeuse : TypeUse)
deriving DecidableEq

/-- `moduletype` -/
structure ModuleType : Type where
  mk ::
  externtypes : List ExternType
  externtypes_2 : List ExternType
deriving DecidableEq

def Spec.IN : Nat → Option Inn
  | 32 => some AddrType.I32
  | 64 => some AddrType.I64
  | _ => none

def Spec.FN : Nat → Option Fnn
  | 32 => some Fnn.F32
  | 64 => some Fnn.F64
  | _ => none

def Spec.JN : Nat → Option Jnn
  | 8 => some Jnn.I8
  | 16 => some Jnn.I16
  | 32 => some Jnn.I32
  | 64 => some Jnn.I64
  | _ => none

def Spec.size : NumType → Nat
  | NumType.I32 => 32
  | NumType.I64 => 64
  | NumType.F32 => 32
  | NumType.F64 => 64

def Spec.vsize : VecType → Nat
  | VecType.V128 => 128

def Spec.psize : PackType → Nat
  | PackType.I8 => 8
  | PackType.I16 => 16

def Spec.lsize : LaneType → Nat
  | LaneType.I32 => Spec.size NumType.I32
  | LaneType.I64 => Spec.size NumType.I64
  | LaneType.F32 => Spec.size NumType.F32
  | LaneType.F64 => Spec.size NumType.F64
  | LaneType.I8 => Spec.psize PackType.I8
  | LaneType.I16 => Spec.psize PackType.I16

def Spec.zsize : StorageType → Option Nat
  | StorageType.I32 => some (Spec.size NumType.I32)
  | StorageType.I64 => some (Spec.size NumType.I64)
  | StorageType.F32 => some (Spec.size NumType.F32)
  | StorageType.F64 => some (Spec.size NumType.F64)
  | StorageType.V128 => some (Spec.vsize VecType.V128)
  | StorageType.I8 => some (Spec.psize PackType.I8)
  | StorageType.I16 => some (Spec.psize PackType.I16)
  | _ => none

def Spec.isize (inn : Inn) : Nat :=
  Spec.size inn.toNumType

def Spec.jsize (jnn : Jnn) : Nat :=
  Spec.lsize jnn.toLaneType

def Spec.fsize (fnn : Fnn) : Nat :=
  Spec.size fnn.toNumType

def Spec.inv_isize : Nat → Option Inn
  | 32 => some AddrType.I32
  | 64 => some AddrType.I64
  | _ => none

def Spec.inv_jsize : Nat → Option Jnn
  | 8 => some Jnn.I8
  | 16 => some Jnn.I16
  | n => do
    let v ← Spec.inv_isize n
    some v.toJnn

def Spec.inv_fsize : Nat → Option Fnn
  | 32 => some Fnn.F32
  | 64 => some Fnn.F64
  | _ => none

def Spec.sizenn (nt : NumType) : Nat :=
  Spec.size nt

def Spec.sizenn1 (nt : NumType) : Nat :=
  Spec.size nt

def Spec.sizenn2 (nt : NumType) : Nat :=
  Spec.size nt

def Spec.vsizenn (vt : VecType) : Nat :=
  Spec.vsize vt

def Spec.psizenn (pt : PackType) : Nat :=
  Spec.psize pt

def Spec.lsizenn (lt : LaneType) : Nat :=
  Spec.lsize lt

def Spec.lsizenn1 (lt : LaneType) : Nat :=
  Spec.lsize lt

def Spec.lsizenn2 (lt : LaneType) : Nat :=
  Spec.lsize lt

def Spec.jsizenn (jnn : Jnn) : Nat :=
  Spec.lsize jnn.toLaneType

def Spec.inv_jsizenn (n : Nat) : Option Jnn :=
  Spec.inv_jsize n

def Spec.lunpack : LaneType → NumType
  | LaneType.I32 => NumType.I32
  | LaneType.I64 => NumType.I64
  | LaneType.F32 => NumType.F32
  | LaneType.F64 => NumType.F64
  | LaneType.I8 => NumType.I32
  | LaneType.I16 => NumType.I32

def Spec.unpack : StorageType → ValType
  | StorageType.I32 => ValType.I32
  | StorageType.I64 => ValType.I64
  | StorageType.F32 => ValType.F32
  | StorageType.F64 => ValType.F64
  | StorageType.V128 => ValType.V128
  | StorageType.REF null?_valtype heaptype_valtype => ValType.REF null?_valtype heaptype_valtype
  | StorageType.BOT => ValType.BOT
  | StorageType.I8 => ValType.I32
  | StorageType.I16 => ValType.I32

def Spec.nunpack : StorageType → Option NumType
  | StorageType.I32 => some NumType.I32
  | StorageType.I64 => some NumType.I64
  | StorageType.F32 => some NumType.F32
  | StorageType.F64 => some NumType.F64
  | StorageType.I8 => some NumType.I32
  | StorageType.I16 => some NumType.I32
  | _ => none

def Spec.vunpack : StorageType → Option VecType
  | StorageType.V128 => some VecType.V128
  | _ => none

def Spec.cunpack : StorageType → Option ConstType
  | StorageType.I32 => some ConstType.I32
  | StorageType.I64 => some ConstType.I64
  | StorageType.F32 => some ConstType.F32
  | StorageType.F64 => some ConstType.F64
  | StorageType.V128 => some ConstType.V128
  | StorageType.I8 => some ConstType.I32
  | StorageType.I16 => some ConstType.I32
  | _ => none

def Spec.minat (at_1 : AddrType) (at_2 : AddrType) : AddrType :=
  if Spec.size at_1.toNumType ≤ Spec.size at_2.toNumType then at_1
  else at_2

def Spec.diffrt : RefType → RefType → RefType
  | RefType.REF null_1? ht_1, RefType.REF (some Null.NULL) ht_2 => RefType.REF none ht_1
  | RefType.REF null_1? ht_1, RefType.REF none ht_2 => RefType.REF null_1? ht_1

def Spec.as_deftype : TypeUse → Option DefType
  | TypeUse.DEF rectype_dt n_dt => some (DefType.DEF rectype_dt n_dt)
  | _ => none

def Spec.tagsxt : List ExternType → List TagType
  | [] => []
  | (ExternType.TAG jt) :: xts => [jt] ++ Spec.tagsxt xts
  | externtype :: xts => Spec.tagsxt xts
termination_by structural x => x

def Spec.globalsxt : List ExternType → List GlobalType
  | [] => []
  | (ExternType.GLOBAL gt) :: xts => [gt] ++ Spec.globalsxt xts
  | externtype :: xts => Spec.globalsxt xts
termination_by structural x => x

def Spec.memsxt : List ExternType → List MemType
  | [] => []
  | (ExternType.MEM mt) :: xts => [mt] ++ Spec.memsxt xts
  | externtype :: xts => Spec.memsxt xts
termination_by structural x => x

def Spec.tablesxt : List ExternType → List TableType
  | [] => []
  | (ExternType.TABLE tt) :: xts => [tt] ++ Spec.tablesxt xts
  | externtype :: xts => Spec.tablesxt xts
termination_by structural x => x

def Spec.funcsxt : List ExternType → List DefType
  | [] => []
  | (ExternType.FUNC (TypeUse.DEF rectype_dt n_dt)) :: xts => [DefType.DEF rectype_dt n_dt] ++ Spec.funcsxt xts
  | externtype :: xts => Spec.funcsxt xts
termination_by structural x => x

def Spec.subst_typevar : TypeVar → List TypeVar → List TypeUse → Option TypeUse
  | tv, [], [] => some tv.toTypeUse
  | tv, tv_1 :: tv's, tu_1 :: tu's =>
    if tv = tv_1 then some tu_1
    else Spec.subst_typevar tv tv's tu's
  | _, _, _ => none
termination_by structural _ x => x

def Spec.minus_recs : List TypeVar → List TypeUse → Option ((List TypeVar) × (List TypeUse))
  | [], [] => some ([], [])
  | (TypeVar.REC n) :: tvs, tu_1 :: tus => Spec.minus_recs tvs tus
  | (TypeVar.IDX x) :: tvs, tu_1 :: tus => do
    let v ← Spec.minus_recs tvs tus
    some ([TypeVar.IDX x] ++ v.1, [tu_1] ++ v.2)
  | _, _ => none
termination_by structural x => x

def Spec.subst_packtype (pt : PackType) (tvs : List TypeVar) (tus : List TypeUse) : PackType :=
  pt

def Spec.subst_numtype (nt : NumType) (tvs : List TypeVar) (tus : List TypeUse) : NumType :=
  nt

def Spec.subst_vectype (vt : VecType) (tvs : List TypeVar) (tus : List TypeUse) : VecType :=
  vt

mutual
def Spec.subst_typeuse : TypeUse → List TypeVar → List TypeUse → Option TypeUse
  | TypeUse.IDX typeidx_tv', tvs, tus => Spec.subst_typevar (TypeVar.IDX typeidx_tv') tvs tus
  | TypeUse.REC n_tv', tvs, tus => Spec.subst_typevar (TypeVar.REC n_tv') tvs tus
  | TypeUse.DEF rectype_dt n_dt, tvs, tus => do
    let rectype ← Spec.subst_rectype rectype_dt tvs tus
    some (DefType.DEF rectype n_dt).toTypeUse
termination_by structural x => x

def Spec.subst_heaptype : HeapType → List TypeVar → List TypeUse → Option HeapType
  | HeapType.IDX typeidx_tv', tvs, tus => do
    let typeuse ← Spec.subst_typevar (TypeVar.IDX typeidx_tv') tvs tus
    some typeuse.toHeapType
  | HeapType.REC n_tv', tvs, tus => do
    let typeuse ← Spec.subst_typevar (TypeVar.REC n_tv') tvs tus
    some typeuse.toHeapType
  | HeapType.DEF rectype_dt n_dt, tvs, tus => do
    let rectype ← Spec.subst_rectype rectype_dt tvs tus
    some (DefType.DEF rectype n_dt).toHeapType
  | ht, tvs, tus => some ht
termination_by structural x => x

def Spec.subst_valtype : ValType → List TypeVar → List TypeUse → Option ValType
  | ValType.I32, tvs, tus => some (Spec.subst_numtype NumType.I32 tvs tus).toValType
  | ValType.I64, tvs, tus => some (Spec.subst_numtype NumType.I64 tvs tus).toValType
  | ValType.F32, tvs, tus => some (Spec.subst_numtype NumType.F32 tvs tus).toValType
  | ValType.F64, tvs, tus => some (Spec.subst_numtype NumType.F64 tvs tus).toValType
  | ValType.V128, tvs, tus => some (Spec.subst_vectype VecType.V128 tvs tus).toValType
  | ValType.REF null?_rt heaptype_rt, tvs, tus => do
    let heaptype ← Spec.subst_heaptype heaptype_rt tvs tus
    some (RefType.REF null?_rt heaptype).toValType
  | ValType.BOT, tvs, tus => some ValType.BOT
termination_by structural x => x

def Spec.subst_storagetype : StorageType → List TypeVar → List TypeUse → Option StorageType
  | StorageType.I32, tvs, tus => some (Spec.subst_numtype NumType.I32 tvs tus).toValType.toStorageType
  | StorageType.I64, tvs, tus => some (Spec.subst_numtype NumType.I64 tvs tus).toValType.toStorageType
  | StorageType.F32, tvs, tus => some (Spec.subst_numtype NumType.F32 tvs tus).toValType.toStorageType
  | StorageType.F64, tvs, tus => some (Spec.subst_numtype NumType.F64 tvs tus).toValType.toStorageType
  | StorageType.V128, tvs, tus => some (Spec.subst_vectype VecType.V128 tvs tus).toValType.toStorageType
  | StorageType.REF null?_t heaptype_t, tvs, tus => do
    let heaptype ← Spec.subst_heaptype heaptype_t tvs tus
    some (RefType.REF null?_t heaptype).toValType.toStorageType
  | StorageType.BOT, tvs, tus => some ValType.BOT.toStorageType
  | StorageType.I8, tvs, tus => some (Spec.subst_packtype PackType.I8 tvs tus).toStorageType
  | StorageType.I16, tvs, tus => some (Spec.subst_packtype PackType.I16 tvs tus).toStorageType
termination_by structural x => x

def Spec.subst_fieldtype : FieldType → List TypeVar → List TypeUse → Option FieldType
  | FieldType.mk mut? zt, tvs, tus => do
    let storagetype ← Spec.subst_storagetype zt tvs tus
    some (FieldType.mk mut? storagetype)
termination_by structural x => x

def Spec.subst_comptype : CompType → List TypeVar → List TypeUse → Option CompType
  | CompType.STRUCT fts, tvs, tus => do
    let fieldtypes ← Spec.subst_fieldtype_each fts tvs tus
    some (CompType.STRUCT fieldtypes)
  | CompType.ARRAY ft, tvs, tus => do
    let fieldtype ← Spec.subst_fieldtype ft tvs tus
    some (CompType.ARRAY fieldtype)
  | CompType.FUNC t_1s t_2s, tvs, tus => do
    let valtypes ← Spec.subst_valtype_each t_1s tvs tus
    let valtypes_1 ← Spec.subst_valtype_each t_2s tvs tus
    some (CompType.FUNC valtypes valtypes_1)
termination_by structural x => x

def Spec.subst_subtype : SubType → List TypeVar → List TypeUse → Option SubType
  | SubType.SUB final? tu's ct, tvs, tus => do
    let typeuses ← Spec.subst_typeuse_each tu's tvs tus
    let comptype ← Spec.subst_comptype ct tvs tus
    some (SubType.SUB final? typeuses comptype)
termination_by structural x => x

def Spec.subst_rectype : RecType → List TypeVar → List TypeUse → Option RecType
  | RecType.REC sts, tvs, tus => do
    let v ← Spec.minus_recs tvs tus
    let subtypes ← Spec.subst_subtype_each sts v.1 v.2
    some (RecType.REC subtypes)
termination_by structural x => x

/-- `$subst_fieldtype` of each element. -/
def Spec.subst_fieldtype_each : List FieldType → List TypeVar → List TypeUse → Option (List FieldType)
  | [], _, _ => some []
  | x :: xs, a, a_1 => (Spec.subst_fieldtype x a a_1).bind fun y => (Spec.subst_fieldtype_each xs a a_1).bind fun ys => some (y :: ys)
termination_by structural x => x

/-- `$subst_subtype` of each element. -/
def Spec.subst_subtype_each : List SubType → List TypeVar → List TypeUse → Option (List SubType)
  | [], _, _ => some []
  | x :: xs, a, a_1 => (Spec.subst_subtype x a a_1).bind fun y => (Spec.subst_subtype_each xs a a_1).bind fun ys => some (y :: ys)
termination_by structural x => x

/-- `$subst_typeuse` of each element. -/
def Spec.subst_typeuse_each : List TypeUse → List TypeVar → List TypeUse → Option (List TypeUse)
  | [], _, _ => some []
  | x :: xs, a, a_1 => (Spec.subst_typeuse x a a_1).bind fun y => (Spec.subst_typeuse_each xs a a_1).bind fun ys => some (y :: ys)
termination_by structural x => x

/-- `$subst_valtype` of each element. -/
def Spec.subst_valtype_each : List ValType → List TypeVar → List TypeUse → Option (List ValType)
  | [], _, _ => some []
  | x :: xs, a, a_1 => (Spec.subst_valtype x a a_1).bind fun y => (Spec.subst_valtype_each xs a a_1).bind fun ys => some (y :: ys)
termination_by structural x => x
end

def Spec.subst_reftype : RefType → List TypeVar → List TypeUse → Option RefType
  | RefType.REF null? ht, tvs, tus => do
    let heaptype ← Spec.subst_heaptype ht tvs tus
    some (RefType.REF null? heaptype)

def Spec.subst_deftype : DefType → List TypeVar → List TypeUse → Option DefType
  | DefType.DEF qt i, tvs, tus => do
    let rectype ← Spec.subst_rectype qt tvs tus
    some (DefType.DEF rectype i)

def Spec.subst_addrtype (at_ : AddrType) (tvs : List TypeVar) (tus : List TypeUse) : AddrType :=
  at_

def Spec.subst_tagtype (tu' : TagType) (tvs : List TypeVar) (tus : List TypeUse) : Option TagType :=
  Spec.subst_typeuse tu' tvs tus

def Spec.subst_globaltype : GlobalType → List TypeVar → List TypeUse → Option GlobalType
  | GlobalType.mk mut? t, tvs, tus => do
    let valtype ← Spec.subst_valtype t tvs tus
    some (GlobalType.mk mut? valtype)

def Spec.subst_memtype : MemType → List TypeVar → List TypeUse → MemType
  | MemType.PAGE at_ lim share?, tvs, tus => MemType.PAGE at_ lim share?

def Spec.subst_tabletype : TableType → List TypeVar → List TypeUse → Option TableType
  | TableType.mk at_ lim rt, tvs, tus => do
    let reftype ← Spec.subst_reftype rt tvs tus
    some (TableType.mk at_ lim reftype)

def Spec.subst_externtype : ExternType → List TypeVar → List TypeUse → Option ExternType
  | ExternType.TAG jt, tvs, tus => do
    let tagtype ← Spec.subst_tagtype jt tvs tus
    some (ExternType.TAG tagtype)
  | ExternType.GLOBAL gt, tvs, tus => do
    let globaltype ← Spec.subst_globaltype gt tvs tus
    some (ExternType.GLOBAL globaltype)
  | ExternType.TABLE tt, tvs, tus => do
    let tabletype ← Spec.subst_tabletype tt tvs tus
    some (ExternType.TABLE tabletype)
  | ExternType.MEM mt, tvs, tus => some (ExternType.MEM (Spec.subst_memtype mt tvs tus))
  | ExternType.FUNC tu', tvs, tus => do
    let typeuse ← Spec.subst_typeuse tu' tvs tus
    some (ExternType.FUNC typeuse)

def Spec.subst_moduletype : ModuleType → List TypeVar → List TypeUse → Option ModuleType
  | ModuleType.mk xt_1s xt_2s, tvs, tus => do
    let externtypes ← xt_1s.mapM fun xt_1 => Spec.subst_externtype xt_1 tvs tus
    let externtypes_1 ← xt_2s.mapM fun xt_2 => Spec.subst_externtype xt_2 tvs tus
    some (ModuleType.mk externtypes externtypes_1)

def Spec.subst_all_valtype (t : ValType) (tus : List TypeUse) : Option ValType := do
  let typevars ← (List.range tus.length).mapM fun i => do let c ← uN.mk? 32 i; some (TypeVar.IDX c)
  Spec.subst_valtype t typevars tus

def Spec.subst_all_reftype (rt : RefType) (tus : List TypeUse) : Option RefType := do
  let typevars ← (List.range tus.length).mapM fun i => do let c ← uN.mk? 32 i; some (TypeVar.IDX c)
  Spec.subst_reftype rt typevars tus

def Spec.subst_all_deftype (dt : DefType) (tus : List TypeUse) : Option DefType := do
  let typevars ← (List.range tus.length).mapM fun i => do let c ← uN.mk? 32 i; some (TypeVar.IDX c)
  Spec.subst_deftype dt typevars tus

def Spec.subst_all_tagtype (jt : TagType) (tus : List TypeUse) : Option TagType := do
  let typevars ← (List.range tus.length).mapM fun i => do let c ← uN.mk? 32 i; some (TypeVar.IDX c)
  Spec.subst_tagtype jt typevars tus

def Spec.subst_all_globaltype (gt : GlobalType) (tus : List TypeUse) : Option GlobalType := do
  let typevars ← (List.range tus.length).mapM fun i => do let c ← uN.mk? 32 i; some (TypeVar.IDX c)
  Spec.subst_globaltype gt typevars tus

def Spec.subst_all_memtype (mt : MemType) (tus : List TypeUse) : Option MemType := do
  let typevars ← (List.range tus.length).mapM fun i => do let c ← uN.mk? 32 i; some (TypeVar.IDX c)
  some (Spec.subst_memtype mt typevars tus)

def Spec.subst_all_tabletype (tt : TableType) (tus : List TypeUse) : Option TableType := do
  let typevars ← (List.range tus.length).mapM fun i => do let c ← uN.mk? 32 i; some (TypeVar.IDX c)
  Spec.subst_tabletype tt typevars tus

def Spec.subst_all_externtype (xt : ExternType) (tus : List TypeUse) : Option ExternType := do
  let typevars ← (List.range tus.length).mapM fun i => do let c ← uN.mk? 32 i; some (TypeVar.IDX c)
  Spec.subst_externtype xt typevars tus

def Spec.subst_all_moduletype (mmt : ModuleType) (tus : List TypeUse) : Option ModuleType := do
  let typevars ← (List.range tus.length).mapM fun i => do let c ← uN.mk? 32 i; some (TypeVar.IDX c)
  Spec.subst_moduletype mmt typevars tus

def Spec.subst_all_deftypes : List DefType → List TypeUse → Option (List DefType)
  | [], tus => some []
  | dt_1 :: dts, tus => do
    let deftype ← Spec.subst_all_deftype dt_1 tus
    let deftypes ← Spec.subst_all_deftypes dts tus
    some ([deftype] ++ deftypes)
termination_by structural x => x

def Spec.rollrt (x : TypeIdx) (rectype : RecType) : Option RecType := do
  let (RecType.REC subtypes) := rectype
  let subtypes_1 ← subtypes.mapM fun subtype => do let typevars ← ((List.range subtypes.length).mapM fun i => do let c ← uN.mk? 32 (x.toNat + i); some (TypeVar.IDX c)); Spec.subst_subtype subtype typevars ((List.range subtypes.length).map TypeUse.REC)
  some (RecType.REC subtypes_1)

def Spec.unrollrt (rectype : RecType) : Option RecType := do
  let (RecType.REC subtypes) := rectype
  let subtypes_1 ← subtypes.mapM fun subtype => Spec.subst_subtype subtype ((List.range subtypes.length).map TypeVar.REC) ((List.range subtypes.length).map fun i_1 => TypeUse.DEF rectype i_1)
  some (RecType.REC subtypes_1)

def Spec.rolldt (x : TypeIdx) (rectype : RecType) : Option (List DefType) := do
  let rectype_1 ← Spec.rollrt x rectype
  let (RecType.REC subtypes) := rectype_1
  some ((List.range subtypes.length).map fun i => DefType.DEF (RecType.REC subtypes) i)

def Spec.unrolldt : DefType → Option SubType
  | DefType.DEF rectype i => do
    let rectype_1 ← Spec.unrollrt rectype
    let (RecType.REC subtypes) := rectype_1
    subtypes[i]?

def Spec.free_addrtype (addrtype : AddrType) : Free :=
  { TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] : Free }

def Spec.free_numtype (numtype : NumType) : Free :=
  { TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] : Free }

def Spec.free_packtype (packtype : PackType) : Free :=
  { TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] : Free }

def Spec.free_lanetype : LaneType → Free
  | LaneType.I32 => Spec.free_numtype NumType.I32
  | LaneType.I64 => Spec.free_numtype NumType.I64
  | LaneType.F32 => Spec.free_numtype NumType.F32
  | LaneType.F64 => Spec.free_numtype NumType.F64
  | LaneType.I8 => Spec.free_packtype PackType.I8
  | LaneType.I16 => Spec.free_packtype PackType.I16

def Spec.free_vectype (vectype : VecType) : Free :=
  { TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] : Free }

def Spec.free_consttype : ConstType → Free
  | ConstType.I32 => Spec.free_numtype NumType.I32
  | ConstType.I64 => Spec.free_numtype NumType.I64
  | ConstType.F32 => Spec.free_numtype NumType.F32
  | ConstType.F64 => Spec.free_numtype NumType.F64
  | ConstType.V128 => Spec.free_vectype VecType.V128

def Spec.free_absheaptype (absheaptype : AbsHeapType) : Free :=
  { TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] : Free }

def Spec.free_typevar : TypeVar → Free
  | TypeVar.IDX typeidx => Spec.free_typeidx typeidx
  | TypeVar.REC n => { TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] : Free }

mutual
def Spec.free_heaptype : HeapType → Free
  | HeapType.ANY => Spec.free_absheaptype AbsHeapType.ANY
  | HeapType.EQ => Spec.free_absheaptype AbsHeapType.EQ
  | HeapType.I31 => Spec.free_absheaptype AbsHeapType.I31
  | HeapType.STRUCT => Spec.free_absheaptype AbsHeapType.STRUCT
  | HeapType.ARRAY => Spec.free_absheaptype AbsHeapType.ARRAY
  | HeapType.NONE => Spec.free_absheaptype AbsHeapType.NONE
  | HeapType.FUNC => Spec.free_absheaptype AbsHeapType.FUNC
  | HeapType.NOFUNC => Spec.free_absheaptype AbsHeapType.NOFUNC
  | HeapType.EXN => Spec.free_absheaptype AbsHeapType.EXN
  | HeapType.NOEXN => Spec.free_absheaptype AbsHeapType.NOEXN
  | HeapType.EXTERN => Spec.free_absheaptype AbsHeapType.EXTERN
  | HeapType.NOEXTERN => Spec.free_absheaptype AbsHeapType.NOEXTERN
  | HeapType.BOT => Spec.free_absheaptype AbsHeapType.BOT
  | HeapType.IDX typeidx_typeuse => Spec.free_typevar (TypeVar.IDX typeidx_typeuse)
  | HeapType.DEF rectype_typeuse n_typeuse => Spec.free_rectype rectype_typeuse
  | HeapType.REC n_typeuse => Spec.free_typevar (TypeVar.REC n_typeuse)
termination_by structural x => x

def Spec.free_typeuse : TypeUse → Free
  | TypeUse.IDX typeidx_typevar => Spec.free_typevar (TypeVar.IDX typeidx_typevar)
  | TypeUse.REC n_typevar => Spec.free_typevar (TypeVar.REC n_typevar)
  | TypeUse.DEF rectype_deftype n_deftype => Spec.free_rectype rectype_deftype
termination_by structural x => x

def Spec.free_valtype : ValType → Free
  | ValType.I32 => Spec.free_numtype NumType.I32
  | ValType.I64 => Spec.free_numtype NumType.I64
  | ValType.F32 => Spec.free_numtype NumType.F32
  | ValType.F64 => Spec.free_numtype NumType.F64
  | ValType.V128 => Spec.free_vectype VecType.V128
  | ValType.REF null?_reftype heaptype_reftype => Spec.free_heaptype heaptype_reftype
  | ValType.BOT => { TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] : Free }
termination_by structural x => x

def Spec.free_storagetype : StorageType → Free
  | StorageType.I32 => Spec.free_numtype NumType.I32
  | StorageType.I64 => Spec.free_numtype NumType.I64
  | StorageType.F32 => Spec.free_numtype NumType.F32
  | StorageType.F64 => Spec.free_numtype NumType.F64
  | StorageType.V128 => Spec.free_vectype VecType.V128
  | StorageType.REF null?_valtype heaptype_valtype => Spec.free_heaptype heaptype_valtype
  | StorageType.BOT => { TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] : Free }
  | StorageType.I8 => Spec.free_packtype PackType.I8
  | StorageType.I16 => Spec.free_packtype PackType.I16
termination_by structural x => x

def Spec.free_fieldtype : FieldType → Free
  | FieldType.mk mut? storagetype => Spec.free_storagetype storagetype
termination_by structural x => x

def Spec.free_comptype : CompType → Free
  | CompType.STRUCT fieldtypes => Spec.free_list (Spec.free_fieldtype_each fieldtypes)
  | CompType.ARRAY fieldtype => Spec.free_fieldtype fieldtype
  | CompType.FUNC resulttype_1 resulttype_2 => Spec.free_list (Spec.free_valtype_each resulttype_1) ++ Spec.free_list (Spec.free_valtype_each resulttype_2)
termination_by structural x => x

def Spec.free_subtype : SubType → Free
  | SubType.SUB final? typeuses comptype => Spec.free_list (Spec.free_typeuse_each typeuses) ++ Spec.free_comptype comptype
termination_by structural x => x

def Spec.free_rectype : RecType → Free
  | RecType.REC subtypes => Spec.free_list (Spec.free_subtype_each subtypes)
termination_by structural x => x

/-- `$free_fieldtype` of each element. -/
def Spec.free_fieldtype_each : List FieldType → List Free
  | [] => []
  | x :: xs => Spec.free_fieldtype x :: Spec.free_fieldtype_each xs
termination_by structural x => x

/-- `$free_subtype` of each element. -/
def Spec.free_subtype_each : List SubType → List Free
  | [] => []
  | x :: xs => Spec.free_subtype x :: Spec.free_subtype_each xs
termination_by structural x => x

/-- `$free_typeuse` of each element. -/
def Spec.free_typeuse_each : List TypeUse → List Free
  | [] => []
  | x :: xs => Spec.free_typeuse x :: Spec.free_typeuse_each xs
termination_by structural x => x

/-- `$free_valtype` of each element. -/
def Spec.free_valtype_each : List ValType → List Free
  | [] => []
  | x :: xs => Spec.free_valtype x :: Spec.free_valtype_each xs
termination_by structural x => x
end

def Spec.free_reftype : RefType → Free
  | RefType.REF null? heaptype => Spec.free_heaptype heaptype

def Spec.free_resulttype (valtypes : ResultType) : Free :=
  Spec.free_list (valtypes.map Spec.free_valtype)

def Spec.free_deftype : DefType → Free
  | DefType.DEF rectype n => Spec.free_rectype rectype

def Spec.free_tagtype (typeuse : TagType) : Free :=
  Spec.free_typeuse typeuse

def Spec.free_globaltype : GlobalType → Free
  | GlobalType.mk mut? valtype => Spec.free_valtype valtype

def Spec.free_memtype : MemType → Free
  | MemType.PAGE addrtype limits share? => Spec.free_addrtype addrtype

def Spec.free_tabletype : TableType → Free
  | TableType.mk addrtype limits reftype => Spec.free_addrtype addrtype ++ Spec.free_reftype reftype

def Spec.free_datatype : DataType → Free
  | DataType.OK => { TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] : Free }

def Spec.free_elemtype (reftype : ElemType) : Free :=
  Spec.free_reftype reftype

def Spec.free_externtype : ExternType → Free
  | ExternType.TAG tagtype => Spec.free_tagtype tagtype
  | ExternType.GLOBAL globaltype => Spec.free_globaltype globaltype
  | ExternType.MEM memtype => Spec.free_memtype memtype
  | ExternType.TABLE tabletype => Spec.free_tabletype tabletype
  | ExternType.FUNC typeuse => Spec.free_typeuse typeuse

def Spec.free_moduletype : ModuleType → Free
  | ModuleType.mk externtype_1s externtype_2s => Spec.free_list (externtype_1s.map Spec.free_externtype) ++ Spec.free_list (externtype_2s.map Spec.free_externtype)

end Wasm
