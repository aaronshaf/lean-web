import Wasm.Gen.ValidationContexts

/-!
Generated from `specification/wasm-latest/2.1-validation.types.spectec` of the WebAssembly specification. Do not edit.
-/

set_option linter.unusedVariables false

namespace Wasm

/-- `%|-%:OK` -/
inductive Spec.Numtype_ok : Context → NumType → Prop where
  | mk {C : Context} {numtype : NumType} :
      Spec.Numtype_ok C numtype

/-- `%|-%:OK` -/
inductive Spec.Vectype_ok : Context → VecType → Prop where
  | mk {C : Context} {vectype : VecType} :
      Spec.Vectype_ok C vectype

/-- `oktypenat` -/
structure OkTypeNat : Type where
  OK ::
  a : Nat
deriving DecidableEq

/-- `%|-%:OK` -/
inductive Spec.Packtype_ok : Context → PackType → Prop where
  | mk {C : Context} {packtype : PackType} :
      Spec.Packtype_ok C packtype

/-- `%~~%` -/
inductive Spec.Expand : DefType → CompType → Prop where
  | mk {deftype : DefType} {comptype : CompType} {final? : Option Final} {typeuses : List TypeUse} :
      Spec.unrolldt deftype = some (SubType.SUB final? typeuses comptype) →
      Spec.Expand deftype comptype

def Spec.before : TypeUse → Nat → Bool
  | TypeUse.REC j, i => decide (j < i)
  | typeuse, i => true

def Spec.unrollht_ : Context → HeapType → Option SubType
  | C, HeapType.DEF rectype_deftype n_deftype => Spec.unrolldt (DefType.DEF rectype_deftype n_deftype)
  | C, HeapType.IDX typeidx => do
    let deftype ← C.TYPES[typeidx.toNat]?
    Spec.unrolldt deftype
  | C, HeapType.REC i => C.RECS[i]?
  | _, _ => none

/-- `%~~_%%` -/
inductive Spec.Expand_use : TypeUse → Context → CompType → Prop where
  | deftype {deftype : DefType} {C : Context} {comptype : CompType} :
      Spec.Expand deftype comptype →
      Spec.Expand_use deftype.toTypeUse C comptype
  | typeidx {typeidx : TypeIdx} {C : Context} {comptype : CompType} {deftype : DefType} :
      C.TYPES[typeidx.toNat]? = some deftype →
      Spec.Expand deftype comptype →
      Spec.Expand_use (TypeUse.IDX typeidx) C comptype

/-- `oktypeidx` -/
structure OkTypeIdx : Type where
  OK ::
  typeidx : TypeIdx
deriving DecidableEq

/-- `%|-%:%` -/
inductive Spec.Limits_ok : Context → Limits → Nat → Prop where
  | mk {C : Context} {n : uN 64} {m? : Option Nat} {k : Nat} {u? : Option (uN 64)} :
      (m?.mapM fun m => uN.mk? 64 m) = some u? →
      n.toNat ≤ k →
      (∀ m_1 ∈ m?, n.toNat ≤ m_1 ∧ m_1 ≤ k) →
      Spec.Limits_ok C (Limits.mk n u?) k

/-- `%|-%:OK` -/
inductive Spec.Memtype_ok : Context → MemType → Prop where
  | mk {C : Context} {addrtype : AddrType} {i : U64} {j? : Option U64} {share? : Option Share} :
      16 ≤ Spec.size addrtype.toNumType →
      Spec.Limits_ok C (Limits.mk i j?) (2 ^ (Spec.size addrtype.toNumType - 16)) →
      share? = none ∨ j? ≠ none →
      Spec.Memtype_ok C (MemType.PAGE addrtype (Limits.mk i j?) share?)

end Wasm
