import Wasm.Gen.ValidationSubtyping

/-!
Generated from `specification/wasm-latest/2.3-validation.instructions.spectec` of the WebAssembly specification. Do not edit.
-/

set_option linter.unusedVariables false

namespace Wasm

/-- `%|-%:%` -/
inductive Spec.Blocktype_ok : Context → BlockType → InstrType → Prop where
  | valtype {C : Context} {valtype? : Option ValType} :
      (∀ valtype ∈ valtype?, Spec.Valtype_ok C valtype) →
      Spec.Blocktype_ok C (BlockType.RESULT valtype?) (InstrType.mk [] [] valtype?.toList)
  | typeidx {C : Context} {typeidx : TypeIdx} {t_1s t_2s : List ValType} {deftype : DefType} :
      C.TYPES[typeidx.toNat]? = some deftype →
      Spec.Expand deftype (CompType.FUNC t_1s t_2s) →
      Spec.Blocktype_ok C (BlockType.IDX typeidx) (InstrType.mk t_1s [] t_2s)

/-- `%|-%:OK` -/
inductive Spec.Catch_ok : Context → Catch → Prop where
  | catch_ {C : Context} {x : Idx} {l : LabelIdx} {ts : List ValType} {tagtype : TagType} {deftype : DefType}
      {resulttype : ResultType} :
      C.TAGS[x.toNat]? = some tagtype →
      Spec.as_deftype tagtype = some deftype →
      Spec.Expand deftype (CompType.FUNC ts []) →
      C.LABELS[l.toNat]? = some resulttype →
      Spec.Resulttype_sub C ts resulttype →
      Spec.Catch_ok C (Catch.CATCH x l)
  | catch_ref {C : Context} {x : Idx} {l : LabelIdx} {ts : List ValType} {tagtype : TagType} {deftype : DefType}
      {resulttype : ResultType} :
      C.TAGS[x.toNat]? = some tagtype →
      Spec.as_deftype tagtype = some deftype →
      Spec.Expand deftype (CompType.FUNC ts []) →
      C.LABELS[l.toNat]? = some resulttype →
      Spec.Resulttype_sub C (ts ++ [ValType.REF none HeapType.EXN]) resulttype →
      Spec.Catch_ok C (Catch.CATCH_REF x l)
  | catch_all {C : Context} {l : LabelIdx} {resulttype : ResultType} :
      C.LABELS[l.toNat]? = some resulttype →
      Spec.Resulttype_sub C [] resulttype →
      Spec.Catch_ok C (Catch.CATCH_ALL l)
  | catch_all_ref {C : Context} {l : LabelIdx} {resulttype : ResultType} :
      C.LABELS[l.toNat]? = some resulttype →
      Spec.Resulttype_sub C [ValType.REF none HeapType.EXN] resulttype →
      Spec.Catch_ok C (Catch.CATCH_ALL_REF l)

/-- `|-%:%->%` -/
inductive Spec.Memarg_ok : MemArg → AddrType → Nat → Prop where
  | mk {n : uN 32} {m : uN 64} {at_ : AddrType} {N : Nat} :
      ((2 ^ n.toNat : Nat) : Rat) ≤ (N : Rat) / (8 : Rat) →
      m.toNat < 2 ^ Spec.size at_.toNumType →
      Spec.Memarg_ok { ALIGN := n, OFFSET := m : MemArg } at_ N

/-- `|-%:%->%` -/
inductive Spec.Memarg_ok_atomic : MemArg → AddrType → Nat → Prop where
  | mk {n : uN 32} {m : uN 64} {at_ : AddrType} {N : Nat} :
      ((2 ^ n.toNat : Nat) : Rat) = (N : Rat) / (8 : Rat) →
      m.toNat < 2 ^ Spec.size at_.toNumType →
      Spec.Memarg_ok_atomic { ALIGN := n, OFFSET := m : MemArg } at_ N

def Spec.is_packtype (zt : StorageType) : Bool :=
  decide (zt ≠ (Spec.unpack zt).toStorageType)

end Wasm
