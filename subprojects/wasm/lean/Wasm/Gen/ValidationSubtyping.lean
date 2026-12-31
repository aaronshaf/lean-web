import Wasm.Gen.ValidationTypes

/-!
Generated from `specification/wasm-latest/2.2-validation.subtyping.spectec` of the WebAssembly specification. Do not edit.
-/

set_option linter.unusedVariables false

namespace Wasm

/-- `%|-%<:%` -/
inductive Spec.Packtype_sub : Context → PackType → PackType → Prop where
  | mk {C : Context} {packtype : PackType} :
      Spec.Packtype_sub C packtype packtype

/-- `%|-%<:%` -/
inductive Spec.Numtype_sub : Context → NumType → NumType → Prop where
  | mk {C : Context} {numtype : NumType} :
      Spec.Numtype_sub C numtype numtype

/-- `%|-%<:%` -/
inductive Spec.Vectype_sub : Context → VecType → VecType → Prop where
  | mk {C : Context} {vectype : VecType} :
      Spec.Vectype_sub C vectype vectype

mutual
/-- `%|-%:OK` -/
inductive Spec.Heaptype_ok : Context → HeapType → Prop where
  | abs {C : Context} {absheaptype : AbsHeapType} :
      Spec.Heaptype_ok C absheaptype.toHeapType
  | typeuse {C : Context} {typeuse : TypeUse} :
      Spec.Typeuse_ok C typeuse →
      Spec.Heaptype_ok C typeuse.toHeapType
  | bot {C : Context} :
      Spec.Heaptype_ok C HeapType.BOT

/-- `%|-%:OK` -/
inductive Spec.Reftype_ok : Context → RefType → Prop where
  | mk {C : Context} {heaptype : HeapType} {null? : Option Null} :
      Spec.Heaptype_ok C heaptype →
      Spec.Reftype_ok C (RefType.REF null? heaptype)

/-- `%|-%:OK` -/
inductive Spec.Valtype_ok : Context → ValType → Prop where
  | num {C : Context} {numtype : NumType} :
      Spec.Numtype_ok C numtype →
      Spec.Valtype_ok C numtype.toValType
  | vec {C : Context} {vectype : VecType} :
      Spec.Vectype_ok C vectype →
      Spec.Valtype_ok C vectype.toValType
  | ref {C : Context} {reftype : RefType} :
      Spec.Reftype_ok C reftype →
      Spec.Valtype_ok C reftype.toValType
  | bot {C : Context} :
      Spec.Valtype_ok C ValType.BOT

/-- `%|-%:OK` -/
inductive Spec.Typeuse_ok : Context → TypeUse → Prop where
  | typeidx {C : Context} {typeidx : TypeIdx} {dt : DefType} :
      C.TYPES[typeidx.toNat]? = some dt →
      Spec.Typeuse_ok C (TypeUse.IDX typeidx)
  | rec_ {C : Context} {i : Nat} {st : SubType} :
      C.RECS[i]? = some st →
      Spec.Typeuse_ok C (TypeUse.REC i)
  | deftype {C : Context} {deftype : DefType} :
      Spec.Deftype_ok C deftype →
      Spec.Typeuse_ok C deftype.toTypeUse

/-- `%|-%:OK` -/
inductive Spec.Resulttype_ok : Context → ResultType → Prop where
  | mk {C : Context} {ts : List ValType} :
      (∀ t ∈ ts, Spec.Valtype_ok C t) →
      Spec.Resulttype_ok C ts

/-- `%|-%:OK` -/
inductive Spec.Fieldtype_ok : Context → FieldType → Prop where
  | mk {C : Context} {storagetype : StorageType} {mut? : Option Mut} :
      Spec.Storagetype_ok C storagetype →
      Spec.Fieldtype_ok C (FieldType.mk mut? storagetype)

/-- `%|-%:OK` -/
inductive Spec.Storagetype_ok : Context → StorageType → Prop where
  | val {C : Context} {valtype : ValType} :
      Spec.Valtype_ok C valtype →
      Spec.Storagetype_ok C valtype.toStorageType
  | pack {C : Context} {packtype : PackType} :
      Spec.Packtype_ok C packtype →
      Spec.Storagetype_ok C packtype.toStorageType

/-- `%|-%:OK` -/
inductive Spec.Comptype_ok : Context → CompType → Prop where
  | struct {C : Context} {fieldtypes : List FieldType} :
      (∀ fieldtype ∈ fieldtypes, Spec.Fieldtype_ok C fieldtype) →
      Spec.Comptype_ok C (CompType.STRUCT fieldtypes)
  | array {C : Context} {fieldtype : FieldType} :
      Spec.Fieldtype_ok C fieldtype →
      Spec.Comptype_ok C (CompType.ARRAY fieldtype)
  | func {C : Context} {t_1s t_2s : List ValType} :
      Spec.Resulttype_ok C t_1s →
      Spec.Resulttype_ok C t_2s →
      Spec.Comptype_ok C (CompType.FUNC t_1s t_2s)

/-- `%|-%:%` -/
inductive Spec.Subtype_ok2 : Context → SubType → OkTypeNat → Prop where
  | mk {C : Context} {typeuses : List TypeUse} {comptype : CompType} {i : Nat} {comptype's : List CompType}
      {typeuse'ss : List (List TypeUse)} {final? : Option Final} :
      typeuses.length ≤ 1 →
      (∀ typeuse ∈ typeuses, Spec.Typeuse_ok C typeuse) →
      (∀ typeuse_1 ∈ typeuses, Spec.before typeuse_1 i = true) →
      comptype's.length = typeuses.length →
      comptype's.length = typeuse'ss.length →
      (∀ comptype' typeuse_2 typeuse's, (comptype', typeuse_2, typeuse's) ∈ List.zip comptype's (List.zip typeuses typeuse'ss) → Spec.unrollht_ C typeuse_2.toHeapType = some (SubType.SUB none typeuse's comptype')) →
      Spec.Comptype_ok C comptype →
      (∀ comptype'_1 ∈ comptype's, Spec.Comptype_sub C comptype comptype'_1) →
      Spec.Subtype_ok2 C (SubType.SUB final? typeuses comptype) (OkTypeNat.OK i)

/-- `%|-%:%` -/
inductive Spec.Rectype_ok2 : Context → RecType → OkTypeNat → Prop where
  | empty {C : Context} {i : Nat} :
      Spec.Rectype_ok2 C (RecType.REC []) (OkTypeNat.OK i)
  | cons {C : Context} {subtype_1 : SubType} {subtypes : List SubType} {i : Nat} :
      Spec.Subtype_ok2 C subtype_1 (OkTypeNat.OK i) →
      Spec.Rectype_ok2 C (RecType.REC subtypes) (OkTypeNat.OK (i + 1)) →
      Spec.Rectype_ok2 C (RecType.REC ([subtype_1] ++ subtypes)) (OkTypeNat.OK i)

/-- `%|-%:OK` -/
inductive Spec.Deftype_ok : Context → DefType → Prop where
  | mk {C : Context} {rectype : RecType} {i n : Nat} {subtypes : List SubType} :
      subtypes.length = n →
      Spec.Rectype_ok2 { C with RECS := subtypes ++ C.RECS } rectype (OkTypeNat.OK 0) →
      rectype = RecType.REC subtypes →
      i < n →
      Spec.Deftype_ok C (DefType.DEF rectype i)

/-- `%|-%<:%` -/
inductive Spec.Comptype_sub : Context → CompType → CompType → Prop where
  | struct {C : Context} {ft_1s ft'_1s ft_2s : List FieldType} :
      ft_1s.length = ft_2s.length →
      (∀ ft_1 ft_2, (ft_1, ft_2) ∈ List.zip ft_1s ft_2s → Spec.Fieldtype_sub C ft_1 ft_2) →
      Spec.Comptype_sub C (CompType.STRUCT (ft_1s ++ ft'_1s)) (CompType.STRUCT ft_2s)
  | array {C : Context} {ft_1 ft_2 : FieldType} :
      Spec.Fieldtype_sub C ft_1 ft_2 →
      Spec.Comptype_sub C (CompType.ARRAY ft_1) (CompType.ARRAY ft_2)
  | func {C : Context} {t_11s t_12s t_21s t_22s : List ValType} :
      Spec.Resulttype_sub C t_21s t_11s →
      Spec.Resulttype_sub C t_12s t_22s →
      Spec.Comptype_sub C (CompType.FUNC t_11s t_12s) (CompType.FUNC t_21s t_22s)

/-- `%|-%<:%` -/
inductive Spec.Deftype_sub : Context → DefType → DefType → Prop where
  | refl {C : Context} {deftype_1 deftype_2 deftype_3 : DefType} :
      Spec.clos_deftype C deftype_2 = some deftype_3 →
      Spec.clos_deftype C deftype_1 = some deftype_3 →
      Spec.Deftype_sub C deftype_1 deftype_2
  | super {C : Context} {deftype_1 deftype_2 : DefType} {final? : Option Final} {typeuses : List TypeUse} {ct : CompType}
      {i : Nat} {typeuse : TypeUse} :
      Spec.unrolldt deftype_1 = some (SubType.SUB final? typeuses ct) →
      typeuses[i]? = some typeuse →
      Spec.Heaptype_sub C typeuse.toHeapType deftype_2.toHeapType →
      Spec.Deftype_sub C deftype_1 deftype_2

/-- `%|-%<:%` -/
inductive Spec.Heaptype_sub : Context → HeapType → HeapType → Prop where
  | refl {C : Context} {heaptype : HeapType} :
      Spec.Heaptype_sub C heaptype heaptype
  | trans {C : Context} {heaptype_1 heaptype_2 heaptype' : HeapType} :
      Spec.Heaptype_ok C heaptype' →
      Spec.Heaptype_sub C heaptype_1 heaptype' →
      Spec.Heaptype_sub C heaptype' heaptype_2 →
      Spec.Heaptype_sub C heaptype_1 heaptype_2
  | eq_any {C : Context} :
      Spec.Heaptype_sub C HeapType.EQ HeapType.ANY
  | i31_eq {C : Context} :
      Spec.Heaptype_sub C HeapType.I31 HeapType.EQ
  | struct_eq {C : Context} :
      Spec.Heaptype_sub C HeapType.STRUCT HeapType.EQ
  | array_eq {C : Context} :
      Spec.Heaptype_sub C HeapType.ARRAY HeapType.EQ
  | struct {C : Context} {deftype : DefType} {fieldtypes : List FieldType} :
      Spec.Expand deftype (CompType.STRUCT fieldtypes) →
      Spec.Heaptype_sub C deftype.toHeapType HeapType.STRUCT
  | array {C : Context} {deftype : DefType} {fieldtype : FieldType} :
      Spec.Expand deftype (CompType.ARRAY fieldtype) →
      Spec.Heaptype_sub C deftype.toHeapType HeapType.ARRAY
  | func {C : Context} {deftype : DefType} {t_1s t_2s : List ValType} :
      Spec.Expand deftype (CompType.FUNC t_1s t_2s) →
      Spec.Heaptype_sub C deftype.toHeapType HeapType.FUNC
  | def_ {C : Context} {deftype_1 deftype_2 : DefType} :
      Spec.Deftype_sub C deftype_1 deftype_2 →
      Spec.Heaptype_sub C deftype_1.toHeapType deftype_2.toHeapType
  | typeidx_l {C : Context} {typeidx : TypeIdx} {heaptype : HeapType} {deftype : DefType} :
      C.TYPES[typeidx.toNat]? = some deftype →
      Spec.Heaptype_sub C deftype.toHeapType heaptype →
      Spec.Heaptype_sub C (HeapType.IDX typeidx) heaptype
  | typeidx_r {C : Context} {heaptype : HeapType} {typeidx : TypeIdx} {deftype : DefType} :
      C.TYPES[typeidx.toNat]? = some deftype →
      Spec.Heaptype_sub C heaptype deftype.toHeapType →
      Spec.Heaptype_sub C heaptype (HeapType.IDX typeidx)
  | rec_struct {C : Context} {i : Nat} {final? : Option Final} {fieldtypes : List FieldType} :
      C.RECS[i]? = some (SubType.SUB final? [] (CompType.STRUCT fieldtypes)) →
      Spec.Heaptype_sub C (HeapType.REC i) HeapType.STRUCT
  | rec_array {C : Context} {i : Nat} {final? : Option Final} {fieldtype : FieldType} :
      C.RECS[i]? = some (SubType.SUB final? [] (CompType.ARRAY fieldtype)) →
      Spec.Heaptype_sub C (HeapType.REC i) HeapType.ARRAY
  | rec_func {C : Context} {i : Nat} {final? : Option Final} {t_1s t_2s : List ValType} :
      C.RECS[i]? = some (SubType.SUB final? [] (CompType.FUNC t_1s t_2s)) →
      Spec.Heaptype_sub C (HeapType.REC i) HeapType.FUNC
  | rec_sub {C : Context} {i : Nat} {typeuses : List TypeUse} {j : Nat} {final? : Option Final} {ct : CompType}
      {typeuse : TypeUse} :
      typeuses[j]? = some typeuse →
      C.RECS[i]? = some (SubType.SUB final? typeuses ct) →
      Spec.Heaptype_sub C (HeapType.REC i) typeuse.toHeapType
  | none {C : Context} {heaptype : HeapType} :
      Spec.Heaptype_sub C heaptype HeapType.ANY →
      heaptype ≠ HeapType.BOT →
      Spec.Heaptype_sub C HeapType.NONE heaptype
  | nofunc {C : Context} {heaptype : HeapType} :
      Spec.Heaptype_sub C heaptype HeapType.FUNC →
      heaptype ≠ HeapType.BOT →
      Spec.Heaptype_sub C HeapType.NOFUNC heaptype
  | noexn {C : Context} {heaptype : HeapType} :
      Spec.Heaptype_sub C heaptype HeapType.EXN →
      heaptype ≠ HeapType.BOT →
      Spec.Heaptype_sub C HeapType.NOEXN heaptype
  | noextern {C : Context} {heaptype : HeapType} :
      Spec.Heaptype_sub C heaptype HeapType.EXTERN →
      heaptype ≠ HeapType.BOT →
      Spec.Heaptype_sub C HeapType.NOEXTERN heaptype
  | bot {C : Context} {heaptype : HeapType} :
      Spec.Heaptype_sub C HeapType.BOT heaptype

/-- `%|-%<:%` -/
inductive Spec.Reftype_sub : Context → RefType → RefType → Prop where
  | nonnull {C : Context} {ht_1 ht_2 : HeapType} :
      Spec.Heaptype_sub C ht_1 ht_2 →
      Spec.Reftype_sub C (RefType.REF none ht_1) (RefType.REF none ht_2)
  | null {C : Context} {ht_1 ht_2 : HeapType} {null? : Option Null} :
      Spec.Heaptype_sub C ht_1 ht_2 →
      Spec.Reftype_sub C (RefType.REF null? ht_1) (RefType.REF (some Null.NULL) ht_2)

/-- `%|-%<:%` -/
inductive Spec.Valtype_sub : Context → ValType → ValType → Prop where
  | num {C : Context} {numtype_1 numtype_2 : NumType} :
      Spec.Numtype_sub C numtype_1 numtype_2 →
      Spec.Valtype_sub C numtype_1.toValType numtype_2.toValType
  | vec {C : Context} {vectype_1 vectype_2 : VecType} :
      Spec.Vectype_sub C vectype_1 vectype_2 →
      Spec.Valtype_sub C vectype_1.toValType vectype_2.toValType
  | ref {C : Context} {reftype_1 reftype_2 : RefType} :
      Spec.Reftype_sub C reftype_1 reftype_2 →
      Spec.Valtype_sub C reftype_1.toValType reftype_2.toValType
  | bot {C : Context} {valtype : ValType} :
      Spec.Valtype_sub C ValType.BOT valtype

/-- `%|-%<:%` -/
inductive Spec.Resulttype_sub : Context → ResultType → ResultType → Prop where
  | mk {C : Context} {t_1s t_2s : List ValType} :
      t_1s.length = t_2s.length →
      (∀ t_1 t_2, (t_1, t_2) ∈ List.zip t_1s t_2s → Spec.Valtype_sub C t_1 t_2) →
      Spec.Resulttype_sub C t_1s t_2s

/-- `%|-%<:%` -/
inductive Spec.Storagetype_sub : Context → StorageType → StorageType → Prop where
  | val {C : Context} {valtype_1 valtype_2 : ValType} :
      Spec.Valtype_sub C valtype_1 valtype_2 →
      Spec.Storagetype_sub C valtype_1.toStorageType valtype_2.toStorageType
  | pack {C : Context} {packtype_1 packtype_2 : PackType} :
      Spec.Packtype_sub C packtype_1 packtype_2 →
      Spec.Storagetype_sub C packtype_1.toStorageType packtype_2.toStorageType

/-- `%|-%<:%` -/
inductive Spec.Fieldtype_sub : Context → FieldType → FieldType → Prop where
  | const {C : Context} {zt_1 zt_2 : StorageType} :
      Spec.Storagetype_sub C zt_1 zt_2 →
      Spec.Fieldtype_sub C (FieldType.mk none zt_1) (FieldType.mk none zt_2)
  | var {C : Context} {zt_1 zt_2 : StorageType} :
      Spec.Storagetype_sub C zt_1 zt_2 →
      Spec.Storagetype_sub C zt_2 zt_1 →
      Spec.Fieldtype_sub C (FieldType.mk (some Mut.MUT) zt_1) (FieldType.mk (some Mut.MUT) zt_2)
end

/-- `%|-%:OK` -/
inductive Spec.Localtype_ok : Context → LocalType → Prop where
  | mk {C : Context} {init : Init} {t : ValType} :
      Spec.Valtype_ok C t →
      Spec.Localtype_ok C (LocalType.mk init t)

/-- `%|-%:OK` -/
inductive Spec.Instrtype_ok : Context → InstrType → Prop where
  | mk {C : Context} {t_1s : List ValType} {xs : List Idx} {t_2s : List ValType} {lcts : List LocalType} :
      Spec.Resulttype_ok C t_1s →
      Spec.Resulttype_ok C t_2s →
      lcts.length = xs.length →
      (∀ lct x, (lct, x) ∈ List.zip lcts xs → C.LOCALS[x.toNat]? = some lct) →
      Spec.Instrtype_ok C (InstrType.mk t_1s xs t_2s)

/-- `%|-%:%` -/
inductive Spec.Subtype_ok : Context → SubType → OkTypeIdx → Prop where
  | mk {C : Context} {xs : List Idx} {comptype : CompType} {x_0 : Idx} {comptype's : List CompType}
      {yyss : List (List TypeUse)} {final? : Option Final} :
      xs.length ≤ 1 →
      (∀ x_1 ∈ xs, x_1.toNat < x_0.toNat) →
      comptype's.length = xs.length →
      comptype's.length = yyss.length →
      (∀ comptype' x_2 yys, (comptype', x_2, yys) ∈ List.zip comptype's (List.zip xs yyss) → ∃ deftype ∈ C.TYPES[x_2.toNat]?, Spec.unrolldt deftype = some (SubType.SUB none yys comptype')) →
      Spec.Comptype_ok C comptype →
      (∀ comptype'_1 ∈ comptype's, Spec.Comptype_sub C comptype comptype'_1) →
      Spec.Subtype_ok C (SubType.SUB final? (xs.map TypeUse.IDX) comptype) (OkTypeIdx.OK x_0)

/-- `%|-%:%` -/
inductive Spec.Rectype_ok : Context → RecType → OkTypeIdx → Prop where
  | empty {C : Context} {x : Idx} :
      Spec.Rectype_ok C (RecType.REC []) (OkTypeIdx.OK x)
  | cons {C : Context} {subtype_1 : SubType} {subtypes : List SubType} {x : Idx} {c : uN 32} :
      Spec.Subtype_ok C subtype_1 (OkTypeIdx.OK x) →
      uN.mk? 32 (x.toNat + 1) = some c →
      Spec.Rectype_ok C (RecType.REC subtypes) (OkTypeIdx.OK c) →
      Spec.Rectype_ok C (RecType.REC ([subtype_1] ++ subtypes)) (OkTypeIdx.OK x)

/-- `%|-%:OK` -/
inductive Spec.Tagtype_ok : Context → TagType → Prop where
  | mk {C : Context} {typeuse : TypeUse} {t_1s : List ValType} :
      Spec.Typeuse_ok C typeuse →
      Spec.Expand_use typeuse C (CompType.FUNC t_1s []) →
      Spec.Tagtype_ok C typeuse

/-- `%|-%:OK` -/
inductive Spec.Globaltype_ok : Context → GlobalType → Prop where
  | mk {C : Context} {t : ValType} {mut? : Option Mut} :
      Spec.Valtype_ok C t →
      Spec.Globaltype_ok C (GlobalType.mk mut? t)

/-- `%|-%:OK` -/
inductive Spec.Tabletype_ok : Context → TableType → Prop where
  | mk {C : Context} {addrtype : AddrType} {limits : Limits} {reftype : RefType} :
      1 ≤ 2 ^ Spec.size addrtype.toNumType →
      Spec.Limits_ok C limits (2 ^ Spec.size addrtype.toNumType - 1) →
      Spec.Reftype_ok C reftype →
      Spec.Tabletype_ok C (TableType.mk addrtype limits reftype)

/-- `%|-%:OK` -/
inductive Spec.Externtype_ok : Context → ExternType → Prop where
  | tag {C : Context} {tagtype : TagType} :
      Spec.Tagtype_ok C tagtype →
      Spec.Externtype_ok C (ExternType.TAG tagtype)
  | global_ {C : Context} {globaltype : GlobalType} :
      Spec.Globaltype_ok C globaltype →
      Spec.Externtype_ok C (ExternType.GLOBAL globaltype)
  | mem {C : Context} {memtype : MemType} :
      Spec.Memtype_ok C memtype →
      Spec.Externtype_ok C (ExternType.MEM memtype)
  | table {C : Context} {tabletype : TableType} :
      Spec.Tabletype_ok C tabletype →
      Spec.Externtype_ok C (ExternType.TABLE tabletype)
  | func {C : Context} {typeuse : TypeUse} {t_1s t_2s : List ValType} :
      Spec.Typeuse_ok C typeuse →
      Spec.Expand_use typeuse C (CompType.FUNC t_1s t_2s) →
      Spec.Externtype_ok C (ExternType.FUNC typeuse)

/-- `%|-%<:%` -/
inductive Spec.Instrtype_sub : Context → InstrType → InstrType → Prop where
  | mk {C : Context} {t_11s : List ValType} {x_1s : List Idx} {t_12s t_21s : List ValType} {x_2s : List Idx}
      {t_22s : List ValType} {xs : List Idx} {ts : List ValType} :
      Spec.Resulttype_sub C t_21s t_11s →
      Spec.Resulttype_sub C t_12s t_22s →
      xs = Spec.setminus_ x_2s x_1s →
      ts.length = xs.length →
      (∀ t x, (t, x) ∈ List.zip ts xs → C.LOCALS[x.toNat]? = some (LocalType.mk Init.SET t)) →
      Spec.Instrtype_sub C (InstrType.mk t_11s x_1s t_12s) (InstrType.mk t_21s x_2s t_22s)

/-- `%|-%<:%` -/
inductive Spec.Limits_sub : Context → Limits → Limits → Prop where
  | max {C : Context} {n_1 m_1 n_2 : uN 64} {m_2? : Option Nat} {u? : Option (uN 64)} :
      (m_2?.mapM fun m_2 => uN.mk? 64 m_2) = some u? →
      n_1.toNat ≥ n_2.toNat →
      (∀ m_2_1 ∈ m_2?, m_1.toNat ≤ m_2_1) →
      Spec.Limits_sub C (Limits.mk n_1 (some m_1)) (Limits.mk n_2 u?)
  | eps {C : Context} {n_1 n_2 : uN 64} :
      n_1.toNat ≥ n_2.toNat →
      Spec.Limits_sub C (Limits.mk n_1 none) (Limits.mk n_2 none)

/-- `%|-%<:%` -/
inductive Spec.Tagtype_sub : Context → TagType → TagType → Prop where
  | mk {C : Context} {deftype_1 deftype_2 : DefType} :
      Spec.Deftype_sub C deftype_1 deftype_2 →
      Spec.Deftype_sub C deftype_2 deftype_1 →
      Spec.Tagtype_sub C deftype_1.toTypeUse deftype_2.toTypeUse

/-- `%|-%<:%` -/
inductive Spec.Globaltype_sub : Context → GlobalType → GlobalType → Prop where
  | const {C : Context} {valtype_1 valtype_2 : ValType} :
      Spec.Valtype_sub C valtype_1 valtype_2 →
      Spec.Globaltype_sub C (GlobalType.mk none valtype_1) (GlobalType.mk none valtype_2)
  | var {C : Context} {valtype_1 valtype_2 : ValType} :
      Spec.Valtype_sub C valtype_1 valtype_2 →
      Spec.Valtype_sub C valtype_2 valtype_1 →
      Spec.Globaltype_sub C (GlobalType.mk (some Mut.MUT) valtype_1) (GlobalType.mk (some Mut.MUT) valtype_2)

/-- `%|-%<:%` -/
inductive Spec.Memtype_sub : Context → MemType → MemType → Prop where
  | mk {C : Context} {addrtype : AddrType} {limits_1 : Limits} {share? : Option Share} {limits_2 : Limits} :
      Spec.Limits_sub C limits_1 limits_2 →
      Spec.Memtype_sub C (MemType.PAGE addrtype limits_1 share?) (MemType.PAGE addrtype limits_2 share?)

/-- `%|-%<:%` -/
inductive Spec.Tabletype_sub : Context → TableType → TableType → Prop where
  | mk {C : Context} {addrtype : AddrType} {limits_1 : Limits} {reftype_1 : RefType} {limits_2 : Limits}
      {reftype_2 : RefType} :
      Spec.Limits_sub C limits_1 limits_2 →
      Spec.Reftype_sub C reftype_1 reftype_2 →
      Spec.Reftype_sub C reftype_2 reftype_1 →
      Spec.Tabletype_sub C (TableType.mk addrtype limits_1 reftype_1) (TableType.mk addrtype limits_2 reftype_2)

/-- `%|-%<:%` -/
inductive Spec.Externtype_sub : Context → ExternType → ExternType → Prop where
  | tag {C : Context} {tagtype_1 tagtype_2 : TagType} :
      Spec.Tagtype_sub C tagtype_1 tagtype_2 →
      Spec.Externtype_sub C (ExternType.TAG tagtype_1) (ExternType.TAG tagtype_2)
  | global_ {C : Context} {globaltype_1 globaltype_2 : GlobalType} :
      Spec.Globaltype_sub C globaltype_1 globaltype_2 →
      Spec.Externtype_sub C (ExternType.GLOBAL globaltype_1) (ExternType.GLOBAL globaltype_2)
  | mem {C : Context} {memtype_1 memtype_2 : MemType} :
      Spec.Memtype_sub C memtype_1 memtype_2 →
      Spec.Externtype_sub C (ExternType.MEM memtype_1) (ExternType.MEM memtype_2)
  | table {C : Context} {tabletype_1 tabletype_2 : TableType} :
      Spec.Tabletype_sub C tabletype_1 tabletype_2 →
      Spec.Externtype_sub C (ExternType.TABLE tabletype_1) (ExternType.TABLE tabletype_2)
  | func {C : Context} {deftype_1 deftype_2 : DefType} :
      Spec.Deftype_sub C deftype_1 deftype_2 →
      Spec.Externtype_sub C (ExternType.FUNC deftype_1.toTypeUse) (ExternType.FUNC deftype_2.toTypeUse)

end Wasm
