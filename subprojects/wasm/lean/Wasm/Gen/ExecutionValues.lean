import Wasm.Gen.ExecutionConfigurations

/-!
Generated from `specification/wasm-latest/4.1-execution.values.spectec` of the WebAssembly specification. Do not edit.
-/

set_option linter.unusedVariables false

namespace Wasm

def Spec.default_ : ValType → Option (Option Val)
  | ValType.I32 => some (some (Val.CONST NumType.I32 (BitVec.ofNat 32 0)))
  | ValType.I64 => some (some (Val.CONST NumType.I64 (BitVec.ofNat 64 0)))
  | ValType.F32 => do
    let f ← Spec.fzero (Spec.size NumType.F32)
    some (some (Val.CONST NumType.F32 f))
  | ValType.F64 => do
    let f ← Spec.fzero (Spec.size NumType.F64)
    some (some (Val.CONST NumType.F64 f))
  | ValType.V128 => some (some (Val.VCONST VecType.V128 (BitVec.ofNat 128 0)))
  | ValType.REF (some Null.NULL) ht => some (some Val.REF_NULL_ADDR)
  | ValType.REF none ht => some none
  | _ => none

/-- `|-%DEFAULTABLE` -/
inductive Spec.Defaultable : ValType → Prop where
  | mk {t : ValType} {val? : Option Val} :
      Spec.default_ t = some val? →
      val? ≠ none →
      Spec.Defaultable t

theorem LoadOp_of_Inn (v : Inn) : LoadOp.Inn v = LoadOp v.toNumType := by cases v <;> rfl

theorem StoreOp_of_Inn (v : Inn) : StoreOp.Inn v = StoreOp v.toNumType := by cases v <;> rfl

mutual
/-- `%|-%:%` -/
inductive Spec.Instr_ok : Context → Instr → InstrType → Prop where
  | nop {C : Context} :
      Spec.Instr_ok C Instr.NOP (InstrType.mk [] [] [])
  | unreachable {C : Context} {t_1s t_2s : List ValType} :
      Spec.Instrtype_ok C (InstrType.mk t_1s [] t_2s) →
      Spec.Instr_ok C Instr.UNREACHABLE (InstrType.mk t_1s [] t_2s)
  | drop {C : Context} {t : ValType} :
      Spec.Valtype_ok C t →
      Spec.Instr_ok C Instr.DROP (InstrType.mk [t] [] [])
  | select_expl {C : Context} {t : ValType} :
      Spec.Valtype_ok C t →
      Spec.Instr_ok C (Instr.SELECT (some [t])) (InstrType.mk [t, t, ValType.I32] [] [t])
  | select_impl {C : Context} {t t' : ValType} {numtype : NumType} {vectype : VecType} :
      Spec.Valtype_ok C t →
      Spec.Valtype_sub C t t' →
      t' = numtype.toValType ∨ t' = vectype.toValType →
      Spec.Instr_ok C (Instr.SELECT none) (InstrType.mk [t, t, ValType.I32] [] [t])
  | block {C : Context} {bt : BlockType} {instrs : List Instr} {t_1s t_2s : List ValType} {xs : List Idx} :
      Spec.Blocktype_ok C bt (InstrType.mk t_1s [] t_2s) →
      Spec.Instrs_ok { C with LABELS := [t_2s] ++ C.LABELS } instrs (InstrType.mk t_1s xs t_2s) →
      Spec.Instr_ok C (Instr.BLOCK bt instrs) (InstrType.mk t_1s [] t_2s)
  | loop {C : Context} {bt : BlockType} {instrs : List Instr} {t_1s t_2s : List ValType} {xs : List Idx} :
      Spec.Blocktype_ok C bt (InstrType.mk t_1s [] t_2s) →
      Spec.Instrs_ok { C with LABELS := [t_1s] ++ C.LABELS } instrs (InstrType.mk t_1s xs t_2s) →
      Spec.Instr_ok C (Instr.LOOP bt instrs) (InstrType.mk t_1s [] t_2s)
  | if_ {C : Context} {bt : BlockType} {instr_1s instr_2s : List Instr} {t_1s t_2s : List ValType} {x_1s x_2s : List Idx} :
      Spec.Blocktype_ok C bt (InstrType.mk t_1s [] t_2s) →
      Spec.Instrs_ok { C with LABELS := [t_2s] ++ C.LABELS } instr_1s (InstrType.mk t_1s x_1s t_2s) →
      Spec.Instrs_ok { C with LABELS := [t_2s] ++ C.LABELS } instr_2s (InstrType.mk t_1s x_2s t_2s) →
      Spec.Instr_ok C (Instr.IF_ELSE bt instr_1s instr_2s) (InstrType.mk (t_1s ++ [ValType.I32]) [] t_2s)
  | br {C : Context} {l : LabelIdx} {t_1s ts t_2s : List ValType} :
      C.LABELS[l.toNat]? = some ts →
      Spec.Instrtype_ok C (InstrType.mk t_1s [] t_2s) →
      Spec.Instr_ok C (Instr.BR l) (InstrType.mk (t_1s ++ ts) [] t_2s)
  | br_if {C : Context} {l : LabelIdx} {ts : List ValType} :
      C.LABELS[l.toNat]? = some ts →
      Spec.Instr_ok C (Instr.BR_IF l) (InstrType.mk (ts ++ [ValType.I32]) [] ts)
  | br_table {C : Context} {ls : List LabelIdx} {l' : LabelIdx} {t_1s ts t_2s : List ValType} {resulttype_1 : ResultType} :
      (∀ l ∈ ls, C.LABELS[l.toNat]?.isSome = true) →
      (∀ l ∈ ls, ∀ resulttype, C.LABELS[l.toNat]? = some resulttype → Spec.Resulttype_sub C ts resulttype) →
      C.LABELS[l'.toNat]? = some resulttype_1 →
      Spec.Resulttype_sub C ts resulttype_1 →
      Spec.Instrtype_ok C (InstrType.mk (t_1s ++ (ts ++ [ValType.I32])) [] t_2s) →
      Spec.Instr_ok C (Instr.BR_TABLE ls l') (InstrType.mk (t_1s ++ (ts ++ [ValType.I32])) [] t_2s)
  | br_on_null {C : Context} {l : LabelIdx} {ts : List ValType} {ht : HeapType} :
      C.LABELS[l.toNat]? = some ts →
      Spec.Heaptype_ok C ht →
      Spec.Instr_ok C (Instr.BR_ON_NULL l) (InstrType.mk (ts ++ [ValType.REF (some Null.NULL) ht]) [] (ts ++ [ValType.REF none ht]))
  | br_on_non_null {C : Context} {l : LabelIdx} {ts : List ValType} {ht : HeapType} {null? : Option Null} :
      C.LABELS[l.toNat]? = some (ts ++ [ValType.REF null? ht]) →
      Spec.Instr_ok C (Instr.BR_ON_NON_NULL l) (InstrType.mk (ts ++ [ValType.REF (some Null.NULL) ht]) [] ts)
  | br_on_cast {C : Context} {l : LabelIdx} {rt_1 rt_2 : RefType} {ts : List ValType} {rt : RefType} :
      C.LABELS[l.toNat]? = some (ts ++ [rt.toValType]) →
      Spec.Reftype_ok C rt_1 →
      Spec.Reftype_ok C rt_2 →
      Spec.Reftype_sub C rt_2 rt_1 →
      Spec.Reftype_sub C rt_2 rt →
      Spec.Instr_ok C (Instr.BR_ON_CAST l rt_1 rt_2) (InstrType.mk (ts ++ [rt_1.toValType]) [] (ts ++ [(Spec.diffrt rt_1 rt_2).toValType]))
  | br_on_cast_fail {C : Context} {l : LabelIdx} {rt_1 rt_2 : RefType} {ts : List ValType} {rt : RefType} :
      C.LABELS[l.toNat]? = some (ts ++ [rt.toValType]) →
      Spec.Reftype_ok C rt_1 →
      Spec.Reftype_ok C rt_2 →
      Spec.Reftype_sub C rt_2 rt_1 →
      Spec.Reftype_sub C (Spec.diffrt rt_1 rt_2) rt →
      Spec.Instr_ok C (Instr.BR_ON_CAST_FAIL l rt_1 rt_2) (InstrType.mk (ts ++ [rt_1.toValType]) [] (ts ++ [rt_2.toValType]))
  | call {C : Context} {x : Idx} {t_1s t_2s : List ValType} {deftype : DefType} :
      C.FUNCS[x.toNat]? = some deftype →
      Spec.Expand deftype (CompType.FUNC t_1s t_2s) →
      Spec.Instr_ok C (Instr.CALL x) (InstrType.mk t_1s [] t_2s)
  | call_ref {C : Context} {x : Idx} {t_1s t_2s : List ValType} {deftype : DefType} :
      C.TYPES[x.toNat]? = some deftype →
      Spec.Expand deftype (CompType.FUNC t_1s t_2s) →
      Spec.Instr_ok C (Instr.CALL_REF (TypeUse.IDX x)) (InstrType.mk (t_1s ++ [ValType.REF (some Null.NULL) (HeapType.IDX x)]) [] t_2s)
  | call_indirect {C : Context} {x y : Idx} {t_1s : List ValType} {at_ : AddrType} {t_2s : List ValType} {lim : Limits}
      {rt : RefType} {deftype : DefType} :
      C.TABLES[x.toNat]? = some (TableType.mk at_ lim rt) →
      Spec.Reftype_sub C rt (RefType.REF (some Null.NULL) HeapType.FUNC) →
      C.TYPES[y.toNat]? = some deftype →
      Spec.Expand deftype (CompType.FUNC t_1s t_2s) →
      Spec.Instr_ok C (Instr.CALL_INDIRECT x (TypeUse.IDX y)) (InstrType.mk (t_1s ++ [at_.toValType]) [] t_2s)
  | return_ {C : Context} {t_1s ts t_2s : List ValType} :
      C.RETURN = some ts →
      Spec.Instrtype_ok C (InstrType.mk t_1s [] t_2s) →
      Spec.Instr_ok C Instr.RETURN (InstrType.mk (t_1s ++ ts) [] t_2s)
  | return_call {C : Context} {x : Idx} {t_3s t_1s t_4s t_2s t'_2s : List ValType} {deftype : DefType} :
      C.FUNCS[x.toNat]? = some deftype →
      Spec.Expand deftype (CompType.FUNC t_1s t_2s) →
      C.RETURN = some t'_2s →
      Spec.Resulttype_sub C t_2s t'_2s →
      Spec.Instrtype_ok C (InstrType.mk t_3s [] t_4s) →
      Spec.Instr_ok C (Instr.RETURN_CALL x) (InstrType.mk (t_3s ++ t_1s) [] t_4s)
  | return_call_ref {C : Context} {x : Idx} {t_3s t_1s t_4s t_2s t'_2s : List ValType} {deftype : DefType} :
      C.TYPES[x.toNat]? = some deftype →
      Spec.Expand deftype (CompType.FUNC t_1s t_2s) →
      C.RETURN = some t'_2s →
      Spec.Resulttype_sub C t_2s t'_2s →
      Spec.Instrtype_ok C (InstrType.mk t_3s [] t_4s) →
      Spec.Instr_ok C (Instr.RETURN_CALL_REF (TypeUse.IDX x)) (InstrType.mk (t_3s ++ (t_1s ++ [ValType.REF (some Null.NULL) (HeapType.IDX x)])) [] t_4s)
  | return_call_indirect {C : Context} {x y : Idx} {t_3s t_1s : List ValType} {at_ : AddrType} {t_4s : List ValType}
      {lim : Limits} {rt : RefType} {t_2s t'_2s : List ValType} {deftype : DefType} :
      C.TABLES[x.toNat]? = some (TableType.mk at_ lim rt) →
      Spec.Reftype_sub C rt (RefType.REF (some Null.NULL) HeapType.FUNC) →
      C.TYPES[y.toNat]? = some deftype →
      Spec.Expand deftype (CompType.FUNC t_1s t_2s) →
      C.RETURN = some t'_2s →
      Spec.Resulttype_sub C t_2s t'_2s →
      Spec.Instrtype_ok C (InstrType.mk t_3s [] t_4s) →
      Spec.Instr_ok C (Instr.RETURN_CALL_INDIRECT x (TypeUse.IDX y)) (InstrType.mk (t_3s ++ (t_1s ++ [at_.toValType])) [] t_4s)
  | throw {C : Context} {x : Idx} {t_1s ts t_2s : List ValType} {tagtype : TagType} {deftype : DefType} :
      C.TAGS[x.toNat]? = some tagtype →
      Spec.as_deftype tagtype = some deftype →
      Spec.Expand deftype (CompType.FUNC ts []) →
      Spec.Instrtype_ok C (InstrType.mk t_1s [] t_2s) →
      Spec.Instr_ok C (Instr.THROW x) (InstrType.mk (t_1s ++ ts) [] t_2s)
  | throw_ref {C : Context} {t_1s t_2s : List ValType} :
      Spec.Instrtype_ok C (InstrType.mk t_1s [] t_2s) →
      Spec.Instr_ok C Instr.THROW_REF (InstrType.mk (t_1s ++ [ValType.REF (some Null.NULL) HeapType.EXN]) [] t_2s)
  | try_table {C : Context} {bt : BlockType} {catchs : List Catch} {instrs : List Instr} {t_1s t_2s : List ValType}
      {xs : List Idx} :
      Spec.Blocktype_ok C bt (InstrType.mk t_1s [] t_2s) →
      Spec.Instrs_ok { C with LABELS := [t_2s] ++ C.LABELS } instrs (InstrType.mk t_1s xs t_2s) →
      (∀ catch_ ∈ catchs, Spec.Catch_ok C catch_) →
      Spec.Instr_ok C (Instr.TRY_TABLE bt catchs instrs) (InstrType.mk t_1s [] t_2s)
  | try_ {C : Context} {bt : BlockType} {instrs : List Instr} {clauses : List Clause} {t_1s t_2s : List ValType}
      {xs : List Idx} :
      Spec.Blocktype_ok C bt (InstrType.mk t_1s [] t_2s) →
      Spec.Instrs_ok { C with LABELS := [t_2s] ++ C.LABELS } instrs (InstrType.mk t_1s xs t_2s) →
      (∀ clause ∈ clauses, Spec.Clause_ok C clause t_2s) →
      Spec.Instr_ok C (Instr.TRY bt instrs clauses) (InstrType.mk t_1s [] t_2s)
  | try_delegate {C : Context} {bt : BlockType} {instrs : List Instr} {l : LabelIdx} {t_1s t_2s : List ValType}
      {xs : List Idx} {ts : List ValType} :
      Spec.Blocktype_ok C bt (InstrType.mk t_1s [] t_2s) →
      Spec.Instrs_ok { C with LABELS := [t_2s] ++ C.LABELS } instrs (InstrType.mk t_1s xs t_2s) →
      C.LABELS[l.toNat]? = some ts →
      Spec.Instr_ok C (Instr.TRY_DELEGATE bt instrs l) (InstrType.mk t_1s [] t_2s)
  | rethrow {C : Context} {l : LabelIdx} {t_1s t_2s : List ValType} {n : Nat} :
      n + l.toNat + 1 = C.LABELS.length →
      n ∈ C.CATCHES →
      Spec.Instrtype_ok C (InstrType.mk t_1s [] t_2s) →
      Spec.Instr_ok C (Instr.RETHROW l) (InstrType.mk t_1s [] t_2s)
  | ref_null {C : Context} {ht : HeapType} :
      Spec.Heaptype_ok C ht →
      Spec.Instr_ok C (Instr.REF_NULL ht) (InstrType.mk [] [] [ValType.REF (some Null.NULL) ht])
  | ref_func {C : Context} {x : Idx} {dt : DefType} :
      C.FUNCS[x.toNat]? = some dt →
      x ∈ C.REFS →
      Spec.Instr_ok C (Instr.REF_FUNC x) (InstrType.mk [] [] [ValType.REF none dt.toHeapType])
  | ref_i31 {C : Context} :
      Spec.Instr_ok C Instr.REF_I31 (InstrType.mk [ValType.I32] [] [ValType.REF none HeapType.I31])
  | ref_is_null {C : Context} {ht : HeapType} :
      Spec.Heaptype_ok C ht →
      Spec.Instr_ok C Instr.REF_IS_NULL (InstrType.mk [ValType.REF (some Null.NULL) ht] [] [ValType.I32])
  | ref_as_non_null {C : Context} {ht : HeapType} :
      Spec.Heaptype_ok C ht →
      Spec.Instr_ok C Instr.REF_AS_NON_NULL (InstrType.mk [ValType.REF (some Null.NULL) ht] [] [ValType.REF none ht])
  | ref_eq {C : Context} :
      Spec.Instr_ok C Instr.REF_EQ (InstrType.mk [ValType.REF (some Null.NULL) HeapType.EQ, ValType.REF (some Null.NULL) HeapType.EQ] [] [ValType.I32])
  | ref_test {C : Context} {rt rt' : RefType} :
      Spec.Reftype_ok C rt →
      Spec.Reftype_ok C rt' →
      Spec.Reftype_sub C rt rt' →
      Spec.Instr_ok C (Instr.REF_TEST rt) (InstrType.mk [rt'.toValType] [] [ValType.I32])
  | ref_cast {C : Context} {rt rt' : RefType} :
      Spec.Reftype_ok C rt →
      Spec.Reftype_ok C rt' →
      Spec.Reftype_sub C rt rt' →
      Spec.Instr_ok C (Instr.REF_CAST rt) (InstrType.mk [rt'.toValType] [] [rt.toValType])
  | i31_get {C : Context} {sx : Sx} :
      Spec.Instr_ok C (Instr.I31_GET sx) (InstrType.mk [ValType.REF (some Null.NULL) HeapType.I31] [] [ValType.I32])
  | struct_new {C : Context} {x : Idx} {zts : List StorageType} {mut?s : List (Option Mut)} {deftype : DefType} :
      C.TYPES[x.toNat]? = some deftype →
      mut?s.length = zts.length →
      Spec.Expand deftype (CompType.STRUCT ((List.zip mut?s zts).map fun (mut?, zt_1) => FieldType.mk mut? zt_1)) →
      Spec.Instr_ok C (Instr.STRUCT_NEW x) (InstrType.mk (zts.map Spec.unpack) [] [ValType.REF none (HeapType.IDX x)])
  | struct_new_default {C : Context} {x : Idx} {mut?s : List (Option Mut)} {zts : List StorageType} {deftype : DefType} :
      C.TYPES[x.toNat]? = some deftype →
      mut?s.length = zts.length →
      Spec.Expand deftype (CompType.STRUCT ((List.zip mut?s zts).map fun (mut?, zt) => FieldType.mk mut? zt)) →
      (∀ zt_1 ∈ zts, Spec.Defaultable (Spec.unpack zt_1)) →
      Spec.Instr_ok C (Instr.STRUCT_NEW_DEFAULT x) (InstrType.mk [] [] [ValType.REF none (HeapType.IDX x)])
  | struct_get {C : Context} {sx? : Option Sx} {x : Idx} {i : FieldIdx} {zt : StorageType} {fts : List FieldType}
      {mut? : Option Mut} {deftype : DefType} :
      C.TYPES[x.toNat]? = some deftype →
      Spec.Expand deftype (CompType.STRUCT fts) →
      fts[i.toNat]? = some (FieldType.mk mut? zt) →
      (sx? ≠ none ↔ Spec.is_packtype zt = true) →
      Spec.Instr_ok C (Instr.STRUCT_GET sx? x i) (InstrType.mk [ValType.REF (some Null.NULL) (HeapType.IDX x)] [] [Spec.unpack zt])
  | struct_set {C : Context} {x : Idx} {i : FieldIdx} {zt : StorageType} {fts : List FieldType} {deftype : DefType} :
      C.TYPES[x.toNat]? = some deftype →
      Spec.Expand deftype (CompType.STRUCT fts) →
      fts[i.toNat]? = some (FieldType.mk (some Mut.MUT) zt) →
      Spec.Instr_ok C (Instr.STRUCT_SET x i) (InstrType.mk [ValType.REF (some Null.NULL) (HeapType.IDX x), Spec.unpack zt] [] [])
  | array_new {C : Context} {x : Idx} {zt : StorageType} {mut? : Option Mut} {deftype : DefType} :
      C.TYPES[x.toNat]? = some deftype →
      Spec.Expand deftype (CompType.ARRAY (FieldType.mk mut? zt)) →
      Spec.Instr_ok C (Instr.ARRAY_NEW x) (InstrType.mk [Spec.unpack zt, ValType.I32] [] [ValType.REF none (HeapType.IDX x)])
  | array_new_default {C : Context} {x : Idx} {mut? : Option Mut} {zt : StorageType} {deftype : DefType} :
      C.TYPES[x.toNat]? = some deftype →
      Spec.Expand deftype (CompType.ARRAY (FieldType.mk mut? zt)) →
      Spec.Defaultable (Spec.unpack zt) →
      Spec.Instr_ok C (Instr.ARRAY_NEW_DEFAULT x) (InstrType.mk [ValType.I32] [] [ValType.REF none (HeapType.IDX x)])
  | array_new_fixed {C : Context} {x : Idx} {n : uN 32} {zt : StorageType} {mut? : Option Mut} {deftype : DefType} :
      C.TYPES[x.toNat]? = some deftype →
      Spec.Expand deftype (CompType.ARRAY (FieldType.mk mut? zt)) →
      Spec.Instr_ok C (Instr.ARRAY_NEW_FIXED x n) (InstrType.mk (List.replicate n.toNat (Spec.unpack zt)) [] [ValType.REF none (HeapType.IDX x)])
  | array_new_elem {C : Context} {x y : Idx} {mut? : Option Mut} {rt : RefType} {deftype : DefType} {elemtype : ElemType} :
      C.TYPES[x.toNat]? = some deftype →
      Spec.Expand deftype (CompType.ARRAY (FieldType.mk mut? rt.toStorageType)) →
      C.ELEMS[y.toNat]? = some elemtype →
      Spec.Reftype_sub C elemtype rt →
      Spec.Instr_ok C (Instr.ARRAY_NEW_ELEM x y) (InstrType.mk [ValType.I32, ValType.I32] [] [ValType.REF none (HeapType.IDX x)])
  | array_new_data {C : Context} {x y : Idx} {mut? : Option Mut} {zt : StorageType} {numtype : NumType}
      {vectype : VecType} {deftype : DefType} :
      C.TYPES[x.toNat]? = some deftype →
      Spec.Expand deftype (CompType.ARRAY (FieldType.mk mut? zt)) →
      Spec.unpack zt = numtype.toValType ∨ Spec.unpack zt = vectype.toValType →
      C.DATAS[y.toNat]? = some DataType.OK →
      Spec.Instr_ok C (Instr.ARRAY_NEW_DATA x y) (InstrType.mk [ValType.I32, ValType.I32] [] [ValType.REF none (HeapType.IDX x)])
  | array_get {C : Context} {sx? : Option Sx} {x : Idx} {zt : StorageType} {mut? : Option Mut} {deftype : DefType} :
      C.TYPES[x.toNat]? = some deftype →
      Spec.Expand deftype (CompType.ARRAY (FieldType.mk mut? zt)) →
      (sx? ≠ none ↔ Spec.is_packtype zt = true) →
      Spec.Instr_ok C (Instr.ARRAY_GET sx? x) (InstrType.mk [ValType.REF (some Null.NULL) (HeapType.IDX x), ValType.I32] [] [Spec.unpack zt])
  | array_set {C : Context} {x : Idx} {zt : StorageType} {deftype : DefType} :
      C.TYPES[x.toNat]? = some deftype →
      Spec.Expand deftype (CompType.ARRAY (FieldType.mk (some Mut.MUT) zt)) →
      Spec.Instr_ok C (Instr.ARRAY_SET x) (InstrType.mk [ValType.REF (some Null.NULL) (HeapType.IDX x), ValType.I32, Spec.unpack zt] [] [])
  | array_len {C : Context} :
      Spec.Instr_ok C Instr.ARRAY_LEN (InstrType.mk [ValType.REF (some Null.NULL) HeapType.ARRAY] [] [ValType.I32])
  | array_fill {C : Context} {x : Idx} {zt : StorageType} {deftype : DefType} :
      C.TYPES[x.toNat]? = some deftype →
      Spec.Expand deftype (CompType.ARRAY (FieldType.mk (some Mut.MUT) zt)) →
      Spec.Instr_ok C (Instr.ARRAY_FILL x) (InstrType.mk [ValType.REF (some Null.NULL) (HeapType.IDX x), ValType.I32, Spec.unpack zt, ValType.I32] [] [])
  | array_copy {C : Context} {x_1 x_2 : Idx} {zt_1 : StorageType} {mut? : Option Mut} {zt_2 : StorageType}
      {deftype deftype_1 : DefType} :
      C.TYPES[x_1.toNat]? = some deftype →
      Spec.Expand deftype (CompType.ARRAY (FieldType.mk (some Mut.MUT) zt_1)) →
      C.TYPES[x_2.toNat]? = some deftype_1 →
      Spec.Expand deftype_1 (CompType.ARRAY (FieldType.mk mut? zt_2)) →
      Spec.Storagetype_sub C zt_2 zt_1 →
      Spec.Instr_ok C (Instr.ARRAY_COPY x_1 x_2) (InstrType.mk [ValType.REF (some Null.NULL) (HeapType.IDX x_1), ValType.I32, ValType.REF (some Null.NULL) (HeapType.IDX x_2), ValType.I32, ValType.I32] [] [])
  | array_init_elem {C : Context} {x y : Idx} {zt : StorageType} {deftype : DefType} {elemtype : ElemType} :
      C.TYPES[x.toNat]? = some deftype →
      Spec.Expand deftype (CompType.ARRAY (FieldType.mk (some Mut.MUT) zt)) →
      C.ELEMS[y.toNat]? = some elemtype →
      Spec.Storagetype_sub C elemtype.toStorageType zt →
      Spec.Instr_ok C (Instr.ARRAY_INIT_ELEM x y) (InstrType.mk [ValType.REF (some Null.NULL) (HeapType.IDX x), ValType.I32, ValType.I32, ValType.I32] [] [])
  | array_init_data {C : Context} {x y : Idx} {zt : StorageType} {numtype : NumType} {vectype : VecType}
      {deftype : DefType} :
      C.TYPES[x.toNat]? = some deftype →
      Spec.Expand deftype (CompType.ARRAY (FieldType.mk (some Mut.MUT) zt)) →
      Spec.unpack zt = numtype.toValType ∨ Spec.unpack zt = vectype.toValType →
      C.DATAS[y.toNat]? = some DataType.OK →
      Spec.Instr_ok C (Instr.ARRAY_INIT_DATA x y) (InstrType.mk [ValType.REF (some Null.NULL) (HeapType.IDX x), ValType.I32, ValType.I32, ValType.I32] [] [])
  | extern_convert_any {C : Context} {null_1? null_2? : Option Null} :
      null_1? = null_2? →
      Spec.Instr_ok C Instr.EXTERN_CONVERT_ANY (InstrType.mk [ValType.REF null_1? HeapType.ANY] [] [ValType.REF null_2? HeapType.EXTERN])
  | any_convert_extern {C : Context} {null_1? null_2? : Option Null} :
      null_1? = null_2? →
      Spec.Instr_ok C Instr.ANY_CONVERT_EXTERN (InstrType.mk [ValType.REF null_1? HeapType.EXTERN] [] [ValType.REF null_2? HeapType.ANY])
  | local_get {C : Context} {x : Idx} {t : ValType} :
      C.LOCALS[x.toNat]? = some (LocalType.mk Init.SET t) →
      Spec.Instr_ok C (Instr.LOCAL_GET x) (InstrType.mk [] [] [t])
  | local_set {C : Context} {x : Idx} {t : ValType} {init : Init} :
      C.LOCALS[x.toNat]? = some (LocalType.mk init t) →
      Spec.Instr_ok C (Instr.LOCAL_SET x) (InstrType.mk [t] [x] [])
  | local_tee {C : Context} {x : Idx} {t : ValType} {init : Init} :
      C.LOCALS[x.toNat]? = some (LocalType.mk init t) →
      Spec.Instr_ok C (Instr.LOCAL_TEE x) (InstrType.mk [t] [x] [t])
  | global_get {C : Context} {x : Idx} {t : ValType} {mut? : Option Mut} :
      C.GLOBALS[x.toNat]? = some (GlobalType.mk mut? t) →
      Spec.Instr_ok C (Instr.GLOBAL_GET x) (InstrType.mk [] [] [t])
  | global_set {C : Context} {x : Idx} {t : ValType} :
      C.GLOBALS[x.toNat]? = some (GlobalType.mk (some Mut.MUT) t) →
      Spec.Instr_ok C (Instr.GLOBAL_SET x) (InstrType.mk [t] [] [])
  | table_get {C : Context} {x : Idx} {at_ : AddrType} {rt : RefType} {lim : Limits} :
      C.TABLES[x.toNat]? = some (TableType.mk at_ lim rt) →
      Spec.Instr_ok C (Instr.TABLE_GET x) (InstrType.mk [at_.toValType] [] [rt.toValType])
  | table_set {C : Context} {x : Idx} {at_ : AddrType} {rt : RefType} {lim : Limits} :
      C.TABLES[x.toNat]? = some (TableType.mk at_ lim rt) →
      Spec.Instr_ok C (Instr.TABLE_SET x) (InstrType.mk [at_.toValType, rt.toValType] [] [])
  | table_size {C : Context} {x : Idx} {at_ : AddrType} {lim : Limits} {rt : RefType} :
      C.TABLES[x.toNat]? = some (TableType.mk at_ lim rt) →
      Spec.Instr_ok C (Instr.TABLE_SIZE x) (InstrType.mk [] [] [at_.toValType])
  | table_grow {C : Context} {x : Idx} {rt : RefType} {at_ : AddrType} {lim : Limits} :
      C.TABLES[x.toNat]? = some (TableType.mk at_ lim rt) →
      Spec.Instr_ok C (Instr.TABLE_GROW x) (InstrType.mk [rt.toValType, at_.toValType] [] [at_.toValType])
  | table_fill {C : Context} {x : Idx} {at_ : AddrType} {rt : RefType} {lim : Limits} :
      C.TABLES[x.toNat]? = some (TableType.mk at_ lim rt) →
      Spec.Instr_ok C (Instr.TABLE_FILL x) (InstrType.mk [at_.toValType, rt.toValType, at_.toValType] [] [])
  | table_copy {C : Context} {x_1 x_2 : Idx} {at_1 at_2 : AddrType} {lim_1 : Limits} {rt_1 : RefType} {lim_2 : Limits}
      {rt_2 : RefType} :
      C.TABLES[x_1.toNat]? = some (TableType.mk at_1 lim_1 rt_1) →
      C.TABLES[x_2.toNat]? = some (TableType.mk at_2 lim_2 rt_2) →
      Spec.Reftype_sub C rt_2 rt_1 →
      Spec.Instr_ok C (Instr.TABLE_COPY x_1 x_2) (InstrType.mk [at_1.toValType, at_2.toValType, (Spec.minat at_1 at_2).toValType] [] [])
  | table_init {C : Context} {x y : Idx} {at_ : AddrType} {lim : Limits} {rt_1 rt_2 : RefType} :
      C.TABLES[x.toNat]? = some (TableType.mk at_ lim rt_1) →
      C.ELEMS[y.toNat]? = some rt_2 →
      Spec.Reftype_sub C rt_2 rt_1 →
      Spec.Instr_ok C (Instr.TABLE_INIT x y) (InstrType.mk [at_.toValType, ValType.I32, ValType.I32] [] [])
  | elem_drop {C : Context} {x : Idx} {rt : RefType} :
      C.ELEMS[x.toNat]? = some rt →
      Spec.Instr_ok C (Instr.ELEM_DROP x) (InstrType.mk [] [] [])
  | atomic_load_num {C : Context} {inn : Inn} {x : Idx} {memarg : MemArg} {at_ : AddrType} {lim : Limits}
      {share? : Option Share} :
      C.MEMS[x.toNat]? = some (MemType.PAGE at_ lim share?) →
      Spec.Memarg_ok_atomic memarg at_ (Spec.sizenn inn.toNumType) →
      Spec.Instr_ok C (Instr.ATOMIC_LOAD inn.toNumType none x memarg) (InstrType.mk [at_.toValType] [] [inn.toValType])
  | atomic_load_pack {C : Context} {inn : Inn} {K : Nat} {x : Idx} {memarg : MemArg} {at_ : AddrType} {lim : Limits}
      {share? : Option Share} (h : Sz.mk_ok K) (h_1 : StoreOp.Inn.mk_ok inn (Sz.mk K h)) :
      C.MEMS[x.toNat]? = some (MemType.PAGE at_ lim share?) →
      Spec.Memarg_ok_atomic memarg at_ K →
      Spec.Instr_ok C (Instr.ATOMIC_LOAD inn.toNumType (some (cast (StoreOp_of_Inn inn) (StoreOp.Inn.mk (Sz.mk K h) h_1))) x memarg) (InstrType.mk [at_.toValType] [] [inn.toValType])
  | atomic_store_num {C : Context} {inn : Inn} {x : Idx} {memarg : MemArg} {at_ : AddrType} {lim : Limits}
      {share? : Option Share} :
      C.MEMS[x.toNat]? = some (MemType.PAGE at_ lim share?) →
      Spec.Memarg_ok_atomic memarg at_ (Spec.sizenn inn.toNumType) →
      Spec.Instr_ok C (Instr.ATOMIC_STORE inn.toNumType none x memarg) (InstrType.mk [at_.toValType, inn.toValType] [] [])
  | atomic_store_pack {C : Context} {inn : Inn} {K : Nat} {x : Idx} {memarg : MemArg} {at_ : AddrType} {lim : Limits}
      {share? : Option Share} (h : Sz.mk_ok K) (h_1 : StoreOp.Inn.mk_ok inn (Sz.mk K h)) :
      C.MEMS[x.toNat]? = some (MemType.PAGE at_ lim share?) →
      Spec.Memarg_ok_atomic memarg at_ K →
      Spec.Instr_ok C (Instr.ATOMIC_STORE inn.toNumType (some (cast (StoreOp_of_Inn inn) (StoreOp.Inn.mk (Sz.mk K h) h_1))) x memarg) (InstrType.mk [at_.toValType, inn.toValType] [] [])
  | atomic_rmw_num {C : Context} {inn : Inn} {atop : Atop} {x : Idx} {memarg : MemArg} {at_ : AddrType} {lim : Limits}
      {share? : Option Share} :
      C.MEMS[x.toNat]? = some (MemType.PAGE at_ lim share?) →
      Spec.Memarg_ok_atomic memarg at_ (Spec.sizenn inn.toNumType) →
      Spec.Instr_ok C (Instr.ATOMIC_RMW inn.toNumType none atop x memarg) (InstrType.mk [at_.toValType, inn.toValType] [] [inn.toValType])
  | atomic_rmw_pack {C : Context} {inn : Inn} {K : Nat} {atop : Atop} {x : Idx} {memarg : MemArg} {at_ : AddrType}
      {lim : Limits} {share? : Option Share} (h : Sz.mk_ok K) (h_1 : StoreOp.Inn.mk_ok inn (Sz.mk K h)) :
      C.MEMS[x.toNat]? = some (MemType.PAGE at_ lim share?) →
      Spec.Memarg_ok_atomic memarg at_ K →
      Spec.Instr_ok C (Instr.ATOMIC_RMW inn.toNumType (some (cast (StoreOp_of_Inn inn) (StoreOp.Inn.mk (Sz.mk K h) h_1))) atop x memarg) (InstrType.mk [at_.toValType, inn.toValType] [] [inn.toValType])
  | atomic_cmpxchg_num {C : Context} {inn : Inn} {x : Idx} {memarg : MemArg} {at_ : AddrType} {lim : Limits}
      {share? : Option Share} :
      C.MEMS[x.toNat]? = some (MemType.PAGE at_ lim share?) →
      Spec.Memarg_ok_atomic memarg at_ (Spec.sizenn inn.toNumType) →
      Spec.Instr_ok C (Instr.ATOMIC_CMPXCHG inn.toNumType none x memarg) (InstrType.mk [at_.toValType, inn.toValType, inn.toValType] [] [inn.toValType])
  | atomic_cmpxchg_pack {C : Context} {inn : Inn} {K : Nat} {x : Idx} {memarg : MemArg} {at_ : AddrType} {lim : Limits}
      {share? : Option Share} (h : Sz.mk_ok K) (h_1 : StoreOp.Inn.mk_ok inn (Sz.mk K h)) :
      C.MEMS[x.toNat]? = some (MemType.PAGE at_ lim share?) →
      Spec.Memarg_ok_atomic memarg at_ K →
      Spec.Instr_ok C (Instr.ATOMIC_CMPXCHG inn.toNumType (some (cast (StoreOp_of_Inn inn) (StoreOp.Inn.mk (Sz.mk K h) h_1))) x memarg) (InstrType.mk [at_.toValType, inn.toValType, inn.toValType] [] [inn.toValType])
  | memory_notify {C : Context} {x : Idx} {memarg : MemArg} {at_ : AddrType} {lim : Limits} {share? : Option Share} :
      C.MEMS[x.toNat]? = some (MemType.PAGE at_ lim share?) →
      Spec.Memarg_ok_atomic memarg at_ 32 →
      Spec.Instr_ok C (Instr.MEMORY_NOTIFY x memarg) (InstrType.mk [at_.toValType, ValType.I32] [] [ValType.I32])
  | memory_wait {C : Context} {inn : Inn} {x : Idx} {memarg : MemArg} {at_ : AddrType} {lim : Limits}
      {share? : Option Share} :
      C.MEMS[x.toNat]? = some (MemType.PAGE at_ lim share?) →
      Spec.Memarg_ok_atomic memarg at_ (Spec.sizenn inn.toNumType) →
      Spec.Instr_ok C (Instr.MEMORY_WAIT inn.toNumType x memarg) (InstrType.mk [at_.toValType, inn.toValType, ValType.I64] [] [ValType.I32])
  | atomic_fence {C : Context} :
      Spec.Instr_ok C Instr.ATOMIC_FENCE (InstrType.mk [] [] [])
  | memory_size {C : Context} {x : Idx} {at_ : AddrType} {lim : Limits} {share? : Option Share} :
      C.MEMS[x.toNat]? = some (MemType.PAGE at_ lim share?) →
      Spec.Instr_ok C (Instr.MEMORY_SIZE x) (InstrType.mk [] [] [at_.toValType])
  | memory_grow {C : Context} {x : Idx} {at_ : AddrType} {lim : Limits} {share? : Option Share} :
      C.MEMS[x.toNat]? = some (MemType.PAGE at_ lim share?) →
      Spec.Instr_ok C (Instr.MEMORY_GROW x) (InstrType.mk [at_.toValType] [] [at_.toValType])
  | memory_fill {C : Context} {x : Idx} {at_ : AddrType} {lim : Limits} {share? : Option Share} :
      C.MEMS[x.toNat]? = some (MemType.PAGE at_ lim share?) →
      Spec.Instr_ok C (Instr.MEMORY_FILL x) (InstrType.mk [at_.toValType, ValType.I32, at_.toValType] [] [])
  | memory_copy {C : Context} {x_1 x_2 : Idx} {at_1 at_2 : AddrType} {lim_1 : Limits} {share_1? : Option Share}
      {lim_2 : Limits} {share_2? : Option Share} :
      C.MEMS[x_1.toNat]? = some (MemType.PAGE at_1 lim_1 share_1?) →
      C.MEMS[x_2.toNat]? = some (MemType.PAGE at_2 lim_2 share_2?) →
      Spec.Instr_ok C (Instr.MEMORY_COPY x_1 x_2) (InstrType.mk [at_1.toValType, at_2.toValType, (Spec.minat at_1 at_2).toValType] [] [])
  | memory_init {C : Context} {x y : Idx} {at_ : AddrType} {lim : Limits} {share? : Option Share} :
      C.MEMS[x.toNat]? = some (MemType.PAGE at_ lim share?) →
      C.DATAS[y.toNat]? = some DataType.OK →
      Spec.Instr_ok C (Instr.MEMORY_INIT x y) (InstrType.mk [at_.toValType, ValType.I32, ValType.I32] [] [])
  | data_drop {C : Context} {x : Idx} :
      C.DATAS[x.toNat]? = some DataType.OK →
      Spec.Instr_ok C (Instr.DATA_DROP x) (InstrType.mk [] [] [])
  | load_num {C : Context} {nt : NumType} {x : Idx} {memarg : MemArg} {at_ : AddrType} {lim : Limits}
      {share? : Option Share} :
      C.MEMS[x.toNat]? = some (MemType.PAGE at_ lim share?) →
      Spec.Memarg_ok memarg at_ (Spec.size nt) →
      Spec.Instr_ok C (Instr.LOAD nt none x memarg) (InstrType.mk [at_.toValType] [] [nt.toValType])
  | load_pack {C : Context} {inn : Inn} {K : Nat} {sx : Sx} {x : Idx} {memarg : MemArg} {at_ : AddrType} {lim : Limits}
      {share? : Option Share} (h : Sz.mk_ok K) (h_1 : LoadOp.Inn.mk_ok inn (Sz.mk K h) sx) :
      C.MEMS[x.toNat]? = some (MemType.PAGE at_ lim share?) →
      Spec.Memarg_ok memarg at_ K →
      Spec.Instr_ok C (Instr.LOAD inn.toNumType (some (cast (LoadOp_of_Inn inn) (LoadOp.Inn.mk (Sz.mk K h) sx h_1))) x memarg) (InstrType.mk [at_.toValType] [] [inn.toValType])
  | store_num {C : Context} {nt : NumType} {x : Idx} {memarg : MemArg} {at_ : AddrType} {lim : Limits}
      {share? : Option Share} :
      C.MEMS[x.toNat]? = some (MemType.PAGE at_ lim share?) →
      Spec.Memarg_ok memarg at_ (Spec.size nt) →
      Spec.Instr_ok C (Instr.STORE nt none x memarg) (InstrType.mk [at_.toValType, nt.toValType] [] [])
  | store_pack {C : Context} {inn : Inn} {K : Nat} {x : Idx} {memarg : MemArg} {at_ : AddrType} {lim : Limits}
      {share? : Option Share} (h : Sz.mk_ok K) (h_1 : StoreOp.Inn.mk_ok inn (Sz.mk K h)) :
      C.MEMS[x.toNat]? = some (MemType.PAGE at_ lim share?) →
      Spec.Memarg_ok memarg at_ K →
      Spec.Instr_ok C (Instr.STORE inn.toNumType (some (cast (StoreOp_of_Inn inn) (StoreOp.Inn.mk (Sz.mk K h) h_1))) x memarg) (InstrType.mk [at_.toValType, inn.toValType] [] [])
  | vload_num {C : Context} {x : Idx} {memarg : MemArg} {at_ : AddrType} {lim : Limits} {share? : Option Share} :
      C.MEMS[x.toNat]? = some (MemType.PAGE at_ lim share?) →
      Spec.Memarg_ok memarg at_ (Spec.vsize VecType.V128) →
      Spec.Instr_ok C (Instr.VLOAD VecType.V128 none x memarg) (InstrType.mk [at_.toValType] [] [ValType.V128])
  | vload_pack {C : Context} {N : Nat} {M : Dim} {sx : Sx} {x : Idx} {memarg : MemArg} {at_ : AddrType} {lim : Limits}
      {share? : Option Share} (h : Sz.mk_ok N) (h_1 : VLoadOp.SHAPE_X_ok VecType.V128 (Sz.mk N h) M sx) :
      C.MEMS[x.toNat]? = some (MemType.PAGE at_ lim share?) →
      Spec.Memarg_ok memarg at_ (N * M.i) →
      Spec.Instr_ok C (Instr.VLOAD VecType.V128 (some (VLoadOp.SHAPE_X (Sz.mk N h) M sx h_1)) x memarg) (InstrType.mk [at_.toValType] [] [ValType.V128])
  | vload_splat {C : Context} {N : Nat} {x : Idx} {memarg : MemArg} {at_ : AddrType} {lim : Limits}
      {share? : Option Share} (h : Sz.mk_ok N) :
      C.MEMS[x.toNat]? = some (MemType.PAGE at_ lim share?) →
      Spec.Memarg_ok memarg at_ N →
      Spec.Instr_ok C (Instr.VLOAD VecType.V128 (some (VLoadOp.SPLAT (Sz.mk N h))) x memarg) (InstrType.mk [at_.toValType] [] [ValType.V128])
  | vload_zero {C : Context} {N : Nat} {x : Idx} {memarg : MemArg} {at_ : AddrType} {lim : Limits}
      {share? : Option Share} (h : Sz.mk_ok N) (h_1 : VLoadOp.ZERO_ok VecType.V128 (Sz.mk N h)) :
      C.MEMS[x.toNat]? = some (MemType.PAGE at_ lim share?) →
      Spec.Memarg_ok memarg at_ N →
      Spec.Instr_ok C (Instr.VLOAD VecType.V128 (some (VLoadOp.ZERO (Sz.mk N h) h_1)) x memarg) (InstrType.mk [at_.toValType] [] [ValType.V128])
  | vload_lane {C : Context} {N : Nat} {x : Idx} {memarg : MemArg} {i : LaneIdx} {at_ : AddrType} {lim : Limits}
      {share? : Option Share} (h : Sz.mk_ok N) :
      C.MEMS[x.toNat]? = some (MemType.PAGE at_ lim share?) →
      Spec.Memarg_ok memarg at_ N →
      N ≠ 0 →
      (i.toNat : Rat) < (128 : Rat) / (N : Rat) →
      Spec.Instr_ok C (Instr.VLOAD_LANE VecType.V128 (Sz.mk N h) x memarg i) (InstrType.mk [at_.toValType, ValType.V128] [] [ValType.V128])
  | vstore {C : Context} {x : Idx} {memarg : MemArg} {at_ : AddrType} {lim : Limits} {share? : Option Share} :
      C.MEMS[x.toNat]? = some (MemType.PAGE at_ lim share?) →
      Spec.Memarg_ok memarg at_ (Spec.vsize VecType.V128) →
      Spec.Instr_ok C (Instr.VSTORE VecType.V128 x memarg) (InstrType.mk [at_.toValType, ValType.V128] [] [])
  | vstore_lane {C : Context} {N : Nat} {x : Idx} {memarg : MemArg} {i : LaneIdx} {at_ : AddrType} {lim : Limits}
      {share? : Option Share} (h : Sz.mk_ok N) :
      C.MEMS[x.toNat]? = some (MemType.PAGE at_ lim share?) →
      Spec.Memarg_ok memarg at_ N →
      N ≠ 0 →
      (i.toNat : Rat) < (128 : Rat) / (N : Rat) →
      Spec.Instr_ok C (Instr.VSTORE_LANE VecType.V128 (Sz.mk N h) x memarg i) (InstrType.mk [at_.toValType, ValType.V128] [] [])
  | const {C : Context} {nt : NumType} {c_nt : Num_ nt} :
      Spec.Instr_ok C (Instr.CONST nt c_nt) (InstrType.mk [] [] [nt.toValType])
  | unop {C : Context} {nt : NumType} {unop_nt : UnOp nt} :
      Spec.Instr_ok C (Instr.UNOP nt unop_nt) (InstrType.mk [nt.toValType] [] [nt.toValType])
  | binop {C : Context} {nt : NumType} {binop_nt : BinOp nt} :
      Spec.Instr_ok C (Instr.BINOP nt binop_nt) (InstrType.mk [nt.toValType, nt.toValType] [] [nt.toValType])
  | testop {C : Context} {nt : NumType} {testop_nt : TestOp nt} :
      Spec.Instr_ok C (Instr.TESTOP nt testop_nt) (InstrType.mk [nt.toValType] [] [ValType.I32])
  | relop {C : Context} {nt : NumType} {relop_nt : RelOp nt} :
      Spec.Instr_ok C (Instr.RELOP nt relop_nt) (InstrType.mk [nt.toValType, nt.toValType] [] [ValType.I32])
  | cvtop {C : Context} {nt_1 nt_2 : NumType} {cvtop : CvtOp nt_2 nt_1} :
      Spec.Instr_ok C (Instr.CVTOP nt_1 nt_2 cvtop) (InstrType.mk [nt_2.toValType] [] [nt_1.toValType])
  | wideop {C : Context} {nt : NumType} {wideop_nt : Wideop_ nt} :
      Spec.Instr_ok C (Instr.WIDEOP nt wideop_nt) (InstrType.mk [nt.toValType, nt.toValType, nt.toValType, nt.toValType] [] [nt.toValType, nt.toValType])
  | extwideop {C : Context} {nt : NumType} {extwideop_nt : ExtWideop_ nt} :
      Spec.Instr_ok C (Instr.EXTWIDEOP nt extwideop_nt) (InstrType.mk [nt.toValType, nt.toValType] [] [nt.toValType, nt.toValType])
  | vconst {C : Context} {c : Vec_ VecType.V128} :
      Spec.Instr_ok C (Instr.VCONST VecType.V128 c) (InstrType.mk [] [] [ValType.V128])
  | vvunop {C : Context} {vvunop : VVUnOp} :
      Spec.Instr_ok C (Instr.VVUNOP VecType.V128 vvunop) (InstrType.mk [ValType.V128] [] [ValType.V128])
  | vvbinop {C : Context} {vvbinop : VVBinOp} :
      Spec.Instr_ok C (Instr.VVBINOP VecType.V128 vvbinop) (InstrType.mk [ValType.V128, ValType.V128] [] [ValType.V128])
  | vvternop {C : Context} {vvternop : VVTernOp} :
      Spec.Instr_ok C (Instr.VVTERNOP VecType.V128 vvternop) (InstrType.mk [ValType.V128, ValType.V128, ValType.V128] [] [ValType.V128])
  | vvtestop {C : Context} {vvtestop : VVTestOp} :
      Spec.Instr_ok C (Instr.VVTESTOP VecType.V128 vvtestop) (InstrType.mk [ValType.V128] [] [ValType.I32])
  | vunop {C : Context} {sh : Shape} {vunop : VUnOp sh} :
      Spec.Instr_ok C (Instr.VUNOP sh vunop) (InstrType.mk [ValType.V128] [] [ValType.V128])
  | vbinop {C : Context} {sh : Shape} {vbinop : VBinOp sh} :
      Spec.Instr_ok C (Instr.VBINOP sh vbinop) (InstrType.mk [ValType.V128, ValType.V128] [] [ValType.V128])
  | vternop {C : Context} {sh : Shape} {vternop : VTernOp sh} :
      Spec.Instr_ok C (Instr.VTERNOP sh vternop) (InstrType.mk [ValType.V128, ValType.V128, ValType.V128] [] [ValType.V128])
  | vtestop {C : Context} {sh : Shape} {vtestop : VTestOp sh} :
      Spec.Instr_ok C (Instr.VTESTOP sh vtestop) (InstrType.mk [ValType.V128] [] [ValType.I32])
  | vrelop {C : Context} {sh : Shape} {vrelop : VRelOp sh} :
      Spec.Instr_ok C (Instr.VRELOP sh vrelop) (InstrType.mk [ValType.V128, ValType.V128] [] [ValType.V128])
  | vshiftop {C : Context} {sh : IShape} {vshiftop : VShiftOp sh} :
      Spec.Instr_ok C (Instr.VSHIFTOP sh vshiftop) (InstrType.mk [ValType.V128, ValType.I32] [] [ValType.V128])
  | vbitmask {C : Context} {sh : IShape} :
      Spec.Instr_ok C (Instr.VBITMASK sh) (InstrType.mk [ValType.V128] [] [ValType.I32])
  | vswizzlop {C : Context} {sh : BShape} {vswizzlop : VSwizzleOp sh} :
      Spec.Instr_ok C (Instr.VSWIZZLOP sh vswizzlop) (InstrType.mk [ValType.V128, ValType.V128] [] [ValType.V128])
  | vshuffle {C : Context} {sh : BShape} {is : List LaneIdx} (h : Instr.VSHUFFLE_ok sh is) :
      (∀ i ∈ is, i.toNat < 2 * (Spec.dim sh.shape).i) →
      Spec.Instr_ok C (Instr.VSHUFFLE sh is h) (InstrType.mk [ValType.V128, ValType.V128] [] [ValType.V128])
  | vsplat {C : Context} {sh : Shape} :
      Spec.Instr_ok C (Instr.VSPLAT sh) (InstrType.mk [(Spec.unpackshape sh).toValType] [] [ValType.V128])
  | vextract_lane {C : Context} {sh : Shape} {sx? : Option Sx} {i : LaneIdx} (h : Instr.VEXTRACT_LANE_ok sh sx? i) :
      i.toNat < (Spec.dim sh).i →
      Spec.Instr_ok C (Instr.VEXTRACT_LANE sh sx? i h) (InstrType.mk [ValType.V128] [] [(Spec.unpackshape sh).toValType])
  | vreplace_lane {C : Context} {sh : Shape} {i : LaneIdx} :
      i.toNat < (Spec.dim sh).i →
      Spec.Instr_ok C (Instr.VREPLACE_LANE sh i) (InstrType.mk [ValType.V128, (Spec.unpackshape sh).toValType] [] [ValType.V128])
  | vextunop {C : Context} {sh_1 sh_2 : IShape} {vextunop : VExtUnOp sh_2 sh_1} :
      Spec.Instr_ok C (Instr.VEXTUNOP sh_1 sh_2 vextunop) (InstrType.mk [ValType.V128] [] [ValType.V128])
  | vextbinop {C : Context} {sh_1 sh_2 : IShape} {vextbinop : VExtBinOp sh_2 sh_1} :
      Spec.Instr_ok C (Instr.VEXTBINOP sh_1 sh_2 vextbinop) (InstrType.mk [ValType.V128, ValType.V128] [] [ValType.V128])
  | vextternop {C : Context} {sh_1 sh_2 : IShape} {vextternop : VExtTernOp sh_2 sh_1} :
      Spec.Instr_ok C (Instr.VEXTTERNOP sh_1 sh_2 vextternop) (InstrType.mk [ValType.V128, ValType.V128, ValType.V128] [] [ValType.V128])
  | vnarrow {C : Context} {sh_1 sh_2 : IShape} {sx : Sx} (h : Instr.VNARROW_ok sh_1 sh_2 sx) :
      Spec.Instr_ok C (Instr.VNARROW sh_1 sh_2 sx h) (InstrType.mk [ValType.V128, ValType.V128] [] [ValType.V128])
  | vcvtop {C : Context} {sh_1 sh_2 : Shape} {vcvtop : VCvtOp sh_2 sh_1} :
      Spec.Instr_ok C (Instr.VCVTOP sh_1 sh_2 vcvtop) (InstrType.mk [ValType.V128] [] [ValType.V128])

/-- `%|-%:%` -/
inductive Spec.Instrs_ok : Context → List Instr → InstrType → Prop where
  | empty {C : Context} :
      Spec.Instrs_ok C [] (InstrType.mk [] [] [])
  | instr {C : Context} {instr : Instr} {t_1s : List ValType} {xs : List Idx} {t_2s : List ValType} :
      Spec.Instr_ok C instr (InstrType.mk t_1s xs t_2s) →
      Spec.Instrs_ok C [instr] (InstrType.mk t_1s xs t_2s)
  | seq {C : Context} {instr_1s instr_2s : List Instr} {t_1s : List ValType} {x_1s x_2s : List Idx}
      {t_3s t_2s : List ValType} {inits : List Init} {ts : List ValType} {context : Context} :
      Spec.Instrs_ok C instr_1s (InstrType.mk t_1s x_1s t_2s) →
      inits.length = ts.length →
      inits.length = x_1s.length →
      (∀ init t x_1, (init, t, x_1) ∈ List.zip inits (List.zip ts x_1s) → C.LOCALS[x_1.toNat]? = some (LocalType.mk init t)) →
      Spec.with_locals C x_1s (ts.map fun t_1 => LocalType.mk Init.SET t_1) = some context →
      Spec.Instrs_ok context instr_2s (InstrType.mk t_2s x_2s t_3s) →
      Spec.Instrs_ok C (instr_1s ++ instr_2s) (InstrType.mk t_1s (x_1s ++ x_2s) t_3s)
  | sub {C : Context} {instrs : List Instr} {it' it : InstrType} :
      Spec.Instrs_ok C instrs it →
      Spec.Instrtype_sub C it it' →
      Spec.Instrtype_ok C it' →
      Spec.Instrs_ok C instrs it'
  | frame {C : Context} {instrs : List Instr} {ts t_1s : List ValType} {xs : List Idx} {t_2s : List ValType} :
      Spec.Instrs_ok C instrs (InstrType.mk t_1s xs t_2s) →
      Spec.Resulttype_ok C ts →
      Spec.Instrs_ok C instrs (InstrType.mk (ts ++ t_1s) xs (ts ++ t_2s))

/-- `%|-%:%` -/
inductive Spec.Clause_ok : Context → Clause → ResultType → Prop where
  | catch_ {C : Context} {x : Idx} {instrs : List Instr} {t_2s ts : List ValType} {n : Nat} {x's : List Idx}
      {tagtype : TagType} {deftype : DefType} :
      C.TAGS[x.toNat]? = some tagtype →
      Spec.as_deftype tagtype = some deftype →
      Spec.Expand deftype (CompType.FUNC ts []) →
      n = C.LABELS.length →
      Spec.Instrs_ok { C with LABELS := [t_2s] ++ C.LABELS, CATCHES := [n] ++ C.CATCHES } instrs (InstrType.mk ts x's t_2s) →
      Spec.Clause_ok C (Clause.CATCH x instrs) t_2s
  | catch_all {C : Context} {instrs : List Instr} {t_2s : List ValType} {n : Nat} {x's : List Idx} :
      n = C.LABELS.length →
      Spec.Instrs_ok { C with LABELS := [t_2s] ++ C.LABELS, CATCHES := [n] ++ C.CATCHES } instrs (InstrType.mk [] x's t_2s) →
      Spec.Clause_ok C (Clause.CATCH_ALL instrs) t_2s
end

/-- `%|-%:%` -/
inductive Spec.Expr_ok : Context → Expr → ResultType → Prop where
  | mk {C : Context} {instrs : List Instr} {ts : List ValType} :
      Spec.Instrs_ok C instrs (InstrType.mk [] [] ts) →
      Spec.Expr_ok C instrs ts

/-- `|-%NONDEFAULTABLE` -/
inductive Spec.Nondefaultable : ValType → Prop where
  | mk {t : ValType} :
      Spec.default_ t = some none →
      Spec.Nondefaultable t

/-- `%|-%:%CONST` -/
inductive Spec.Expr_ok_const : Context → Expr → ValType → Prop where
  | mk {C : Context} {expr : Expr} {t : ValType} :
      Spec.Expr_ok C expr [t] →
      Spec.Expr_const C expr →
      Spec.Expr_ok_const C expr t

/-- `%|-%:%` -/
inductive Spec.Global_ok : Context → Global → GlobalType → Prop where
  | mk {C : Context} {globaltype : GlobalType} {expr : Expr} {t : ValType} {mut? : Option Mut} :
      Spec.Globaltype_ok C globaltype →
      globaltype = GlobalType.mk mut? t →
      Spec.Expr_ok_const C expr t →
      Spec.Global_ok C (Global.GLOBAL globaltype expr) globaltype

/-- `%|-%:%` -/
inductive Spec.Table_ok : Context → Table → TableType → Prop where
  | mk {C : Context} {tabletype : TableType} {expr : Expr} {at_ : AddrType} {lim : Limits} {rt : RefType} :
      Spec.Tabletype_ok C tabletype →
      tabletype = TableType.mk at_ lim rt →
      Spec.Expr_ok_const C expr rt.toValType →
      Spec.Table_ok C (Table.TABLE tabletype expr) tabletype

/-- `%|-%:%` -/
inductive Spec.Local_ok : Context → Local → LocalType → Prop where
  | set {C : Context} {t : ValType} :
      Spec.Valtype_ok C t →
      Spec.Defaultable t →
      Spec.Local_ok C (Local.LOCAL t) (LocalType.mk Init.SET t)
  | unset {C : Context} {t : ValType} :
      Spec.Valtype_ok C t →
      Spec.Nondefaultable t →
      Spec.Local_ok C (Local.LOCAL t) (LocalType.mk Init.UNSET t)

/-- `%|-%:%` -/
inductive Spec.Func_ok : Context → Func → DefType → Prop where
  | mk {C : Context} {x : Idx} {locals : List Local} {expr : Expr} {t_1s t_2s : List ValType} {lcts : List LocalType}
      {deftype : DefType} :
      C.TYPES[x.toNat]? = some deftype →
      Spec.Expand deftype (CompType.FUNC t_1s t_2s) →
      lcts.length = locals.length →
      (∀ lct local_, (lct, local_) ∈ List.zip lcts locals → Spec.Local_ok C local_ lct) →
      C.RETURN = none →
      Spec.Expr_ok { C with LOCALS := C.LOCALS ++ ((t_1s.map fun t_1 => LocalType.mk Init.SET t_1) ++ lcts), LABELS := C.LABELS ++ [t_2s], RETURN := some t_2s } expr t_2s →
      Spec.Func_ok C (Func.FUNC x locals expr) deftype

/-- `%|-%:%` -/
inductive Spec.Datamode_ok : Context → DataMode → DataType → Prop where
  | passive {C : Context} :
      Spec.Datamode_ok C DataMode.PASSIVE DataType.OK
  | active {C : Context} {x : Idx} {expr : Expr} {at_ : AddrType} {lim : Limits} {share? : Option Share} :
      C.MEMS[x.toNat]? = some (MemType.PAGE at_ lim share?) →
      Spec.Expr_ok_const C expr at_.toValType →
      Spec.Datamode_ok C (DataMode.ACTIVE x expr) DataType.OK

/-- `%|-%:%` -/
inductive Spec.Data_ok : Context → Data → DataType → Prop where
  | mk {C : Context} {bs : List Byte} {datamode : DataMode} :
      Spec.Datamode_ok C datamode DataType.OK →
      Spec.Data_ok C (Data.DATA bs datamode) DataType.OK

/-- `%|-%:%` -/
inductive Spec.Elemmode_ok : Context → ElemMode → ElemType → Prop where
  | passive {C : Context} {rt : RefType} :
      Spec.Elemmode_ok C ElemMode.PASSIVE rt
  | declare {C : Context} {rt : RefType} :
      Spec.Elemmode_ok C ElemMode.DECLARE rt
  | active {C : Context} {x : Idx} {expr : Expr} {rt : RefType} {at_ : AddrType} {lim : Limits} {rt' : RefType} :
      C.TABLES[x.toNat]? = some (TableType.mk at_ lim rt') →
      Spec.Reftype_sub C rt rt' →
      Spec.Expr_ok_const C expr at_.toValType →
      Spec.Elemmode_ok C (ElemMode.ACTIVE x expr) rt

/-- `%|-%:%` -/
inductive Spec.Elem_ok : Context → Elem → ElemType → Prop where
  | mk {C : Context} {elemtype : ElemType} {exprs : List Expr} {elemmode : ElemMode} :
      Spec.Reftype_ok C elemtype →
      (∀ expr ∈ exprs, Spec.Expr_ok_const C expr elemtype.toValType) →
      Spec.Elemmode_ok C elemmode elemtype →
      Spec.Elem_ok C (Elem.ELEM elemtype exprs elemmode) elemtype

/-- `%|-%:%` -/
inductive Spec.Globals_ok : Context → List Global → List GlobalType → Prop where
  | empty {C : Context} :
      Spec.Globals_ok C [] []
  | cons {C : Context} {global_1 : Global} {globals : List Global} {gt_1 : GlobalType} {gts : List GlobalType} :
      Spec.Global_ok C global_1 gt_1 →
      Spec.Globals_ok { C with GLOBALS := C.GLOBALS ++ [gt_1] } globals gts →
      Spec.Globals_ok C ([global_1] ++ globals) ([gt_1] ++ gts)

/-- `|-%:%` -/
inductive Spec.Module_ok : Module → ModuleType → Prop where
  | mk {types : List TypeDef} {imports : List Import} {tags : List Tag} {globals : List Global} {mems : List Mem}
      {tables : List Table} {funcs : List Func} {datas : List Data} {elems : List Elem} {start? : Option Start}
      {exports : List Export} {C : Context} {xt_Is xt_Es : List ExternType} {dt's : List DefType} {C' : Context}
      {jts : List TagType} {gts : List GlobalType} {mts : List MemType} {tts : List TableType} {dts : List DefType}
      {oks : List DataType} {rts : List RefType} {nms : List Name} {jt_Is : List TagType} {mt_Is : List MemType}
      {tt_Is : List TableType} {gt_Is : List GlobalType} {dt_Is : List DefType} {xs : List Idx} {moduletype : ModuleType} :
      Spec.clos_moduletype C (ModuleType.mk xt_Is xt_Es) = some moduletype →
      Spec.Types_ok { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], CATCHES := [], RECS := [] : Context } types dt's →
      imports.length = xt_Is.length →
      (∀ import_ xt_I, (import_, xt_I) ∈ List.zip imports xt_Is → Spec.Import_ok { TYPES := dt's, TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], CATCHES := [], RECS := [] : Context } import_ xt_I) →
      jts.length = tags.length →
      (∀ jt tag, (jt, tag) ∈ List.zip jts tags → Spec.Tag_ok C' tag jt) →
      Spec.Globals_ok C' globals gts →
      mems.length = mts.length →
      (∀ mem mt, (mem, mt) ∈ List.zip mems mts → Spec.Mem_ok C' mem mt) →
      tables.length = tts.length →
      (∀ table tt, (table, tt) ∈ List.zip tables tts → Spec.Table_ok C' table tt) →
      dts.length = funcs.length →
      (∀ dt func, (dt, func) ∈ List.zip dts funcs → Spec.Func_ok C func dt) →
      datas.length = oks.length →
      (∀ data ok, (data, ok) ∈ List.zip datas oks → Spec.Data_ok C data ok) →
      elems.length = rts.length →
      (∀ elem rt, (elem, rt) ∈ List.zip elems rts → Spec.Elem_ok C elem rt) →
      (∀ start ∈ start?, Spec.Start_ok C start) →
      exports.length = nms.length →
      exports.length = xt_Es.length →
      (∀ export_ nm xt_E, (export_, nm, xt_E) ∈ List.zip exports (List.zip nms xt_Es) → Spec.Export_ok C export_ nm xt_E) →
      Spec.disjoint_ nms = true →
      C = { C' with TAGS := C'.TAGS ++ (jt_Is ++ jts), GLOBALS := C'.GLOBALS ++ gts, MEMS := C'.MEMS ++ (mt_Is ++ mts), TABLES := C'.TABLES ++ (tt_Is ++ tts), DATAS := C'.DATAS ++ oks, ELEMS := C'.ELEMS ++ rts } →
      C' = { TYPES := dt's, TAGS := [], GLOBALS := gt_Is, MEMS := [], TABLES := [], FUNCS := dt_Is ++ dts, DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := xs, CATCHES := [], RECS := [] : Context } →
      Spec.funcidx_nonfuncs (NonFuncs.mk globals mems tables elems exports) = some xs →
      jt_Is = Spec.tagsxt xt_Is →
      gt_Is = Spec.globalsxt xt_Is →
      mt_Is = Spec.memsxt xt_Is →
      tt_Is = Spec.tablesxt xt_Is →
      dt_Is = Spec.funcsxt xt_Is →
      Spec.Module_ok (Module.MODULE types imports tags globals mems tables funcs datas elems start? exports) moduletype

/-- `%|-%:%` -/
inductive Spec.Num_ok : Store → Num → NumType → Prop where
  | mk {s : Store} {nt : NumType} {c : Num_ nt} :
      Spec.Num_ok s (Num.CONST nt c) nt

/-- `%|-%:%` -/
inductive Spec.Vec_ok : Store → Vec → VecType → Prop where
  | mk {s : Store} {vt : VecType} {c : Vec_ vt} :
      Spec.Vec_ok s (Vec.VCONST vt c) vt

/-- `%|-%:%` -/
inductive Spec.Ref_ok : Store → Ref → RefType → Prop where
  | null {s : Store} :
      Spec.Ref_ok s Ref.REF_NULL_ADDR (RefType.REF (some Null.NULL) HeapType.BOT)
  | i31 {s : Store} {i : U31} :
      Spec.Ref_ok s (Ref.REF_I31_NUM i) (RefType.REF none HeapType.I31)
  | struct {s : Store} {a : Addr} {dt : DefType} {structinst : StructInst} :
      s.STRUCTS[a]? = some structinst →
      structinst.TYPE = dt →
      Spec.Ref_ok s (Ref.REF_STRUCT_ADDR a) (RefType.REF none dt.toHeapType)
  | array {s : Store} {a : Addr} {dt : DefType} {arrayinst : ArrayInst} :
      s.ARRAYS[a]? = some arrayinst →
      arrayinst.TYPE = dt →
      Spec.Ref_ok s (Ref.REF_ARRAY_ADDR a) (RefType.REF none dt.toHeapType)
  | func {s : Store} {a : Addr} {dt : DefType} {funcinst : FuncInst} :
      s.FUNCS[a]? = some funcinst →
      funcinst.TYPE = dt →
      Spec.Ref_ok s (Ref.REF_FUNC_ADDR a) (RefType.REF none dt.toHeapType)
  | exn {s : Store} {a : Addr} {exn : ExnInst} :
      s.EXNS[a]? = some exn →
      Spec.Ref_ok s (Ref.REF_EXN_ADDR a) (RefType.REF none HeapType.EXN)
  | host {s : Store} {a : Addr} :
      Spec.Ref_ok s (Ref.REF_HOST_ADDR a) (RefType.REF none HeapType.ANY)
  | extern {s : Store} {ref : Ref} :
      Spec.Ref_ok s ref (RefType.REF none HeapType.ANY) →
      ref ≠ Ref.REF_NULL_ADDR →
      Spec.Ref_ok s (Ref.REF_EXTERN ref) (RefType.REF none HeapType.EXTERN)
  | sub {s : Store} {ref : Ref} {rt rt' : RefType} :
      Spec.Ref_ok s ref rt' →
      Spec.Reftype_ok { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], CATCHES := [], RECS := [] : Context } rt →
      Spec.Reftype_sub { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], CATCHES := [], RECS := [] : Context } rt' rt →
      Spec.Ref_ok s ref rt

/-- `%|-%:%` -/
inductive Spec.Val_ok : Store → Val → ValType → Prop where
  | num {s : Store} {num : Num} {nt : NumType} :
      Spec.Num_ok s num nt →
      Spec.Val_ok s num.toVal nt.toValType
  | vec {s : Store} {vec : Vec} {vt : VecType} :
      Spec.Vec_ok s vec vt →
      Spec.Val_ok s vec.toVal vt.toValType
  | ref {s : Store} {ref : Ref} {rt : RefType} :
      Spec.Ref_ok s ref rt →
      Spec.Val_ok s ref.toVal rt.toValType

/-- `%|-%:%` -/
inductive Spec.Packval_ok : Store → PackVal → PackType → Prop where
  | mk {s : Store} {pt : PackType} {c : iN (Spec.psizenn pt)} :
      Spec.Packval_ok s (PackVal.PACK pt c) pt

/-- `%|-%:%` -/
inductive Spec.Fieldval_ok : Store → FieldVal → StorageType → Prop where
  | val {s : Store} {val : Val} {t : ValType} :
      Spec.Val_ok s val t →
      Spec.Fieldval_ok s val.toFieldVal t.toStorageType
  | packval {s : Store} {packval : PackVal} {pt : PackType} :
      Spec.Packval_ok s packval pt →
      Spec.Fieldval_ok s packval.toFieldVal pt.toStorageType

/-- `%|-%:%` -/
inductive Spec.Externaddr_ok : Store → ExternAddr → ExternType → Prop where
  | tag {s : Store} {a : Addr} {taginst : TagInst} :
      s.TAGS[a]? = some taginst →
      Spec.Externaddr_ok s (ExternAddr.TAG a) (ExternType.TAG taginst.TYPE)
  | global_ {s : Store} {a : Addr} {globalinst : GlobalInst} :
      s.GLOBALS[a]? = some globalinst →
      Spec.Externaddr_ok s (ExternAddr.GLOBAL a) (ExternType.GLOBAL globalinst.TYPE)
  | mem {s : Store} {a : Addr} {at_ : AddrType} {lim : Limits} {meminst : MemInst} :
      s.MEMS[a]? = some meminst →
      meminst.TYPE = MemType.PAGE at_ lim none →
      Spec.Externaddr_ok s (ExternAddr.MEM a) (ExternType.MEM (MemType.PAGE at_ lim none))
  | table {s : Store} {a : Addr} {tableinst : TableInst} :
      s.TABLES[a]? = some tableinst →
      Spec.Externaddr_ok s (ExternAddr.TABLE a) (ExternType.TABLE tableinst.TYPE)
  | func {s : Store} {a : Addr} {funcinst : FuncInst} :
      s.FUNCS[a]? = some funcinst →
      Spec.Externaddr_ok s (ExternAddr.FUNC a) (ExternType.FUNC funcinst.TYPE.toTypeUse)
  | sub {s : Store} {externaddr : ExternAddr} {xt xt' : ExternType} :
      Spec.Externaddr_ok s externaddr xt' →
      Spec.Externtype_ok { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], CATCHES := [], RECS := [] : Context } xt →
      Spec.Externtype_sub { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], CATCHES := [], RECS := [] : Context } xt' xt →
      Spec.Externaddr_ok s externaddr xt

/-- `%;%|-%:%` -/
inductive Spec.Externaddr_act : Store → List Act → ExternAddr → ExternType → Prop where
  | unshared {s : Store} {externaddr : ExternAddr} {xt : ExternType} :
      Spec.Externaddr_ok s externaddr xt →
      Spec.Externaddr_act s [] externaddr xt
  | shared {s : Store} {a : Addr} {m : Nat} {at_ : AddrType} {n : uN 64} {j? : Option U64} {i : U64} {meminst : MemInst} :
      s.MEMS[a]? = some meminst →
      meminst.TYPE = MemType.PAGE at_ (Limits.mk i j?) (some Share.SHARED) →
      n.toNat * (64 * Spec.Ki) = m →
      Spec.Externaddr_act s [Act.ARD Ord.SEQCST (Location.LOC (Region.LEN a) 0) (StoreVal.LENGTH m) none] (ExternAddr.MEM a) (ExternType.MEM (MemType.PAGE at_ (Limits.mk n j?) (some Share.SHARED)))
  | sub {s : Store} {acts : List Act} {externaddr : ExternAddr} {xt xt' : ExternType} :
      Spec.Externaddr_act s acts externaddr xt' →
      Spec.Externtype_ok { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], CATCHES := [], RECS := [] : Context } xt →
      Spec.Externtype_sub { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], CATCHES := [], RECS := [] : Context } xt' xt →
      Spec.Externaddr_act s acts externaddr xt

end Wasm
