import Wasm.Gen.TextModules

/-!
Generated from `specification/wasm-latest/7.0-soundness.contexts.spectec` of the WebAssembly specification. Do not edit.
-/

set_option linter.unusedVariables false

namespace Wasm

/-- `|-%:OK` -/
inductive Spec.Context_ok : Context → Prop where
  | mk {C : Context} {n : Nat} {dts : List DefType} {jts : List TagType} {gts : List GlobalType} {mts : List MemType}
      {tts : List TableType} {dt_Fs : List DefType} {oks : List DataType} {ets : List ElemType} {lcts : List LocalType}
      {tss : List (List ValType)} {t's? : Option (List ValType)} {xs : List Idx} {n_cs : List Nat} {m : Nat}
      {sts : List SubType} {C_0 : Context} {t_1s t_2s : List ValType} :
      dts.length = n →
      sts.length = m →
      C = { TYPES := dts, TAGS := jts, GLOBALS := gts, MEMS := mts, TABLES := tts, FUNCS := dt_Fs, DATAS := oks, ELEMS := ets, LOCALS := lcts, LABELS := tss.map fun ts => ts, RETURN := t's?.map fun t's => t's, REFS := xs, CATCHES := n_cs, RECS := sts : Context } →
      C_0 = { TYPES := dts, TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], CATCHES := [], RECS := [] : Context } →
      (∀ dt i, (dt, i) ∈ dts.zipIdx → 0 + i ≤ dts.length) →
      (∀ dt i, (dt, i) ∈ dts.zipIdx → Spec.Deftype_ok { TYPES := (dts.drop 0).take i, TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], CATCHES := [], RECS := [] : Context } dt) →
      (∀ st i_1, (st, i_1) ∈ sts.zipIdx → Spec.Subtype_ok2 { TYPES := dts, TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], CATCHES := [], RECS := sts : Context } st (OkTypeNat.OK i_1)) →
      (∀ jt ∈ jts, Spec.Tagtype_ok C_0 jt) →
      (∀ gt ∈ gts, Spec.Globaltype_ok C_0 gt) →
      (∀ mt ∈ mts, Spec.Memtype_ok C_0 mt) →
      (∀ tt ∈ tts, Spec.Tabletype_ok C_0 tt) →
      (∀ dt_F ∈ dt_Fs, Spec.Deftype_ok C_0 dt_F) →
      dt_Fs.length = t_1s.length →
      dt_Fs.length = t_2s.length →
      (∀ dt_F_1 t_1 t_2, (dt_F_1, t_1, t_2) ∈ List.zip dt_Fs (List.zip t_1s t_2s) → Spec.Expand dt_F_1 (CompType.FUNC [t_1] [t_2])) →
      (∀ et ∈ ets, Spec.Reftype_ok C_0 et) →
      (∀ lct ∈ lcts, Spec.Localtype_ok C_0 lct) →
      (∀ ts_1 ∈ tss, Spec.Resulttype_ok C_0 ts_1) →
      (∀ t's_1 ∈ t's?, Spec.Resulttype_ok C_0 t's_1) →
      (∀ x ∈ xs, x.toNat < dt_Fs.length) →
      Spec.Context_ok C

end Wasm
