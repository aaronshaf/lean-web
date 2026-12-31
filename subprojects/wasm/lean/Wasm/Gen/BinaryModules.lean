import Wasm.Gen.BinaryInstructions

/-!
Generated from `specification/wasm-latest/5.4-binary.modules.spectec` of the WebAssembly specification. Do not edit.
-/

set_option linter.unusedVariables false

namespace Wasm

abbrev StartOpt := List Start

abbrev Code := (List Local) × Expr

abbrev Nopt := List U32

/-- `Bsection_` -/
inductive Spec.Bsection_ {en : Type} (BX : List Byte → List en → Prop) : (N : Nat) → List Byte → List en → Prop where
  | X {N : Nat} {ens : List en} {len : uN 32} {c : Byte} {bs bs_1 bs_2 : List Byte} :
      Byte.mk? N = some c →
      Spec.Bbyte bs c →
      Spec.Bu32 bs_1 len →
      BX bs_2 ens →
      len.toNat = bs_2.length →
      Spec.Bsection_ BX N (bs ++ bs_1 ++ bs_2) ens
  | mk {N : Nat} :
      Spec.Bsection_ BX N [] []

/-- `Bcustom` -/
inductive Spec.Bcustom : List Byte → List Unit → Prop where
  | mk {bs : List Byte} {name : Name} {bs_1s : List (List Byte)} {bytes : List Byte} :
      Spec.Bname bs name →
      bs_1s.length = bytes.length →
      (∀ bs_1 byte, (bs_1, byte) ∈ List.zip bs_1s bytes → Spec.Bbyte bs_1 byte) →
      Spec.Bcustom (bs ++ bs_1s.flatten) []

/-- `Bcustomsec` -/
inductive Spec.Bcustomsec : List Byte → Prop where
  | mk {bs : List Byte} {vs : List Unit} :
      Spec.Bsection_ Spec.Bcustom 0 bs vs →
      Spec.Bcustomsec bs

/-- `Btype` -/
inductive Spec.Btype : List Byte → TypeDef → Prop where
  | mk {qt : RecType} {bs : List Byte} :
      Spec.Brectype bs qt →
      Spec.Btype bs (TypeDef.TYPE qt)

/-- `Btypesec` -/
inductive Spec.Btypesec : List Byte → List TypeDef → Prop where
  | mk {tys : List TypeDef} {bs : List Byte} :
      Spec.Bsection_ (Spec.Blist Spec.Btype) 1 bs tys →
      Spec.Btypesec bs tys

/-- `Bimport` -/
inductive Spec.Bimport : List Byte → Import → Prop where
  | mk {nm_1 nm_2 : Name} {xt : ExternType} {bs bs_1 bs_2 : List Byte} :
      Spec.Bname bs nm_1 →
      Spec.Bname bs_1 nm_2 →
      Spec.Bexterntype bs_2 xt →
      Spec.Bimport (bs ++ bs_1 ++ bs_2) (Import.IMPORT nm_1 nm_2 xt)

/-- `Bimportsec` -/
inductive Spec.Bimportsec : List Byte → List Import → Prop where
  | mk {ims : List Import} {bs : List Byte} :
      Spec.Bsection_ (Spec.Blist Spec.Bimport) 2 bs ims →
      Spec.Bimportsec bs ims

/-- `Bimportitem` -/
inductive Spec.Bimportitem : List Byte → Name × ExternType → Prop where
  | mk {nm_2 : Name} {xt : ExternType} {bs bs_1 : List Byte} :
      Spec.Bname bs nm_2 →
      Spec.Bexterntype bs_1 xt →
      Spec.Bimportitem (bs ++ bs_1) (nm_2, xt)

/-- `Bimports` -/
inductive Spec.Bimports : List Byte → List Import → Prop where
  | import_ {im : Import} {bs : List Byte} :
      Spec.Bimport bs im →
      Spec.Bimports bs [im]
  | IMPORT {nm_1 : Name} {nm_2s : List Name} {xts : List ExternType} {nm_e : Name} {bs bs_1 bs_2 : List Byte} :
      Spec.Bname bs nm_1 →
      Spec.Bname bs_1 nm_e →
      nm_2s.length = xts.length →
      Spec.Blist Spec.Bimportitem bs_2 ((List.zip nm_2s xts).map fun (nm_2, xt) => (nm_2, xt)) →
      nm_e = [] →
      Spec.Bimports (bs ++ bs_1 ++ [0x7F] ++ bs_2) ((List.zip nm_2s xts).map fun (nm_2_1, xt_1) => Import.IMPORT nm_1 nm_2_1 xt_1)
  | IMPORT_2 {nm_1 : Name} {xt : ExternType} {nm_2s : List Name} {nm_e : Name} {bs bs_1 bs_2 bs_3 : List Byte} :
      Spec.Bname bs nm_1 →
      Spec.Bname bs_1 nm_e →
      Spec.Bexterntype bs_2 xt →
      Spec.Blist Spec.Bname bs_3 nm_2s →
      nm_e = [] →
      Spec.Bimports (bs ++ bs_1 ++ [0x7E] ++ bs_2 ++ bs_3) (nm_2s.map fun nm_2 => Import.IMPORT nm_1 nm_2 xt)

/-- `Bcompactimportsec` -/
inductive Spec.Bcompactimportsec : List Byte → List Import → Prop where
  | mk {imss : List (List Import)} {bs : List Byte} :
      Spec.Bsection_ (Spec.Blist Spec.Bimports) 2 bs imss →
      Spec.Bcompactimportsec bs (Spec.concat_ imss)

/-- `Bfuncsec` -/
inductive Spec.Bfuncsec : List Byte → List TypeIdx → Prop where
  | mk {xs : List Idx} {bs : List Byte} :
      Spec.Bsection_ (Spec.Blist Spec.Btypeidx) 3 bs xs →
      Spec.Bfuncsec bs xs

/-- `Btable` -/
inductive Spec.Btable : List Byte → Table → Prop where
  | TABLE_REF_NULL {tt : TableType} {ht : HeapType} {at_ : AddrType} {lim : Limits} {bs : List Byte}
      {null? : Option Null} :
      Spec.Btabletype bs tt →
      tt = TableType.mk at_ lim (RefType.REF null? ht) →
      Spec.Btable bs (Table.TABLE tt [Instr.REF_NULL ht])
  | TABLE {tt : TableType} {e : Expr} {bs bs_1 : List Byte} :
      Spec.Btabletype bs tt →
      Spec.Bexpr bs_1 e →
      Spec.Btable ([0x40, 0x00] ++ bs ++ bs_1) (Table.TABLE tt e)

/-- `Btablesec` -/
inductive Spec.Btablesec : List Byte → List Table → Prop where
  | mk {tabs : List Table} {bs : List Byte} :
      Spec.Bsection_ (Spec.Blist Spec.Btable) 4 bs tabs →
      Spec.Btablesec bs tabs

/-- `Bmem` -/
inductive Spec.Bmem : List Byte → Mem → Prop where
  | mk {mt : MemType} {bs : List Byte} :
      Spec.Bmemtype bs mt →
      Spec.Bmem bs (Mem.MEMORY mt)

/-- `Bmemsec` -/
inductive Spec.Bmemsec : List Byte → List Mem → Prop where
  | mk {mems : List Mem} {bs : List Byte} :
      Spec.Bsection_ (Spec.Blist Spec.Bmem) 5 bs mems →
      Spec.Bmemsec bs mems

/-- `Bglobal` -/
inductive Spec.Bglobal : List Byte → Global → Prop where
  | mk {gt : GlobalType} {e : Expr} {bs bs_1 : List Byte} :
      Spec.Bglobaltype bs gt →
      Spec.Bexpr bs_1 e →
      Spec.Bglobal (bs ++ bs_1) (Global.GLOBAL gt e)

/-- `Bglobalsec` -/
inductive Spec.Bglobalsec : List Byte → List Global → Prop where
  | mk {globs : List Global} {bs : List Byte} :
      Spec.Bsection_ (Spec.Blist Spec.Bglobal) 6 bs globs →
      Spec.Bglobalsec bs globs

/-- `Bexport` -/
inductive Spec.Bexport : List Byte → Export → Prop where
  | mk {nm : Name} {xx : ExternIdx} {bs bs_1 : List Byte} :
      Spec.Bname bs nm →
      Spec.Bexternidx bs_1 xx →
      Spec.Bexport (bs ++ bs_1) (Export.EXPORT nm xx)

/-- `Bexportsec` -/
inductive Spec.Bexportsec : List Byte → List Export → Prop where
  | mk {exs : List Export} {bs : List Byte} :
      Spec.Bsection_ (Spec.Blist Spec.Bexport) 7 bs exs →
      Spec.Bexportsec bs exs

/-- `Bstart` -/
inductive Spec.Bstart : List Byte → List Start → Prop where
  | mk {x : Idx} {bs : List Byte} :
      Spec.Bfuncidx bs x →
      Spec.Bstart bs [Start.START x]

/-- `Bstartsec` -/
inductive Spec.Bstartsec : List Byte → Option Start → Prop where
  | mk {startopt : StartOpt} {bs : List Byte} {start? : Option Start} :
      Spec.Bsection_ Spec.Bstart 8 bs startopt →
      Spec.opt_ startopt = some start? →
      Spec.Bstartsec bs start?

/-- `Belemkind` -/
inductive Spec.Belemkind : List Byte → RefType → Prop where
  | mk :
      Spec.Belemkind [0x00] (RefType.REF none HeapType.FUNC)

/-- `Belem` -/
inductive Spec.Belem : List Byte → Elem → Prop where
  | ELEM_REF_FUNC_ACTIVE_0 {e's : List Expr} {e_o : Expr} {ys : List Idx} {bs bs_1 bs_2 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 0) →
      Spec.Bexpr bs_1 e_o →
      Spec.Blist Spec.Bfuncidx bs_2 ys →
      e's.length = ys.length →
      (∀ e' y, (e', y) ∈ List.zip e's ys → e' = [Instr.REF_FUNC y]) →
      Spec.Belem (bs ++ bs_1 ++ bs_2) (Elem.ELEM (RefType.REF none HeapType.FUNC) e's (ElemMode.ACTIVE (BitVec.ofNat 32 0) e_o))
  | ELEM_PASSIVE {rt : RefType} {e's : List Expr} {ys : List Idx} {bs bs_1 bs_2 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 1) →
      Spec.Belemkind bs_1 rt →
      Spec.Blist Spec.Bfuncidx bs_2 ys →
      e's.length = ys.length →
      (∀ e' y, (e', y) ∈ List.zip e's ys → e' = [Instr.REF_FUNC y]) →
      Spec.Belem (bs ++ bs_1 ++ bs_2) (Elem.ELEM rt e's ElemMode.PASSIVE)
  | ELEM_ACTIVE {rt : RefType} {e's : List Expr} {x : Idx} {e : Expr} {ys : List Idx}
      {bs bs_1 bs_2 bs_3 bs_4 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 2) →
      Spec.Btableidx bs_1 x →
      Spec.Bexpr bs_2 e →
      Spec.Belemkind bs_3 rt →
      Spec.Blist Spec.Bfuncidx bs_4 ys →
      e's.length = ys.length →
      (∀ e' y, (e', y) ∈ List.zip e's ys → e' = [Instr.REF_FUNC y]) →
      Spec.Belem (bs ++ bs_1 ++ bs_2 ++ bs_3 ++ bs_4) (Elem.ELEM rt e's (ElemMode.ACTIVE x e))
  | ELEM_DECLARE {rt : RefType} {e's : List Expr} {ys : List Idx} {bs bs_1 bs_2 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 3) →
      Spec.Belemkind bs_1 rt →
      Spec.Blist Spec.Bfuncidx bs_2 ys →
      e's.length = ys.length →
      (∀ e' y, (e', y) ∈ List.zip e's ys → e' = [Instr.REF_FUNC y]) →
      Spec.Belem (bs ++ bs_1 ++ bs_2) (Elem.ELEM rt e's ElemMode.DECLARE)
  | ELEM_REF_NULL_FUNC_ACTIVE_0 {es : List Expr} {e_O : Expr} {bs bs_1 bs_2 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 4) →
      Spec.Bexpr bs_1 e_O →
      Spec.Blist Spec.Bexpr bs_2 es →
      Spec.Belem (bs ++ bs_1 ++ bs_2) (Elem.ELEM (RefType.REF (some Null.NULL) HeapType.FUNC) es (ElemMode.ACTIVE (BitVec.ofNat 32 0) e_O))
  | ELEM_PASSIVE_2 {rt : RefType} {es : List Expr} {bs bs_1 bs_2 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 5) →
      Spec.Breftype bs_1 rt →
      Spec.Blist Spec.Bexpr bs_2 es →
      Spec.Belem (bs ++ bs_1 ++ bs_2) (Elem.ELEM rt es ElemMode.PASSIVE)
  | ELEM_ACTIVE_2 {rt : RefType} {es : List Expr} {x : Idx} {e_O : Expr} {bs bs_1 bs_2 bs_3 bs_4 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 6) →
      Spec.Btableidx bs_1 x →
      Spec.Bexpr bs_2 e_O →
      Spec.Breftype bs_3 rt →
      Spec.Blist Spec.Bexpr bs_4 es →
      Spec.Belem (bs ++ bs_1 ++ bs_2 ++ bs_3 ++ bs_4) (Elem.ELEM rt es (ElemMode.ACTIVE x e_O))
  | ELEM_DECLARE_2 {rt : RefType} {es : List Expr} {bs bs_1 bs_2 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 7) →
      Spec.Breftype bs_1 rt →
      Spec.Blist Spec.Bexpr bs_2 es →
      Spec.Belem (bs ++ bs_1 ++ bs_2) (Elem.ELEM rt es ElemMode.DECLARE)

/-- `Belemsec` -/
inductive Spec.Belemsec : List Byte → List Elem → Prop where
  | mk {elems : List Elem} {bs : List Byte} :
      Spec.Bsection_ (Spec.Blist Spec.Belem) 9 bs elems →
      Spec.Belemsec bs elems

/-- `Blocals` -/
inductive Spec.Blocals : List Byte → List Local → Prop where
  | mk {t : ValType} {n : uN 32} {bs bs_1 : List Byte} :
      Spec.Bu32 bs n →
      Spec.Bvaltype bs_1 t →
      Spec.Blocals (bs ++ bs_1) (List.replicate n.toNat (Local.LOCAL t))

/-- `Bfunc` -/
inductive Spec.Bfunc : List Byte → Code → Prop where
  | mk {locss : List (List Local)} {e : Expr} {bs bs_1 : List Byte} :
      Spec.Blist Spec.Blocals bs locss →
      Spec.Bexpr bs_1 e →
      (Spec.concat_ locss).length < 2 ^ 32 →
      Spec.Bfunc (bs ++ bs_1) (Spec.concat_ locss, e)

/-- `Bcode` -/
inductive Spec.Bcode : List Byte → Code → Prop where
  | mk {code : Code} {len : uN 32} {bs bs_1 : List Byte} :
      Spec.Bu32 bs len →
      Spec.Bfunc bs_1 code →
      len.toNat = bs_1.length →
      Spec.Bcode (bs ++ bs_1) code

/-- `Bcodesec` -/
inductive Spec.Bcodesec : List Byte → List Code → Prop where
  | mk {codes : List Code} {bs : List Byte} :
      Spec.Bsection_ (Spec.Blist Spec.Bcode) 10 bs codes →
      Spec.Bcodesec bs codes

/-- `Bdata` -/
inductive Spec.Bdata : List Byte → Data → Prop where
  | DATA_ACTIVE_0 {bs : List Byte} {e : Expr} {bs_1 bs_2 bs_3 : List Byte} :
      Spec.Bu32 bs_1 (BitVec.ofNat 32 0) →
      Spec.Bexpr bs_2 e →
      Spec.Blist Spec.Bbyte bs_3 bs →
      Spec.Bdata (bs_1 ++ bs_2 ++ bs_3) (Data.DATA bs (DataMode.ACTIVE (BitVec.ofNat 32 0) e))
  | DATA_PASSIVE {bs bs_1 bs_2 : List Byte} :
      Spec.Bu32 bs_1 (BitVec.ofNat 32 1) →
      Spec.Blist Spec.Bbyte bs_2 bs →
      Spec.Bdata (bs_1 ++ bs_2) (Data.DATA bs DataMode.PASSIVE)
  | DATA_ACTIVE {bs : List Byte} {x : Idx} {e : Expr} {bs_1 bs_2 bs_3 bs_4 : List Byte} :
      Spec.Bu32 bs_1 (BitVec.ofNat 32 2) →
      Spec.Bmemidx bs_2 x →
      Spec.Bexpr bs_3 e →
      Spec.Blist Spec.Bbyte bs_4 bs →
      Spec.Bdata (bs_1 ++ bs_2 ++ bs_3 ++ bs_4) (Data.DATA bs (DataMode.ACTIVE x e))

/-- `Bdatasec` -/
inductive Spec.Bdatasec : List Byte → List Data → Prop where
  | mk {datas : List Data} {bs : List Byte} :
      Spec.Bsection_ (Spec.Blist Spec.Bdata) 11 bs datas →
      Spec.Bdatasec bs datas

/-- `Bdatacnt` -/
inductive Spec.Bdatacnt : List Byte → List U32 → Prop where
  | mk {n : uN 32} {bs : List Byte} :
      Spec.Bu32 bs n →
      Spec.Bdatacnt bs [n]

/-- `Bdatacntsec` -/
inductive Spec.Bdatacntsec : List Byte → Option U32 → Prop where
  | mk {nopt : Nopt} {bs : List Byte} {u32? : Option U32} :
      Spec.Bsection_ Spec.Bdatacnt 12 bs nopt →
      Spec.opt_ nopt = some u32? →
      Spec.Bdatacntsec bs u32?

/-- `Btag` -/
inductive Spec.Btag : List Byte → Tag → Prop where
  | mk {jt : TagType} {bs : List Byte} :
      Spec.Btagtype bs jt →
      Spec.Btag bs (Tag.TAG jt)

/-- `Btagsec` -/
inductive Spec.Btagsec : List Byte → List Tag → Prop where
  | mk {tags : List Tag} {bs : List Byte} :
      Spec.Bsection_ (Spec.Blist Spec.Btag) 13 bs tags →
      Spec.Btagsec bs tags

/-- `Bmagic` -/
inductive Spec.Bmagic : List Byte → Prop where
  | mk :
      Spec.Bmagic [0x00, 0x61, 0x73, 0x6D]

/-- `Bversion` -/
inductive Spec.Bversion : List Byte → Prop where
  | mk :
      Spec.Bversion [0x01, 0x00, 0x00, 0x00]

/-- `Bmodule_` -/
inductive Spec.Bmodule_ (BIM : List Byte → List Import → Prop) : List Byte → Module → Prop where
  | mk {types : List TypeDef} {imports : List Import} {tags : List Tag} {globals : List Global} {mems : List Mem}
      {tables : List Table} {funcs : List Func} {datas : List Data} {elems : List Elem} {start? : Option Start}
      {exports : List Export} {typeidxs : List TypeIdx} {n? : Option Nat} {exprs : List Expr}
      {localss : List (List Local)} {bs bs_1 : List Byte} {bs_2s : List (List Byte)} {bs_3 : List Byte}
      {bs_4s : List (List Byte)} {bs_5 : List Byte} {bs_6s : List (List Byte)} {bs_7 : List Byte}
      {bs_8s : List (List Byte)} {bs_9 : List Byte} {bs_10s : List (List Byte)} {bs_11 : List Byte}
      {bs_12s : List (List Byte)} {bs_13 : List Byte} {bs_14s : List (List Byte)} {bs_15 : List Byte}
      {bs_16s : List (List Byte)} {bs_17 : List Byte} {bs_18s : List (List Byte)} {bs_19 : List Byte}
      {bs_20s : List (List Byte)} {bs_21 : List Byte} {bs_22s : List (List Byte)} {u? : Option (uN 32)}
      {bs_23 : List Byte} {bs_24s : List (List Byte)} {bs_25 : List Byte} {bs_26s : List (List Byte)} {bs_27 : List Byte}
      {bs_28s : List (List Byte)} {dataidxs : List DataIdx} :
      Spec.Bmagic bs →
      Spec.Bversion bs_1 →
      (∀ bs_2 ∈ bs_2s, Spec.Bcustomsec bs_2) →
      Spec.Btypesec bs_3 types →
      (∀ bs_4 ∈ bs_4s, Spec.Bcustomsec bs_4) →
      BIM bs_5 imports →
      (∀ bs_6 ∈ bs_6s, Spec.Bcustomsec bs_6) →
      Spec.Bfuncsec bs_7 typeidxs →
      (∀ bs_8 ∈ bs_8s, Spec.Bcustomsec bs_8) →
      Spec.Btablesec bs_9 tables →
      (∀ bs_10 ∈ bs_10s, Spec.Bcustomsec bs_10) →
      Spec.Bmemsec bs_11 mems →
      (∀ bs_12 ∈ bs_12s, Spec.Bcustomsec bs_12) →
      Spec.Btagsec bs_13 tags →
      (∀ bs_14 ∈ bs_14s, Spec.Bcustomsec bs_14) →
      Spec.Bglobalsec bs_15 globals →
      (∀ bs_16 ∈ bs_16s, Spec.Bcustomsec bs_16) →
      Spec.Bexportsec bs_17 exports →
      (∀ bs_18 ∈ bs_18s, Spec.Bcustomsec bs_18) →
      Spec.Bstartsec bs_19 start? →
      (∀ bs_20 ∈ bs_20s, Spec.Bcustomsec bs_20) →
      Spec.Belemsec bs_21 elems →
      (∀ bs_22 ∈ bs_22s, Spec.Bcustomsec bs_22) →
      (n?.mapM fun n => uN.mk? 32 n) = some u? →
      Spec.Bdatacntsec bs_23 u? →
      (∀ bs_24 ∈ bs_24s, Spec.Bcustomsec bs_24) →
      exprs.length = localss.length →
      Spec.Bcodesec bs_25 ((List.zip exprs localss).map fun (expr, locals) => (locals, expr)) →
      (∀ bs_26 ∈ bs_26s, Spec.Bcustomsec bs_26) →
      Spec.Bdatasec bs_27 datas →
      (∀ bs_28 ∈ bs_28s, Spec.Bcustomsec bs_28) →
      (∀ n_1 ∈ n?, n_1 = datas.length) →
      Spec.dataidx_funcs funcs = some dataidxs →
      n? ≠ none ∨ dataidxs = [] →
      exprs.length = funcs.length →
      exprs.length = typeidxs.length →
      (∀ expr_1 func locals_1 typeidx, (expr_1, func, locals_1, typeidx) ∈ List.zip exprs (List.zip funcs (List.zip localss typeidxs)) → func = Func.FUNC typeidx locals_1 expr_1) →
      Spec.Bmodule_ BIM (bs ++ bs_1 ++ bs_2s.flatten ++ bs_3 ++ bs_4s.flatten ++ bs_5 ++ bs_6s.flatten ++ bs_7 ++ bs_8s.flatten ++ bs_9 ++ bs_10s.flatten ++ bs_11 ++ bs_12s.flatten ++ bs_13 ++ bs_14s.flatten ++ bs_15 ++ bs_16s.flatten ++ bs_17 ++ bs_18s.flatten ++ bs_19 ++ bs_20s.flatten ++ bs_21 ++ bs_22s.flatten ++ bs_23 ++ bs_24s.flatten ++ bs_25 ++ bs_26s.flatten ++ bs_27 ++ bs_28s.flatten) (Module.MODULE types imports tags globals mems tables funcs datas elems start? exports)

/-- `Bmodule` -/
inductive Spec.Bmodule : List Byte → Module → Prop where
  | mk {module_ : Module} {bs : List Byte} :
      Spec.Bmodule_ Spec.Bimportsec bs module_ →
      Spec.Bmodule bs module_

/-- `Bcompactmodule` -/
inductive Spec.Bcompactmodule : List Byte → Module → Prop where
  | mk {module_ : Module} {bs : List Byte} :
      Spec.Bmodule_ Spec.Bcompactimportsec bs module_ →
      Spec.Bcompactmodule bs module_

end Wasm
