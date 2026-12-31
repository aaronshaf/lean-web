import Wasm.Gen.BinaryValues

/-!
Generated from `specification/wasm-latest/5.2-binary.types.spectec` of the WebAssembly specification. Do not edit.
-/

set_option linter.unusedVariables false

namespace Wasm

/-- `Bnumtype` -/
inductive Spec.Bnumtype : List Byte → NumType → Prop where
  | F64 :
      Spec.Bnumtype [0x7C] NumType.F64
  | F32 :
      Spec.Bnumtype [0x7D] NumType.F32
  | I64 :
      Spec.Bnumtype [0x7E] NumType.I64
  | I32 :
      Spec.Bnumtype [0x7F] NumType.I32

/-- `Bvectype` -/
inductive Spec.Bvectype : List Byte → VecType → Prop where
  | mk :
      Spec.Bvectype [0x7B] VecType.V128

/-- `Babsheaptype` -/
inductive Spec.Babsheaptype : List Byte → HeapType → Prop where
  | EXN :
      Spec.Babsheaptype [0x69] HeapType.EXN
  | ARRAY :
      Spec.Babsheaptype [0x6A] HeapType.ARRAY
  | STRUCT :
      Spec.Babsheaptype [0x6B] HeapType.STRUCT
  | I31 :
      Spec.Babsheaptype [0x6C] HeapType.I31
  | EQ :
      Spec.Babsheaptype [0x6D] HeapType.EQ
  | ANY :
      Spec.Babsheaptype [0x6E] HeapType.ANY
  | EXTERN :
      Spec.Babsheaptype [0x6F] HeapType.EXTERN
  | FUNC :
      Spec.Babsheaptype [0x70] HeapType.FUNC
  | NONE :
      Spec.Babsheaptype [0x71] HeapType.NONE
  | NOEXTERN :
      Spec.Babsheaptype [0x72] HeapType.NOEXTERN
  | NOFUNC :
      Spec.Babsheaptype [0x73] HeapType.NOFUNC
  | NOEXN :
      Spec.Babsheaptype [0x74] HeapType.NOEXN

/-- `Bheaptype` -/
inductive Spec.Bheaptype : List Byte → HeapType → Prop where
  | absheaptype {ht : HeapType} {bs : List Byte} :
      Spec.Babsheaptype bs ht →
      Spec.Bheaptype bs ht
  | IDX {x33 : S33} {bs : List Byte} {u32 : U32} :
      Spec.Bs33 bs x33 →
      x33.toInt ≥ (0 : Int) →
      Spec.s33_to_u32 x33 = some u32 →
      Spec.Bheaptype bs (HeapType.IDX u32)

/-- `Breftype` -/
inductive Spec.Breftype : List Byte → RefType → Prop where
  | REF_NULL {ht : HeapType} {bs : List Byte} :
      Spec.Bheaptype bs ht →
      Spec.Breftype ([0x63] ++ bs) (RefType.REF (some Null.NULL) ht)
  | REF {ht : HeapType} {bs : List Byte} :
      Spec.Bheaptype bs ht →
      Spec.Breftype ([0x64] ++ bs) (RefType.REF none ht)
  | REF_NULL_2 {ht : HeapType} {bs : List Byte} :
      Spec.Babsheaptype bs ht →
      Spec.Breftype bs (RefType.REF (some Null.NULL) ht)

/-- `Bvaltype` -/
inductive Spec.Bvaltype : List Byte → ValType → Prop where
  | numtype {nt : NumType} {bs : List Byte} :
      Spec.Bnumtype bs nt →
      Spec.Bvaltype bs nt.toValType
  | vectype {vt : VecType} {bs : List Byte} :
      Spec.Bvectype bs vt →
      Spec.Bvaltype bs vt.toValType
  | reftype {rt : RefType} {bs : List Byte} :
      Spec.Breftype bs rt →
      Spec.Bvaltype bs rt.toValType

/-- `Bresulttype` -/
inductive Spec.Bresulttype : List Byte → ResultType → Prop where
  | mk {ts : List ValType} {bs : List Byte} :
      Spec.Blist Spec.Bvaltype bs ts →
      Spec.Bresulttype bs ts

/-- `Bmut` -/
inductive Spec.Bmut : List Byte → Option Mut → Prop where
  | mk :
      Spec.Bmut [0x00] none
  | MUT :
      Spec.Bmut [0x01] (some Mut.MUT)

/-- `Bpacktype` -/
inductive Spec.Bpacktype : List Byte → PackType → Prop where
  | I16 :
      Spec.Bpacktype [0x77] PackType.I16
  | I8 :
      Spec.Bpacktype [0x78] PackType.I8

/-- `Bstoragetype` -/
inductive Spec.Bstoragetype : List Byte → StorageType → Prop where
  | valtype {t : ValType} {bs : List Byte} :
      Spec.Bvaltype bs t →
      Spec.Bstoragetype bs t.toStorageType
  | packtype {pt : PackType} {bs : List Byte} :
      Spec.Bpacktype bs pt →
      Spec.Bstoragetype bs pt.toStorageType

/-- `Bfieldtype` -/
inductive Spec.Bfieldtype : List Byte → FieldType → Prop where
  | mk {mut? : Option Mut} {zt : StorageType} {bs bs_1 : List Byte} :
      Spec.Bstoragetype bs zt →
      Spec.Bmut bs_1 mut? →
      Spec.Bfieldtype (bs ++ bs_1) (FieldType.mk mut? zt)

/-- `Bcomptype` -/
inductive Spec.Bcomptype : List Byte → CompType → Prop where
  | ARRAY {ft : FieldType} {bs : List Byte} :
      Spec.Bfieldtype bs ft →
      Spec.Bcomptype ([0x5E] ++ bs) (CompType.ARRAY ft)
  | STRUCT {fts : List FieldType} {bs : List Byte} :
      Spec.Blist Spec.Bfieldtype bs fts →
      Spec.Bcomptype ([0x5F] ++ bs) (CompType.STRUCT fts)
  | FUNC {t_1s t_2s : List ValType} {bs bs_1 : List Byte} :
      Spec.Bresulttype bs t_1s →
      Spec.Bresulttype bs_1 t_2s →
      Spec.Bcomptype ([0x60] ++ bs ++ bs_1) (CompType.FUNC t_1s t_2s)

/-- `Bsubtype` -/
inductive Spec.Bsubtype : List Byte → SubType → Prop where
  | SUB_FINAL_IDX {xs : List Idx} {ct : CompType} {bs bs_1 : List Byte} :
      Spec.Blist Spec.Btypeidx bs xs →
      Spec.Bcomptype bs_1 ct →
      Spec.Bsubtype ([0x4F] ++ bs ++ bs_1) (SubType.SUB (some Final.FINAL) (xs.map TypeUse.IDX) ct)
  | SUB_IDX {xs : List Idx} {ct : CompType} {bs bs_1 : List Byte} :
      Spec.Blist Spec.Btypeidx bs xs →
      Spec.Bcomptype bs_1 ct →
      Spec.Bsubtype ([0x50] ++ bs ++ bs_1) (SubType.SUB none (xs.map TypeUse.IDX) ct)
  | SUB_FINAL {ct : CompType} {bs : List Byte} :
      Spec.Bcomptype bs ct →
      Spec.Bsubtype bs (SubType.SUB (some Final.FINAL) [] ct)

/-- `Brectype` -/
inductive Spec.Brectype : List Byte → RecType → Prop where
  | REC {sts : List SubType} {bs : List Byte} :
      Spec.Blist Spec.Bsubtype bs sts →
      Spec.Brectype ([0x4E] ++ bs) (RecType.REC sts)
  | REC_2 {st : SubType} {bs : List Byte} :
      Spec.Bsubtype bs st →
      Spec.Brectype bs (RecType.REC [st])

/-- `Blimits` -/
inductive Spec.Blimits : List Byte → AddrType × Limits → Prop where
  | I32 {n : uN 64} {bs : List Byte} :
      Spec.Bu64 bs n →
      Spec.Blimits ([0x00] ++ bs) (AddrType.I32, Limits.mk n none)
  | I32_2 {n m : uN 64} {bs bs_1 : List Byte} :
      Spec.Bu64 bs n →
      Spec.Bu64 bs_1 m →
      Spec.Blimits ([0x01] ++ bs ++ bs_1) (AddrType.I32, Limits.mk n (some m))
  | I64 {n : uN 64} {bs : List Byte} :
      Spec.Bu64 bs n →
      Spec.Blimits ([0x04] ++ bs) (AddrType.I64, Limits.mk n none)
  | I64_2 {n m : uN 64} {bs bs_1 : List Byte} :
      Spec.Bu64 bs n →
      Spec.Bu64 bs_1 m →
      Spec.Blimits ([0x05] ++ bs ++ bs_1) (AddrType.I64, Limits.mk n (some m))

/-- `Btagtype` -/
inductive Spec.Btagtype : List Byte → TagType → Prop where
  | mk {x : Idx} {bs : List Byte} :
      Spec.Btypeidx bs x →
      Spec.Btagtype ([0x00] ++ bs) (TypeUse.IDX x)

/-- `Bglobaltype` -/
inductive Spec.Bglobaltype : List Byte → GlobalType → Prop where
  | mk {mut? : Option Mut} {t : ValType} {bs bs_1 : List Byte} :
      Spec.Bvaltype bs t →
      Spec.Bmut bs_1 mut? →
      Spec.Bglobaltype (bs ++ bs_1) (GlobalType.mk mut? t)

/-- `Bmemtype` -/
inductive Spec.Bmemtype : List Byte → MemType → Prop where
  | PAGE {at_ : AddrType} {lim : Limits} {bs : List Byte} :
      Spec.Blimits bs (at_, lim) →
      Spec.Bmemtype bs (MemType.PAGE at_ lim none)
  | PAGE_I32_SHARED {n m : uN 64} {bs bs_1 : List Byte} :
      Spec.Bu64 bs n →
      Spec.Bu64 bs_1 m →
      Spec.Bmemtype ([0x03] ++ bs ++ bs_1) (MemType.PAGE AddrType.I32 (Limits.mk n (some m)) (some Share.SHARED))
  | PAGE_I64_SHARED {n m : uN 64} {bs bs_1 : List Byte} :
      Spec.Bu64 bs n →
      Spec.Bu64 bs_1 m →
      Spec.Bmemtype ([0x07] ++ bs ++ bs_1) (MemType.PAGE AddrType.I64 (Limits.mk n (some m)) (some Share.SHARED))

/-- `Btabletype` -/
inductive Spec.Btabletype : List Byte → TableType → Prop where
  | mk {at_ : AddrType} {lim : Limits} {rt : RefType} {bs bs_1 : List Byte} :
      Spec.Breftype bs rt →
      Spec.Blimits bs_1 (at_, lim) →
      Spec.Btabletype (bs ++ bs_1) (TableType.mk at_ lim rt)

/-- `Bexterntype` -/
inductive Spec.Bexterntype : List Byte → ExternType → Prop where
  | FUNC_IDX {x : Idx} {bs : List Byte} :
      Spec.Btypeidx bs x →
      Spec.Bexterntype ([0x00] ++ bs) (ExternType.FUNC (TypeUse.IDX x))
  | TABLE {tt : TableType} {bs : List Byte} :
      Spec.Btabletype bs tt →
      Spec.Bexterntype ([0x01] ++ bs) (ExternType.TABLE tt)
  | MEM {mt : MemType} {bs : List Byte} :
      Spec.Bmemtype bs mt →
      Spec.Bexterntype ([0x02] ++ bs) (ExternType.MEM mt)
  | GLOBAL {gt : GlobalType} {bs : List Byte} :
      Spec.Bglobaltype bs gt →
      Spec.Bexterntype ([0x03] ++ bs) (ExternType.GLOBAL gt)
  | TAG {jt : TagType} {bs : List Byte} :
      Spec.Btagtype bs jt →
      Spec.Bexterntype ([0x04] ++ bs) (ExternType.TAG jt)

end Wasm
