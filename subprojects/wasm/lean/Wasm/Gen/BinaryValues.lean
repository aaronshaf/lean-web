import Wasm.Gen.ExecutionModules

/-!
Generated from `specification/wasm-latest/5.1-binary.values.spectec` of the WebAssembly specification. Do not edit.
-/

set_option linter.unusedVariables false

namespace Wasm

def Spec.cont (b : Byte) : Option Nat :=
  if 128 ≤ b.toNat ∧ b.toNat < 192 then some (b.toNat - 128)
  else none

/-- `$utf8single = …` -/
inductive Spec.utf8single_clauses : Char → List Byte → Prop where
  | clause_1 {ch : Char} {b : Byte} :
      ch.toNat < 128 →
      Byte.mk? ch.toNat = some b →
      Spec.utf8single_clauses ch [b]
  | clause_2 {ch : Char} {b_1 b_2 : Byte} {n : Nat} :
      128 ≤ ch.toNat →
      ch.toNat < 2048 →
      Spec.cont b_2 = some n →
      (ch.toNat : Int) = (64 : Int) * ((b_1.toNat : Int) - (192 : Int)) + (n : Int) →
      Spec.utf8single_clauses ch [b_1, b_2]
  | clause_3 {ch : Char} {b_1 b_2 b_3 : Byte} {n n_1 : Nat} :
      2048 ≤ ch.toNat ∧ ch.toNat < 55296 ∨ 57344 ≤ ch.toNat ∧ ch.toNat < 65536 →
      Spec.cont b_2 = some n →
      Spec.cont b_3 = some n_1 →
      (ch.toNat : Int) = (((2 ^ 12 : Nat) : Int) * ((b_1.toNat : Int) - (224 : Int)) + ((64 * n : Nat) : Int)) + (n_1 : Int) →
      Spec.utf8single_clauses ch [b_1, b_2, b_3]
  | clause_4 {ch : Char} {b_1 b_2 b_3 b_4 : Byte} {n n_1 n_2 : Nat} :
      65536 ≤ ch.toNat →
      ch.toNat < 1114112 →
      Spec.cont b_2 = some n →
      Spec.cont b_3 = some n_1 →
      Spec.cont b_4 = some n_2 →
      (ch.toNat : Int) = (((2 ^ 18 : Nat) : Int) * ((b_1.toNat : Int) - (240 : Int)) + ((2 ^ 12 * n : Nat) : Int)) + ((64 * n_1 : Nat) : Int) + (n_2 : Int) →
      Spec.utf8single_clauses ch [b_1, b_2, b_3, b_4]

example : (char : Char) → List Byte := Spec.utf8single

/-- `Bbyte` -/
inductive Spec.Bbyte : List Byte → Byte → Prop where
  | mk {v : Byte} :
      Spec.Bbyte [v] v

/-- `BuN` -/
inductive Spec.BuN : (N : Nat) → List Byte → uN N → Prop where
  | byte {N : Nat} {n : Byte} {bs : List Byte} {c : uN N} :
      Spec.Bbyte bs n →
      n.toNat < 2 ^ 7 →
      n.toNat < 2 ^ N →
      uN.mk? N n.toNat = some c →
      Spec.BuN N bs c
  | uN {N : Nat} {m : uN (N - 7)} {n : Byte} {bs bs_1 : List Byte} {n_1 : Nat} {c : uN N} :
      7 ≤ N →
      Spec.Bbyte bs n →
      Spec.BuN (N - 7) bs_1 m →
      n.toNat ≥ 2 ^ 7 →
      N > 7 →
      Int.toNat? (((2 ^ 7 * m.toNat : Nat) : Int) + ((n.toNat : Int) - ((2 ^ 7 : Nat) : Int))) = some n_1 →
      uN.mk? N n_1 = some c →
      Spec.BuN N (bs ++ bs_1) c

/-- `BsN` -/
inductive Spec.BsN : (N : Nat) → List Byte → sN N → Prop where
  | byte {N : Nat} {n : Byte} {bs : List Byte} {c : sN N} :
      Spec.Bbyte bs n →
      n.toNat < 64 →
      1 ≤ N →
      n.toNat < 2 ^ (N - 1) →
      sN.mk? N (n.toNat : Int) = some c →
      Spec.BsN N bs c
  | byte_2 {N : Nat} {n : Byte} {bs : List Byte} {c : sN N} :
      Spec.Bbyte bs n →
      64 ≤ n.toNat →
      n.toNat < 2 ^ 7 →
      1 ≤ N →
      (n.toNat : Int) ≥ ((2 ^ 7 : Nat) : Int) - ((2 ^ (N - 1) : Nat) : Int) →
      sN.mk? N ((n.toNat : Int) - ((2 ^ 7 : Nat) : Int)) = some c →
      Spec.BsN N bs c
  | sN {N : Nat} {i : sN (N - 7)} {n : Byte} {bs bs_1 : List Byte} {c : sN N} :
      7 ≤ N →
      Spec.Bbyte bs n →
      Spec.BsN (N - 7) bs_1 i →
      n.toNat ≥ 2 ^ 7 →
      N > 7 →
      sN.mk? N (((2 ^ 7 : Nat) : Int) * i.toInt + ((n.toNat : Int) - ((2 ^ 7 : Nat) : Int))) = some c →
      Spec.BsN N (bs ++ bs_1) c

/-- `BiN` -/
inductive Spec.BiN : (N : Nat) → List Byte → iN N → Prop where
  | mk {N : Nat} {i : sN N} {bs : List Byte} {n : Nat} {c : uN N} :
      Spec.BsN N bs i →
      Spec.inv_signed_ N i.toInt = some n →
      uN.mk? N n = some c →
      Spec.BiN N bs c

/-- `BfN` -/
inductive Spec.BfN : (N : Nat) → List Byte → fN N → Prop where
  | mk {N : Nat} {bs : List Byte} {bs_1s : List (List Byte)} {f : fN N} :
      8 ∣ N →
      bs.length = N / 8 →
      bs.length = bs_1s.length →
      (∀ byte bs_1, (byte, bs_1) ∈ List.zip bs bs_1s → Spec.Bbyte bs_1 byte) →
      Spec.inv_fbytes_ N bs = some f →
      Spec.BfN N bs_1s.flatten f

/-- `Bu32` -/
inductive Spec.Bu32 : List Byte → U32 → Prop where
  | mk {v : uN 32} {bs : List Byte} :
      Spec.BuN 32 bs v →
      Spec.Bu32 bs v

/-- `Bu64` -/
inductive Spec.Bu64 : List Byte → U64 → Prop where
  | mk {v : uN 64} {bs : List Byte} :
      Spec.BuN 64 bs v →
      Spec.Bu64 bs v

/-- `Bs33` -/
inductive Spec.Bs33 : List Byte → S33 → Prop where
  | mk {v : sN 33} {bs : List Byte} :
      Spec.BsN 33 bs v →
      Spec.Bs33 bs v

/-- `Bi32` -/
inductive Spec.Bi32 : List Byte → I32 → Prop where
  | mk {v : iN 32} {bs : List Byte} :
      Spec.BiN 32 bs v →
      Spec.Bi32 bs v

/-- `Bi64` -/
inductive Spec.Bi64 : List Byte → I64 → Prop where
  | mk {v : iN 64} {bs : List Byte} :
      Spec.BiN 64 bs v →
      Spec.Bi64 bs v

/-- `Bf32` -/
inductive Spec.Bf32 : List Byte → F32 → Prop where
  | mk {v : fN 32} {bs : List Byte} :
      Spec.BfN 32 bs v →
      Spec.Bf32 bs v

/-- `Bf64` -/
inductive Spec.Bf64 : List Byte → F64 → Prop where
  | mk {v : fN 64} {bs : List Byte} :
      Spec.BfN 64 bs v →
      Spec.Bf64 bs v

/-- `Blist` -/
inductive Spec.Blist {el : Type} (BX : List Byte → el → Prop) : List Byte → List el → Prop where
  | mk {n : uN 32} {els : List el} {bs : List Byte} {bs_1s : List (List Byte)} :
      Spec.Bu32 bs n →
      els.length = n.toNat →
      els.length = bs_1s.length →
      (∀ el bs_1, (el, bs_1) ∈ List.zip els bs_1s → BX bs_1 el) →
      Spec.Blist BX (bs ++ bs_1s.flatten) els

/-- `Bname` -/
inductive Spec.Bname : List Byte → Name → Prop where
  | mk {name : Name} {bs bs_1 : List Byte} :
      Spec.Blist Spec.Bbyte bs_1 bs →
      Spec.utf8 name = bs →
      Spec.Bname bs_1 name

/-- `Btypeidx` -/
inductive Spec.Btypeidx : List Byte → TypeIdx → Prop where
  | mk {x : Idx} {bs : List Byte} :
      Spec.Bu32 bs x →
      Spec.Btypeidx bs x

/-- `Btagidx` -/
inductive Spec.Btagidx : List Byte → TagIdx → Prop where
  | mk {x : Idx} {bs : List Byte} :
      Spec.Bu32 bs x →
      Spec.Btagidx bs x

/-- `Bglobalidx` -/
inductive Spec.Bglobalidx : List Byte → GlobalIdx → Prop where
  | mk {x : Idx} {bs : List Byte} :
      Spec.Bu32 bs x →
      Spec.Bglobalidx bs x

/-- `Bmemidx` -/
inductive Spec.Bmemidx : List Byte → MemIdx → Prop where
  | mk {x : Idx} {bs : List Byte} :
      Spec.Bu32 bs x →
      Spec.Bmemidx bs x

/-- `Btableidx` -/
inductive Spec.Btableidx : List Byte → TableIdx → Prop where
  | mk {x : Idx} {bs : List Byte} :
      Spec.Bu32 bs x →
      Spec.Btableidx bs x

/-- `Bfuncidx` -/
inductive Spec.Bfuncidx : List Byte → FuncIdx → Prop where
  | mk {x : Idx} {bs : List Byte} :
      Spec.Bu32 bs x →
      Spec.Bfuncidx bs x

/-- `Bdataidx` -/
inductive Spec.Bdataidx : List Byte → DataIdx → Prop where
  | mk {x : Idx} {bs : List Byte} :
      Spec.Bu32 bs x →
      Spec.Bdataidx bs x

/-- `Belemidx` -/
inductive Spec.Belemidx : List Byte → ElemIdx → Prop where
  | mk {x : Idx} {bs : List Byte} :
      Spec.Bu32 bs x →
      Spec.Belemidx bs x

/-- `Blocalidx` -/
inductive Spec.Blocalidx : List Byte → LocalIdx → Prop where
  | mk {x : Idx} {bs : List Byte} :
      Spec.Bu32 bs x →
      Spec.Blocalidx bs x

/-- `Bfieldidx` -/
inductive Spec.Bfieldidx : List Byte → FieldIdx → Prop where
  | mk {x : Idx} {bs : List Byte} :
      Spec.Bu32 bs x →
      Spec.Bfieldidx bs x

/-- `Blabelidx` -/
inductive Spec.Blabelidx : List Byte → LabelIdx → Prop where
  | mk {l : LabelIdx} {bs : List Byte} :
      Spec.Bu32 bs l →
      Spec.Blabelidx bs l

/-- `Bexternidx` -/
inductive Spec.Bexternidx : List Byte → ExternIdx → Prop where
  | FUNC {x : Idx} {bs : List Byte} :
      Spec.Bfuncidx bs x →
      Spec.Bexternidx ([0x00] ++ bs) (ExternIdx.FUNC x)
  | TABLE {x : Idx} {bs : List Byte} :
      Spec.Btableidx bs x →
      Spec.Bexternidx ([0x01] ++ bs) (ExternIdx.TABLE x)
  | MEM {x : Idx} {bs : List Byte} :
      Spec.Bmemidx bs x →
      Spec.Bexternidx ([0x02] ++ bs) (ExternIdx.MEM x)
  | GLOBAL {x : Idx} {bs : List Byte} :
      Spec.Bglobalidx bs x →
      Spec.Bexternidx ([0x03] ++ bs) (ExternIdx.GLOBAL x)
  | TAG {x : Idx} {bs : List Byte} :
      Spec.Btagidx bs x →
      Spec.Bexternidx ([0x04] ++ bs) (ExternIdx.TAG x)

end Wasm
