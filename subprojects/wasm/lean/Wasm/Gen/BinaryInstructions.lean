import Wasm.Gen.BinaryTypes

/-!
Generated from `specification/wasm-latest/5.3-binary.instructions.spectec` of the WebAssembly specification. Do not edit.
-/

set_option linter.unusedVariables false

namespace Wasm

abbrev CastOp := (Option Null) × (Option Null)

abbrev MemIdxOp := MemIdx × MemArg

/-- `Bcastop` -/
inductive Spec.Bcastop : List Byte → CastOp → Prop where
  | mk :
      Spec.Bcastop [0x00] (none, none)
  | NULL :
      Spec.Bcastop [0x01] (some Null.NULL, none)
  | NULL_2 :
      Spec.Bcastop [0x02] (none, some Null.NULL)
  | NULL_NULL :
      Spec.Bcastop [0x03] (some Null.NULL, some Null.NULL)

/-- `Bblocktype` -/
inductive Spec.Bblocktype : List Byte → BlockType → Prop where
  | RESULT :
      Spec.Bblocktype [0x40] (BlockType.RESULT none)
  | RESULT_2 {t : ValType} {bs : List Byte} :
      Spec.Bvaltype bs t →
      Spec.Bblocktype bs (BlockType.RESULT (some t))
  | IDX {i : S33} {bs : List Byte} {n : Nat} {c : uN 32} :
      Spec.Bs33 bs i →
      i.toInt ≥ (0 : Int) →
      Int.toNat? i.toInt = some n →
      uN.mk? 32 n = some c →
      Spec.Bblocktype bs (BlockType.IDX c)

/-- `Bcatch` -/
inductive Spec.Bcatch : List Byte → Catch → Prop where
  | CATCH {x : Idx} {l : LabelIdx} {bs bs_1 : List Byte} :
      Spec.Btagidx bs x →
      Spec.Blabelidx bs_1 l →
      Spec.Bcatch ([0x00] ++ bs ++ bs_1) (Catch.CATCH x l)
  | CATCH_REF {x : Idx} {l : LabelIdx} {bs bs_1 : List Byte} :
      Spec.Btagidx bs x →
      Spec.Blabelidx bs_1 l →
      Spec.Bcatch ([0x01] ++ bs ++ bs_1) (Catch.CATCH_REF x l)
  | CATCH_ALL {l : LabelIdx} {bs : List Byte} :
      Spec.Blabelidx bs l →
      Spec.Bcatch ([0x02] ++ bs) (Catch.CATCH_ALL l)
  | CATCH_ALL_REF {l : LabelIdx} {bs : List Byte} :
      Spec.Blabelidx bs l →
      Spec.Bcatch ([0x03] ++ bs) (Catch.CATCH_ALL_REF l)

/-- `Bmemarg` -/
inductive Spec.Bmemarg : List Byte → MemIdxOp → Prop where
  | u64 {n : uN 32} {m : uN 64} {bs bs_1 : List Byte} :
      Spec.Bu32 bs n →
      Spec.Bu64 bs_1 m →
      n.toNat < 64 →
      Spec.Bmemarg (bs ++ bs_1) (BitVec.ofNat 32 0, { ALIGN := n, OFFSET := m : MemArg })
  | u64_2 {x : Idx} {n : uN 32} {m : uN 64} {bs bs_1 bs_2 : List Byte} {c : uN 32} :
      Spec.Bu32 bs n →
      Spec.Bmemidx bs_1 x →
      Spec.Bu64 bs_2 m →
      64 ≤ n.toNat →
      n.toNat < 2 ^ 7 →
      uN.mk? 32 (n.toNat - 64) = some c →
      Spec.Bmemarg (bs ++ bs_1 ++ bs_2) (x, { ALIGN := c, OFFSET := m : MemArg })

/-- `Blaneidx` -/
inductive Spec.Blaneidx : List Byte → LaneIdx → Prop where
  | mk {l : LabelIdx} {c : Byte} {bs : List Byte} {c_1 : uN 8} :
      Byte.mk? l.toNat = some c →
      Spec.Bbyte bs c →
      uN.mk? 8 l.toNat = some c_1 →
      Spec.Blaneidx bs c_1

/-- `Binstr` -/
inductive Spec.Binstr : List Byte → Instr → Prop where
  | UNREACHABLE :
      Spec.Binstr [0x00] Instr.UNREACHABLE
  | NOP :
      Spec.Binstr [0x01] Instr.NOP
  | DROP :
      Spec.Binstr [0x1A] Instr.DROP
  | SELECT :
      Spec.Binstr [0x1B] (Instr.SELECT none)
  | SELECT_2 {ts : List ValType} {bs : List Byte} :
      Spec.Blist Spec.Bvaltype bs ts →
      Spec.Binstr ([0x1C] ++ bs) (Instr.SELECT (some ts))
  | BLOCK {bt : BlockType} {ins : List Instr} {bs : List Byte} {bs_1s : List (List Byte)} :
      Spec.Bblocktype bs bt →
      ins.length = bs_1s.length →
      (∀ in_ bs_1, (in_, bs_1) ∈ List.zip ins bs_1s → Spec.Binstr bs_1 in_) →
      Spec.Binstr ([0x02] ++ bs ++ bs_1s.flatten ++ [0x0B]) (Instr.BLOCK bt ins)
  | LOOP {bt : BlockType} {ins : List Instr} {bs : List Byte} {bs_1s : List (List Byte)} :
      Spec.Bblocktype bs bt →
      ins.length = bs_1s.length →
      (∀ in_ bs_1, (in_, bs_1) ∈ List.zip ins bs_1s → Spec.Binstr bs_1 in_) →
      Spec.Binstr ([0x03] ++ bs ++ bs_1s.flatten ++ [0x0B]) (Instr.LOOP bt ins)
  | IF_ELSE {bt : BlockType} {ins : List Instr} {bs : List Byte} {bs_1s : List (List Byte)} :
      Spec.Bblocktype bs bt →
      ins.length = bs_1s.length →
      (∀ in_ bs_1, (in_, bs_1) ∈ List.zip ins bs_1s → Spec.Binstr bs_1 in_) →
      Spec.Binstr ([0x04] ++ bs ++ bs_1s.flatten ++ [0x0B]) (Instr.IF_ELSE bt ins [])
  | IF_ELSE_2 {bt : BlockType} {in_1s in_2s : List Instr} {bs : List Byte} {bs_1s bs_2s : List (List Byte)} :
      Spec.Bblocktype bs bt →
      in_1s.length = bs_1s.length →
      (∀ in_1 bs_1, (in_1, bs_1) ∈ List.zip in_1s bs_1s → Spec.Binstr bs_1 in_1) →
      in_2s.length = bs_2s.length →
      (∀ in_2 bs_2, (in_2, bs_2) ∈ List.zip in_2s bs_2s → Spec.Binstr bs_2 in_2) →
      Spec.Binstr ([0x04] ++ bs ++ bs_1s.flatten ++ [0x05] ++ bs_2s.flatten ++ [0x0B]) (Instr.IF_ELSE bt in_1s in_2s)
  | TRY_CATCH {bt : BlockType} {ins : List Instr} {in_2ss : List (List Instr)} {xs : List Idx} {bs : List Byte}
      {bs_1s bs_2s : List (List Byte)} {bs_3ss : List (List (List Byte))} :
      Spec.Bblocktype bs bt →
      ins.length = bs_1s.length →
      (∀ in_ bs_1, (in_, bs_1) ∈ List.zip ins bs_1s → Spec.Binstr bs_1 in_) →
      in_2ss.length = xs.length →
      in_2ss.length = bs_2s.length →
      in_2ss.length = bs_3ss.length →
      (∀ x bs_2, (x, bs_2) ∈ List.zip xs bs_2s → Spec.Btagidx bs_2 x) →
      (∀ in_2s bs_3s, (in_2s, bs_3s) ∈ List.zip in_2ss bs_3ss → in_2s.length = bs_3s.length) →
      (∀ in_2s bs_3s, (in_2s, bs_3s) ∈ List.zip in_2ss bs_3ss → (∀ in_2 bs_3, (in_2, bs_3) ∈ List.zip in_2s bs_3s → Spec.Binstr bs_3 in_2)) →
      Spec.Binstr ([0x06] ++ bs ++ bs_1s.flatten ++ ((List.zip bs_2s bs_3ss).map fun (bs_2, bs_3s) => [0x07] ++ bs_2 ++ bs_3s.flatten).flatten ++ [0x0B]) (Instr.TRY bt ins ((List.zip in_2ss xs).map fun (in_2s_1, x_1) => Clause.CATCH x_1 in_2s_1))
  | TRY_CATCH_CATCH_ALL {bt : BlockType} {ins : List Instr} {in_2ss : List (List Instr)} {xs : List Idx}
      {in_3s : List Instr} {bs : List Byte} {bs_1s bs_2s : List (List Byte)} {bs_3ss : List (List (List Byte))}
      {bs_4s : List (List Byte)} :
      Spec.Bblocktype bs bt →
      ins.length = bs_1s.length →
      (∀ in_ bs_1, (in_, bs_1) ∈ List.zip ins bs_1s → Spec.Binstr bs_1 in_) →
      in_2ss.length = xs.length →
      in_2ss.length = bs_2s.length →
      in_2ss.length = bs_3ss.length →
      (∀ x bs_2, (x, bs_2) ∈ List.zip xs bs_2s → Spec.Btagidx bs_2 x) →
      (∀ in_2s bs_3s, (in_2s, bs_3s) ∈ List.zip in_2ss bs_3ss → in_2s.length = bs_3s.length) →
      (∀ in_2s bs_3s, (in_2s, bs_3s) ∈ List.zip in_2ss bs_3ss → (∀ in_2 bs_3, (in_2, bs_3) ∈ List.zip in_2s bs_3s → Spec.Binstr bs_3 in_2)) →
      in_3s.length = bs_4s.length →
      (∀ in_3 bs_4, (in_3, bs_4) ∈ List.zip in_3s bs_4s → Spec.Binstr bs_4 in_3) →
      Spec.Binstr ([0x06] ++ bs ++ bs_1s.flatten ++ ((List.zip bs_2s bs_3ss).map fun (bs_2, bs_3s) => [0x07] ++ bs_2 ++ bs_3s.flatten).flatten ++ [0x19] ++ bs_4s.flatten ++ [0x0B]) (Instr.TRY bt ins (((List.zip in_2ss xs).map fun (in_2s_1, x_1) => Clause.CATCH x_1 in_2s_1) ++ [Clause.CATCH_ALL in_3s]))
  | TRY_DELEGATE {bt : BlockType} {ins : List Instr} {l : LabelIdx} {bs : List Byte} {bs_1s : List (List Byte)}
      {bs_2 : List Byte} :
      Spec.Bblocktype bs bt →
      ins.length = bs_1s.length →
      (∀ in_ bs_1, (in_, bs_1) ∈ List.zip ins bs_1s → Spec.Binstr bs_1 in_) →
      Spec.Blabelidx bs_2 l →
      Spec.Binstr ([0x06] ++ bs ++ bs_1s.flatten ++ [0x18] ++ bs_2) (Instr.TRY_DELEGATE bt ins l)
  | THROW {x : Idx} {bs : List Byte} :
      Spec.Btagidx bs x →
      Spec.Binstr ([0x08] ++ bs) (Instr.THROW x)
  | RETHROW {l : LabelIdx} {bs : List Byte} :
      Spec.Blabelidx bs l →
      Spec.Binstr ([0x09] ++ bs) (Instr.RETHROW l)
  | THROW_REF :
      Spec.Binstr [0x0A] Instr.THROW_REF
  | BR {l : LabelIdx} {bs : List Byte} :
      Spec.Blabelidx bs l →
      Spec.Binstr ([0x0C] ++ bs) (Instr.BR l)
  | BR_IF {l : LabelIdx} {bs : List Byte} :
      Spec.Blabelidx bs l →
      Spec.Binstr ([0x0D] ++ bs) (Instr.BR_IF l)
  | BR_TABLE {ls : List LabelIdx} {l_n : LabelIdx} {bs bs_1 : List Byte} :
      Spec.Blist Spec.Blabelidx bs ls →
      Spec.Blabelidx bs_1 l_n →
      Spec.Binstr ([0x0E] ++ bs ++ bs_1) (Instr.BR_TABLE ls l_n)
  | RETURN :
      Spec.Binstr [0x0F] Instr.RETURN
  | CALL {x : Idx} {bs : List Byte} :
      Spec.Bfuncidx bs x →
      Spec.Binstr ([0x10] ++ bs) (Instr.CALL x)
  | CALL_INDIRECT_IDX {x y : Idx} {bs bs_1 : List Byte} :
      Spec.Btypeidx bs y →
      Spec.Btableidx bs_1 x →
      Spec.Binstr ([0x11] ++ bs ++ bs_1) (Instr.CALL_INDIRECT x (TypeUse.IDX y))
  | RETURN_CALL {x : Idx} {bs : List Byte} :
      Spec.Bfuncidx bs x →
      Spec.Binstr ([0x12] ++ bs) (Instr.RETURN_CALL x)
  | RETURN_CALL_INDIRECT_IDX {x y : Idx} {bs bs_1 : List Byte} :
      Spec.Btypeidx bs y →
      Spec.Btableidx bs_1 x →
      Spec.Binstr ([0x13] ++ bs ++ bs_1) (Instr.RETURN_CALL_INDIRECT x (TypeUse.IDX y))
  | CALL_REF_IDX {x : Idx} {bs : List Byte} :
      Spec.Btypeidx bs x →
      Spec.Binstr ([0x14] ++ bs) (Instr.CALL_REF (TypeUse.IDX x))
  | RETURN_CALL_REF_IDX {x : Idx} {bs : List Byte} :
      Spec.Btypeidx bs x →
      Spec.Binstr ([0x15] ++ bs) (Instr.RETURN_CALL_REF (TypeUse.IDX x))
  | TRY_TABLE {bt : BlockType} {cs : List Catch} {ins : List Instr} {bs bs_1 : List Byte} {bs_2s : List (List Byte)} :
      Spec.Bblocktype bs bt →
      Spec.Blist Spec.Bcatch bs_1 cs →
      ins.length = bs_2s.length →
      (∀ in_ bs_2, (in_, bs_2) ∈ List.zip ins bs_2s → Spec.Binstr bs_2 in_) →
      Spec.Binstr ([0x1F] ++ bs ++ bs_1 ++ bs_2s.flatten ++ [0x0B]) (Instr.TRY_TABLE bt cs ins)
  | BR_ON_NULL {l : LabelIdx} {bs : List Byte} :
      Spec.Blabelidx bs l →
      Spec.Binstr ([0xD5] ++ bs) (Instr.BR_ON_NULL l)
  | BR_ON_NON_NULL {l : LabelIdx} {bs : List Byte} :
      Spec.Blabelidx bs l →
      Spec.Binstr ([0xD6] ++ bs) (Instr.BR_ON_NON_NULL l)
  | BR_ON_CAST_REF_REF {l : LabelIdx} {null_1? : Option Null} {ht_1 : HeapType} {null_2? : Option Null} {ht_2 : HeapType}
      {bs bs_1 bs_2 bs_3 bs_4 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 24) →
      Spec.Bcastop bs_1 (null_1?, null_2?) →
      Spec.Blabelidx bs_2 l →
      Spec.Bheaptype bs_3 ht_1 →
      Spec.Bheaptype bs_4 ht_2 →
      Spec.Binstr ([0xFB] ++ bs ++ bs_1 ++ bs_2 ++ bs_3 ++ bs_4) (Instr.BR_ON_CAST l (RefType.REF null_1? ht_1) (RefType.REF null_2? ht_2))
  | BR_ON_CAST_FAIL_REF_REF {l : LabelIdx} {null_1? : Option Null} {ht_1 : HeapType} {null_2? : Option Null}
      {ht_2 : HeapType} {bs bs_1 bs_2 bs_3 bs_4 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 25) →
      Spec.Bcastop bs_1 (null_1?, null_2?) →
      Spec.Blabelidx bs_2 l →
      Spec.Bheaptype bs_3 ht_1 →
      Spec.Bheaptype bs_4 ht_2 →
      Spec.Binstr ([0xFB] ++ bs ++ bs_1 ++ bs_2 ++ bs_3 ++ bs_4) (Instr.BR_ON_CAST_FAIL l (RefType.REF null_1? ht_1) (RefType.REF null_2? ht_2))
  | LOCAL_GET {x : Idx} {bs : List Byte} :
      Spec.Blocalidx bs x →
      Spec.Binstr ([0x20] ++ bs) (Instr.LOCAL_GET x)
  | LOCAL_SET {x : Idx} {bs : List Byte} :
      Spec.Blocalidx bs x →
      Spec.Binstr ([0x21] ++ bs) (Instr.LOCAL_SET x)
  | LOCAL_TEE {x : Idx} {bs : List Byte} :
      Spec.Blocalidx bs x →
      Spec.Binstr ([0x22] ++ bs) (Instr.LOCAL_TEE x)
  | GLOBAL_GET {x : Idx} {bs : List Byte} :
      Spec.Bglobalidx bs x →
      Spec.Binstr ([0x23] ++ bs) (Instr.GLOBAL_GET x)
  | GLOBAL_SET {x : Idx} {bs : List Byte} :
      Spec.Bglobalidx bs x →
      Spec.Binstr ([0x24] ++ bs) (Instr.GLOBAL_SET x)
  | TABLE_GET {x : Idx} {bs : List Byte} :
      Spec.Btableidx bs x →
      Spec.Binstr ([0x25] ++ bs) (Instr.TABLE_GET x)
  | TABLE_SET {x : Idx} {bs : List Byte} :
      Spec.Btableidx bs x →
      Spec.Binstr ([0x26] ++ bs) (Instr.TABLE_SET x)
  | TABLE_INIT {x y : Idx} {bs bs_1 bs_2 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 12) →
      Spec.Belemidx bs_1 y →
      Spec.Btableidx bs_2 x →
      Spec.Binstr ([0xFC] ++ bs ++ bs_1 ++ bs_2) (Instr.TABLE_INIT x y)
  | ELEM_DROP {x : Idx} {bs bs_1 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 13) →
      Spec.Belemidx bs_1 x →
      Spec.Binstr ([0xFC] ++ bs ++ bs_1) (Instr.ELEM_DROP x)
  | TABLE_COPY {x_1 x_2 : Idx} {bs bs_1 bs_2 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 14) →
      Spec.Btableidx bs_1 x_1 →
      Spec.Btableidx bs_2 x_2 →
      Spec.Binstr ([0xFC] ++ bs ++ bs_1 ++ bs_2) (Instr.TABLE_COPY x_1 x_2)
  | TABLE_GROW {x : Idx} {bs bs_1 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 15) →
      Spec.Btableidx bs_1 x →
      Spec.Binstr ([0xFC] ++ bs ++ bs_1) (Instr.TABLE_GROW x)
  | TABLE_SIZE {x : Idx} {bs bs_1 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 16) →
      Spec.Btableidx bs_1 x →
      Spec.Binstr ([0xFC] ++ bs ++ bs_1) (Instr.TABLE_SIZE x)
  | TABLE_FILL {x : Idx} {bs bs_1 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 17) →
      Spec.Btableidx bs_1 x →
      Spec.Binstr ([0xFC] ++ bs ++ bs_1) (Instr.TABLE_FILL x)
  | LOAD_I32 {x : Idx} {ao : MemArg} {bs : List Byte} :
      Spec.Bmemarg bs (x, ao) →
      Spec.Binstr ([0x28] ++ bs) (Instr.LOAD NumType.I32 none x ao)
  | LOAD_I64 {x : Idx} {ao : MemArg} {bs : List Byte} :
      Spec.Bmemarg bs (x, ao) →
      Spec.Binstr ([0x29] ++ bs) (Instr.LOAD NumType.I64 none x ao)
  | LOAD_F32 {x : Idx} {ao : MemArg} {bs : List Byte} :
      Spec.Bmemarg bs (x, ao) →
      Spec.Binstr ([0x2A] ++ bs) (Instr.LOAD NumType.F32 none x ao)
  | LOAD_F64 {x : Idx} {ao : MemArg} {bs : List Byte} :
      Spec.Bmemarg bs (x, ao) →
      Spec.Binstr ([0x2B] ++ bs) (Instr.LOAD NumType.F64 none x ao)
  | LOAD_I32_8_S {x : Idx} {ao : MemArg} {bs : List Byte} (h : Sz.mk_ok 8)
      (h_1 : LoadOp.Inn.mk_ok AddrType.I32 (Sz.mk 8 h) Sx.S) :
      Spec.Bmemarg bs (x, ao) →
      Spec.Binstr ([0x2C] ++ bs) (Instr.LOAD NumType.I32 (some (LoadOp.Inn.mk (Sz.mk 8 h) Sx.S h_1)) x ao)
  | LOAD_I32_8_U {x : Idx} {ao : MemArg} {bs : List Byte} (h : Sz.mk_ok 8)
      (h_1 : LoadOp.Inn.mk_ok AddrType.I32 (Sz.mk 8 h) Sx.U) :
      Spec.Bmemarg bs (x, ao) →
      Spec.Binstr ([0x2D] ++ bs) (Instr.LOAD NumType.I32 (some (LoadOp.Inn.mk (Sz.mk 8 h) Sx.U h_1)) x ao)
  | LOAD_I32_16_S {x : Idx} {ao : MemArg} {bs : List Byte} (h : Sz.mk_ok 16)
      (h_1 : LoadOp.Inn.mk_ok AddrType.I32 (Sz.mk 16 h) Sx.S) :
      Spec.Bmemarg bs (x, ao) →
      Spec.Binstr ([0x2E] ++ bs) (Instr.LOAD NumType.I32 (some (LoadOp.Inn.mk (Sz.mk 16 h) Sx.S h_1)) x ao)
  | LOAD_I32_16_U {x : Idx} {ao : MemArg} {bs : List Byte} (h : Sz.mk_ok 16)
      (h_1 : LoadOp.Inn.mk_ok AddrType.I32 (Sz.mk 16 h) Sx.U) :
      Spec.Bmemarg bs (x, ao) →
      Spec.Binstr ([0x2F] ++ bs) (Instr.LOAD NumType.I32 (some (LoadOp.Inn.mk (Sz.mk 16 h) Sx.U h_1)) x ao)
  | LOAD_I64_8_S {x : Idx} {ao : MemArg} {bs : List Byte} (h : Sz.mk_ok 8)
      (h_1 : LoadOp.Inn.mk_ok AddrType.I64 (Sz.mk 8 h) Sx.S) :
      Spec.Bmemarg bs (x, ao) →
      Spec.Binstr ([0x30] ++ bs) (Instr.LOAD NumType.I64 (some (LoadOp.Inn.mk (Sz.mk 8 h) Sx.S h_1)) x ao)
  | LOAD_I64_8_U {x : Idx} {ao : MemArg} {bs : List Byte} (h : Sz.mk_ok 8)
      (h_1 : LoadOp.Inn.mk_ok AddrType.I64 (Sz.mk 8 h) Sx.U) :
      Spec.Bmemarg bs (x, ao) →
      Spec.Binstr ([0x31] ++ bs) (Instr.LOAD NumType.I64 (some (LoadOp.Inn.mk (Sz.mk 8 h) Sx.U h_1)) x ao)
  | LOAD_I64_16_S {x : Idx} {ao : MemArg} {bs : List Byte} (h : Sz.mk_ok 16)
      (h_1 : LoadOp.Inn.mk_ok AddrType.I64 (Sz.mk 16 h) Sx.S) :
      Spec.Bmemarg bs (x, ao) →
      Spec.Binstr ([0x32] ++ bs) (Instr.LOAD NumType.I64 (some (LoadOp.Inn.mk (Sz.mk 16 h) Sx.S h_1)) x ao)
  | LOAD_I64_16_U {x : Idx} {ao : MemArg} {bs : List Byte} (h : Sz.mk_ok 16)
      (h_1 : LoadOp.Inn.mk_ok AddrType.I64 (Sz.mk 16 h) Sx.U) :
      Spec.Bmemarg bs (x, ao) →
      Spec.Binstr ([0x33] ++ bs) (Instr.LOAD NumType.I64 (some (LoadOp.Inn.mk (Sz.mk 16 h) Sx.U h_1)) x ao)
  | LOAD_I64_32_S {x : Idx} {ao : MemArg} {bs : List Byte} (h : Sz.mk_ok 32)
      (h_1 : LoadOp.Inn.mk_ok AddrType.I64 (Sz.mk 32 h) Sx.S) :
      Spec.Bmemarg bs (x, ao) →
      Spec.Binstr ([0x34] ++ bs) (Instr.LOAD NumType.I64 (some (LoadOp.Inn.mk (Sz.mk 32 h) Sx.S h_1)) x ao)
  | LOAD_I64_32_U {x : Idx} {ao : MemArg} {bs : List Byte} (h : Sz.mk_ok 32)
      (h_1 : LoadOp.Inn.mk_ok AddrType.I64 (Sz.mk 32 h) Sx.U) :
      Spec.Bmemarg bs (x, ao) →
      Spec.Binstr ([0x35] ++ bs) (Instr.LOAD NumType.I64 (some (LoadOp.Inn.mk (Sz.mk 32 h) Sx.U h_1)) x ao)
  | STORE_I32 {x : Idx} {ao : MemArg} {bs : List Byte} :
      Spec.Bmemarg bs (x, ao) →
      Spec.Binstr ([0x36] ++ bs) (Instr.STORE NumType.I32 none x ao)
  | STORE_I64 {x : Idx} {ao : MemArg} {bs : List Byte} :
      Spec.Bmemarg bs (x, ao) →
      Spec.Binstr ([0x37] ++ bs) (Instr.STORE NumType.I64 none x ao)
  | STORE_F32 {x : Idx} {ao : MemArg} {bs : List Byte} :
      Spec.Bmemarg bs (x, ao) →
      Spec.Binstr ([0x38] ++ bs) (Instr.STORE NumType.F32 none x ao)
  | STORE_F64 {x : Idx} {ao : MemArg} {bs : List Byte} :
      Spec.Bmemarg bs (x, ao) →
      Spec.Binstr ([0x39] ++ bs) (Instr.STORE NumType.F64 none x ao)
  | STORE_I32_8 {x : Idx} {ao : MemArg} {bs : List Byte} (h : Sz.mk_ok 8)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I32 (Sz.mk 8 h)) :
      Spec.Bmemarg bs (x, ao) →
      Spec.Binstr ([0x3A] ++ bs) (Instr.STORE NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 8 h) h_1)) x ao)
  | STORE_I32_16 {x : Idx} {ao : MemArg} {bs : List Byte} (h : Sz.mk_ok 16)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I32 (Sz.mk 16 h)) :
      Spec.Bmemarg bs (x, ao) →
      Spec.Binstr ([0x3B] ++ bs) (Instr.STORE NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 16 h) h_1)) x ao)
  | STORE_I64_8 {x : Idx} {ao : MemArg} {bs : List Byte} (h : Sz.mk_ok 8)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 8 h)) :
      Spec.Bmemarg bs (x, ao) →
      Spec.Binstr ([0x3C] ++ bs) (Instr.STORE NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 8 h) h_1)) x ao)
  | STORE_I64_16 {x : Idx} {ao : MemArg} {bs : List Byte} (h : Sz.mk_ok 16)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 16 h)) :
      Spec.Bmemarg bs (x, ao) →
      Spec.Binstr ([0x3D] ++ bs) (Instr.STORE NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 16 h) h_1)) x ao)
  | STORE_I64_32 {x : Idx} {ao : MemArg} {bs : List Byte} (h : Sz.mk_ok 32)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 32 h)) :
      Spec.Bmemarg bs (x, ao) →
      Spec.Binstr ([0x3E] ++ bs) (Instr.STORE NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 32 h) h_1)) x ao)
  | MEMORY_SIZE {x : Idx} {bs : List Byte} :
      Spec.Bmemidx bs x →
      Spec.Binstr ([0x3F] ++ bs) (Instr.MEMORY_SIZE x)
  | MEMORY_GROW {x : Idx} {bs : List Byte} :
      Spec.Bmemidx bs x →
      Spec.Binstr ([0x40] ++ bs) (Instr.MEMORY_GROW x)
  | MEMORY_INIT {x y : Idx} {bs bs_1 bs_2 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 8) →
      Spec.Bdataidx bs_1 y →
      Spec.Bmemidx bs_2 x →
      Spec.Binstr ([0xFC] ++ bs ++ bs_1 ++ bs_2) (Instr.MEMORY_INIT x y)
  | DATA_DROP {x : Idx} {bs bs_1 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 9) →
      Spec.Bdataidx bs_1 x →
      Spec.Binstr ([0xFC] ++ bs ++ bs_1) (Instr.DATA_DROP x)
  | MEMORY_COPY {x_1 x_2 : Idx} {bs bs_1 bs_2 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 10) →
      Spec.Bmemidx bs_1 x_1 →
      Spec.Bmemidx bs_2 x_2 →
      Spec.Binstr ([0xFC] ++ bs ++ bs_1 ++ bs_2) (Instr.MEMORY_COPY x_1 x_2)
  | MEMORY_FILL {x : Idx} {bs bs_1 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 11) →
      Spec.Bmemidx bs_1 x →
      Spec.Binstr ([0xFC] ++ bs ++ bs_1) (Instr.MEMORY_FILL x)
  | MEMORY_NOTIFY {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 0) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.MEMORY_NOTIFY x ao)
  | MEMORY_WAIT_I32 {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 1) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.MEMORY_WAIT NumType.I32 x ao)
  | MEMORY_WAIT_I64 {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 2) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.MEMORY_WAIT NumType.I64 x ao)
  | ATOMIC_FENCE {bs : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 3) →
      Spec.Binstr ([0xFE] ++ bs ++ [0x00]) Instr.ATOMIC_FENCE
  | ATOMIC_LOAD_I32 {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 16) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_LOAD NumType.I32 none x ao)
  | ATOMIC_LOAD_I64 {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 17) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_LOAD NumType.I64 none x ao)
  | ATOMIC_LOAD_I32_8 {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 8)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I32 (Sz.mk 8 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 18) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_LOAD NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 8 h) h_1)) x ao)
  | ATOMIC_LOAD_I32_16 {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 16)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I32 (Sz.mk 16 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 19) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_LOAD NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 16 h) h_1)) x ao)
  | ATOMIC_LOAD_I64_8 {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 8)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 8 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 20) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_LOAD NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 8 h) h_1)) x ao)
  | ATOMIC_LOAD_I64_16 {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 16)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 16 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 21) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_LOAD NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 16 h) h_1)) x ao)
  | ATOMIC_LOAD_I64_32 {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 32)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 32 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 22) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_LOAD NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 32 h) h_1)) x ao)
  | ATOMIC_STORE_I32 {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 23) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_STORE NumType.I32 none x ao)
  | ATOMIC_STORE_I64 {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 24) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_STORE NumType.I64 none x ao)
  | ATOMIC_STORE_I32_8 {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 8)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I32 (Sz.mk 8 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 25) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_STORE NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 8 h) h_1)) x ao)
  | ATOMIC_STORE_I32_16 {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 16)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I32 (Sz.mk 16 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 26) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_STORE NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 16 h) h_1)) x ao)
  | ATOMIC_STORE_I64_8 {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 8)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 8 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 27) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_STORE NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 8 h) h_1)) x ao)
  | ATOMIC_STORE_I64_16 {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 16)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 16 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 28) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_STORE NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 16 h) h_1)) x ao)
  | ATOMIC_STORE_I64_32 {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 32)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 32 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 29) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_STORE NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 32 h) h_1)) x ao)
  | ATOMIC_RMW_I32_ADD {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 30) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I32 none Atop.ADD x ao)
  | ATOMIC_RMW_I64_ADD {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 31) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I64 none Atop.ADD x ao)
  | ATOMIC_RMW_I32_8_ADD {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 8)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I32 (Sz.mk 8 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 32) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 8 h) h_1)) Atop.ADD x ao)
  | ATOMIC_RMW_I32_16_ADD {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 16)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I32 (Sz.mk 16 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 33) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 16 h) h_1)) Atop.ADD x ao)
  | ATOMIC_RMW_I64_8_ADD {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 8)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 8 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 34) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 8 h) h_1)) Atop.ADD x ao)
  | ATOMIC_RMW_I64_16_ADD {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 16)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 16 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 35) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 16 h) h_1)) Atop.ADD x ao)
  | ATOMIC_RMW_I64_32_ADD {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 32)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 32 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 36) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 32 h) h_1)) Atop.ADD x ao)
  | ATOMIC_RMW_I32_SUB {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 37) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I32 none Atop.SUB x ao)
  | ATOMIC_RMW_I64_SUB {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 38) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I64 none Atop.SUB x ao)
  | ATOMIC_RMW_I32_8_SUB {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 8)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I32 (Sz.mk 8 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 39) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 8 h) h_1)) Atop.SUB x ao)
  | ATOMIC_RMW_I32_16_SUB {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 16)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I32 (Sz.mk 16 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 40) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 16 h) h_1)) Atop.SUB x ao)
  | ATOMIC_RMW_I64_8_SUB {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 8)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 8 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 41) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 8 h) h_1)) Atop.SUB x ao)
  | ATOMIC_RMW_I64_16_SUB {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 16)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 16 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 42) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 16 h) h_1)) Atop.SUB x ao)
  | ATOMIC_RMW_I64_32_SUB {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 32)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 32 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 43) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 32 h) h_1)) Atop.SUB x ao)
  | ATOMIC_RMW_I32_AND {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 44) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I32 none Atop.AND x ao)
  | ATOMIC_RMW_I64_AND {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 45) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I64 none Atop.AND x ao)
  | ATOMIC_RMW_I32_8_AND {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 8)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I32 (Sz.mk 8 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 46) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 8 h) h_1)) Atop.AND x ao)
  | ATOMIC_RMW_I32_16_AND {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 16)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I32 (Sz.mk 16 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 47) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 16 h) h_1)) Atop.AND x ao)
  | ATOMIC_RMW_I64_8_AND {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 8)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 8 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 48) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 8 h) h_1)) Atop.AND x ao)
  | ATOMIC_RMW_I64_16_AND {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 16)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 16 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 49) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 16 h) h_1)) Atop.AND x ao)
  | ATOMIC_RMW_I64_32_AND {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 32)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 32 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 50) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 32 h) h_1)) Atop.AND x ao)
  | ATOMIC_RMW_I32_OR {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 51) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I32 none Atop.OR x ao)
  | ATOMIC_RMW_I64_OR {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 52) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I64 none Atop.OR x ao)
  | ATOMIC_RMW_I32_8_OR {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 8)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I32 (Sz.mk 8 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 53) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 8 h) h_1)) Atop.OR x ao)
  | ATOMIC_RMW_I32_16_OR {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 16)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I32 (Sz.mk 16 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 54) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 16 h) h_1)) Atop.OR x ao)
  | ATOMIC_RMW_I64_8_OR {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 8)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 8 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 55) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 8 h) h_1)) Atop.OR x ao)
  | ATOMIC_RMW_I64_16_OR {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 16)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 16 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 56) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 16 h) h_1)) Atop.OR x ao)
  | ATOMIC_RMW_I64_32_OR {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 32)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 32 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 57) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 32 h) h_1)) Atop.OR x ao)
  | ATOMIC_RMW_I32_XOR {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 58) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I32 none Atop.XOR x ao)
  | ATOMIC_RMW_I64_XOR {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 59) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I64 none Atop.XOR x ao)
  | ATOMIC_RMW_I32_8_XOR {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 8)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I32 (Sz.mk 8 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 60) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 8 h) h_1)) Atop.XOR x ao)
  | ATOMIC_RMW_I32_16_XOR {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 16)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I32 (Sz.mk 16 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 61) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 16 h) h_1)) Atop.XOR x ao)
  | ATOMIC_RMW_I64_8_XOR {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 8)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 8 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 62) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 8 h) h_1)) Atop.XOR x ao)
  | ATOMIC_RMW_I64_16_XOR {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 16)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 16 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 63) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 16 h) h_1)) Atop.XOR x ao)
  | ATOMIC_RMW_I64_32_XOR {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 32)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 32 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 64) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 32 h) h_1)) Atop.XOR x ao)
  | ATOMIC_RMW_I32_XCHG {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 65) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I32 none Atop.XCHG x ao)
  | ATOMIC_RMW_I64_XCHG {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 66) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I64 none Atop.XCHG x ao)
  | ATOMIC_RMW_I32_8_XCHG {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 8)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I32 (Sz.mk 8 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 67) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 8 h) h_1)) Atop.XCHG x ao)
  | ATOMIC_RMW_I32_16_XCHG {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 16)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I32 (Sz.mk 16 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 68) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 16 h) h_1)) Atop.XCHG x ao)
  | ATOMIC_RMW_I64_8_XCHG {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 8)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 8 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 69) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 8 h) h_1)) Atop.XCHG x ao)
  | ATOMIC_RMW_I64_16_XCHG {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 16)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 16 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 70) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 16 h) h_1)) Atop.XCHG x ao)
  | ATOMIC_RMW_I64_32_XCHG {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 32)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 32 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 71) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 32 h) h_1)) Atop.XCHG x ao)
  | ATOMIC_CMPXCHG_I32 {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 72) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_CMPXCHG NumType.I32 none x ao)
  | ATOMIC_CMPXCHG_I64 {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 73) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_CMPXCHG NumType.I64 none x ao)
  | ATOMIC_CMPXCHG_I32_8 {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 8)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I32 (Sz.mk 8 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 74) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_CMPXCHG NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 8 h) h_1)) x ao)
  | ATOMIC_CMPXCHG_I32_16 {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 16)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I32 (Sz.mk 16 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 75) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_CMPXCHG NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 16 h) h_1)) x ao)
  | ATOMIC_CMPXCHG_I64_8 {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 8)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 8 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 76) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_CMPXCHG NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 8 h) h_1)) x ao)
  | ATOMIC_CMPXCHG_I64_16 {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 16)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 16 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 77) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_CMPXCHG NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 16 h) h_1)) x ao)
  | ATOMIC_CMPXCHG_I64_32 {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 32)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 32 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 78) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFE] ++ bs ++ bs_1) (Instr.ATOMIC_CMPXCHG NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 32 h) h_1)) x ao)
  | REF_NULL {ht : HeapType} {bs : List Byte} :
      Spec.Bheaptype bs ht →
      Spec.Binstr ([0xD0] ++ bs) (Instr.REF_NULL ht)
  | REF_IS_NULL :
      Spec.Binstr [0xD1] Instr.REF_IS_NULL
  | REF_FUNC {x : Idx} {bs : List Byte} :
      Spec.Bfuncidx bs x →
      Spec.Binstr ([0xD2] ++ bs) (Instr.REF_FUNC x)
  | REF_EQ :
      Spec.Binstr [0xD3] Instr.REF_EQ
  | REF_AS_NON_NULL :
      Spec.Binstr [0xD4] Instr.REF_AS_NON_NULL
  | REF_TEST_REF {ht : HeapType} {bs bs_1 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 20) →
      Spec.Bheaptype bs_1 ht →
      Spec.Binstr ([0xFB] ++ bs ++ bs_1) (Instr.REF_TEST (RefType.REF none ht))
  | REF_TEST_REF_NULL {ht : HeapType} {bs bs_1 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 21) →
      Spec.Bheaptype bs_1 ht →
      Spec.Binstr ([0xFB] ++ bs ++ bs_1) (Instr.REF_TEST (RefType.REF (some Null.NULL) ht))
  | REF_CAST_REF {ht : HeapType} {bs bs_1 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 22) →
      Spec.Bheaptype bs_1 ht →
      Spec.Binstr ([0xFB] ++ bs ++ bs_1) (Instr.REF_CAST (RefType.REF none ht))
  | REF_CAST_REF_NULL {ht : HeapType} {bs bs_1 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 23) →
      Spec.Bheaptype bs_1 ht →
      Spec.Binstr ([0xFB] ++ bs ++ bs_1) (Instr.REF_CAST (RefType.REF (some Null.NULL) ht))
  | STRUCT_NEW {x : Idx} {bs bs_1 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 0) →
      Spec.Btypeidx bs_1 x →
      Spec.Binstr ([0xFB] ++ bs ++ bs_1) (Instr.STRUCT_NEW x)
  | STRUCT_NEW_DEFAULT {x : Idx} {bs bs_1 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 1) →
      Spec.Btypeidx bs_1 x →
      Spec.Binstr ([0xFB] ++ bs ++ bs_1) (Instr.STRUCT_NEW_DEFAULT x)
  | STRUCT_GET {x : Idx} {i : FieldIdx} {bs bs_1 bs_2 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 2) →
      Spec.Btypeidx bs_1 x →
      Spec.Bfieldidx bs_2 i →
      Spec.Binstr ([0xFB] ++ bs ++ bs_1 ++ bs_2) (Instr.STRUCT_GET none x i)
  | STRUCT_GET_S {x : Idx} {i : FieldIdx} {bs bs_1 bs_2 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 3) →
      Spec.Btypeidx bs_1 x →
      Spec.Bfieldidx bs_2 i →
      Spec.Binstr ([0xFB] ++ bs ++ bs_1 ++ bs_2) (Instr.STRUCT_GET (some Sx.S) x i)
  | STRUCT_GET_U {x : Idx} {i : FieldIdx} {bs bs_1 bs_2 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 4) →
      Spec.Btypeidx bs_1 x →
      Spec.Bfieldidx bs_2 i →
      Spec.Binstr ([0xFB] ++ bs ++ bs_1 ++ bs_2) (Instr.STRUCT_GET (some Sx.U) x i)
  | STRUCT_SET {x : Idx} {i : FieldIdx} {bs bs_1 bs_2 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 5) →
      Spec.Btypeidx bs_1 x →
      Spec.Bfieldidx bs_2 i →
      Spec.Binstr ([0xFB] ++ bs ++ bs_1 ++ bs_2) (Instr.STRUCT_SET x i)
  | ARRAY_NEW {x : Idx} {bs bs_1 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 6) →
      Spec.Btypeidx bs_1 x →
      Spec.Binstr ([0xFB] ++ bs ++ bs_1) (Instr.ARRAY_NEW x)
  | ARRAY_NEW_DEFAULT {x : Idx} {bs bs_1 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 7) →
      Spec.Btypeidx bs_1 x →
      Spec.Binstr ([0xFB] ++ bs ++ bs_1) (Instr.ARRAY_NEW_DEFAULT x)
  | ARRAY_NEW_FIXED {x : Idx} {n : uN 32} {bs bs_1 bs_2 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 8) →
      Spec.Btypeidx bs_1 x →
      Spec.Bu32 bs_2 n →
      Spec.Binstr ([0xFB] ++ bs ++ bs_1 ++ bs_2) (Instr.ARRAY_NEW_FIXED x n)
  | ARRAY_NEW_DATA {x y : Idx} {bs bs_1 bs_2 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 9) →
      Spec.Btypeidx bs_1 x →
      Spec.Bdataidx bs_2 y →
      Spec.Binstr ([0xFB] ++ bs ++ bs_1 ++ bs_2) (Instr.ARRAY_NEW_DATA x y)
  | ARRAY_NEW_ELEM {x y : Idx} {bs bs_1 bs_2 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 10) →
      Spec.Btypeidx bs_1 x →
      Spec.Belemidx bs_2 y →
      Spec.Binstr ([0xFB] ++ bs ++ bs_1 ++ bs_2) (Instr.ARRAY_NEW_ELEM x y)
  | ARRAY_GET {x : Idx} {bs bs_1 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 11) →
      Spec.Btypeidx bs_1 x →
      Spec.Binstr ([0xFB] ++ bs ++ bs_1) (Instr.ARRAY_GET none x)
  | ARRAY_GET_S {x : Idx} {bs bs_1 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 12) →
      Spec.Btypeidx bs_1 x →
      Spec.Binstr ([0xFB] ++ bs ++ bs_1) (Instr.ARRAY_GET (some Sx.S) x)
  | ARRAY_GET_U {x : Idx} {bs bs_1 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 13) →
      Spec.Btypeidx bs_1 x →
      Spec.Binstr ([0xFB] ++ bs ++ bs_1) (Instr.ARRAY_GET (some Sx.U) x)
  | ARRAY_SET {x : Idx} {bs bs_1 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 14) →
      Spec.Btypeidx bs_1 x →
      Spec.Binstr ([0xFB] ++ bs ++ bs_1) (Instr.ARRAY_SET x)
  | ARRAY_LEN {bs : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 15) →
      Spec.Binstr ([0xFB] ++ bs) Instr.ARRAY_LEN
  | ARRAY_FILL {x : Idx} {bs bs_1 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 16) →
      Spec.Btypeidx bs_1 x →
      Spec.Binstr ([0xFB] ++ bs ++ bs_1) (Instr.ARRAY_FILL x)
  | ARRAY_COPY {x_1 x_2 : Idx} {bs bs_1 bs_2 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 17) →
      Spec.Btypeidx bs_1 x_1 →
      Spec.Btypeidx bs_2 x_2 →
      Spec.Binstr ([0xFB] ++ bs ++ bs_1 ++ bs_2) (Instr.ARRAY_COPY x_1 x_2)
  | ARRAY_INIT_DATA {x y : Idx} {bs bs_1 bs_2 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 18) →
      Spec.Btypeidx bs_1 x →
      Spec.Bdataidx bs_2 y →
      Spec.Binstr ([0xFB] ++ bs ++ bs_1 ++ bs_2) (Instr.ARRAY_INIT_DATA x y)
  | ARRAY_INIT_ELEM {x y : Idx} {bs bs_1 bs_2 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 19) →
      Spec.Btypeidx bs_1 x →
      Spec.Belemidx bs_2 y →
      Spec.Binstr ([0xFB] ++ bs ++ bs_1 ++ bs_2) (Instr.ARRAY_INIT_ELEM x y)
  | ANY_CONVERT_EXTERN {bs : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 26) →
      Spec.Binstr ([0xFB] ++ bs) Instr.ANY_CONVERT_EXTERN
  | EXTERN_CONVERT_ANY {bs : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 27) →
      Spec.Binstr ([0xFB] ++ bs) Instr.EXTERN_CONVERT_ANY
  | REF_I31 {bs : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 28) →
      Spec.Binstr ([0xFB] ++ bs) Instr.REF_I31
  | I31_GET_S {bs : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 29) →
      Spec.Binstr ([0xFB] ++ bs) (Instr.I31_GET Sx.S)
  | I31_GET_U {bs : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 30) →
      Spec.Binstr ([0xFB] ++ bs) (Instr.I31_GET Sx.U)
  | CONST_I32 {i : I32} {bs : List Byte} :
      Spec.Bi32 bs i →
      Spec.Binstr ([0x41] ++ bs) (Instr.CONST NumType.I32 i)
  | CONST_I64 {i : I64} {bs : List Byte} :
      Spec.Bi64 bs i →
      Spec.Binstr ([0x42] ++ bs) (Instr.CONST NumType.I64 i)
  | CONST_F32 {p : F32} {bs : List Byte} :
      Spec.Bf32 bs p →
      Spec.Binstr ([0x43] ++ bs) (Instr.CONST NumType.F32 p)
  | CONST_F64 {p : F64} {bs : List Byte} :
      Spec.Bf64 bs p →
      Spec.Binstr ([0x44] ++ bs) (Instr.CONST NumType.F64 p)
  | TESTOP_I32_EQZ :
      Spec.Binstr [0x45] (Instr.TESTOP NumType.I32 TestOp.Inn.EQZ)
  | RELOP_I32_EQ :
      Spec.Binstr [0x46] (Instr.RELOP NumType.I32 RelOp.Inn.EQ)
  | RELOP_I32_NE :
      Spec.Binstr [0x47] (Instr.RELOP NumType.I32 RelOp.Inn.NE)
  | RELOP_I32_LT_S :
      Spec.Binstr [0x48] (Instr.RELOP NumType.I32 (RelOp.Inn.LT Sx.S))
  | RELOP_I32_LT_U :
      Spec.Binstr [0x49] (Instr.RELOP NumType.I32 (RelOp.Inn.LT Sx.U))
  | RELOP_I32_GT_S :
      Spec.Binstr [0x4A] (Instr.RELOP NumType.I32 (RelOp.Inn.GT Sx.S))
  | RELOP_I32_GT_U :
      Spec.Binstr [0x4B] (Instr.RELOP NumType.I32 (RelOp.Inn.GT Sx.U))
  | RELOP_I32_LE_S :
      Spec.Binstr [0x4C] (Instr.RELOP NumType.I32 (RelOp.Inn.LE Sx.S))
  | RELOP_I32_LE_U :
      Spec.Binstr [0x4D] (Instr.RELOP NumType.I32 (RelOp.Inn.LE Sx.U))
  | RELOP_I32_GE_S :
      Spec.Binstr [0x4E] (Instr.RELOP NumType.I32 (RelOp.Inn.GE Sx.S))
  | RELOP_I32_GE_U :
      Spec.Binstr [0x4F] (Instr.RELOP NumType.I32 (RelOp.Inn.GE Sx.U))
  | TESTOP_I64_EQZ :
      Spec.Binstr [0x50] (Instr.TESTOP NumType.I64 TestOp.Inn.EQZ)
  | RELOP_I64_EQ :
      Spec.Binstr [0x51] (Instr.RELOP NumType.I64 RelOp.Inn.EQ)
  | RELOP_I64_NE :
      Spec.Binstr [0x52] (Instr.RELOP NumType.I64 RelOp.Inn.NE)
  | RELOP_I64_LT_S :
      Spec.Binstr [0x53] (Instr.RELOP NumType.I64 (RelOp.Inn.LT Sx.S))
  | RELOP_I64_LT_U :
      Spec.Binstr [0x54] (Instr.RELOP NumType.I64 (RelOp.Inn.LT Sx.U))
  | RELOP_I64_GT_S :
      Spec.Binstr [0x55] (Instr.RELOP NumType.I64 (RelOp.Inn.GT Sx.S))
  | RELOP_I64_GT_U :
      Spec.Binstr [0x56] (Instr.RELOP NumType.I64 (RelOp.Inn.GT Sx.U))
  | RELOP_I64_LE_S :
      Spec.Binstr [0x57] (Instr.RELOP NumType.I64 (RelOp.Inn.LE Sx.S))
  | RELOP_I64_LE_U :
      Spec.Binstr [0x58] (Instr.RELOP NumType.I64 (RelOp.Inn.LE Sx.U))
  | RELOP_I64_GE_S :
      Spec.Binstr [0x59] (Instr.RELOP NumType.I64 (RelOp.Inn.GE Sx.S))
  | RELOP_I64_GE_U :
      Spec.Binstr [0x5A] (Instr.RELOP NumType.I64 (RelOp.Inn.GE Sx.U))
  | RELOP_F32_EQ :
      Spec.Binstr [0x5B] (Instr.RELOP NumType.F32 RelOp.Fnn.EQ)
  | RELOP_F32_NE :
      Spec.Binstr [0x5C] (Instr.RELOP NumType.F32 RelOp.Fnn.NE)
  | RELOP_F32_LT :
      Spec.Binstr [0x5D] (Instr.RELOP NumType.F32 RelOp.Fnn.LT)
  | RELOP_F32_GT :
      Spec.Binstr [0x5E] (Instr.RELOP NumType.F32 RelOp.Fnn.GT)
  | RELOP_F32_LE :
      Spec.Binstr [0x5F] (Instr.RELOP NumType.F32 RelOp.Fnn.LE)
  | RELOP_F32_GE :
      Spec.Binstr [0x60] (Instr.RELOP NumType.F32 RelOp.Fnn.GE)
  | RELOP_F64_EQ :
      Spec.Binstr [0x61] (Instr.RELOP NumType.F64 RelOp.Fnn.EQ)
  | RELOP_F64_NE :
      Spec.Binstr [0x62] (Instr.RELOP NumType.F64 RelOp.Fnn.NE)
  | RELOP_F64_LT :
      Spec.Binstr [0x63] (Instr.RELOP NumType.F64 RelOp.Fnn.LT)
  | RELOP_F64_GT :
      Spec.Binstr [0x64] (Instr.RELOP NumType.F64 RelOp.Fnn.GT)
  | RELOP_F64_LE :
      Spec.Binstr [0x65] (Instr.RELOP NumType.F64 RelOp.Fnn.LE)
  | RELOP_F64_GE :
      Spec.Binstr [0x66] (Instr.RELOP NumType.F64 RelOp.Fnn.GE)
  | UNOP_I32_CLZ :
      Spec.Binstr [0x67] (Instr.UNOP NumType.I32 UnOp.Inn.CLZ)
  | UNOP_I32_CTZ :
      Spec.Binstr [0x68] (Instr.UNOP NumType.I32 UnOp.Inn.CTZ)
  | UNOP_I32_POPCNT :
      Spec.Binstr [0x69] (Instr.UNOP NumType.I32 UnOp.Inn.POPCNT)
  | BINOP_I32_ADD :
      Spec.Binstr [0x6A] (Instr.BINOP NumType.I32 BinOp.Inn.ADD)
  | BINOP_I32_SUB :
      Spec.Binstr [0x6B] (Instr.BINOP NumType.I32 BinOp.Inn.SUB)
  | BINOP_I32_MUL :
      Spec.Binstr [0x6C] (Instr.BINOP NumType.I32 BinOp.Inn.MUL)
  | BINOP_I32_DIV_S :
      Spec.Binstr [0x6D] (Instr.BINOP NumType.I32 (BinOp.Inn.DIV Sx.S))
  | BINOP_I32_DIV_U :
      Spec.Binstr [0x6E] (Instr.BINOP NumType.I32 (BinOp.Inn.DIV Sx.U))
  | BINOP_I32_REM_S :
      Spec.Binstr [0x6F] (Instr.BINOP NumType.I32 (BinOp.Inn.REM Sx.S))
  | BINOP_I32_REM_U :
      Spec.Binstr [0x70] (Instr.BINOP NumType.I32 (BinOp.Inn.REM Sx.U))
  | BINOP_I32_AND :
      Spec.Binstr [0x71] (Instr.BINOP NumType.I32 BinOp.Inn.AND)
  | BINOP_I32_OR :
      Spec.Binstr [0x72] (Instr.BINOP NumType.I32 BinOp.Inn.OR)
  | BINOP_I32_XOR :
      Spec.Binstr [0x73] (Instr.BINOP NumType.I32 BinOp.Inn.XOR)
  | BINOP_I32_SHL :
      Spec.Binstr [0x74] (Instr.BINOP NumType.I32 BinOp.Inn.SHL)
  | BINOP_I32_SHR_S :
      Spec.Binstr [0x75] (Instr.BINOP NumType.I32 (BinOp.Inn.SHR Sx.S))
  | BINOP_I32_SHR_U :
      Spec.Binstr [0x76] (Instr.BINOP NumType.I32 (BinOp.Inn.SHR Sx.U))
  | BINOP_I32_ROTL :
      Spec.Binstr [0x77] (Instr.BINOP NumType.I32 BinOp.Inn.ROTL)
  | BINOP_I32_ROTR :
      Spec.Binstr [0x78] (Instr.BINOP NumType.I32 BinOp.Inn.ROTR)
  | UNOP_I64_CLZ :
      Spec.Binstr [0x79] (Instr.UNOP NumType.I64 UnOp.Inn.CLZ)
  | UNOP_I64_CTZ :
      Spec.Binstr [0x7A] (Instr.UNOP NumType.I64 UnOp.Inn.CTZ)
  | UNOP_I64_POPCNT :
      Spec.Binstr [0x7B] (Instr.UNOP NumType.I64 UnOp.Inn.POPCNT)
  | UNOP_I32_EXTEND_8 (h : Sz.mk_ok 8) (h_1 : UnOp.Inn.EXTEND_ok AddrType.I32 (Sz.mk 8 h)) :
      Spec.Binstr [0xC0] (Instr.UNOP NumType.I32 (UnOp.Inn.EXTEND (Sz.mk 8 h) h_1))
  | UNOP_I32_EXTEND_16 (h : Sz.mk_ok 16) (h_1 : UnOp.Inn.EXTEND_ok AddrType.I32 (Sz.mk 16 h)) :
      Spec.Binstr [0xC1] (Instr.UNOP NumType.I32 (UnOp.Inn.EXTEND (Sz.mk 16 h) h_1))
  | UNOP_I64_EXTEND_8 (h : Sz.mk_ok 8) (h_1 : UnOp.Inn.EXTEND_ok AddrType.I64 (Sz.mk 8 h)) :
      Spec.Binstr [0xC2] (Instr.UNOP NumType.I64 (UnOp.Inn.EXTEND (Sz.mk 8 h) h_1))
  | UNOP_I64_EXTEND_16 (h : Sz.mk_ok 16) (h_1 : UnOp.Inn.EXTEND_ok AddrType.I64 (Sz.mk 16 h)) :
      Spec.Binstr [0xC3] (Instr.UNOP NumType.I64 (UnOp.Inn.EXTEND (Sz.mk 16 h) h_1))
  | UNOP_I64_EXTEND_32 (h : Sz.mk_ok 32) (h_1 : UnOp.Inn.EXTEND_ok AddrType.I64 (Sz.mk 32 h)) :
      Spec.Binstr [0xC4] (Instr.UNOP NumType.I64 (UnOp.Inn.EXTEND (Sz.mk 32 h) h_1))
  | BINOP_I64_ADD :
      Spec.Binstr [0x7C] (Instr.BINOP NumType.I64 BinOp.Inn.ADD)
  | BINOP_I64_SUB :
      Spec.Binstr [0x7D] (Instr.BINOP NumType.I64 BinOp.Inn.SUB)
  | BINOP_I64_MUL :
      Spec.Binstr [0x7E] (Instr.BINOP NumType.I64 BinOp.Inn.MUL)
  | BINOP_I64_DIV_S :
      Spec.Binstr [0x7F] (Instr.BINOP NumType.I64 (BinOp.Inn.DIV Sx.S))
  | BINOP_I64_DIV_U :
      Spec.Binstr [0x80] (Instr.BINOP NumType.I64 (BinOp.Inn.DIV Sx.U))
  | BINOP_I64_REM_S :
      Spec.Binstr [0x81] (Instr.BINOP NumType.I64 (BinOp.Inn.REM Sx.S))
  | BINOP_I64_REM_U :
      Spec.Binstr [0x82] (Instr.BINOP NumType.I64 (BinOp.Inn.REM Sx.U))
  | BINOP_I64_AND :
      Spec.Binstr [0x83] (Instr.BINOP NumType.I64 BinOp.Inn.AND)
  | BINOP_I64_OR :
      Spec.Binstr [0x84] (Instr.BINOP NumType.I64 BinOp.Inn.OR)
  | BINOP_I64_XOR :
      Spec.Binstr [0x85] (Instr.BINOP NumType.I64 BinOp.Inn.XOR)
  | BINOP_I64_SHL :
      Spec.Binstr [0x86] (Instr.BINOP NumType.I64 BinOp.Inn.SHL)
  | BINOP_I64_SHR_S :
      Spec.Binstr [0x87] (Instr.BINOP NumType.I64 (BinOp.Inn.SHR Sx.S))
  | BINOP_I64_SHR_U :
      Spec.Binstr [0x88] (Instr.BINOP NumType.I64 (BinOp.Inn.SHR Sx.U))
  | BINOP_I64_ROTL :
      Spec.Binstr [0x89] (Instr.BINOP NumType.I64 BinOp.Inn.ROTL)
  | BINOP_I64_ROTR :
      Spec.Binstr [0x8A] (Instr.BINOP NumType.I64 BinOp.Inn.ROTR)
  | UNOP_F32_ABS :
      Spec.Binstr [0x8B] (Instr.UNOP NumType.F32 UnOp.Fnn.ABS)
  | UNOP_F32_NEG :
      Spec.Binstr [0x8C] (Instr.UNOP NumType.F32 UnOp.Fnn.NEG)
  | UNOP_F32_CEIL :
      Spec.Binstr [0x8D] (Instr.UNOP NumType.F32 UnOp.Fnn.CEIL)
  | UNOP_F32_FLOOR :
      Spec.Binstr [0x8E] (Instr.UNOP NumType.F32 UnOp.Fnn.FLOOR)
  | UNOP_F32_TRUNC :
      Spec.Binstr [0x8F] (Instr.UNOP NumType.F32 UnOp.Fnn.TRUNC)
  | UNOP_F32_NEAREST :
      Spec.Binstr [0x90] (Instr.UNOP NumType.F32 UnOp.Fnn.NEAREST)
  | UNOP_F32_SQRT :
      Spec.Binstr [0x91] (Instr.UNOP NumType.F32 UnOp.Fnn.SQRT)
  | BINOP_F32_ADD :
      Spec.Binstr [0x92] (Instr.BINOP NumType.F32 BinOp.Fnn.ADD)
  | BINOP_F32_SUB :
      Spec.Binstr [0x93] (Instr.BINOP NumType.F32 BinOp.Fnn.SUB)
  | BINOP_F32_MUL :
      Spec.Binstr [0x94] (Instr.BINOP NumType.F32 BinOp.Fnn.MUL)
  | BINOP_F32_DIV :
      Spec.Binstr [0x95] (Instr.BINOP NumType.F32 BinOp.Fnn.DIV)
  | BINOP_F32_MIN :
      Spec.Binstr [0x96] (Instr.BINOP NumType.F32 BinOp.Fnn.MIN)
  | BINOP_F32_MAX :
      Spec.Binstr [0x97] (Instr.BINOP NumType.F32 BinOp.Fnn.MAX)
  | BINOP_F32_COPYSIGN :
      Spec.Binstr [0x98] (Instr.BINOP NumType.F32 BinOp.Fnn.COPYSIGN)
  | UNOP_F64_ABS :
      Spec.Binstr [0x99] (Instr.UNOP NumType.F64 UnOp.Fnn.ABS)
  | UNOP_F64_NEG :
      Spec.Binstr [0x9A] (Instr.UNOP NumType.F64 UnOp.Fnn.NEG)
  | UNOP_F64_CEIL :
      Spec.Binstr [0x9B] (Instr.UNOP NumType.F64 UnOp.Fnn.CEIL)
  | UNOP_F64_FLOOR :
      Spec.Binstr [0x9C] (Instr.UNOP NumType.F64 UnOp.Fnn.FLOOR)
  | UNOP_F64_TRUNC :
      Spec.Binstr [0x9D] (Instr.UNOP NumType.F64 UnOp.Fnn.TRUNC)
  | UNOP_F64_NEAREST :
      Spec.Binstr [0x9E] (Instr.UNOP NumType.F64 UnOp.Fnn.NEAREST)
  | UNOP_F64_SQRT :
      Spec.Binstr [0x9F] (Instr.UNOP NumType.F64 UnOp.Fnn.SQRT)
  | BINOP_F64_ADD :
      Spec.Binstr [0xA0] (Instr.BINOP NumType.F64 BinOp.Fnn.ADD)
  | BINOP_F64_SUB :
      Spec.Binstr [0xA1] (Instr.BINOP NumType.F64 BinOp.Fnn.SUB)
  | BINOP_F64_MUL :
      Spec.Binstr [0xA2] (Instr.BINOP NumType.F64 BinOp.Fnn.MUL)
  | BINOP_F64_DIV :
      Spec.Binstr [0xA3] (Instr.BINOP NumType.F64 BinOp.Fnn.DIV)
  | BINOP_F64_MIN :
      Spec.Binstr [0xA4] (Instr.BINOP NumType.F64 BinOp.Fnn.MIN)
  | BINOP_F64_MAX :
      Spec.Binstr [0xA5] (Instr.BINOP NumType.F64 BinOp.Fnn.MAX)
  | BINOP_F64_COPYSIGN :
      Spec.Binstr [0xA6] (Instr.BINOP NumType.F64 BinOp.Fnn.COPYSIGN)
  | CVTOP_I32_I64_WRAP (h : CvtOp.Inn_Inn.WRAP_ok AddrType.I64 AddrType.I32) :
      Spec.Binstr [0xA7] (Instr.CVTOP NumType.I32 NumType.I64 (CvtOp.Inn_Inn.WRAP h))
  | CVTOP_I32_F32_TRUNC_S :
      Spec.Binstr [0xA8] (Instr.CVTOP NumType.I32 NumType.F32 (CvtOp.Fnn_Inn.TRUNC Sx.S))
  | CVTOP_I32_F32_TRUNC_U :
      Spec.Binstr [0xA9] (Instr.CVTOP NumType.I32 NumType.F32 (CvtOp.Fnn_Inn.TRUNC Sx.U))
  | CVTOP_I32_F64_TRUNC_S :
      Spec.Binstr [0xAA] (Instr.CVTOP NumType.I32 NumType.F64 (CvtOp.Fnn_Inn.TRUNC Sx.S))
  | CVTOP_I32_F64_TRUNC_U :
      Spec.Binstr [0xAB] (Instr.CVTOP NumType.I32 NumType.F64 (CvtOp.Fnn_Inn.TRUNC Sx.U))
  | CVTOP_I64_I32_EXTEND_S (h : CvtOp.Inn_Inn.EXTEND_ok AddrType.I32 AddrType.I64 Sx.S) :
      Spec.Binstr [0xAC] (Instr.CVTOP NumType.I64 NumType.I32 (CvtOp.Inn_Inn.EXTEND Sx.S h))
  | CVTOP_I64_I32_EXTEND_U (h : CvtOp.Inn_Inn.EXTEND_ok AddrType.I32 AddrType.I64 Sx.U) :
      Spec.Binstr [0xAD] (Instr.CVTOP NumType.I64 NumType.I32 (CvtOp.Inn_Inn.EXTEND Sx.U h))
  | CVTOP_I64_F32_TRUNC_S :
      Spec.Binstr [0xAE] (Instr.CVTOP NumType.I64 NumType.F32 (CvtOp.Fnn_Inn.TRUNC Sx.S))
  | CVTOP_I64_F32_TRUNC_U :
      Spec.Binstr [0xAF] (Instr.CVTOP NumType.I64 NumType.F32 (CvtOp.Fnn_Inn.TRUNC Sx.U))
  | CVTOP_I64_F64_TRUNC_S :
      Spec.Binstr [0xB0] (Instr.CVTOP NumType.I64 NumType.F64 (CvtOp.Fnn_Inn.TRUNC Sx.S))
  | CVTOP_I64_F64_TRUNC_U :
      Spec.Binstr [0xB1] (Instr.CVTOP NumType.I64 NumType.F64 (CvtOp.Fnn_Inn.TRUNC Sx.U))
  | CVTOP_F32_I32_CONVERT_S :
      Spec.Binstr [0xB2] (Instr.CVTOP NumType.F32 NumType.I32 (CvtOp.Inn_Fnn.CONVERT Sx.S))
  | CVTOP_F32_I32_CONVERT_U :
      Spec.Binstr [0xB3] (Instr.CVTOP NumType.F32 NumType.I32 (CvtOp.Inn_Fnn.CONVERT Sx.U))
  | CVTOP_F32_I64_CONVERT_S :
      Spec.Binstr [0xB4] (Instr.CVTOP NumType.F32 NumType.I64 (CvtOp.Inn_Fnn.CONVERT Sx.S))
  | CVTOP_F32_I64_CONVERT_U :
      Spec.Binstr [0xB5] (Instr.CVTOP NumType.F32 NumType.I64 (CvtOp.Inn_Fnn.CONVERT Sx.U))
  | CVTOP_F32_F64_DEMOTE (h : CvtOp.Fnn_Fnn.DEMOTE_ok Fnn.F64 Fnn.F32) :
      Spec.Binstr [0xB6] (Instr.CVTOP NumType.F32 NumType.F64 (CvtOp.Fnn_Fnn.DEMOTE h))
  | CVTOP_F64_I32_CONVERT_S :
      Spec.Binstr [0xB7] (Instr.CVTOP NumType.F64 NumType.I32 (CvtOp.Inn_Fnn.CONVERT Sx.S))
  | CVTOP_F64_I32_CONVERT_U :
      Spec.Binstr [0xB8] (Instr.CVTOP NumType.F64 NumType.I32 (CvtOp.Inn_Fnn.CONVERT Sx.U))
  | CVTOP_F64_I64_CONVERT_S :
      Spec.Binstr [0xB9] (Instr.CVTOP NumType.F64 NumType.I64 (CvtOp.Inn_Fnn.CONVERT Sx.S))
  | CVTOP_F64_I64_CONVERT_U :
      Spec.Binstr [0xBA] (Instr.CVTOP NumType.F64 NumType.I64 (CvtOp.Inn_Fnn.CONVERT Sx.U))
  | CVTOP_F64_F32_PROMOTE (h : CvtOp.Fnn_Fnn.PROMOTE_ok Fnn.F32 Fnn.F64) :
      Spec.Binstr [0xBB] (Instr.CVTOP NumType.F64 NumType.F32 (CvtOp.Fnn_Fnn.PROMOTE h))
  | CVTOP_I32_F32_REINTERPRET (h : CvtOp.Fnn_Inn.REINTERPRET_ok Fnn.F32 AddrType.I32) :
      Spec.Binstr [0xBC] (Instr.CVTOP NumType.I32 NumType.F32 (CvtOp.Fnn_Inn.REINTERPRET h))
  | CVTOP_I64_F64_REINTERPRET (h : CvtOp.Fnn_Inn.REINTERPRET_ok Fnn.F64 AddrType.I64) :
      Spec.Binstr [0xBD] (Instr.CVTOP NumType.I64 NumType.F64 (CvtOp.Fnn_Inn.REINTERPRET h))
  | CVTOP_F32_I32_REINTERPRET (h : CvtOp.Inn_Fnn.REINTERPRET_ok AddrType.I32 Fnn.F32) :
      Spec.Binstr [0xBE] (Instr.CVTOP NumType.F32 NumType.I32 (CvtOp.Inn_Fnn.REINTERPRET h))
  | CVTOP_F64_I64_REINTERPRET (h : CvtOp.Inn_Fnn.REINTERPRET_ok AddrType.I64 Fnn.F64) :
      Spec.Binstr [0xBF] (Instr.CVTOP NumType.F64 NumType.I64 (CvtOp.Inn_Fnn.REINTERPRET h))
  | CVTOP_I32_F32_TRUNC_SAT_S {bs : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 0) →
      Spec.Binstr ([0xFC] ++ bs) (Instr.CVTOP NumType.I32 NumType.F32 (CvtOp.Fnn_Inn.TRUNC_SAT Sx.S))
  | CVTOP_I32_F32_TRUNC_SAT_U {bs : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 1) →
      Spec.Binstr ([0xFC] ++ bs) (Instr.CVTOP NumType.I32 NumType.F32 (CvtOp.Fnn_Inn.TRUNC_SAT Sx.U))
  | CVTOP_I32_F64_TRUNC_SAT_S {bs : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 2) →
      Spec.Binstr ([0xFC] ++ bs) (Instr.CVTOP NumType.I32 NumType.F64 (CvtOp.Fnn_Inn.TRUNC_SAT Sx.S))
  | CVTOP_I32_F64_TRUNC_SAT_U {bs : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 3) →
      Spec.Binstr ([0xFC] ++ bs) (Instr.CVTOP NumType.I32 NumType.F64 (CvtOp.Fnn_Inn.TRUNC_SAT Sx.U))
  | CVTOP_I64_F32_TRUNC_SAT_S {bs : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 4) →
      Spec.Binstr ([0xFC] ++ bs) (Instr.CVTOP NumType.I64 NumType.F32 (CvtOp.Fnn_Inn.TRUNC_SAT Sx.S))
  | CVTOP_I64_F32_TRUNC_SAT_U {bs : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 5) →
      Spec.Binstr ([0xFC] ++ bs) (Instr.CVTOP NumType.I64 NumType.F32 (CvtOp.Fnn_Inn.TRUNC_SAT Sx.U))
  | CVTOP_I64_F64_TRUNC_SAT_S {bs : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 6) →
      Spec.Binstr ([0xFC] ++ bs) (Instr.CVTOP NumType.I64 NumType.F64 (CvtOp.Fnn_Inn.TRUNC_SAT Sx.S))
  | CVTOP_I64_F64_TRUNC_SAT_U {bs : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 7) →
      Spec.Binstr ([0xFC] ++ bs) (Instr.CVTOP NumType.I64 NumType.F64 (CvtOp.Fnn_Inn.TRUNC_SAT Sx.U))
  | WIDEOP_I64_ADD128 {bs : List Byte} (h : Wideop_.Inn.ADD128_ok AddrType.I64) :
      Spec.Bu32 bs (BitVec.ofNat 32 19) →
      Spec.Binstr ([0xFC] ++ bs) (Instr.WIDEOP NumType.I64 (Wideop_.Inn.ADD128 h))
  | WIDEOP_I64_SUB128 {bs : List Byte} (h : Wideop_.Inn.SUB128_ok AddrType.I64) :
      Spec.Bu32 bs (BitVec.ofNat 32 20) →
      Spec.Binstr ([0xFC] ++ bs) (Instr.WIDEOP NumType.I64 (Wideop_.Inn.SUB128 h))
  | EXTWIDEOP_I64_MUL_WIDE_S {bs : List Byte} (h : ExtWideop_.Inn.MUL_WIDE_ok AddrType.I64 Sx.S) :
      Spec.Bu32 bs (BitVec.ofNat 32 21) →
      Spec.Binstr ([0xFC] ++ bs) (Instr.EXTWIDEOP NumType.I64 (ExtWideop_.Inn.MUL_WIDE Sx.S h))
  | EXTWIDEOP_I64_MUL_WIDE_U {bs : List Byte} (h : ExtWideop_.Inn.MUL_WIDE_ok AddrType.I64 Sx.U) :
      Spec.Bu32 bs (BitVec.ofNat 32 22) →
      Spec.Binstr ([0xFC] ++ bs) (Instr.EXTWIDEOP NumType.I64 (ExtWideop_.Inn.MUL_WIDE Sx.U h))
  | VLOAD_V128 {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 0) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFD] ++ bs ++ bs_1) (Instr.VLOAD VecType.V128 none x ao)
  | VLOAD_V128_SHAPE_X_8_8_S {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 8) (h_1 : Dim.mk_ok 8)
      (h_2 : VLoadOp.SHAPE_X_ok VecType.V128 (Sz.mk 8 h) (Dim.mk 8 h_1) Sx.S) :
      Spec.Bu32 bs (BitVec.ofNat 32 1) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFD] ++ bs ++ bs_1) (Instr.VLOAD VecType.V128 (some (VLoadOp.SHAPE_X (Sz.mk 8 h) (Dim.mk 8 h_1) Sx.S h_2)) x ao)
  | VLOAD_V128_SHAPE_X_8_8_U {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 8) (h_1 : Dim.mk_ok 8)
      (h_2 : VLoadOp.SHAPE_X_ok VecType.V128 (Sz.mk 8 h) (Dim.mk 8 h_1) Sx.U) :
      Spec.Bu32 bs (BitVec.ofNat 32 2) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFD] ++ bs ++ bs_1) (Instr.VLOAD VecType.V128 (some (VLoadOp.SHAPE_X (Sz.mk 8 h) (Dim.mk 8 h_1) Sx.U h_2)) x ao)
  | VLOAD_V128_SHAPE_X_16_4_S {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 16) (h_1 : Dim.mk_ok 4)
      (h_2 : VLoadOp.SHAPE_X_ok VecType.V128 (Sz.mk 16 h) (Dim.mk 4 h_1) Sx.S) :
      Spec.Bu32 bs (BitVec.ofNat 32 3) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFD] ++ bs ++ bs_1) (Instr.VLOAD VecType.V128 (some (VLoadOp.SHAPE_X (Sz.mk 16 h) (Dim.mk 4 h_1) Sx.S h_2)) x ao)
  | VLOAD_V128_SHAPE_X_16_4_U {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 16) (h_1 : Dim.mk_ok 4)
      (h_2 : VLoadOp.SHAPE_X_ok VecType.V128 (Sz.mk 16 h) (Dim.mk 4 h_1) Sx.U) :
      Spec.Bu32 bs (BitVec.ofNat 32 4) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFD] ++ bs ++ bs_1) (Instr.VLOAD VecType.V128 (some (VLoadOp.SHAPE_X (Sz.mk 16 h) (Dim.mk 4 h_1) Sx.U h_2)) x ao)
  | VLOAD_V128_SHAPE_X_32_2_S {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 32) (h_1 : Dim.mk_ok 2)
      (h_2 : VLoadOp.SHAPE_X_ok VecType.V128 (Sz.mk 32 h) (Dim.mk 2 h_1) Sx.S) :
      Spec.Bu32 bs (BitVec.ofNat 32 5) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFD] ++ bs ++ bs_1) (Instr.VLOAD VecType.V128 (some (VLoadOp.SHAPE_X (Sz.mk 32 h) (Dim.mk 2 h_1) Sx.S h_2)) x ao)
  | VLOAD_V128_SHAPE_X_32_2_U {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 32) (h_1 : Dim.mk_ok 2)
      (h_2 : VLoadOp.SHAPE_X_ok VecType.V128 (Sz.mk 32 h) (Dim.mk 2 h_1) Sx.U) :
      Spec.Bu32 bs (BitVec.ofNat 32 6) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFD] ++ bs ++ bs_1) (Instr.VLOAD VecType.V128 (some (VLoadOp.SHAPE_X (Sz.mk 32 h) (Dim.mk 2 h_1) Sx.U h_2)) x ao)
  | VLOAD_V128_SPLAT_8 {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 8) :
      Spec.Bu32 bs (BitVec.ofNat 32 7) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFD] ++ bs ++ bs_1) (Instr.VLOAD VecType.V128 (some (VLoadOp.SPLAT (Sz.mk 8 h))) x ao)
  | VLOAD_V128_SPLAT_16 {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 16) :
      Spec.Bu32 bs (BitVec.ofNat 32 8) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFD] ++ bs ++ bs_1) (Instr.VLOAD VecType.V128 (some (VLoadOp.SPLAT (Sz.mk 16 h))) x ao)
  | VLOAD_V128_SPLAT_32 {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 32) :
      Spec.Bu32 bs (BitVec.ofNat 32 9) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFD] ++ bs ++ bs_1) (Instr.VLOAD VecType.V128 (some (VLoadOp.SPLAT (Sz.mk 32 h))) x ao)
  | VLOAD_V128_SPLAT_64 {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 64) :
      Spec.Bu32 bs (BitVec.ofNat 32 10) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFD] ++ bs ++ bs_1) (Instr.VLOAD VecType.V128 (some (VLoadOp.SPLAT (Sz.mk 64 h))) x ao)
  | VSTORE_V128 {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 11) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFD] ++ bs ++ bs_1) (Instr.VSTORE VecType.V128 x ao)
  | VLOAD_LANE_V128_8 {x : Idx} {ao : MemArg} {i : LaneIdx} {bs bs_1 bs_2 : List Byte} (h : Sz.mk_ok 8) :
      Spec.Bu32 bs (BitVec.ofNat 32 84) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Blaneidx bs_2 i →
      Spec.Binstr ([0xFD] ++ bs ++ bs_1 ++ bs_2) (Instr.VLOAD_LANE VecType.V128 (Sz.mk 8 h) x ao i)
  | VLOAD_LANE_V128_16 {x : Idx} {ao : MemArg} {i : LaneIdx} {bs bs_1 bs_2 : List Byte} (h : Sz.mk_ok 16) :
      Spec.Bu32 bs (BitVec.ofNat 32 85) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Blaneidx bs_2 i →
      Spec.Binstr ([0xFD] ++ bs ++ bs_1 ++ bs_2) (Instr.VLOAD_LANE VecType.V128 (Sz.mk 16 h) x ao i)
  | VLOAD_LANE_V128_32 {x : Idx} {ao : MemArg} {i : LaneIdx} {bs bs_1 bs_2 : List Byte} (h : Sz.mk_ok 32) :
      Spec.Bu32 bs (BitVec.ofNat 32 86) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Blaneidx bs_2 i →
      Spec.Binstr ([0xFD] ++ bs ++ bs_1 ++ bs_2) (Instr.VLOAD_LANE VecType.V128 (Sz.mk 32 h) x ao i)
  | VLOAD_LANE_V128_64 {x : Idx} {ao : MemArg} {i : LaneIdx} {bs bs_1 bs_2 : List Byte} (h : Sz.mk_ok 64) :
      Spec.Bu32 bs (BitVec.ofNat 32 87) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Blaneidx bs_2 i →
      Spec.Binstr ([0xFD] ++ bs ++ bs_1 ++ bs_2) (Instr.VLOAD_LANE VecType.V128 (Sz.mk 64 h) x ao i)
  | VSTORE_LANE_V128_8 {x : Idx} {ao : MemArg} {i : LaneIdx} {bs bs_1 bs_2 : List Byte} (h : Sz.mk_ok 8) :
      Spec.Bu32 bs (BitVec.ofNat 32 88) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Blaneidx bs_2 i →
      Spec.Binstr ([0xFD] ++ bs ++ bs_1 ++ bs_2) (Instr.VSTORE_LANE VecType.V128 (Sz.mk 8 h) x ao i)
  | VSTORE_LANE_V128_16 {x : Idx} {ao : MemArg} {i : LaneIdx} {bs bs_1 bs_2 : List Byte} (h : Sz.mk_ok 16) :
      Spec.Bu32 bs (BitVec.ofNat 32 89) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Blaneidx bs_2 i →
      Spec.Binstr ([0xFD] ++ bs ++ bs_1 ++ bs_2) (Instr.VSTORE_LANE VecType.V128 (Sz.mk 16 h) x ao i)
  | VSTORE_LANE_V128_32 {x : Idx} {ao : MemArg} {i : LaneIdx} {bs bs_1 bs_2 : List Byte} (h : Sz.mk_ok 32) :
      Spec.Bu32 bs (BitVec.ofNat 32 90) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Blaneidx bs_2 i →
      Spec.Binstr ([0xFD] ++ bs ++ bs_1 ++ bs_2) (Instr.VSTORE_LANE VecType.V128 (Sz.mk 32 h) x ao i)
  | VSTORE_LANE_V128_64 {x : Idx} {ao : MemArg} {i : LaneIdx} {bs bs_1 bs_2 : List Byte} (h : Sz.mk_ok 64) :
      Spec.Bu32 bs (BitVec.ofNat 32 91) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Blaneidx bs_2 i →
      Spec.Binstr ([0xFD] ++ bs ++ bs_1 ++ bs_2) (Instr.VSTORE_LANE VecType.V128 (Sz.mk 64 h) x ao i)
  | VLOAD_V128_ZERO_32 {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 32)
      (h_1 : VLoadOp.ZERO_ok VecType.V128 (Sz.mk 32 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 92) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFD] ++ bs ++ bs_1) (Instr.VLOAD VecType.V128 (some (VLoadOp.ZERO (Sz.mk 32 h) h_1)) x ao)
  | VLOAD_V128_ZERO_64 {x : Idx} {ao : MemArg} {bs bs_1 : List Byte} (h : Sz.mk_ok 64)
      (h_1 : VLoadOp.ZERO_ok VecType.V128 (Sz.mk 64 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 93) →
      Spec.Bmemarg bs_1 (x, ao) →
      Spec.Binstr ([0xFD] ++ bs ++ bs_1) (Instr.VLOAD VecType.V128 (some (VLoadOp.ZERO (Sz.mk 64 h) h_1)) x ao)
  | VCONST_V128 {bs bs_1 : List Byte} {bs_2s : List (List Byte)} {i : iN 128} :
      Spec.Bu32 bs_1 (BitVec.ofNat 32 12) →
      bs.length = 16 →
      bs.length = bs_2s.length →
      (∀ b bs_2, (b, bs_2) ∈ List.zip bs bs_2s → Spec.Bbyte bs_2 b) →
      Spec.inv_ibytes_ 128 bs = some i →
      Spec.Binstr ([0xFD] ++ bs_1 ++ bs_2s.flatten) (Instr.VCONST VecType.V128 i)
  | VSHUFFLE_X_I8_16 {ls : List LabelIdx} {bs : List Byte} {cs : List (uN 8)} {bs_1s : List (List Byte)}
      (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : BShape.mk_ok (Shape.X LaneType.I8 (Dim.mk 16 h) h_1)) {us : List (uN 8)}
      (h_3 : Instr.VSHUFFLE_ok (BShape.mk (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) h_2) us) :
      Spec.Bu32 bs (BitVec.ofNat 32 13) →
      ls.length = 16 →
      ls.length = cs.length →
      ls.length = bs_1s.length →
      (∀ l c, (l, c) ∈ List.zip ls cs → uN.mk? 8 l.toNat = some c) →
      (∀ c bs_1, (c, bs_1) ∈ List.zip cs bs_1s → Spec.Blaneidx bs_1 c) →
      (ls.mapM fun l_1 => uN.mk? 8 l_1.toNat) = some us →
      Spec.Binstr ([0xFD] ++ bs ++ bs_1s.flatten) (Instr.VSHUFFLE (BShape.mk (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) h_2) us h_3)
  | VSWIZZLOP_X_I8_16_SWIZZLE {bs : List Byte} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : BShape.mk_ok (Shape.X LaneType.I8 (Dim.mk 16 h) h_1)) :
      Spec.Bu32 bs (BitVec.ofNat 32 14) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VSWIZZLOP (BShape.mk (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) h_2) VSwizzleOp.Only.SWIZZLE)
  | VSWIZZLOP_X_I8_16_RELAXED_SWIZZLE {bs : List Byte} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : BShape.mk_ok (Shape.X LaneType.I8 (Dim.mk 16 h) h_1)) :
      Spec.Bu32 bs (BitVec.ofNat 32 256) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VSWIZZLOP (BShape.mk (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) h_2) VSwizzleOp.Only.RELAXED_SWIZZLE)
  | VSPLAT_X_I8_16 {bs : List Byte} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 15) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VSPLAT (Shape.X LaneType.I8 (Dim.mk 16 h) h_1))
  | VSPLAT_X_I16_8 {bs : List Byte} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 16) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VSPLAT (Shape.X LaneType.I16 (Dim.mk 8 h) h_1))
  | VSPLAT_X_I32_4 {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 17) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VSPLAT (Shape.X LaneType.I32 (Dim.mk 4 h) h_1))
  | VSPLAT_X_I64_2 {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 18) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VSPLAT (Shape.X LaneType.I64 (Dim.mk 2 h) h_1))
  | VSPLAT_X_F32_4 {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 19) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VSPLAT (Shape.X LaneType.F32 (Dim.mk 4 h) h_1))
  | VSPLAT_X_F64_2 {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 20) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VSPLAT (Shape.X LaneType.F64 (Dim.mk 2 h) h_1))
  | VEXTRACT_LANE_X_I8_16_S {l : LabelIdx} {bs : List Byte} {c : uN 8} {bs_1 : List Byte} (h : Dim.mk_ok 16)
      (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : Instr.VEXTRACT_LANE_ok (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) (some Sx.S) c) :
      Spec.Bu32 bs (BitVec.ofNat 32 21) →
      uN.mk? 8 l.toNat = some c →
      Spec.Blaneidx bs_1 c →
      Spec.Binstr ([0xFD] ++ bs ++ bs_1) (Instr.VEXTRACT_LANE (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) (some Sx.S) c h_2)
  | VEXTRACT_LANE_X_I8_16_U {l : LabelIdx} {bs : List Byte} {c : uN 8} {bs_1 : List Byte} (h : Dim.mk_ok 16)
      (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : Instr.VEXTRACT_LANE_ok (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) (some Sx.U) c) :
      Spec.Bu32 bs (BitVec.ofNat 32 22) →
      uN.mk? 8 l.toNat = some c →
      Spec.Blaneidx bs_1 c →
      Spec.Binstr ([0xFD] ++ bs ++ bs_1) (Instr.VEXTRACT_LANE (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) (some Sx.U) c h_2)
  | VREPLACE_LANE_X_I8_16 {l : LabelIdx} {bs : List Byte} {c : uN 8} {bs_1 : List Byte} (h : Dim.mk_ok 16)
      (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 23) →
      uN.mk? 8 l.toNat = some c →
      Spec.Blaneidx bs_1 c →
      Spec.Binstr ([0xFD] ++ bs ++ bs_1) (Instr.VREPLACE_LANE (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) c)
  | VEXTRACT_LANE_X_I16_8_S {l : LabelIdx} {bs : List Byte} {c : uN 8} {bs_1 : List Byte} (h : Dim.mk_ok 8)
      (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : Instr.VEXTRACT_LANE_ok (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (some Sx.S) c) :
      Spec.Bu32 bs (BitVec.ofNat 32 24) →
      uN.mk? 8 l.toNat = some c →
      Spec.Blaneidx bs_1 c →
      Spec.Binstr ([0xFD] ++ bs ++ bs_1) (Instr.VEXTRACT_LANE (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (some Sx.S) c h_2)
  | VEXTRACT_LANE_X_I16_8_U {l : LabelIdx} {bs : List Byte} {c : uN 8} {bs_1 : List Byte} (h : Dim.mk_ok 8)
      (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : Instr.VEXTRACT_LANE_ok (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (some Sx.U) c) :
      Spec.Bu32 bs (BitVec.ofNat 32 25) →
      uN.mk? 8 l.toNat = some c →
      Spec.Blaneidx bs_1 c →
      Spec.Binstr ([0xFD] ++ bs ++ bs_1) (Instr.VEXTRACT_LANE (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (some Sx.U) c h_2)
  | VREPLACE_LANE_X_I16_8 {l : LabelIdx} {bs : List Byte} {c : uN 8} {bs_1 : List Byte} (h : Dim.mk_ok 8)
      (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 26) →
      uN.mk? 8 l.toNat = some c →
      Spec.Blaneidx bs_1 c →
      Spec.Binstr ([0xFD] ++ bs ++ bs_1) (Instr.VREPLACE_LANE (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) c)
  | VEXTRACT_LANE_X_I32_4 {l : LabelIdx} {bs : List Byte} {c : uN 8} {bs_1 : List Byte} (h : Dim.mk_ok 4)
      (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : Instr.VEXTRACT_LANE_ok (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) none c) :
      Spec.Bu32 bs (BitVec.ofNat 32 27) →
      uN.mk? 8 l.toNat = some c →
      Spec.Blaneidx bs_1 c →
      Spec.Binstr ([0xFD] ++ bs ++ bs_1) (Instr.VEXTRACT_LANE (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) none c h_2)
  | VREPLACE_LANE_X_I32_4 {l : LabelIdx} {bs : List Byte} {c : uN 8} {bs_1 : List Byte} (h : Dim.mk_ok 4)
      (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 28) →
      uN.mk? 8 l.toNat = some c →
      Spec.Blaneidx bs_1 c →
      Spec.Binstr ([0xFD] ++ bs ++ bs_1) (Instr.VREPLACE_LANE (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) c)
  | VEXTRACT_LANE_X_I64_2 {l : LabelIdx} {bs : List Byte} {c : uN 8} {bs_1 : List Byte} (h : Dim.mk_ok 2)
      (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h))
      (h_2 : Instr.VEXTRACT_LANE_ok (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) none c) :
      Spec.Bu32 bs (BitVec.ofNat 32 29) →
      uN.mk? 8 l.toNat = some c →
      Spec.Blaneidx bs_1 c →
      Spec.Binstr ([0xFD] ++ bs ++ bs_1) (Instr.VEXTRACT_LANE (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) none c h_2)
  | VREPLACE_LANE_X_I64_2 {l : LabelIdx} {bs : List Byte} {c : uN 8} {bs_1 : List Byte} (h : Dim.mk_ok 2)
      (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 30) →
      uN.mk? 8 l.toNat = some c →
      Spec.Blaneidx bs_1 c →
      Spec.Binstr ([0xFD] ++ bs ++ bs_1) (Instr.VREPLACE_LANE (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) c)
  | VEXTRACT_LANE_X_F32_4 {l : LabelIdx} {bs : List Byte} {c : uN 8} {bs_1 : List Byte} (h : Dim.mk_ok 4)
      (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h))
      (h_2 : Instr.VEXTRACT_LANE_ok (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) none c) :
      Spec.Bu32 bs (BitVec.ofNat 32 31) →
      uN.mk? 8 l.toNat = some c →
      Spec.Blaneidx bs_1 c →
      Spec.Binstr ([0xFD] ++ bs ++ bs_1) (Instr.VEXTRACT_LANE (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) none c h_2)
  | VREPLACE_LANE_X_F32_4 {l : LabelIdx} {bs : List Byte} {c : uN 8} {bs_1 : List Byte} (h : Dim.mk_ok 4)
      (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 32) →
      uN.mk? 8 l.toNat = some c →
      Spec.Blaneidx bs_1 c →
      Spec.Binstr ([0xFD] ++ bs ++ bs_1) (Instr.VREPLACE_LANE (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) c)
  | VEXTRACT_LANE_X_F64_2 {l : LabelIdx} {bs : List Byte} {c : uN 8} {bs_1 : List Byte} (h : Dim.mk_ok 2)
      (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h))
      (h_2 : Instr.VEXTRACT_LANE_ok (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) none c) :
      Spec.Bu32 bs (BitVec.ofNat 32 33) →
      uN.mk? 8 l.toNat = some c →
      Spec.Blaneidx bs_1 c →
      Spec.Binstr ([0xFD] ++ bs ++ bs_1) (Instr.VEXTRACT_LANE (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) none c h_2)
  | VREPLACE_LANE_X_F64_2 {l : LabelIdx} {bs : List Byte} {c : uN 8} {bs_1 : List Byte} (h : Dim.mk_ok 2)
      (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 34) →
      uN.mk? 8 l.toNat = some c →
      Spec.Blaneidx bs_1 c →
      Spec.Binstr ([0xFD] ++ bs ++ bs_1) (Instr.VREPLACE_LANE (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) c)
  | VRELOP_X_I8_16_EQ {bs : List Byte} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 35) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VRELOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) VRelOp.Jnn.EQ)
  | VRELOP_X_I8_16_NE {bs : List Byte} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 36) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VRELOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) VRelOp.Jnn.NE)
  | VRELOP_X_I8_16_LT_S {bs : List Byte} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : VRelOp.Jnn.LT_ok Jnn.I8 (Dim.mk 16 h) Sx.S) :
      Spec.Bu32 bs (BitVec.ofNat 32 37) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VRELOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) (VRelOp.Jnn.LT Sx.S h_2))
  | VRELOP_X_I8_16_LT_U {bs : List Byte} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : VRelOp.Jnn.LT_ok Jnn.I8 (Dim.mk 16 h) Sx.U) :
      Spec.Bu32 bs (BitVec.ofNat 32 38) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VRELOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) (VRelOp.Jnn.LT Sx.U h_2))
  | VRELOP_X_I8_16_GT_S {bs : List Byte} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : VRelOp.Jnn.GT_ok Jnn.I8 (Dim.mk 16 h) Sx.S) :
      Spec.Bu32 bs (BitVec.ofNat 32 39) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VRELOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) (VRelOp.Jnn.GT Sx.S h_2))
  | VRELOP_X_I8_16_GT_U {bs : List Byte} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : VRelOp.Jnn.GT_ok Jnn.I8 (Dim.mk 16 h) Sx.U) :
      Spec.Bu32 bs (BitVec.ofNat 32 40) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VRELOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) (VRelOp.Jnn.GT Sx.U h_2))
  | VRELOP_X_I8_16_LE_S {bs : List Byte} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : VRelOp.Jnn.LE_ok Jnn.I8 (Dim.mk 16 h) Sx.S) :
      Spec.Bu32 bs (BitVec.ofNat 32 41) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VRELOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) (VRelOp.Jnn.LE Sx.S h_2))
  | VRELOP_X_I8_16_LE_U {bs : List Byte} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : VRelOp.Jnn.LE_ok Jnn.I8 (Dim.mk 16 h) Sx.U) :
      Spec.Bu32 bs (BitVec.ofNat 32 42) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VRELOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) (VRelOp.Jnn.LE Sx.U h_2))
  | VRELOP_X_I8_16_GE_S {bs : List Byte} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : VRelOp.Jnn.GE_ok Jnn.I8 (Dim.mk 16 h) Sx.S) :
      Spec.Bu32 bs (BitVec.ofNat 32 43) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VRELOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) (VRelOp.Jnn.GE Sx.S h_2))
  | VRELOP_X_I8_16_GE_U {bs : List Byte} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : VRelOp.Jnn.GE_ok Jnn.I8 (Dim.mk 16 h) Sx.U) :
      Spec.Bu32 bs (BitVec.ofNat 32 44) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VRELOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) (VRelOp.Jnn.GE Sx.U h_2))
  | VRELOP_X_I16_8_EQ {bs : List Byte} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 45) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VRELOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) VRelOp.Jnn.EQ)
  | VRELOP_X_I16_8_NE {bs : List Byte} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 46) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VRELOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) VRelOp.Jnn.NE)
  | VRELOP_X_I16_8_LT_S {bs : List Byte} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : VRelOp.Jnn.LT_ok Jnn.I16 (Dim.mk 8 h) Sx.S) :
      Spec.Bu32 bs (BitVec.ofNat 32 47) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VRELOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (VRelOp.Jnn.LT Sx.S h_2))
  | VRELOP_X_I16_8_LT_U {bs : List Byte} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : VRelOp.Jnn.LT_ok Jnn.I16 (Dim.mk 8 h) Sx.U) :
      Spec.Bu32 bs (BitVec.ofNat 32 48) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VRELOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (VRelOp.Jnn.LT Sx.U h_2))
  | VRELOP_X_I16_8_GT_S {bs : List Byte} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : VRelOp.Jnn.GT_ok Jnn.I16 (Dim.mk 8 h) Sx.S) :
      Spec.Bu32 bs (BitVec.ofNat 32 49) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VRELOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (VRelOp.Jnn.GT Sx.S h_2))
  | VRELOP_X_I16_8_GT_U {bs : List Byte} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : VRelOp.Jnn.GT_ok Jnn.I16 (Dim.mk 8 h) Sx.U) :
      Spec.Bu32 bs (BitVec.ofNat 32 50) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VRELOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (VRelOp.Jnn.GT Sx.U h_2))
  | VRELOP_X_I16_8_LE_S {bs : List Byte} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : VRelOp.Jnn.LE_ok Jnn.I16 (Dim.mk 8 h) Sx.S) :
      Spec.Bu32 bs (BitVec.ofNat 32 51) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VRELOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (VRelOp.Jnn.LE Sx.S h_2))
  | VRELOP_X_I16_8_LE_U {bs : List Byte} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : VRelOp.Jnn.LE_ok Jnn.I16 (Dim.mk 8 h) Sx.U) :
      Spec.Bu32 bs (BitVec.ofNat 32 52) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VRELOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (VRelOp.Jnn.LE Sx.U h_2))
  | VRELOP_X_I16_8_GE_S {bs : List Byte} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : VRelOp.Jnn.GE_ok Jnn.I16 (Dim.mk 8 h) Sx.S) :
      Spec.Bu32 bs (BitVec.ofNat 32 53) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VRELOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (VRelOp.Jnn.GE Sx.S h_2))
  | VRELOP_X_I16_8_GE_U {bs : List Byte} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : VRelOp.Jnn.GE_ok Jnn.I16 (Dim.mk 8 h) Sx.U) :
      Spec.Bu32 bs (BitVec.ofNat 32 54) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VRELOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (VRelOp.Jnn.GE Sx.U h_2))
  | VRELOP_X_I32_4_EQ {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 55) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VRELOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) VRelOp.Jnn.EQ)
  | VRELOP_X_I32_4_NE {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 56) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VRELOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) VRelOp.Jnn.NE)
  | VRELOP_X_I32_4_LT_S {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : VRelOp.Jnn.LT_ok Jnn.I32 (Dim.mk 4 h) Sx.S) :
      Spec.Bu32 bs (BitVec.ofNat 32 57) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VRELOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (VRelOp.Jnn.LT Sx.S h_2))
  | VRELOP_X_I32_4_LT_U {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : VRelOp.Jnn.LT_ok Jnn.I32 (Dim.mk 4 h) Sx.U) :
      Spec.Bu32 bs (BitVec.ofNat 32 58) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VRELOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (VRelOp.Jnn.LT Sx.U h_2))
  | VRELOP_X_I32_4_GT_S {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : VRelOp.Jnn.GT_ok Jnn.I32 (Dim.mk 4 h) Sx.S) :
      Spec.Bu32 bs (BitVec.ofNat 32 59) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VRELOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (VRelOp.Jnn.GT Sx.S h_2))
  | VRELOP_X_I32_4_GT_U {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : VRelOp.Jnn.GT_ok Jnn.I32 (Dim.mk 4 h) Sx.U) :
      Spec.Bu32 bs (BitVec.ofNat 32 60) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VRELOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (VRelOp.Jnn.GT Sx.U h_2))
  | VRELOP_X_I32_4_LE_S {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : VRelOp.Jnn.LE_ok Jnn.I32 (Dim.mk 4 h) Sx.S) :
      Spec.Bu32 bs (BitVec.ofNat 32 61) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VRELOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (VRelOp.Jnn.LE Sx.S h_2))
  | VRELOP_X_I32_4_LE_U {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : VRelOp.Jnn.LE_ok Jnn.I32 (Dim.mk 4 h) Sx.U) :
      Spec.Bu32 bs (BitVec.ofNat 32 62) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VRELOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (VRelOp.Jnn.LE Sx.U h_2))
  | VRELOP_X_I32_4_GE_S {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : VRelOp.Jnn.GE_ok Jnn.I32 (Dim.mk 4 h) Sx.S) :
      Spec.Bu32 bs (BitVec.ofNat 32 63) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VRELOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (VRelOp.Jnn.GE Sx.S h_2))
  | VRELOP_X_I32_4_GE_U {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : VRelOp.Jnn.GE_ok Jnn.I32 (Dim.mk 4 h) Sx.U) :
      Spec.Bu32 bs (BitVec.ofNat 32 64) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VRELOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (VRelOp.Jnn.GE Sx.U h_2))
  | VRELOP_X_F32_4_EQ {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 65) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VRELOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VRelOp.Fnn.EQ)
  | VRELOP_X_F32_4_NE {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 66) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VRELOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VRelOp.Fnn.NE)
  | VRELOP_X_F32_4_LT {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 67) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VRELOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VRelOp.Fnn.LT)
  | VRELOP_X_F32_4_GT {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 68) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VRELOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VRelOp.Fnn.GT)
  | VRELOP_X_F32_4_LE {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 69) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VRELOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VRelOp.Fnn.LE)
  | VRELOP_X_F32_4_GE {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 70) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VRELOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VRelOp.Fnn.GE)
  | VRELOP_X_F64_2_EQ {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 71) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VRELOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VRelOp.Fnn.EQ)
  | VRELOP_X_F64_2_NE {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 72) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VRELOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VRelOp.Fnn.NE)
  | VRELOP_X_F64_2_LT {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 73) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VRELOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VRelOp.Fnn.LT)
  | VRELOP_X_F64_2_GT {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 74) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VRELOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VRelOp.Fnn.GT)
  | VRELOP_X_F64_2_LE {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 75) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VRELOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VRelOp.Fnn.LE)
  | VRELOP_X_F64_2_GE {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 76) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VRELOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VRelOp.Fnn.GE)
  | VVUNOP_V128_NOT {bs : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 77) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VVUNOP VecType.V128 VVUnOp.NOT)
  | VVBINOP_V128_AND {bs : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 78) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VVBINOP VecType.V128 VVBinOp.AND)
  | VVBINOP_V128_ANDNOT {bs : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 79) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VVBINOP VecType.V128 VVBinOp.ANDNOT)
  | VVBINOP_V128_OR {bs : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 80) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VVBINOP VecType.V128 VVBinOp.OR)
  | VVBINOP_V128_XOR {bs : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 81) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VVBINOP VecType.V128 VVBinOp.XOR)
  | VVTERNOP_V128_BITSELECT {bs : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 82) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VVTERNOP VecType.V128 VVTernOp.BITSELECT)
  | VVTESTOP_V128_ANY_TRUE {bs : List Byte} :
      Spec.Bu32 bs (BitVec.ofNat 32 83) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VVTESTOP VecType.V128 VVTestOp.ANY_TRUE)
  | VUNOP_X_I8_16_ABS {bs : List Byte} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 96) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VUNOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) VUnOp.Jnn.ABS)
  | VUNOP_X_I8_16_NEG {bs : List Byte} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 97) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VUNOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) VUnOp.Jnn.NEG)
  | VUNOP_X_I8_16_POPCNT {bs : List Byte} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : VUnOp.Jnn.POPCNT_ok Jnn.I8 (Dim.mk 16 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 98) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VUNOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) (VUnOp.Jnn.POPCNT h_2))
  | VTESTOP_X_I8_16_ALL_TRUE {bs : List Byte} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 99) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VTESTOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) VTestOp.Jnn.ALL_TRUE)
  | VBITMASK_X_I8_16 {bs : List Byte} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I8 (Dim.mk 16 h) h_1)) :
      Spec.Bu32 bs (BitVec.ofNat 32 100) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBITMASK (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) h_2))
  | VNARROW_X_I8_16_X_I16_8_S {bs : List Byte} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I8 (Dim.mk 16 h) h_1)) (h_3 : Dim.mk_ok 8)
      (h_4 : Shape.X_ok LaneType.I16 (Dim.mk 8 h_3)) (h_5 : IShape.mk_ok (Shape.X LaneType.I16 (Dim.mk 8 h_3) h_4))
      (h_6 : Instr.VNARROW_ok (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h_3) h_4) h_5) Sx.S) :
      Spec.Bu32 bs (BitVec.ofNat 32 101) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VNARROW (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h_3) h_4) h_5) Sx.S h_6)
  | VNARROW_X_I8_16_X_I16_8_U {bs : List Byte} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I8 (Dim.mk 16 h) h_1)) (h_3 : Dim.mk_ok 8)
      (h_4 : Shape.X_ok LaneType.I16 (Dim.mk 8 h_3)) (h_5 : IShape.mk_ok (Shape.X LaneType.I16 (Dim.mk 8 h_3) h_4))
      (h_6 : Instr.VNARROW_ok (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h_3) h_4) h_5) Sx.U) :
      Spec.Bu32 bs (BitVec.ofNat 32 102) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VNARROW (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h_3) h_4) h_5) Sx.U h_6)
  | VSHIFTOP_X_I8_16_SHL {bs : List Byte} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I8 (Dim.mk 16 h) h_1)) :
      Spec.Bu32 bs (BitVec.ofNat 32 107) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VSHIFTOP (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) h_2) VShiftOp.Jnn.SHL)
  | VSHIFTOP_X_I8_16_SHR_S {bs : List Byte} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I8 (Dim.mk 16 h) h_1)) :
      Spec.Bu32 bs (BitVec.ofNat 32 108) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VSHIFTOP (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) h_2) (VShiftOp.Jnn.SHR Sx.S))
  | VSHIFTOP_X_I8_16_SHR_U {bs : List Byte} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I8 (Dim.mk 16 h) h_1)) :
      Spec.Bu32 bs (BitVec.ofNat 32 109) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VSHIFTOP (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) h_2) (VShiftOp.Jnn.SHR Sx.U))
  | VBINOP_X_I8_16_ADD {bs : List Byte} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 110) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) VBinOp.Jnn.ADD)
  | VBINOP_X_I8_16_ADD_SAT_S {bs : List Byte} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : VBinOp.Jnn.ADD_SAT_ok Jnn.I8 (Dim.mk 16 h) Sx.S) :
      Spec.Bu32 bs (BitVec.ofNat 32 111) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) (VBinOp.Jnn.ADD_SAT Sx.S h_2))
  | VBINOP_X_I8_16_ADD_SAT_U {bs : List Byte} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : VBinOp.Jnn.ADD_SAT_ok Jnn.I8 (Dim.mk 16 h) Sx.U) :
      Spec.Bu32 bs (BitVec.ofNat 32 112) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) (VBinOp.Jnn.ADD_SAT Sx.U h_2))
  | VBINOP_X_I8_16_SUB {bs : List Byte} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 113) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) VBinOp.Jnn.SUB)
  | VBINOP_X_I8_16_SUB_SAT_S {bs : List Byte} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : VBinOp.Jnn.SUB_SAT_ok Jnn.I8 (Dim.mk 16 h) Sx.S) :
      Spec.Bu32 bs (BitVec.ofNat 32 114) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) (VBinOp.Jnn.SUB_SAT Sx.S h_2))
  | VBINOP_X_I8_16_SUB_SAT_U {bs : List Byte} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : VBinOp.Jnn.SUB_SAT_ok Jnn.I8 (Dim.mk 16 h) Sx.U) :
      Spec.Bu32 bs (BitVec.ofNat 32 115) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) (VBinOp.Jnn.SUB_SAT Sx.U h_2))
  | VBINOP_X_I8_16_MIN_S {bs : List Byte} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : VBinOp.Jnn.MIN_ok Jnn.I8 (Dim.mk 16 h) Sx.S) :
      Spec.Bu32 bs (BitVec.ofNat 32 118) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) (VBinOp.Jnn.MIN Sx.S h_2))
  | VBINOP_X_I8_16_MIN_U {bs : List Byte} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : VBinOp.Jnn.MIN_ok Jnn.I8 (Dim.mk 16 h) Sx.U) :
      Spec.Bu32 bs (BitVec.ofNat 32 119) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) (VBinOp.Jnn.MIN Sx.U h_2))
  | VBINOP_X_I8_16_MAX_S {bs : List Byte} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : VBinOp.Jnn.MAX_ok Jnn.I8 (Dim.mk 16 h) Sx.S) :
      Spec.Bu32 bs (BitVec.ofNat 32 120) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) (VBinOp.Jnn.MAX Sx.S h_2))
  | VBINOP_X_I8_16_MAX_U {bs : List Byte} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : VBinOp.Jnn.MAX_ok Jnn.I8 (Dim.mk 16 h) Sx.U) :
      Spec.Bu32 bs (BitVec.ofNat 32 121) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) (VBinOp.Jnn.MAX Sx.U h_2))
  | VBINOP_X_I8_16_AVGR_U {bs : List Byte} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : VBinOp.Jnn.AVGR_U_ok Jnn.I8 (Dim.mk 16 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 123) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) (VBinOp.Jnn.AVGR_U h_2))
  | VEXTUNOP_X_I16_8_X_I8_16_EXTADD_PAIRWISE_S {bs : List Byte} (h : Dim.mk_ok 8)
      (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h)) (h_2 : IShape.mk_ok (Shape.X LaneType.I16 (Dim.mk 8 h) h_1))
      (h_3 : Dim.mk_ok 16) (h_4 : Shape.X_ok LaneType.I8 (Dim.mk 16 h_3))
      (h_5 : IShape.mk_ok (Shape.X LaneType.I8 (Dim.mk 16 h_3) h_4))
      (h_6 : VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE_ok Jnn.I8 (Dim.mk 16 h_3) Jnn.I16 (Dim.mk 8 h) Sx.S) :
      Spec.Bu32 bs (BitVec.ofNat 32 124) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VEXTUNOP (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 h_3) h_4) h_5) (VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE Sx.S h_6))
  | VEXTUNOP_X_I16_8_X_I8_16_EXTADD_PAIRWISE_U {bs : List Byte} (h : Dim.mk_ok 8)
      (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h)) (h_2 : IShape.mk_ok (Shape.X LaneType.I16 (Dim.mk 8 h) h_1))
      (h_3 : Dim.mk_ok 16) (h_4 : Shape.X_ok LaneType.I8 (Dim.mk 16 h_3))
      (h_5 : IShape.mk_ok (Shape.X LaneType.I8 (Dim.mk 16 h_3) h_4))
      (h_6 : VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE_ok Jnn.I8 (Dim.mk 16 h_3) Jnn.I16 (Dim.mk 8 h) Sx.U) :
      Spec.Bu32 bs (BitVec.ofNat 32 125) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VEXTUNOP (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 h_3) h_4) h_5) (VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE Sx.U h_6))
  | VUNOP_X_I16_8_ABS {bs : List Byte} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 128) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VUNOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) VUnOp.Jnn.ABS)
  | VUNOP_X_I16_8_NEG {bs : List Byte} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 129) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VUNOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) VUnOp.Jnn.NEG)
  | VBINOP_X_I16_8_Q15MULR_SAT_S {bs : List Byte} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : VBinOp.Jnn.Q15MULR_SAT_S_ok Jnn.I16 (Dim.mk 8 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 130) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (VBinOp.Jnn.Q15MULR_SAT_S h_2))
  | VBINOP_X_I16_8_ADD {bs : List Byte} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 142) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) VBinOp.Jnn.ADD)
  | VBINOP_X_I16_8_ADD_SAT_S {bs : List Byte} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : VBinOp.Jnn.ADD_SAT_ok Jnn.I16 (Dim.mk 8 h) Sx.S) :
      Spec.Bu32 bs (BitVec.ofNat 32 143) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (VBinOp.Jnn.ADD_SAT Sx.S h_2))
  | VBINOP_X_I16_8_ADD_SAT_U {bs : List Byte} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : VBinOp.Jnn.ADD_SAT_ok Jnn.I16 (Dim.mk 8 h) Sx.U) :
      Spec.Bu32 bs (BitVec.ofNat 32 144) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (VBinOp.Jnn.ADD_SAT Sx.U h_2))
  | VBINOP_X_I16_8_SUB {bs : List Byte} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 145) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) VBinOp.Jnn.SUB)
  | VBINOP_X_I16_8_SUB_SAT_S {bs : List Byte} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : VBinOp.Jnn.SUB_SAT_ok Jnn.I16 (Dim.mk 8 h) Sx.S) :
      Spec.Bu32 bs (BitVec.ofNat 32 146) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (VBinOp.Jnn.SUB_SAT Sx.S h_2))
  | VBINOP_X_I16_8_SUB_SAT_U {bs : List Byte} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : VBinOp.Jnn.SUB_SAT_ok Jnn.I16 (Dim.mk 8 h) Sx.U) :
      Spec.Bu32 bs (BitVec.ofNat 32 147) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (VBinOp.Jnn.SUB_SAT Sx.U h_2))
  | VBINOP_X_I16_8_MUL {bs : List Byte} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : VBinOp.Jnn.MUL_ok Jnn.I16 (Dim.mk 8 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 149) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (VBinOp.Jnn.MUL h_2))
  | VBINOP_X_I16_8_MIN_S {bs : List Byte} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : VBinOp.Jnn.MIN_ok Jnn.I16 (Dim.mk 8 h) Sx.S) :
      Spec.Bu32 bs (BitVec.ofNat 32 150) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (VBinOp.Jnn.MIN Sx.S h_2))
  | VBINOP_X_I16_8_MIN_U {bs : List Byte} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : VBinOp.Jnn.MIN_ok Jnn.I16 (Dim.mk 8 h) Sx.U) :
      Spec.Bu32 bs (BitVec.ofNat 32 151) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (VBinOp.Jnn.MIN Sx.U h_2))
  | VBINOP_X_I16_8_MAX_S {bs : List Byte} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : VBinOp.Jnn.MAX_ok Jnn.I16 (Dim.mk 8 h) Sx.S) :
      Spec.Bu32 bs (BitVec.ofNat 32 152) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (VBinOp.Jnn.MAX Sx.S h_2))
  | VBINOP_X_I16_8_MAX_U {bs : List Byte} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : VBinOp.Jnn.MAX_ok Jnn.I16 (Dim.mk 8 h) Sx.U) :
      Spec.Bu32 bs (BitVec.ofNat 32 153) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (VBinOp.Jnn.MAX Sx.U h_2))
  | VBINOP_X_I16_8_AVGR_U {bs : List Byte} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : VBinOp.Jnn.AVGR_U_ok Jnn.I16 (Dim.mk 8 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 155) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (VBinOp.Jnn.AVGR_U h_2))
  | VBINOP_X_I16_8_RELAXED_Q15MULR_S {bs : List Byte} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : VBinOp.Jnn.RELAXED_Q15MULR_S_ok Jnn.I16 (Dim.mk 8 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 273) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (VBinOp.Jnn.RELAXED_Q15MULR_S h_2))
  | VTESTOP_X_I16_8_ALL_TRUE {bs : List Byte} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 131) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VTESTOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) VTestOp.Jnn.ALL_TRUE)
  | VBITMASK_X_I16_8 {bs : List Byte} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I16 (Dim.mk 8 h) h_1)) :
      Spec.Bu32 bs (BitVec.ofNat 32 132) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBITMASK (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) h_2))
  | VNARROW_X_I16_8_X_I32_4_S {bs : List Byte} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I16 (Dim.mk 8 h) h_1)) (h_3 : Dim.mk_ok 4)
      (h_4 : Shape.X_ok LaneType.I32 (Dim.mk 4 h_3)) (h_5 : IShape.mk_ok (Shape.X LaneType.I32 (Dim.mk 4 h_3) h_4))
      (h_6 : Instr.VNARROW_ok (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 h_3) h_4) h_5) Sx.S) :
      Spec.Bu32 bs (BitVec.ofNat 32 133) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VNARROW (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 h_3) h_4) h_5) Sx.S h_6)
  | VNARROW_X_I16_8_X_I32_4_U {bs : List Byte} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I16 (Dim.mk 8 h) h_1)) (h_3 : Dim.mk_ok 4)
      (h_4 : Shape.X_ok LaneType.I32 (Dim.mk 4 h_3)) (h_5 : IShape.mk_ok (Shape.X LaneType.I32 (Dim.mk 4 h_3) h_4))
      (h_6 : Instr.VNARROW_ok (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 h_3) h_4) h_5) Sx.U) :
      Spec.Bu32 bs (BitVec.ofNat 32 134) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VNARROW (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 h_3) h_4) h_5) Sx.U h_6)
  | VCVTOP_X_I16_8_X_I8_16_EXTEND_LOW_S {bs : List Byte} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : Dim.mk_ok 16) (h_3 : Shape.X_ok LaneType.I8 (Dim.mk 16 h_2))
      (h_4 : VCvtOp.Jnn_Jnn.EXTEND_ok Jnn.I8 (Dim.mk 16 h_2) Jnn.I16 (Dim.mk 8 h) HalfOp.LOW Sx.S) :
      Spec.Bu32 bs (BitVec.ofNat 32 135) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VCVTOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (Shape.X LaneType.I8 (Dim.mk 16 h_2) h_3) (VCvtOp.Jnn_Jnn.EXTEND HalfOp.LOW Sx.S h_4))
  | VCVTOP_X_I16_8_X_I8_16_EXTEND_HIGH_S {bs : List Byte} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : Dim.mk_ok 16) (h_3 : Shape.X_ok LaneType.I8 (Dim.mk 16 h_2))
      (h_4 : VCvtOp.Jnn_Jnn.EXTEND_ok Jnn.I8 (Dim.mk 16 h_2) Jnn.I16 (Dim.mk 8 h) HalfOp.HIGH Sx.S) :
      Spec.Bu32 bs (BitVec.ofNat 32 136) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VCVTOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (Shape.X LaneType.I8 (Dim.mk 16 h_2) h_3) (VCvtOp.Jnn_Jnn.EXTEND HalfOp.HIGH Sx.S h_4))
  | VCVTOP_X_I16_8_X_I8_16_EXTEND_LOW_U {bs : List Byte} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : Dim.mk_ok 16) (h_3 : Shape.X_ok LaneType.I8 (Dim.mk 16 h_2))
      (h_4 : VCvtOp.Jnn_Jnn.EXTEND_ok Jnn.I8 (Dim.mk 16 h_2) Jnn.I16 (Dim.mk 8 h) HalfOp.LOW Sx.U) :
      Spec.Bu32 bs (BitVec.ofNat 32 137) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VCVTOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (Shape.X LaneType.I8 (Dim.mk 16 h_2) h_3) (VCvtOp.Jnn_Jnn.EXTEND HalfOp.LOW Sx.U h_4))
  | VCVTOP_X_I16_8_X_I8_16_EXTEND_HIGH_U {bs : List Byte} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : Dim.mk_ok 16) (h_3 : Shape.X_ok LaneType.I8 (Dim.mk 16 h_2))
      (h_4 : VCvtOp.Jnn_Jnn.EXTEND_ok Jnn.I8 (Dim.mk 16 h_2) Jnn.I16 (Dim.mk 8 h) HalfOp.HIGH Sx.U) :
      Spec.Bu32 bs (BitVec.ofNat 32 138) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VCVTOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (Shape.X LaneType.I8 (Dim.mk 16 h_2) h_3) (VCvtOp.Jnn_Jnn.EXTEND HalfOp.HIGH Sx.U h_4))
  | VSHIFTOP_X_I16_8_SHL {bs : List Byte} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I16 (Dim.mk 8 h) h_1)) :
      Spec.Bu32 bs (BitVec.ofNat 32 139) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VSHIFTOP (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) h_2) VShiftOp.Jnn.SHL)
  | VSHIFTOP_X_I16_8_SHR_S {bs : List Byte} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I16 (Dim.mk 8 h) h_1)) :
      Spec.Bu32 bs (BitVec.ofNat 32 140) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VSHIFTOP (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) h_2) (VShiftOp.Jnn.SHR Sx.S))
  | VSHIFTOP_X_I16_8_SHR_U {bs : List Byte} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I16 (Dim.mk 8 h) h_1)) :
      Spec.Bu32 bs (BitVec.ofNat 32 141) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VSHIFTOP (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) h_2) (VShiftOp.Jnn.SHR Sx.U))
  | VEXTBINOP_X_I16_8_X_I8_16_EXTMUL_LOW_S {bs : List Byte} (h : Dim.mk_ok 8)
      (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h)) (h_2 : IShape.mk_ok (Shape.X LaneType.I16 (Dim.mk 8 h) h_1))
      (h_3 : Dim.mk_ok 16) (h_4 : Shape.X_ok LaneType.I8 (Dim.mk 16 h_3))
      (h_5 : IShape.mk_ok (Shape.X LaneType.I8 (Dim.mk 16 h_3) h_4))
      (h_6 : VExtBinOp.Jnn_Jnn.EXTMUL_ok Jnn.I8 (Dim.mk 16 h_3) Jnn.I16 (Dim.mk 8 h) HalfOp.LOW Sx.S) :
      Spec.Bu32 bs (BitVec.ofNat 32 156) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VEXTBINOP (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 h_3) h_4) h_5) (VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.LOW Sx.S h_6))
  | VEXTBINOP_X_I16_8_X_I8_16_EXTMUL_HIGH_S {bs : List Byte} (h : Dim.mk_ok 8)
      (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h)) (h_2 : IShape.mk_ok (Shape.X LaneType.I16 (Dim.mk 8 h) h_1))
      (h_3 : Dim.mk_ok 16) (h_4 : Shape.X_ok LaneType.I8 (Dim.mk 16 h_3))
      (h_5 : IShape.mk_ok (Shape.X LaneType.I8 (Dim.mk 16 h_3) h_4))
      (h_6 : VExtBinOp.Jnn_Jnn.EXTMUL_ok Jnn.I8 (Dim.mk 16 h_3) Jnn.I16 (Dim.mk 8 h) HalfOp.HIGH Sx.S) :
      Spec.Bu32 bs (BitVec.ofNat 32 157) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VEXTBINOP (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 h_3) h_4) h_5) (VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.HIGH Sx.S h_6))
  | VEXTBINOP_X_I16_8_X_I8_16_EXTMUL_LOW_U {bs : List Byte} (h : Dim.mk_ok 8)
      (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h)) (h_2 : IShape.mk_ok (Shape.X LaneType.I16 (Dim.mk 8 h) h_1))
      (h_3 : Dim.mk_ok 16) (h_4 : Shape.X_ok LaneType.I8 (Dim.mk 16 h_3))
      (h_5 : IShape.mk_ok (Shape.X LaneType.I8 (Dim.mk 16 h_3) h_4))
      (h_6 : VExtBinOp.Jnn_Jnn.EXTMUL_ok Jnn.I8 (Dim.mk 16 h_3) Jnn.I16 (Dim.mk 8 h) HalfOp.LOW Sx.U) :
      Spec.Bu32 bs (BitVec.ofNat 32 158) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VEXTBINOP (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 h_3) h_4) h_5) (VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.LOW Sx.U h_6))
  | VEXTBINOP_X_I16_8_X_I8_16_EXTMUL_HIGH_U {bs : List Byte} (h : Dim.mk_ok 8)
      (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h)) (h_2 : IShape.mk_ok (Shape.X LaneType.I16 (Dim.mk 8 h) h_1))
      (h_3 : Dim.mk_ok 16) (h_4 : Shape.X_ok LaneType.I8 (Dim.mk 16 h_3))
      (h_5 : IShape.mk_ok (Shape.X LaneType.I8 (Dim.mk 16 h_3) h_4))
      (h_6 : VExtBinOp.Jnn_Jnn.EXTMUL_ok Jnn.I8 (Dim.mk 16 h_3) Jnn.I16 (Dim.mk 8 h) HalfOp.HIGH Sx.U) :
      Spec.Bu32 bs (BitVec.ofNat 32 159) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VEXTBINOP (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 h_3) h_4) h_5) (VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.HIGH Sx.U h_6))
  | VEXTBINOP_X_I16_8_X_I8_16_RELAXED_DOT_S {bs : List Byte} (h : Dim.mk_ok 8)
      (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h)) (h_2 : IShape.mk_ok (Shape.X LaneType.I16 (Dim.mk 8 h) h_1))
      (h_3 : Dim.mk_ok 16) (h_4 : Shape.X_ok LaneType.I8 (Dim.mk 16 h_3))
      (h_5 : IShape.mk_ok (Shape.X LaneType.I8 (Dim.mk 16 h_3) h_4))
      (h_6 : VExtBinOp.Jnn_Jnn.RELAXED_DOT_S_ok Jnn.I8 (Dim.mk 16 h_3) Jnn.I16 (Dim.mk 8 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 274) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VEXTBINOP (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 h_3) h_4) h_5) (VExtBinOp.Jnn_Jnn.RELAXED_DOT_S h_6))
  | VEXTUNOP_X_I32_4_X_I16_8_EXTADD_PAIRWISE_S {bs : List Byte} (h : Dim.mk_ok 4)
      (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h)) (h_2 : IShape.mk_ok (Shape.X LaneType.I32 (Dim.mk 4 h) h_1))
      (h_3 : Dim.mk_ok 8) (h_4 : Shape.X_ok LaneType.I16 (Dim.mk 8 h_3))
      (h_5 : IShape.mk_ok (Shape.X LaneType.I16 (Dim.mk 8 h_3) h_4))
      (h_6 : VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE_ok Jnn.I16 (Dim.mk 8 h_3) Jnn.I32 (Dim.mk 4 h) Sx.S) :
      Spec.Bu32 bs (BitVec.ofNat 32 126) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VEXTUNOP (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h_3) h_4) h_5) (VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE Sx.S h_6))
  | VEXTUNOP_X_I32_4_X_I16_8_EXTADD_PAIRWISE_U {bs : List Byte} (h : Dim.mk_ok 4)
      (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h)) (h_2 : IShape.mk_ok (Shape.X LaneType.I32 (Dim.mk 4 h) h_1))
      (h_3 : Dim.mk_ok 8) (h_4 : Shape.X_ok LaneType.I16 (Dim.mk 8 h_3))
      (h_5 : IShape.mk_ok (Shape.X LaneType.I16 (Dim.mk 8 h_3) h_4))
      (h_6 : VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE_ok Jnn.I16 (Dim.mk 8 h_3) Jnn.I32 (Dim.mk 4 h) Sx.U) :
      Spec.Bu32 bs (BitVec.ofNat 32 127) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VEXTUNOP (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h_3) h_4) h_5) (VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE Sx.U h_6))
  | VUNOP_X_I32_4_ABS {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 160) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VUNOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) VUnOp.Jnn.ABS)
  | VUNOP_X_I32_4_NEG {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 161) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VUNOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) VUnOp.Jnn.NEG)
  | VTESTOP_X_I32_4_ALL_TRUE {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 163) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VTESTOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) VTestOp.Jnn.ALL_TRUE)
  | VBITMASK_X_I32_4 {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I32 (Dim.mk 4 h) h_1)) :
      Spec.Bu32 bs (BitVec.ofNat 32 164) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBITMASK (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) h_2))
  | VCVTOP_X_I32_4_X_I16_8_EXTEND_LOW_S {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : Dim.mk_ok 8) (h_3 : Shape.X_ok LaneType.I16 (Dim.mk 8 h_2))
      (h_4 : VCvtOp.Jnn_Jnn.EXTEND_ok Jnn.I16 (Dim.mk 8 h_2) Jnn.I32 (Dim.mk 4 h) HalfOp.LOW Sx.S) :
      Spec.Bu32 bs (BitVec.ofNat 32 167) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VCVTOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (Shape.X LaneType.I16 (Dim.mk 8 h_2) h_3) (VCvtOp.Jnn_Jnn.EXTEND HalfOp.LOW Sx.S h_4))
  | VCVTOP_X_I32_4_X_I16_8_EXTEND_HIGH_S {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : Dim.mk_ok 8) (h_3 : Shape.X_ok LaneType.I16 (Dim.mk 8 h_2))
      (h_4 : VCvtOp.Jnn_Jnn.EXTEND_ok Jnn.I16 (Dim.mk 8 h_2) Jnn.I32 (Dim.mk 4 h) HalfOp.HIGH Sx.S) :
      Spec.Bu32 bs (BitVec.ofNat 32 168) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VCVTOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (Shape.X LaneType.I16 (Dim.mk 8 h_2) h_3) (VCvtOp.Jnn_Jnn.EXTEND HalfOp.HIGH Sx.S h_4))
  | VCVTOP_X_I32_4_X_I16_8_EXTEND_LOW_U {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : Dim.mk_ok 8) (h_3 : Shape.X_ok LaneType.I16 (Dim.mk 8 h_2))
      (h_4 : VCvtOp.Jnn_Jnn.EXTEND_ok Jnn.I16 (Dim.mk 8 h_2) Jnn.I32 (Dim.mk 4 h) HalfOp.LOW Sx.U) :
      Spec.Bu32 bs (BitVec.ofNat 32 169) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VCVTOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (Shape.X LaneType.I16 (Dim.mk 8 h_2) h_3) (VCvtOp.Jnn_Jnn.EXTEND HalfOp.LOW Sx.U h_4))
  | VCVTOP_X_I32_4_X_I16_8_EXTEND_HIGH_U {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : Dim.mk_ok 8) (h_3 : Shape.X_ok LaneType.I16 (Dim.mk 8 h_2))
      (h_4 : VCvtOp.Jnn_Jnn.EXTEND_ok Jnn.I16 (Dim.mk 8 h_2) Jnn.I32 (Dim.mk 4 h) HalfOp.HIGH Sx.U) :
      Spec.Bu32 bs (BitVec.ofNat 32 170) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VCVTOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (Shape.X LaneType.I16 (Dim.mk 8 h_2) h_3) (VCvtOp.Jnn_Jnn.EXTEND HalfOp.HIGH Sx.U h_4))
  | VSHIFTOP_X_I32_4_SHL {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I32 (Dim.mk 4 h) h_1)) :
      Spec.Bu32 bs (BitVec.ofNat 32 171) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VSHIFTOP (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) h_2) VShiftOp.Jnn.SHL)
  | VSHIFTOP_X_I32_4_SHR_S {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I32 (Dim.mk 4 h) h_1)) :
      Spec.Bu32 bs (BitVec.ofNat 32 172) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VSHIFTOP (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) h_2) (VShiftOp.Jnn.SHR Sx.S))
  | VSHIFTOP_X_I32_4_SHR_U {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I32 (Dim.mk 4 h) h_1)) :
      Spec.Bu32 bs (BitVec.ofNat 32 173) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VSHIFTOP (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) h_2) (VShiftOp.Jnn.SHR Sx.U))
  | VBINOP_X_I32_4_ADD {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 174) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) VBinOp.Jnn.ADD)
  | VBINOP_X_I32_4_SUB {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 177) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) VBinOp.Jnn.SUB)
  | VBINOP_X_I32_4_MUL {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : VBinOp.Jnn.MUL_ok Jnn.I32 (Dim.mk 4 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 181) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (VBinOp.Jnn.MUL h_2))
  | VBINOP_X_I32_4_MIN_S {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : VBinOp.Jnn.MIN_ok Jnn.I32 (Dim.mk 4 h) Sx.S) :
      Spec.Bu32 bs (BitVec.ofNat 32 182) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (VBinOp.Jnn.MIN Sx.S h_2))
  | VBINOP_X_I32_4_MIN_U {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : VBinOp.Jnn.MIN_ok Jnn.I32 (Dim.mk 4 h) Sx.U) :
      Spec.Bu32 bs (BitVec.ofNat 32 183) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (VBinOp.Jnn.MIN Sx.U h_2))
  | VBINOP_X_I32_4_MAX_S {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : VBinOp.Jnn.MAX_ok Jnn.I32 (Dim.mk 4 h) Sx.S) :
      Spec.Bu32 bs (BitVec.ofNat 32 184) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (VBinOp.Jnn.MAX Sx.S h_2))
  | VBINOP_X_I32_4_MAX_U {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : VBinOp.Jnn.MAX_ok Jnn.I32 (Dim.mk 4 h) Sx.U) :
      Spec.Bu32 bs (BitVec.ofNat 32 185) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (VBinOp.Jnn.MAX Sx.U h_2))
  | VEXTBINOP_X_I32_4_X_I16_8_DOT_S {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I32 (Dim.mk 4 h) h_1)) (h_3 : Dim.mk_ok 8)
      (h_4 : Shape.X_ok LaneType.I16 (Dim.mk 8 h_3)) (h_5 : IShape.mk_ok (Shape.X LaneType.I16 (Dim.mk 8 h_3) h_4))
      (h_6 : VExtBinOp.Jnn_Jnn.DOT_S_ok Jnn.I16 (Dim.mk 8 h_3) Jnn.I32 (Dim.mk 4 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 186) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VEXTBINOP (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h_3) h_4) h_5) (VExtBinOp.Jnn_Jnn.DOT_S h_6))
  | VEXTBINOP_X_I32_4_X_I16_8_EXTMUL_LOW_S {bs : List Byte} (h : Dim.mk_ok 4)
      (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h)) (h_2 : IShape.mk_ok (Shape.X LaneType.I32 (Dim.mk 4 h) h_1))
      (h_3 : Dim.mk_ok 8) (h_4 : Shape.X_ok LaneType.I16 (Dim.mk 8 h_3))
      (h_5 : IShape.mk_ok (Shape.X LaneType.I16 (Dim.mk 8 h_3) h_4))
      (h_6 : VExtBinOp.Jnn_Jnn.EXTMUL_ok Jnn.I16 (Dim.mk 8 h_3) Jnn.I32 (Dim.mk 4 h) HalfOp.LOW Sx.S) :
      Spec.Bu32 bs (BitVec.ofNat 32 188) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VEXTBINOP (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h_3) h_4) h_5) (VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.LOW Sx.S h_6))
  | VEXTBINOP_X_I32_4_X_I16_8_EXTMUL_HIGH_S {bs : List Byte} (h : Dim.mk_ok 4)
      (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h)) (h_2 : IShape.mk_ok (Shape.X LaneType.I32 (Dim.mk 4 h) h_1))
      (h_3 : Dim.mk_ok 8) (h_4 : Shape.X_ok LaneType.I16 (Dim.mk 8 h_3))
      (h_5 : IShape.mk_ok (Shape.X LaneType.I16 (Dim.mk 8 h_3) h_4))
      (h_6 : VExtBinOp.Jnn_Jnn.EXTMUL_ok Jnn.I16 (Dim.mk 8 h_3) Jnn.I32 (Dim.mk 4 h) HalfOp.HIGH Sx.S) :
      Spec.Bu32 bs (BitVec.ofNat 32 189) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VEXTBINOP (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h_3) h_4) h_5) (VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.HIGH Sx.S h_6))
  | VEXTBINOP_X_I32_4_X_I16_8_EXTMUL_LOW_U {bs : List Byte} (h : Dim.mk_ok 4)
      (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h)) (h_2 : IShape.mk_ok (Shape.X LaneType.I32 (Dim.mk 4 h) h_1))
      (h_3 : Dim.mk_ok 8) (h_4 : Shape.X_ok LaneType.I16 (Dim.mk 8 h_3))
      (h_5 : IShape.mk_ok (Shape.X LaneType.I16 (Dim.mk 8 h_3) h_4))
      (h_6 : VExtBinOp.Jnn_Jnn.EXTMUL_ok Jnn.I16 (Dim.mk 8 h_3) Jnn.I32 (Dim.mk 4 h) HalfOp.LOW Sx.U) :
      Spec.Bu32 bs (BitVec.ofNat 32 190) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VEXTBINOP (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h_3) h_4) h_5) (VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.LOW Sx.U h_6))
  | VEXTBINOP_X_I32_4_X_I16_8_EXTMUL_HIGH_U {bs : List Byte} (h : Dim.mk_ok 4)
      (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h)) (h_2 : IShape.mk_ok (Shape.X LaneType.I32 (Dim.mk 4 h) h_1))
      (h_3 : Dim.mk_ok 8) (h_4 : Shape.X_ok LaneType.I16 (Dim.mk 8 h_3))
      (h_5 : IShape.mk_ok (Shape.X LaneType.I16 (Dim.mk 8 h_3) h_4))
      (h_6 : VExtBinOp.Jnn_Jnn.EXTMUL_ok Jnn.I16 (Dim.mk 8 h_3) Jnn.I32 (Dim.mk 4 h) HalfOp.HIGH Sx.U) :
      Spec.Bu32 bs (BitVec.ofNat 32 191) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VEXTBINOP (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h_3) h_4) h_5) (VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.HIGH Sx.U h_6))
  | VEXTTERNOP_X_I32_4_X_I8_16_RELAXED_DOT_ADD_S {bs : List Byte} (h : Dim.mk_ok 4)
      (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h)) (h_2 : IShape.mk_ok (Shape.X LaneType.I32 (Dim.mk 4 h) h_1))
      (h_3 : Dim.mk_ok 16) (h_4 : Shape.X_ok LaneType.I8 (Dim.mk 16 h_3))
      (h_5 : IShape.mk_ok (Shape.X LaneType.I8 (Dim.mk 16 h_3) h_4))
      (h_6 : VExtTernOp.Jnn_Jnn.RELAXED_DOT_ADD_S_ok Jnn.I8 (Dim.mk 16 h_3) Jnn.I32 (Dim.mk 4 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 275) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VEXTTERNOP (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 h_3) h_4) h_5) (VExtTernOp.Jnn_Jnn.RELAXED_DOT_ADD_S h_6))
  | VUNOP_X_I64_2_ABS {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 192) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VUNOP (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) VUnOp.Jnn.ABS)
  | VUNOP_X_I64_2_NEG {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 193) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VUNOP (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) VUnOp.Jnn.NEG)
  | VTESTOP_X_I64_2_ALL_TRUE {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 195) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VTESTOP (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) VTestOp.Jnn.ALL_TRUE)
  | VBITMASK_X_I64_2 {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I64 (Dim.mk 2 h) h_1)) :
      Spec.Bu32 bs (BitVec.ofNat 32 196) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBITMASK (IShape.mk (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) h_2))
  | VCVTOP_X_I64_2_X_I32_4_EXTEND_LOW_S {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h))
      (h_2 : Dim.mk_ok 4) (h_3 : Shape.X_ok LaneType.I32 (Dim.mk 4 h_2))
      (h_4 : VCvtOp.Jnn_Jnn.EXTEND_ok Jnn.I32 (Dim.mk 4 h_2) Jnn.I64 (Dim.mk 2 h) HalfOp.LOW Sx.S) :
      Spec.Bu32 bs (BitVec.ofNat 32 199) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VCVTOP (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) (Shape.X LaneType.I32 (Dim.mk 4 h_2) h_3) (VCvtOp.Jnn_Jnn.EXTEND HalfOp.LOW Sx.S h_4))
  | VCVTOP_X_I64_2_X_I32_4_EXTEND_HIGH_S {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h))
      (h_2 : Dim.mk_ok 4) (h_3 : Shape.X_ok LaneType.I32 (Dim.mk 4 h_2))
      (h_4 : VCvtOp.Jnn_Jnn.EXTEND_ok Jnn.I32 (Dim.mk 4 h_2) Jnn.I64 (Dim.mk 2 h) HalfOp.HIGH Sx.S) :
      Spec.Bu32 bs (BitVec.ofNat 32 200) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VCVTOP (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) (Shape.X LaneType.I32 (Dim.mk 4 h_2) h_3) (VCvtOp.Jnn_Jnn.EXTEND HalfOp.HIGH Sx.S h_4))
  | VCVTOP_X_I64_2_X_I32_4_EXTEND_LOW_U {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h))
      (h_2 : Dim.mk_ok 4) (h_3 : Shape.X_ok LaneType.I32 (Dim.mk 4 h_2))
      (h_4 : VCvtOp.Jnn_Jnn.EXTEND_ok Jnn.I32 (Dim.mk 4 h_2) Jnn.I64 (Dim.mk 2 h) HalfOp.LOW Sx.U) :
      Spec.Bu32 bs (BitVec.ofNat 32 201) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VCVTOP (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) (Shape.X LaneType.I32 (Dim.mk 4 h_2) h_3) (VCvtOp.Jnn_Jnn.EXTEND HalfOp.LOW Sx.U h_4))
  | VCVTOP_X_I64_2_X_I32_4_EXTEND_HIGH_U {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h))
      (h_2 : Dim.mk_ok 4) (h_3 : Shape.X_ok LaneType.I32 (Dim.mk 4 h_2))
      (h_4 : VCvtOp.Jnn_Jnn.EXTEND_ok Jnn.I32 (Dim.mk 4 h_2) Jnn.I64 (Dim.mk 2 h) HalfOp.HIGH Sx.U) :
      Spec.Bu32 bs (BitVec.ofNat 32 202) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VCVTOP (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) (Shape.X LaneType.I32 (Dim.mk 4 h_2) h_3) (VCvtOp.Jnn_Jnn.EXTEND HalfOp.HIGH Sx.U h_4))
  | VSHIFTOP_X_I64_2_SHL {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I64 (Dim.mk 2 h) h_1)) :
      Spec.Bu32 bs (BitVec.ofNat 32 203) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VSHIFTOP (IShape.mk (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) h_2) VShiftOp.Jnn.SHL)
  | VSHIFTOP_X_I64_2_SHR_S {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I64 (Dim.mk 2 h) h_1)) :
      Spec.Bu32 bs (BitVec.ofNat 32 204) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VSHIFTOP (IShape.mk (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) h_2) (VShiftOp.Jnn.SHR Sx.S))
  | VSHIFTOP_X_I64_2_SHR_U {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I64 (Dim.mk 2 h) h_1)) :
      Spec.Bu32 bs (BitVec.ofNat 32 205) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VSHIFTOP (IShape.mk (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) h_2) (VShiftOp.Jnn.SHR Sx.U))
  | VBINOP_X_I64_2_ADD {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 206) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) VBinOp.Jnn.ADD)
  | VBINOP_X_I64_2_SUB {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 209) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) VBinOp.Jnn.SUB)
  | VBINOP_X_I64_2_MUL {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h))
      (h_2 : VBinOp.Jnn.MUL_ok Jnn.I64 (Dim.mk 2 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 213) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) (VBinOp.Jnn.MUL h_2))
  | VRELOP_X_I64_2_EQ {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 214) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VRELOP (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) VRelOp.Jnn.EQ)
  | VRELOP_X_I64_2_NE {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 215) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VRELOP (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) VRelOp.Jnn.NE)
  | VRELOP_X_I64_2_LT_S {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h))
      (h_2 : VRelOp.Jnn.LT_ok Jnn.I64 (Dim.mk 2 h) Sx.S) :
      Spec.Bu32 bs (BitVec.ofNat 32 216) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VRELOP (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) (VRelOp.Jnn.LT Sx.S h_2))
  | VRELOP_X_I64_2_GT_S {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h))
      (h_2 : VRelOp.Jnn.GT_ok Jnn.I64 (Dim.mk 2 h) Sx.S) :
      Spec.Bu32 bs (BitVec.ofNat 32 217) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VRELOP (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) (VRelOp.Jnn.GT Sx.S h_2))
  | VRELOP_X_I64_2_LE_S {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h))
      (h_2 : VRelOp.Jnn.LE_ok Jnn.I64 (Dim.mk 2 h) Sx.S) :
      Spec.Bu32 bs (BitVec.ofNat 32 218) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VRELOP (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) (VRelOp.Jnn.LE Sx.S h_2))
  | VRELOP_X_I64_2_GE_S {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h))
      (h_2 : VRelOp.Jnn.GE_ok Jnn.I64 (Dim.mk 2 h) Sx.S) :
      Spec.Bu32 bs (BitVec.ofNat 32 219) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VRELOP (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) (VRelOp.Jnn.GE Sx.S h_2))
  | VEXTBINOP_X_I64_2_X_I32_4_EXTMUL_LOW_S {bs : List Byte} (h : Dim.mk_ok 2)
      (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h)) (h_2 : IShape.mk_ok (Shape.X LaneType.I64 (Dim.mk 2 h) h_1))
      (h_3 : Dim.mk_ok 4) (h_4 : Shape.X_ok LaneType.I32 (Dim.mk 4 h_3))
      (h_5 : IShape.mk_ok (Shape.X LaneType.I32 (Dim.mk 4 h_3) h_4))
      (h_6 : VExtBinOp.Jnn_Jnn.EXTMUL_ok Jnn.I32 (Dim.mk 4 h_3) Jnn.I64 (Dim.mk 2 h) HalfOp.LOW Sx.S) :
      Spec.Bu32 bs (BitVec.ofNat 32 220) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VEXTBINOP (IShape.mk (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 h_3) h_4) h_5) (VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.LOW Sx.S h_6))
  | VEXTBINOP_X_I64_2_X_I32_4_EXTMUL_HIGH_S {bs : List Byte} (h : Dim.mk_ok 2)
      (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h)) (h_2 : IShape.mk_ok (Shape.X LaneType.I64 (Dim.mk 2 h) h_1))
      (h_3 : Dim.mk_ok 4) (h_4 : Shape.X_ok LaneType.I32 (Dim.mk 4 h_3))
      (h_5 : IShape.mk_ok (Shape.X LaneType.I32 (Dim.mk 4 h_3) h_4))
      (h_6 : VExtBinOp.Jnn_Jnn.EXTMUL_ok Jnn.I32 (Dim.mk 4 h_3) Jnn.I64 (Dim.mk 2 h) HalfOp.HIGH Sx.S) :
      Spec.Bu32 bs (BitVec.ofNat 32 221) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VEXTBINOP (IShape.mk (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 h_3) h_4) h_5) (VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.HIGH Sx.S h_6))
  | VEXTBINOP_X_I64_2_X_I32_4_EXTMUL_LOW_U {bs : List Byte} (h : Dim.mk_ok 2)
      (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h)) (h_2 : IShape.mk_ok (Shape.X LaneType.I64 (Dim.mk 2 h) h_1))
      (h_3 : Dim.mk_ok 4) (h_4 : Shape.X_ok LaneType.I32 (Dim.mk 4 h_3))
      (h_5 : IShape.mk_ok (Shape.X LaneType.I32 (Dim.mk 4 h_3) h_4))
      (h_6 : VExtBinOp.Jnn_Jnn.EXTMUL_ok Jnn.I32 (Dim.mk 4 h_3) Jnn.I64 (Dim.mk 2 h) HalfOp.LOW Sx.U) :
      Spec.Bu32 bs (BitVec.ofNat 32 222) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VEXTBINOP (IShape.mk (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 h_3) h_4) h_5) (VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.LOW Sx.U h_6))
  | VEXTBINOP_X_I64_2_X_I32_4_EXTMUL_HIGH_U {bs : List Byte} (h : Dim.mk_ok 2)
      (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h)) (h_2 : IShape.mk_ok (Shape.X LaneType.I64 (Dim.mk 2 h) h_1))
      (h_3 : Dim.mk_ok 4) (h_4 : Shape.X_ok LaneType.I32 (Dim.mk 4 h_3))
      (h_5 : IShape.mk_ok (Shape.X LaneType.I32 (Dim.mk 4 h_3) h_4))
      (h_6 : VExtBinOp.Jnn_Jnn.EXTMUL_ok Jnn.I32 (Dim.mk 4 h_3) Jnn.I64 (Dim.mk 2 h) HalfOp.HIGH Sx.U) :
      Spec.Bu32 bs (BitVec.ofNat 32 223) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VEXTBINOP (IShape.mk (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 h_3) h_4) h_5) (VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.HIGH Sx.U h_6))
  | VUNOP_X_F32_4_CEIL {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 103) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VUNOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VUnOp.Fnn.CEIL)
  | VUNOP_X_F32_4_FLOOR {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 104) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VUNOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VUnOp.Fnn.FLOOR)
  | VUNOP_X_F32_4_TRUNC {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 105) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VUNOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VUnOp.Fnn.TRUNC)
  | VUNOP_X_F32_4_NEAREST {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 106) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VUNOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VUnOp.Fnn.NEAREST)
  | VUNOP_X_F32_4_ABS {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 224) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VUNOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VUnOp.Fnn.ABS)
  | VUNOP_X_F32_4_NEG {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 225) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VUNOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VUnOp.Fnn.NEG)
  | VUNOP_X_F32_4_SQRT {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 227) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VUNOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VUnOp.Fnn.SQRT)
  | VBINOP_X_F32_4_ADD {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 228) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VBinOp.Fnn.ADD)
  | VBINOP_X_F32_4_SUB {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 229) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VBinOp.Fnn.SUB)
  | VBINOP_X_F32_4_MUL {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 230) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VBinOp.Fnn.MUL)
  | VBINOP_X_F32_4_DIV {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 231) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VBinOp.Fnn.DIV)
  | VBINOP_X_F32_4_MIN {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 232) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VBinOp.Fnn.MIN)
  | VBINOP_X_F32_4_MAX {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 233) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VBinOp.Fnn.MAX)
  | VBINOP_X_F32_4_PMIN {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 234) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VBinOp.Fnn.PMIN)
  | VBINOP_X_F32_4_PMAX {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 235) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VBinOp.Fnn.PMAX)
  | VBINOP_X_F32_4_RELAXED_MIN {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 269) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VBinOp.Fnn.RELAXED_MIN)
  | VBINOP_X_F32_4_RELAXED_MAX {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 270) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VBinOp.Fnn.RELAXED_MAX)
  | VTERNOP_X_F32_4_RELAXED_MADD {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 261) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VTERNOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VTernOp.Fnn.RELAXED_MADD)
  | VTERNOP_X_F32_4_RELAXED_NMADD {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 262) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VTERNOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VTernOp.Fnn.RELAXED_NMADD)
  | VUNOP_X_F64_2_CEIL {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 116) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VUNOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VUnOp.Fnn.CEIL)
  | VUNOP_X_F64_2_FLOOR {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 117) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VUNOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VUnOp.Fnn.FLOOR)
  | VUNOP_X_F64_2_TRUNC {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 122) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VUNOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VUnOp.Fnn.TRUNC)
  | VUNOP_X_F64_2_NEAREST {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 148) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VUNOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VUnOp.Fnn.NEAREST)
  | VUNOP_X_F64_2_ABS {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 236) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VUNOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VUnOp.Fnn.ABS)
  | VUNOP_X_F64_2_NEG {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 237) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VUNOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VUnOp.Fnn.NEG)
  | VUNOP_X_F64_2_SQRT {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 239) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VUNOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VUnOp.Fnn.SQRT)
  | VBINOP_X_F64_2_ADD {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 240) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VBinOp.Fnn.ADD)
  | VBINOP_X_F64_2_SUB {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 241) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VBinOp.Fnn.SUB)
  | VBINOP_X_F64_2_MUL {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 242) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VBinOp.Fnn.MUL)
  | VBINOP_X_F64_2_DIV {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 243) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VBinOp.Fnn.DIV)
  | VBINOP_X_F64_2_MIN {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 244) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VBinOp.Fnn.MIN)
  | VBINOP_X_F64_2_MAX {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 245) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VBinOp.Fnn.MAX)
  | VBINOP_X_F64_2_PMIN {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 246) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VBinOp.Fnn.PMIN)
  | VBINOP_X_F64_2_PMAX {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 247) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VBinOp.Fnn.PMAX)
  | VBINOP_X_F64_2_RELAXED_MIN {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 271) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VBinOp.Fnn.RELAXED_MIN)
  | VBINOP_X_F64_2_RELAXED_MAX {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 272) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VBINOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VBinOp.Fnn.RELAXED_MAX)
  | VTERNOP_X_F64_2_RELAXED_MADD {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 263) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VTERNOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VTernOp.Fnn.RELAXED_MADD)
  | VTERNOP_X_F64_2_RELAXED_NMADD {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 264) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VTERNOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VTernOp.Fnn.RELAXED_NMADD)
  | VTERNOP_X_I8_16_RELAXED_LANESELECT {bs : List Byte} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 265) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VTERNOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) VTernOp.Jnn.RELAXED_LANESELECT)
  | VTERNOP_X_I16_8_RELAXED_LANESELECT {bs : List Byte} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 266) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VTERNOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) VTernOp.Jnn.RELAXED_LANESELECT)
  | VTERNOP_X_I32_4_RELAXED_LANESELECT {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 267) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VTERNOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) VTernOp.Jnn.RELAXED_LANESELECT)
  | VTERNOP_X_I64_2_RELAXED_LANESELECT {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 268) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VTERNOP (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) VTernOp.Jnn.RELAXED_LANESELECT)
  | VCVTOP_X_F32_4_X_F64_2_DEMOTE_ZERO {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h))
      (h_2 : Dim.mk_ok 2) (h_3 : Shape.X_ok LaneType.F64 (Dim.mk 2 h_2))
      (h_4 : VCvtOp.Fnn_Fnn.DEMOTE_ok Fnn.F64 (Dim.mk 2 h_2) Fnn.F32 (Dim.mk 4 h) ZeroOp.ZERO) :
      Spec.Bu32 bs (BitVec.ofNat 32 94) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VCVTOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) (Shape.X LaneType.F64 (Dim.mk 2 h_2) h_3) (VCvtOp.Fnn_Fnn.DEMOTE ZeroOp.ZERO h_4))
  | VCVTOP_X_F64_2_X_F32_4_PROMOTE_LOW {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h))
      (h_2 : Dim.mk_ok 4) (h_3 : Shape.X_ok LaneType.F32 (Dim.mk 4 h_2))
      (h_4 : VCvtOp.Fnn_Fnn.PROMOTE_LOW_ok Fnn.F32 (Dim.mk 4 h_2) Fnn.F64 (Dim.mk 2 h)) :
      Spec.Bu32 bs (BitVec.ofNat 32 95) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VCVTOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) (Shape.X LaneType.F32 (Dim.mk 4 h_2) h_3) (VCvtOp.Fnn_Fnn.PROMOTE_LOW h_4))
  | VCVTOP_X_I32_4_X_F32_4_TRUNC_SAT_S {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : Shape.X_ok LaneType.F32 (Dim.mk 4 h))
      (h_3 : VCvtOp.Fnn_Inn.TRUNC_SAT_ok Fnn.F32 (Dim.mk 4 h) AddrType.I32 (Dim.mk 4 h) Sx.S none) :
      Spec.Bu32 bs (BitVec.ofNat 32 248) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VCVTOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (Shape.X LaneType.F32 (Dim.mk 4 h) h_2) (VCvtOp.Fnn_Inn.TRUNC_SAT Sx.S none h_3))
  | VCVTOP_X_I32_4_X_F32_4_TRUNC_SAT_U {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : Shape.X_ok LaneType.F32 (Dim.mk 4 h))
      (h_3 : VCvtOp.Fnn_Inn.TRUNC_SAT_ok Fnn.F32 (Dim.mk 4 h) AddrType.I32 (Dim.mk 4 h) Sx.U none) :
      Spec.Bu32 bs (BitVec.ofNat 32 249) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VCVTOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (Shape.X LaneType.F32 (Dim.mk 4 h) h_2) (VCvtOp.Fnn_Inn.TRUNC_SAT Sx.U none h_3))
  | VCVTOP_X_F32_4_X_I32_4_CONVERT_S {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h))
      (h_2 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_3 : VCvtOp.Jnn_Fnn.CONVERT_ok Jnn.I32 (Dim.mk 4 h) Fnn.F32 (Dim.mk 4 h) none Sx.S) :
      Spec.Bu32 bs (BitVec.ofNat 32 250) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VCVTOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) (Shape.X LaneType.I32 (Dim.mk 4 h) h_2) (VCvtOp.Jnn_Fnn.CONVERT none Sx.S h_3))
  | VCVTOP_X_F32_4_X_I32_4_CONVERT_U {bs : List Byte} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h))
      (h_2 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_3 : VCvtOp.Jnn_Fnn.CONVERT_ok Jnn.I32 (Dim.mk 4 h) Fnn.F32 (Dim.mk 4 h) none Sx.U) :
      Spec.Bu32 bs (BitVec.ofNat 32 251) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VCVTOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) (Shape.X LaneType.I32 (Dim.mk 4 h) h_2) (VCvtOp.Jnn_Fnn.CONVERT none Sx.U h_3))
  | VCVTOP_X_I32_4_X_F64_2_TRUNC_SAT_S_ZERO {bs : List Byte} (h : Dim.mk_ok 4)
      (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h)) (h_2 : Dim.mk_ok 2) (h_3 : Shape.X_ok LaneType.F64 (Dim.mk 2 h_2))
      (h_4 : VCvtOp.Fnn_Inn.TRUNC_SAT_ok Fnn.F64 (Dim.mk 2 h_2) AddrType.I32 (Dim.mk 4 h) Sx.S (some ZeroOp.ZERO)) :
      Spec.Bu32 bs (BitVec.ofNat 32 252) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VCVTOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (Shape.X LaneType.F64 (Dim.mk 2 h_2) h_3) (VCvtOp.Fnn_Inn.TRUNC_SAT Sx.S (some ZeroOp.ZERO) h_4))
  | VCVTOP_X_I32_4_X_F64_2_TRUNC_SAT_U_ZERO {bs : List Byte} (h : Dim.mk_ok 4)
      (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h)) (h_2 : Dim.mk_ok 2) (h_3 : Shape.X_ok LaneType.F64 (Dim.mk 2 h_2))
      (h_4 : VCvtOp.Fnn_Inn.TRUNC_SAT_ok Fnn.F64 (Dim.mk 2 h_2) AddrType.I32 (Dim.mk 4 h) Sx.U (some ZeroOp.ZERO)) :
      Spec.Bu32 bs (BitVec.ofNat 32 253) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VCVTOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (Shape.X LaneType.F64 (Dim.mk 2 h_2) h_3) (VCvtOp.Fnn_Inn.TRUNC_SAT Sx.U (some ZeroOp.ZERO) h_4))
  | VCVTOP_X_F64_2_X_I32_4_CONVERT_LOW_S {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h))
      (h_2 : Dim.mk_ok 4) (h_3 : Shape.X_ok LaneType.I32 (Dim.mk 4 h_2))
      (h_4 : VCvtOp.Jnn_Fnn.CONVERT_ok Jnn.I32 (Dim.mk 4 h_2) Fnn.F64 (Dim.mk 2 h) (some HalfOp.LOW) Sx.S) :
      Spec.Bu32 bs (BitVec.ofNat 32 254) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VCVTOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) (Shape.X LaneType.I32 (Dim.mk 4 h_2) h_3) (VCvtOp.Jnn_Fnn.CONVERT (some HalfOp.LOW) Sx.S h_4))
  | VCVTOP_X_F64_2_X_I32_4_CONVERT_LOW_U {bs : List Byte} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h))
      (h_2 : Dim.mk_ok 4) (h_3 : Shape.X_ok LaneType.I32 (Dim.mk 4 h_2))
      (h_4 : VCvtOp.Jnn_Fnn.CONVERT_ok Jnn.I32 (Dim.mk 4 h_2) Fnn.F64 (Dim.mk 2 h) (some HalfOp.LOW) Sx.U) :
      Spec.Bu32 bs (BitVec.ofNat 32 255) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VCVTOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) (Shape.X LaneType.I32 (Dim.mk 4 h_2) h_3) (VCvtOp.Jnn_Fnn.CONVERT (some HalfOp.LOW) Sx.U h_4))
  | VCVTOP_X_I32_4_X_F32_4_RELAXED_TRUNC_S {bs : List Byte} (h : Dim.mk_ok 4)
      (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h)) (h_2 : Shape.X_ok LaneType.F32 (Dim.mk 4 h))
      (h_3 : VCvtOp.Fnn_Inn.RELAXED_TRUNC_ok Fnn.F32 (Dim.mk 4 h) AddrType.I32 (Dim.mk 4 h) Sx.S none) :
      Spec.Bu32 bs (BitVec.ofNat 32 257) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VCVTOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (Shape.X LaneType.F32 (Dim.mk 4 h) h_2) (VCvtOp.Fnn_Inn.RELAXED_TRUNC Sx.S none h_3))
  | VCVTOP_X_I32_4_X_F32_4_RELAXED_TRUNC_U {bs : List Byte} (h : Dim.mk_ok 4)
      (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h)) (h_2 : Shape.X_ok LaneType.F32 (Dim.mk 4 h))
      (h_3 : VCvtOp.Fnn_Inn.RELAXED_TRUNC_ok Fnn.F32 (Dim.mk 4 h) AddrType.I32 (Dim.mk 4 h) Sx.U none) :
      Spec.Bu32 bs (BitVec.ofNat 32 258) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VCVTOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (Shape.X LaneType.F32 (Dim.mk 4 h) h_2) (VCvtOp.Fnn_Inn.RELAXED_TRUNC Sx.U none h_3))
  | VCVTOP_X_I32_4_X_F64_2_RELAXED_TRUNC_S_ZERO {bs : List Byte} (h : Dim.mk_ok 4)
      (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h)) (h_2 : Dim.mk_ok 2) (h_3 : Shape.X_ok LaneType.F64 (Dim.mk 2 h_2))
      (h_4 : VCvtOp.Fnn_Inn.RELAXED_TRUNC_ok Fnn.F64 (Dim.mk 2 h_2) AddrType.I32 (Dim.mk 4 h) Sx.S (some ZeroOp.ZERO)) :
      Spec.Bu32 bs (BitVec.ofNat 32 259) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VCVTOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (Shape.X LaneType.F64 (Dim.mk 2 h_2) h_3) (VCvtOp.Fnn_Inn.RELAXED_TRUNC Sx.S (some ZeroOp.ZERO) h_4))
  | VCVTOP_X_I32_4_X_F64_2_RELAXED_TRUNC_U_ZERO {bs : List Byte} (h : Dim.mk_ok 4)
      (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h)) (h_2 : Dim.mk_ok 2) (h_3 : Shape.X_ok LaneType.F64 (Dim.mk 2 h_2))
      (h_4 : VCvtOp.Fnn_Inn.RELAXED_TRUNC_ok Fnn.F64 (Dim.mk 2 h_2) AddrType.I32 (Dim.mk 4 h) Sx.U (some ZeroOp.ZERO)) :
      Spec.Bu32 bs (BitVec.ofNat 32 260) →
      Spec.Binstr ([0xFD] ++ bs) (Instr.VCVTOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (Shape.X LaneType.F64 (Dim.mk 2 h_2) h_3) (VCvtOp.Fnn_Inn.RELAXED_TRUNC Sx.U (some ZeroOp.ZERO) h_4))

/-- `Bexpr` -/
inductive Spec.Bexpr : List Byte → Expr → Prop where
  | mk {ins : List Instr} {bss : List (List Byte)} :
      ins.length = bss.length →
      (∀ in_ bs, (in_, bs) ∈ List.zip ins bss → Spec.Binstr bs in_) →
      Spec.Bexpr (bss.flatten ++ [0x0B]) ins

end Wasm
