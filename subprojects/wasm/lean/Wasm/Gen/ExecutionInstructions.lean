import Wasm.Gen.ExecutionTypes

/-!
Generated from `specification/wasm-latest/4.3-execution.instructions.spectec` of the WebAssembly specification. Do not edit.
-/

set_option linter.unusedVariables false

namespace Wasm

/-- `%;%|-%~>%` -/
inductive Spec.Rethrow : ExnAddr → Nat → List Instr → List Instr → Prop where
  | here {a : Addr} {k : Nat} {vals : List Val} {l : LabelIdx} {instrs : List Instr} :
      l.toNat = k →
      Spec.Rethrow a k (vals.map Val.toInstr ++ ([Instr.RETHROW l] ++ instrs)) (vals.map Val.toInstr ++ ([Instr.REF_EXN_ADDR a] ++ ([Instr.THROW_REF] ++ instrs)))
  | label {a : Addr} {k : Nat} {vals : List Val} {n : Nat} {instr_0s instrs instr_1s instr's : List Instr} :
      Spec.Rethrow a (k + 1) instrs instr's →
      Spec.Rethrow a k (vals.map Val.toInstr ++ ([Instr.LABEL n instr_0s instrs] ++ instr_1s)) (vals.map Val.toInstr ++ ([Instr.LABEL n instr_0s instr's] ++ instr_1s))
  | handler {a : Addr} {k : Nat} {vals : List Val} {n : Nat} {catchs : List Catch} {instrs instr_1s instr's : List Instr} :
      Spec.Rethrow a k instrs instr's →
      Spec.Rethrow a k (vals.map Val.toInstr ++ ([Instr.HANDLER n catchs instrs] ++ instr_1s)) (vals.map Val.toInstr ++ ([Instr.HANDLER n catchs instr's] ++ instr_1s))
  | legacy {a : Addr} {k : Nat} {vals : List Val} {n : Nat} {clauses : List Clause}
      {instrs instr_1s instr's : List Instr} :
      Spec.Rethrow a k instrs instr's →
      Spec.Rethrow a k (vals.map Val.toInstr ++ ([Instr.LEGACY n clauses instrs] ++ instr_1s)) (vals.map Val.toInstr ++ ([Instr.LEGACY n clauses instr's] ++ instr_1s))
  | delegate {a : Addr} {k : Nat} {vals : List Val} {n : Nat} {l : LabelIdx} {instrs instr_1s instr's : List Instr} :
      Spec.Rethrow a k instrs instr's →
      Spec.Rethrow a k (vals.map Val.toInstr ++ ([Instr.DELEGATE n l instrs] ++ instr_1s)) (vals.map Val.toInstr ++ ([Instr.DELEGATE n l instr's] ++ instr_1s))
  | caught {a : Addr} {k : Nat} {vals : List Val} {n : Nat} {a' : Addr} {instrs instr_1s instr's : List Instr} :
      Spec.Rethrow a k instrs instr's →
      Spec.Rethrow a k (vals.map Val.toInstr ++ ([Instr.CAUGHT n a' instrs] ++ instr_1s)) (vals.map Val.toInstr ++ ([Instr.CAUGHT n a' instr's] ++ instr_1s))

def Spec.aligned (i : Nat) (N : Nat) : Bool :=
  if N ≠ 0 ∧ (8 * i) % N = 0 then true
  else false

def Spec.storesize : (numtype : NumType) → StoreOp numtype → Option Nat
  | NumType.I32, StoreOp.Inn.mk (Sz.mk n h) h_1 => some n
  | NumType.I64, StoreOp.Inn.mk (Sz.mk n h) h_1 => some n
  | _, _ => none

def Spec.atomicsize : (numtype : NumType) → Option (StoreOp numtype) → Option Nat
  | nt, none => some (Spec.size nt)
  | nt, some storeop => Spec.storesize nt storeop

theorem Num__of_AddrType (addrtype : AddrType) : Num_ addrtype.toNumType = uN (Spec.size addrtype.toNumType) := by cases addrtype <;> rfl

theorem Num__of_NumType (numtype : NumType) : Num_ (Spec.lunpack numtype.toLaneType) = Num_ numtype := by cases numtype <;> rfl

theorem Lane__of_PackType (packtype : PackType) : Lane_ packtype.toLaneType = uN (Spec.psize packtype) := by cases packtype <;> rfl

theorem VTestOp_of_Jnn (v : Jnn) (v_2 : Dim) (h : Shape.X_ok v.toLaneType v_2) : VTestOp.Jnn v v_2 = VTestOp (Shape.X v.toLaneType v_2 h) := by cases v <;> rfl

theorem Lane__of_Jnn (v : Jnn) : Lane_ v.toLaneType = uN (Spec.lsize v.toLaneType) := by cases v <;> rfl

/-- Something before `br_on_null_addr` applies. -/
inductive Spec.Step_pure.before_br_on_null_addr : List Instr → Prop where
  | br_on_null_null {val : Val} {l : LabelIdx} :
      val = Val.REF_NULL_ADDR →
      Spec.Step_pure.before_br_on_null_addr [val.toInstr, Instr.BR_ON_NULL l]

/-- Something before `br_on_non_null_addr` applies. -/
inductive Spec.Step_pure.before_br_on_non_null_addr : List Instr → Prop where
  | br_on_non_null_null {val : Val} {l : LabelIdx} :
      val = Val.REF_NULL_ADDR →
      Spec.Step_pure.before_br_on_non_null_addr [val.toInstr, Instr.BR_ON_NON_NULL l]

/-- Something before `ref_is_null_false` applies. -/
inductive Spec.Step_pure.before_ref_is_null_false : List Instr → Prop where
  | ref_is_null_true {ref : Ref} :
      ref = Ref.REF_NULL_ADDR →
      Spec.Step_pure.before_ref_is_null_false [ref.toInstr, Instr.REF_IS_NULL]

/-- Something before `ref_as_non_null_addr` applies. -/
inductive Spec.Step_pure.before_ref_as_non_null_addr : List Instr → Prop where
  | ref_as_non_null_null {ref : Ref} :
      ref = Ref.REF_NULL_ADDR →
      Spec.Step_pure.before_ref_as_non_null_addr [ref.toInstr, Instr.REF_AS_NON_NULL]

/-- Something before `ref_eq_false` applies. -/
inductive Spec.Step_pure.before_ref_eq_false : List Instr → Prop where
  | ref_eq_true {ref_1 ref_2 : Ref} :
      ref_1 = ref_2 →
      Spec.Step_pure.before_ref_eq_false [ref_1.toInstr, ref_2.toInstr, Instr.REF_EQ]

/-- Something before `extern_convert_any_addr` applies. -/
inductive Spec.Step_pure.before_extern_convert_any_addr : List Instr → Prop where
  | extern_convert_any_null {ref : Ref} :
      ref = Ref.REF_NULL_ADDR →
      Spec.Step_pure.before_extern_convert_any_addr [ref.toInstr, Instr.EXTERN_CONVERT_ANY]

/-- `%~>%` -/
inductive Spec.Step_pure (P : Choices) : List Instr → List Instr → Prop where
  | unreachable :
      Spec.Step_pure P [Instr.UNREACHABLE] [Instr.TRAP]
  | nop :
      Spec.Step_pure P [Instr.NOP] []
  | drop {val : Val} :
      Spec.Step_pure P [val.toInstr, Instr.DROP] []
  | select_true {val_1 val_2 : Val} {c : Num_ NumType.I32} {ts? : Option (List ValType)} :
      c.toNat ≠ 0 →
      Spec.Step_pure P [val_1.toInstr, val_2.toInstr, Instr.CONST NumType.I32 c, Instr.SELECT ts?] [val_1.toInstr]
  | select_false {val_1 val_2 : Val} {c : Num_ NumType.I32} {ts? : Option (List ValType)} :
      c.toNat = 0 →
      Spec.Step_pure P [val_1.toInstr, val_2.toInstr, Instr.CONST NumType.I32 c, Instr.SELECT ts?] [val_2.toInstr]
  | if_true {c : Num_ NumType.I32} {bt : BlockType} {instr_1s instr_2s : List Instr} :
      c.toNat ≠ 0 →
      Spec.Step_pure P [Instr.CONST NumType.I32 c, Instr.IF_ELSE bt instr_1s instr_2s] [Instr.BLOCK bt instr_1s]
  | if_false {c : Num_ NumType.I32} {bt : BlockType} {instr_1s instr_2s : List Instr} :
      c.toNat = 0 →
      Spec.Step_pure P [Instr.CONST NumType.I32 c, Instr.IF_ELSE bt instr_1s instr_2s] [Instr.BLOCK bt instr_2s]
  | label_vals {n : Nat} {instrs : List Instr} {vals : List Val} :
      Spec.Step_pure P [Instr.LABEL n instrs (vals.map Val.toInstr)] (vals.map Val.toInstr)
  | br_label_zero {n : Nat} {instr's : List Instr} {val's vals : List Val} {l : LabelIdx} {instrs : List Instr} :
      vals.length = n →
      l.toNat = 0 →
      Spec.Step_pure P [Instr.LABEL n instr's (val's.map Val.toInstr ++ vals.map Val.toInstr ++ [Instr.BR l] ++ instrs)] (vals.map Val.toInstr ++ instr's)
  | br_label_succ {n : Nat} {instr's : List Instr} {vals : List Val} {l : LabelIdx} {instrs : List Instr} {c : uN 32} :
      l.toNat > 0 →
      1 ≤ l.toNat →
      uN.mk? 32 (l.toNat - 1) = some c →
      Spec.Step_pure P [Instr.LABEL n instr's (vals.map Val.toInstr ++ [Instr.BR l] ++ instrs)] (vals.map Val.toInstr ++ [Instr.BR c])
  | br_handler {n : Nat} {catchs : List Catch} {vals : List Val} {l : LabelIdx} {instrs : List Instr} :
      Spec.Step_pure P [Instr.HANDLER n catchs (vals.map Val.toInstr ++ [Instr.BR l] ++ instrs)] (vals.map Val.toInstr ++ [Instr.BR l])
  | br_legacy {n : Nat} {clauses : List Clause} {vals : List Val} {l : LabelIdx} {instrs : List Instr} :
      Spec.Step_pure P [Instr.LEGACY n clauses (vals.map Val.toInstr ++ [Instr.BR l] ++ instrs)] (vals.map Val.toInstr ++ [Instr.BR l])
  | br_delegate {n : Nat} {l' : LabelIdx} {vals : List Val} {l : LabelIdx} {instrs : List Instr} :
      Spec.Step_pure P [Instr.DELEGATE n l' (vals.map Val.toInstr ++ [Instr.BR l] ++ instrs)] (vals.map Val.toInstr ++ [Instr.BR l])
  | br_caught {n : Nat} {a : Addr} {vals : List Val} {l : LabelIdx} {instrs : List Instr} :
      Spec.Step_pure P [Instr.CAUGHT n a (vals.map Val.toInstr ++ [Instr.BR l] ++ instrs)] (vals.map Val.toInstr ++ [Instr.BR l])
  | br_if_true {c : Num_ NumType.I32} {l : LabelIdx} :
      c.toNat ≠ 0 →
      Spec.Step_pure P [Instr.CONST NumType.I32 c, Instr.BR_IF l] [Instr.BR l]
  | br_if_false {c : Num_ NumType.I32} {l : LabelIdx} :
      c.toNat = 0 →
      Spec.Step_pure P [Instr.CONST NumType.I32 c, Instr.BR_IF l] []
  | br_table_lt {i : Num_ NumType.I32} {ls : List LabelIdx} {l' labelidx : LabelIdx} :
      i.toNat < ls.length →
      ls[i.toNat]? = some labelidx →
      Spec.Step_pure P [Instr.CONST NumType.I32 i, Instr.BR_TABLE ls l'] [Instr.BR labelidx]
  | br_table_ge {i : Num_ NumType.I32} {ls : List LabelIdx} {l' : LabelIdx} :
      i.toNat ≥ ls.length →
      Spec.Step_pure P [Instr.CONST NumType.I32 i, Instr.BR_TABLE ls l'] [Instr.BR l']
  | br_on_null_null {val : Val} {l : LabelIdx} :
      val = Val.REF_NULL_ADDR →
      Spec.Step_pure P [val.toInstr, Instr.BR_ON_NULL l] [Instr.BR l]
  | br_on_null_addr {val : Val} {l : LabelIdx} :
      ¬ Spec.Step_pure.before_br_on_null_addr [val.toInstr, Instr.BR_ON_NULL l] →
      Spec.Step_pure P [val.toInstr, Instr.BR_ON_NULL l] [val.toInstr]
  | br_on_non_null_null {val : Val} {l : LabelIdx} :
      val = Val.REF_NULL_ADDR →
      Spec.Step_pure P [val.toInstr, Instr.BR_ON_NON_NULL l] []
  | br_on_non_null_addr {val : Val} {l : LabelIdx} :
      ¬ Spec.Step_pure.before_br_on_non_null_addr [val.toInstr, Instr.BR_ON_NON_NULL l] →
      Spec.Step_pure P [val.toInstr, Instr.BR_ON_NON_NULL l] [val.toInstr, Instr.BR l]
  | call_indirect {x : Idx} {yy : TypeUse} :
      Spec.Step_pure P [Instr.CALL_INDIRECT x yy] [Instr.TABLE_GET x, Instr.REF_CAST (RefType.REF (some Null.NULL) yy.toHeapType), Instr.CALL_REF yy]
  | return_call_indirect {x : Idx} {yy : TypeUse} :
      Spec.Step_pure P [Instr.RETURN_CALL_INDIRECT x yy] [Instr.TABLE_GET x, Instr.REF_CAST (RefType.REF (some Null.NULL) yy.toHeapType), Instr.RETURN_CALL_REF yy]
  | frame_vals {n : Nat} {f : Frame} {vals : List Val} :
      vals.length = n →
      Spec.Step_pure P [Instr.FRAME n f (vals.map Val.toInstr)] (vals.map Val.toInstr)
  | return_frame {n : Nat} {f : Frame} {val's vals : List Val} {instrs : List Instr} :
      vals.length = n →
      Spec.Step_pure P [Instr.FRAME n f (val's.map Val.toInstr ++ vals.map Val.toInstr ++ [Instr.RETURN] ++ instrs)] (vals.map Val.toInstr)
  | return_label {n : Nat} {instr's : List Instr} {vals : List Val} {instrs : List Instr} :
      Spec.Step_pure P [Instr.LABEL n instr's (vals.map Val.toInstr ++ [Instr.RETURN] ++ instrs)] (vals.map Val.toInstr ++ [Instr.RETURN])
  | return_handler {n : Nat} {catchs : List Catch} {vals : List Val} {instrs : List Instr} :
      Spec.Step_pure P [Instr.HANDLER n catchs (vals.map Val.toInstr ++ [Instr.RETURN] ++ instrs)] (vals.map Val.toInstr ++ [Instr.RETURN])
  | return_legacy {n : Nat} {clauses : List Clause} {vals : List Val} {instrs : List Instr} :
      Spec.Step_pure P [Instr.LEGACY n clauses (vals.map Val.toInstr ++ [Instr.RETURN] ++ instrs)] (vals.map Val.toInstr ++ [Instr.RETURN])
  | return_delegate {n : Nat} {l : LabelIdx} {vals : List Val} {instrs : List Instr} :
      Spec.Step_pure P [Instr.DELEGATE n l (vals.map Val.toInstr ++ [Instr.RETURN] ++ instrs)] (vals.map Val.toInstr ++ [Instr.RETURN])
  | return_caught {n : Nat} {a : Addr} {vals : List Val} {instrs : List Instr} :
      Spec.Step_pure P [Instr.CAUGHT n a (vals.map Val.toInstr ++ [Instr.RETURN] ++ instrs)] (vals.map Val.toInstr ++ [Instr.RETURN])
  | delegating_instrs {vals : List Val} {a : Addr} {k : Nat} {instrs : List Instr} :
      vals ≠ [] ∨ instrs ≠ [] →
      Spec.Step_pure P (vals.map Val.toInstr ++ ([Instr.REF_EXN_ADDR a] ++ ([Instr.DELEGATING k] ++ instrs))) [Instr.REF_EXN_ADDR a, Instr.DELEGATING k]
  | delegating_label_zero {n : Nat} {instr's : List Instr} {a : Addr} :
      Spec.Step_pure P [Instr.LABEL n instr's [Instr.REF_EXN_ADDR a, Instr.DELEGATING 0]] [Instr.REF_EXN_ADDR a, Instr.THROW_REF]
  | delegating_label_succ {n : Nat} {instr's : List Instr} {a : Addr} {k : Nat} :
      k > 0 →
      1 ≤ k →
      Spec.Step_pure P [Instr.LABEL n instr's [Instr.REF_EXN_ADDR a, Instr.DELEGATING k]] [Instr.REF_EXN_ADDR a, Instr.DELEGATING (k - 1)]
  | delegating_handler {n : Nat} {catchs : List Catch} {a : Addr} {k : Nat} :
      Spec.Step_pure P [Instr.HANDLER n catchs [Instr.REF_EXN_ADDR a, Instr.DELEGATING k]] [Instr.REF_EXN_ADDR a, Instr.DELEGATING k]
  | delegating_legacy {n : Nat} {clauses : List Clause} {a : Addr} {k : Nat} :
      Spec.Step_pure P [Instr.LEGACY n clauses [Instr.REF_EXN_ADDR a, Instr.DELEGATING k]] [Instr.REF_EXN_ADDR a, Instr.DELEGATING k]
  | delegating_delegate {n : Nat} {l : LabelIdx} {a : Addr} {k : Nat} :
      Spec.Step_pure P [Instr.DELEGATE n l [Instr.REF_EXN_ADDR a, Instr.DELEGATING k]] [Instr.REF_EXN_ADDR a, Instr.DELEGATING k]
  | delegating_caught {n : Nat} {a' a : Addr} {k : Nat} :
      Spec.Step_pure P [Instr.CAUGHT n a' [Instr.REF_EXN_ADDR a, Instr.DELEGATING k]] [Instr.REF_EXN_ADDR a, Instr.DELEGATING k]
  | rethrow {n : Nat} {a : Addr} {instrs instr's : List Instr} :
      Spec.Rethrow a 0 instrs instr's →
      Spec.Step_pure P [Instr.CAUGHT n a instrs] [Instr.CAUGHT n a instr's]
  | legacy_vals {n : Nat} {clauses : List Clause} {vals : List Val} :
      Spec.Step_pure P [Instr.LEGACY n clauses (vals.map Val.toInstr)] (vals.map Val.toInstr)
  | delegate_vals {n : Nat} {l : LabelIdx} {vals : List Val} :
      Spec.Step_pure P [Instr.DELEGATE n l (vals.map Val.toInstr)] (vals.map Val.toInstr)
  | caught_vals {n : Nat} {a : Addr} {vals : List Val} :
      Spec.Step_pure P [Instr.CAUGHT n a (vals.map Val.toInstr)] (vals.map Val.toInstr)
  | trap_legacy {n : Nat} {clauses : List Clause} :
      Spec.Step_pure P [Instr.LEGACY n clauses [Instr.TRAP]] [Instr.TRAP]
  | trap_delegate {n : Nat} {l : LabelIdx} :
      Spec.Step_pure P [Instr.DELEGATE n l [Instr.TRAP]] [Instr.TRAP]
  | trap_caught {n : Nat} {a : Addr} :
      Spec.Step_pure P [Instr.CAUGHT n a [Instr.TRAP]] [Instr.TRAP]
  | handler_vals {n : Nat} {catchs : List Catch} {vals : List Val} :
      Spec.Step_pure P [Instr.HANDLER n catchs (vals.map Val.toInstr)] (vals.map Val.toInstr)
  | trap_instrs {vals : List Val} {instrs : List Instr} :
      vals ≠ [] ∨ instrs ≠ [] →
      Spec.Step_pure P (vals.map Val.toInstr ++ ([Instr.TRAP] ++ instrs)) [Instr.TRAP]
  | trap_label {n : Nat} {instr's : List Instr} :
      Spec.Step_pure P [Instr.LABEL n instr's [Instr.TRAP]] [Instr.TRAP]
  | trap_handler {n : Nat} {catchs : List Catch} :
      Spec.Step_pure P [Instr.HANDLER n catchs [Instr.TRAP]] [Instr.TRAP]
  | trap_frame {n : Nat} {f : Frame} :
      Spec.Step_pure P [Instr.FRAME n f [Instr.TRAP]] [Instr.TRAP]
  | local_tee {val : Val} {x : Idx} :
      Spec.Step_pure P [val.toInstr, Instr.LOCAL_TEE x] [val.toInstr, val.toInstr, Instr.LOCAL_SET x]
  | ref_i31 {i : Num_ NumType.I32} :
      Spec.Step_pure P [Instr.CONST NumType.I32 i, Instr.REF_I31] [Instr.REF_I31_NUM (Spec.wrap__ 32 31 i)]
  | ref_is_null_true {ref : Ref} :
      ref = Ref.REF_NULL_ADDR →
      Spec.Step_pure P [ref.toInstr, Instr.REF_IS_NULL] [Instr.CONST NumType.I32 (BitVec.ofNat 32 1)]
  | ref_is_null_false {ref : Ref} :
      ¬ Spec.Step_pure.before_ref_is_null_false [ref.toInstr, Instr.REF_IS_NULL] →
      Spec.Step_pure P [ref.toInstr, Instr.REF_IS_NULL] [Instr.CONST NumType.I32 (BitVec.ofNat 32 0)]
  | ref_as_non_null_null {ref : Ref} :
      ref = Ref.REF_NULL_ADDR →
      Spec.Step_pure P [ref.toInstr, Instr.REF_AS_NON_NULL] [Instr.TRAP]
  | ref_as_non_null_addr {ref : Ref} :
      ¬ Spec.Step_pure.before_ref_as_non_null_addr [ref.toInstr, Instr.REF_AS_NON_NULL] →
      Spec.Step_pure P [ref.toInstr, Instr.REF_AS_NON_NULL] [ref.toInstr]
  | ref_eq_true {ref_1 ref_2 : Ref} :
      ref_1 = ref_2 →
      Spec.Step_pure P [ref_1.toInstr, ref_2.toInstr, Instr.REF_EQ] [Instr.CONST NumType.I32 (BitVec.ofNat 32 1)]
  | ref_eq_false {ref_1 ref_2 : Ref} :
      ¬ Spec.Step_pure.before_ref_eq_false [ref_1.toInstr, ref_2.toInstr, Instr.REF_EQ] →
      Spec.Step_pure P [ref_1.toInstr, ref_2.toInstr, Instr.REF_EQ] [Instr.CONST NumType.I32 (BitVec.ofNat 32 0)]
  | i31_get_null {sx : Sx} :
      Spec.Step_pure P [Instr.REF_NULL_ADDR, Instr.I31_GET sx] [Instr.TRAP]
  | i31_get_num {i : U31} {sx : Sx} {i_1 : iN 32} :
      Spec.extend__ 31 32 sx i = some i_1 →
      Spec.Step_pure P [Instr.REF_I31_NUM i, Instr.I31_GET sx] [Instr.CONST NumType.I32 i_1]
  | array_new {val : Val} {n : uN 32} {x : Idx} :
      Spec.Step_pure P [val.toInstr, Instr.CONST NumType.I32 n, Instr.ARRAY_NEW x] (List.replicate n.toNat val.toInstr ++ [Instr.ARRAY_NEW_FIXED x n])
  | extern_convert_any_null {ref : Ref} :
      ref = Ref.REF_NULL_ADDR →
      Spec.Step_pure P [ref.toInstr, Instr.EXTERN_CONVERT_ANY] [Instr.REF_NULL_ADDR]
  | extern_convert_any_addr {ref : Ref} :
      ¬ Spec.Step_pure.before_extern_convert_any_addr [ref.toInstr, Instr.EXTERN_CONVERT_ANY] →
      Spec.Step_pure P [ref.toInstr, Instr.EXTERN_CONVERT_ANY] [Instr.REF_EXTERN ref]
  | any_convert_extern_null :
      Spec.Step_pure P [Instr.REF_NULL_ADDR, Instr.ANY_CONVERT_EXTERN] [Instr.REF_NULL_ADDR]
  | any_convert_extern_addr {ref : Ref} :
      Spec.Step_pure P [Instr.REF_EXTERN ref, Instr.ANY_CONVERT_EXTERN] [ref.toInstr]
  | unop_val {nt : NumType} {c_1 : Num_ nt} {unop : UnOp nt} {c : Num_ nt} {nums : List (Num_ nt)} :
      Spec.unop_ P nt unop c_1 = some nums →
      c ∈ nums →
      Spec.Step_pure P [Instr.CONST nt c_1, Instr.UNOP nt unop] [Instr.CONST nt c]
  | unop_trap {nt : NumType} {c_1 : Num_ nt} {unop : UnOp nt} :
      Spec.unop_ P nt unop c_1 = some [] →
      Spec.Step_pure P [Instr.CONST nt c_1, Instr.UNOP nt unop] [Instr.TRAP]
  | binop_val {nt : NumType} {c_1 c_2 : Num_ nt} {binop : BinOp nt} {c : Num_ nt} {nums : List (Num_ nt)} :
      Spec.binop_ P nt binop c_1 c_2 = some nums →
      c ∈ nums →
      Spec.Step_pure P [Instr.CONST nt c_1, Instr.CONST nt c_2, Instr.BINOP nt binop] [Instr.CONST nt c]
  | binop_trap {nt : NumType} {c_1 c_2 : Num_ nt} {binop : BinOp nt} :
      Spec.binop_ P nt binop c_1 c_2 = some [] →
      Spec.Step_pure P [Instr.CONST nt c_1, Instr.CONST nt c_2, Instr.BINOP nt binop] [Instr.TRAP]
  | testop {nt : NumType} {c_1 : Num_ nt} {testop : TestOp nt} {c : Num_ NumType.I32} :
      Spec.testop_ nt testop c_1 = some c →
      Spec.Step_pure P [Instr.CONST nt c_1, Instr.TESTOP nt testop] [Instr.CONST NumType.I32 c]
  | relop {nt : NumType} {c_1 c_2 : Num_ nt} {relop : RelOp nt} {c : Num_ NumType.I32} :
      Spec.relop_ nt relop c_1 c_2 = some c →
      Spec.Step_pure P [Instr.CONST nt c_1, Instr.CONST nt c_2, Instr.RELOP nt relop] [Instr.CONST NumType.I32 c]
  | wideop {nt : NumType} {c_1 c_2 c_3 c_4 : Num_ nt} {wideop_nt : Wideop_ nt} {c_5 c_6 : Num_ nt} :
      Spec.wideop__ nt wideop_nt c_1 c_2 c_3 c_4 = some (c_5, c_6) →
      Spec.Step_pure P [Instr.CONST nt c_1, Instr.CONST nt c_2, Instr.CONST nt c_3, Instr.CONST nt c_4, Instr.WIDEOP nt wideop_nt] [Instr.CONST nt c_5, Instr.CONST nt c_6]
  | extwideop {nt : NumType} {c_1 c_2 : Num_ nt} {extwideop_nt : ExtWideop_ nt} {c_5 c_6 : Num_ nt} :
      Spec.extwideop__ nt extwideop_nt c_1 c_2 = some (c_5, c_6) →
      Spec.Step_pure P [Instr.CONST nt c_1, Instr.CONST nt c_2, Instr.EXTWIDEOP nt extwideop_nt] [Instr.CONST nt c_5, Instr.CONST nt c_6]
  | cvtop_val {nt_1 : NumType} {c_1 : Num_ nt_1} {nt_2 : NumType} {cvtop : CvtOp nt_1 nt_2} {c : Num_ nt_2}
      {nums : List (Num_ nt_2)} :
      Spec.cvtop__ P nt_1 nt_2 cvtop c_1 = some nums →
      c ∈ nums →
      Spec.Step_pure P [Instr.CONST nt_1 c_1, Instr.CVTOP nt_2 nt_1 cvtop] [Instr.CONST nt_2 c]
  | cvtop_trap {nt_1 : NumType} {c_1 : Num_ nt_1} {nt_2 : NumType} {cvtop : CvtOp nt_1 nt_2} :
      Spec.cvtop__ P nt_1 nt_2 cvtop c_1 = some [] →
      Spec.Step_pure P [Instr.CONST nt_1 c_1, Instr.CVTOP nt_2 nt_1 cvtop] [Instr.TRAP]
  | vvunop {c_1 : Vec_ VecType.V128} {vvunop : VVUnOp} {c : Vec_ VecType.V128} {vecs : List (Vec_ VecType.V128)} :
      Spec.vvunop_ VecType.V128 vvunop c_1 = some vecs →
      c ∈ vecs →
      Spec.Step_pure P [Instr.VCONST VecType.V128 c_1, Instr.VVUNOP VecType.V128 vvunop] [Instr.VCONST VecType.V128 c]
  | vvbinop {c_1 c_2 : Vec_ VecType.V128} {vvbinop : VVBinOp} {c : Vec_ VecType.V128} {vecs : List (Vec_ VecType.V128)} :
      Spec.vvbinop_ VecType.V128 vvbinop c_1 c_2 = some vecs →
      c ∈ vecs →
      Spec.Step_pure P [Instr.VCONST VecType.V128 c_1, Instr.VCONST VecType.V128 c_2, Instr.VVBINOP VecType.V128 vvbinop] [Instr.VCONST VecType.V128 c]
  | vvternop {c_1 c_2 c_3 : Vec_ VecType.V128} {vvternop : VVTernOp} {c : Vec_ VecType.V128}
      {vecs : List (Vec_ VecType.V128)} :
      Spec.vvternop_ VecType.V128 vvternop c_1 c_2 c_3 = some vecs →
      c ∈ vecs →
      Spec.Step_pure P [Instr.VCONST VecType.V128 c_1, Instr.VCONST VecType.V128 c_2, Instr.VCONST VecType.V128 c_3, Instr.VVTERNOP VecType.V128 vvternop] [Instr.VCONST VecType.V128 c]
  | vvtestop {c_1 : Vec_ VecType.V128} {c : Num_ NumType.I32} :
      c = Spec.inez_ (Spec.vsize VecType.V128) c_1 →
      Spec.Step_pure P [Instr.VCONST VecType.V128 c_1, Instr.VVTESTOP VecType.V128 VVTestOp.ANY_TRUE] [Instr.CONST NumType.I32 c]
  | vunop_val {c_1 : Vec_ VecType.V128} {sh : Shape} {vunop : VUnOp sh} {c : Vec_ VecType.V128}
      {vecs : List (Vec_ VecType.V128)} :
      Spec.vunop_ P sh vunop c_1 = some vecs →
      c ∈ vecs →
      Spec.Step_pure P [Instr.VCONST VecType.V128 c_1, Instr.VUNOP sh vunop] [Instr.VCONST VecType.V128 c]
  | vunop_trap {c_1 : Vec_ VecType.V128} {sh : Shape} {vunop : VUnOp sh} :
      Spec.vunop_ P sh vunop c_1 = some [] →
      Spec.Step_pure P [Instr.VCONST VecType.V128 c_1, Instr.VUNOP sh vunop] [Instr.TRAP]
  | vbinop_val {c_1 c_2 : Vec_ VecType.V128} {sh : Shape} {vbinop : VBinOp sh} {c : Vec_ VecType.V128}
      {vecs : List (Vec_ VecType.V128)} :
      Spec.vbinop_ P sh vbinop c_1 c_2 = some vecs →
      c ∈ vecs →
      Spec.Step_pure P [Instr.VCONST VecType.V128 c_1, Instr.VCONST VecType.V128 c_2, Instr.VBINOP sh vbinop] [Instr.VCONST VecType.V128 c]
  | vbinop_trap {c_1 c_2 : Vec_ VecType.V128} {sh : Shape} {vbinop : VBinOp sh} :
      Spec.vbinop_ P sh vbinop c_1 c_2 = some [] →
      Spec.Step_pure P [Instr.VCONST VecType.V128 c_1, Instr.VCONST VecType.V128 c_2, Instr.VBINOP sh vbinop] [Instr.TRAP]
  | vternop_val {c_1 c_2 c_3 : Vec_ VecType.V128} {sh : Shape} {vternop : VTernOp sh} {c : Vec_ VecType.V128}
      {vecs : List (Vec_ VecType.V128)} :
      Spec.vternop_ P sh vternop c_1 c_2 c_3 = some vecs →
      c ∈ vecs →
      Spec.Step_pure P [Instr.VCONST VecType.V128 c_1, Instr.VCONST VecType.V128 c_2, Instr.VCONST VecType.V128 c_3, Instr.VTERNOP sh vternop] [Instr.VCONST VecType.V128 c]
  | vternop_trap {c_1 c_2 c_3 : Vec_ VecType.V128} {sh : Shape} {vternop : VTernOp sh} :
      Spec.vternop_ P sh vternop c_1 c_2 c_3 = some [] →
      Spec.Step_pure P [Instr.VCONST VecType.V128 c_1, Instr.VCONST VecType.V128 c_2, Instr.VCONST VecType.V128 c_3, Instr.VTERNOP sh vternop] [Instr.TRAP]
  | vtestop {c_1 : Vec_ VecType.V128} {jnn : Jnn} {M : Dim} {c : Num_ NumType.I32} (h : Shape.X_ok jnn.toLaneType M)
      {is : List (Lane_ (Spec.lanetype (Shape.X jnn.toLaneType M h)))} :
      Spec.lanes_ (Shape.X jnn.toLaneType M h) c_1 = some is →
      c.toNat = Spec.prod (is.map fun i => (Spec.inez_ (Spec.jsizenn jnn) (cast (Lane__of_Jnn jnn) i)).toNat) →
      Spec.Step_pure P [Instr.VCONST VecType.V128 c_1, Instr.VTESTOP (Shape.X jnn.toLaneType M h) (cast (VTestOp_of_Jnn jnn M h) VTestOp.Jnn.ALL_TRUE)] [Instr.CONST NumType.I32 c]
  | vrelop {c_1 c_2 : Vec_ VecType.V128} {sh : Shape} {vrelop : VRelOp sh} {c : Vec_ VecType.V128} :
      Spec.vrelop_ sh vrelop c_1 c_2 = some c →
      Spec.Step_pure P [Instr.VCONST VecType.V128 c_1, Instr.VCONST VecType.V128 c_2, Instr.VRELOP sh vrelop] [Instr.VCONST VecType.V128 c]
  | vshiftop {c_1 : Vec_ VecType.V128} {i : Num_ NumType.I32} {sh : IShape} {vshiftop : VShiftOp sh}
      {c : Vec_ VecType.V128} :
      Spec.vshiftop_ sh vshiftop c_1 i = some c →
      Spec.Step_pure P [Instr.VCONST VecType.V128 c_1, Instr.CONST NumType.I32 i, Instr.VSHIFTOP sh vshiftop] [Instr.VCONST VecType.V128 c]
  | vbitmask {c_1 : Vec_ VecType.V128} {sh : IShape} {c : Num_ NumType.I32} :
      Spec.vbitmaskop_ sh c_1 = some c →
      Spec.Step_pure P [Instr.VCONST VecType.V128 c_1, Instr.VBITMASK sh] [Instr.CONST NumType.I32 c]
  | vswizzlop {c_1 c_2 : Vec_ VecType.V128} {sh : BShape} {swizzlop : VSwizzleOp sh} {c : Vec_ VecType.V128} :
      Spec.vswizzlop_ P sh swizzlop c_1 c_2 = some c →
      Spec.Step_pure P [Instr.VCONST VecType.V128 c_1, Instr.VCONST VecType.V128 c_2, Instr.VSWIZZLOP sh swizzlop] [Instr.VCONST VecType.V128 c]
  | vshuffle {c_1 c_2 : Vec_ VecType.V128} {sh : BShape} {is : List LaneIdx} {c : Vec_ VecType.V128}
      (h : Instr.VSHUFFLE_ok sh is) :
      Spec.vshufflop_ sh is c_1 c_2 = some c →
      Spec.Step_pure P [Instr.VCONST VecType.V128 c_1, Instr.VCONST VecType.V128 c_2, Instr.VSHUFFLE sh is h] [Instr.VCONST VecType.V128 c]
  | vsplat {lnn : Lnn} {c_1 : Num_ (Spec.lunpack lnn)} {M : Dim} {c : Vec_ VecType.V128} (h : Shape.X_ok lnn M) :
      Spec.inv_lanes_ (Shape.X lnn M h) (List.replicate M.i (Spec.lpacknum_ lnn c_1)) = some c →
      Spec.Step_pure P [Instr.CONST (Spec.lunpack lnn) c_1, Instr.VSPLAT (Shape.X lnn M h)] [Instr.VCONST VecType.V128 c]
  | vextract_lane_num {c_1 : Vec_ VecType.V128} {nt : NumType} {M : Dim} {i : LaneIdx} {c_2 : Num_ nt}
      (h : Shape.X_ok nt.toLaneType M) (h_1 : Instr.VEXTRACT_LANE_ok (Shape.X nt.toLaneType M h) none i)
      {lanes : List (Lane_ (Spec.lanetype (Shape.X nt.toLaneType M h)))}
      {lane : Lane_ (Spec.lanetype (Shape.X nt.toLaneType M h))} {num : Num_ (Spec.lunpack nt.toLaneType)} :
      Spec.lanes_ (Shape.X nt.toLaneType M h) c_1 = some lanes →
      lanes[i.toNat]? = some lane →
      Spec.lunpacknum_ nt.toLaneType lane = some num →
      c_2 = cast (Num__of_NumType nt) num →
      Spec.Step_pure P [Instr.VCONST VecType.V128 c_1, Instr.VEXTRACT_LANE (Shape.X nt.toLaneType M h) none i h_1] [Instr.CONST nt c_2]
  | vextract_lane_pack {c_1 : Vec_ VecType.V128} {pt : PackType} {M : Dim} {sx : Sx} {i : LaneIdx}
      {c_2 : Num_ NumType.I32} (h : Shape.X_ok pt.toLaneType M)
      (h_1 : Instr.VEXTRACT_LANE_ok (Shape.X pt.toLaneType M h) (some sx) i)
      {lanes : List (Lane_ (Spec.lanetype (Shape.X pt.toLaneType M h)))}
      {lane : Lane_ (Spec.lanetype (Shape.X pt.toLaneType M h))} :
      Spec.lanes_ (Shape.X pt.toLaneType M h) c_1 = some lanes →
      lanes[i.toNat]? = some lane →
      Spec.extend__ (Spec.psize pt) 32 sx (cast (Lane__of_PackType pt) lane) = some c_2 →
      Spec.Step_pure P [Instr.VCONST VecType.V128 c_1, Instr.VEXTRACT_LANE (Shape.X pt.toLaneType M h) (some sx) i h_1] [Instr.CONST NumType.I32 c_2]
  | vreplace_lane {c_1 : Vec_ VecType.V128} {lnn : Lnn} {c_2 : Num_ (Spec.lunpack lnn)} {M : Dim} {i : LaneIdx}
      {c : Vec_ VecType.V128} (h : Shape.X_ok lnn M) {lanes : List (Lane_ (Spec.lanetype (Shape.X lnn M h)))} :
      Spec.lanes_ (Shape.X lnn M h) c_1 = some lanes →
      i.toNat < lanes.length →
      Spec.inv_lanes_ (Shape.X lnn M h) (lanes.set i.toNat (Spec.lpacknum_ lnn c_2)) = some c →
      Spec.Step_pure P [Instr.VCONST VecType.V128 c_1, Instr.CONST (Spec.lunpack lnn) c_2, Instr.VREPLACE_LANE (Shape.X lnn M h) i] [Instr.VCONST VecType.V128 c]
  | vextunop {c_1 : Vec_ VecType.V128} {sh_2 sh_1 : IShape} {vextunop : VExtUnOp sh_1 sh_2} {c : Vec_ VecType.V128} :
      Spec.vextunop__ sh_1 sh_2 vextunop c_1 = some c →
      Spec.Step_pure P [Instr.VCONST VecType.V128 c_1, Instr.VEXTUNOP sh_2 sh_1 vextunop] [Instr.VCONST VecType.V128 c]
  | vextbinop {c_1 c_2 : Vec_ VecType.V128} {sh_2 sh_1 : IShape} {vextbinop : VExtBinOp sh_1 sh_2}
      {c : Vec_ VecType.V128} :
      Spec.vextbinop__ P sh_1 sh_2 vextbinop c_1 c_2 = some c →
      Spec.Step_pure P [Instr.VCONST VecType.V128 c_1, Instr.VCONST VecType.V128 c_2, Instr.VEXTBINOP sh_2 sh_1 vextbinop] [Instr.VCONST VecType.V128 c]
  | vextternop {c_1 c_2 c_3 : Vec_ VecType.V128} {sh_2 sh_1 : IShape} {vextternop : VExtTernOp sh_1 sh_2}
      {c vec : Vec_ VecType.V128} :
      Spec.vextternop__ P sh_1 sh_2 vextternop c_1 c_2 c_3 vec →
      vec = c →
      Spec.Step_pure P [Instr.VCONST VecType.V128 c_1, Instr.VCONST VecType.V128 c_2, Instr.VCONST VecType.V128 c_3, Instr.VEXTTERNOP sh_2 sh_1 vextternop] [Instr.VCONST VecType.V128 c]
  | vnarrow {c_1 c_2 : Vec_ VecType.V128} {sh_2 sh_1 : IShape} {sx : Sx} {c : Vec_ VecType.V128}
      (h : Instr.VNARROW_ok sh_2 sh_1 sx) :
      Spec.vnarrowop__ sh_1.shape sh_2.shape sx c_1 c_2 = some c →
      Spec.Step_pure P [Instr.VCONST VecType.V128 c_1, Instr.VCONST VecType.V128 c_2, Instr.VNARROW sh_2 sh_1 sx h] [Instr.VCONST VecType.V128 c]
  | vcvtop {c_1 : Vec_ VecType.V128} {sh_2 sh_1 : Shape} {vcvtop : VCvtOp sh_1 sh_2} {c vec : Vec_ VecType.V128} :
      Spec.vcvtop__ P sh_1 sh_2 vcvtop c_1 vec →
      c = vec →
      Spec.Step_pure P [Instr.VCONST VecType.V128 c_1, Instr.VCVTOP sh_2 sh_1 vcvtop] [Instr.VCONST VecType.V128 c]
  | atomic_unaligned_load {at_ : AddrType} {i : Num_ at_.toNumType} {inn : Inn}
      {storeop? : Option (StoreOp inn.toNumType)} {x : Idx} {ao : MemArg} {n : Nat} :
      Spec.atomicsize inn.toNumType storeop? = some n →
      ¬ Spec.aligned ((cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat) n = true →
      Spec.Step_pure P [Instr.CONST at_.toNumType i, Instr.ATOMIC_LOAD inn.toNumType storeop? x ao] [Instr.TRAP]
  | atomic_unaligned_store {at_ : AddrType} {i : Num_ at_.toNumType} {inn : Inn} {c : Num_ inn.toNumType}
      {storeop? : Option (StoreOp inn.toNumType)} {x : Idx} {ao : MemArg} {n : Nat} :
      Spec.atomicsize inn.toNumType storeop? = some n →
      ¬ Spec.aligned ((cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat) n = true →
      Spec.Step_pure P [Instr.CONST at_.toNumType i, Instr.CONST inn.toNumType c, Instr.ATOMIC_STORE inn.toNumType storeop? x ao] [Instr.TRAP]
  | atomic_unaligned_rmw {at_ : AddrType} {i : Num_ at_.toNumType} {inn : Inn} {c : Num_ inn.toNumType}
      {storeop? : Option (StoreOp inn.toNumType)} {atop : Atop} {x : Idx} {ao : MemArg} {n : Nat} :
      Spec.atomicsize inn.toNumType storeop? = some n →
      ¬ Spec.aligned ((cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat) n = true →
      Spec.Step_pure P [Instr.CONST at_.toNumType i, Instr.CONST inn.toNumType c, Instr.ATOMIC_RMW inn.toNumType storeop? atop x ao] [Instr.TRAP]
  | atomic_unaligned_cmpxchg {at_ : AddrType} {i : Num_ at_.toNumType} {inn : Inn} {c_1 c_2 : Num_ inn.toNumType}
      {storeop? : Option (StoreOp inn.toNumType)} {x : Idx} {ao : MemArg} {n : Nat} :
      Spec.atomicsize inn.toNumType storeop? = some n →
      ¬ Spec.aligned ((cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat) n = true →
      Spec.Step_pure P [Instr.CONST at_.toNumType i, Instr.CONST inn.toNumType c_1, Instr.CONST inn.toNumType c_2, Instr.ATOMIC_CMPXCHG inn.toNumType storeop? x ao] [Instr.TRAP]
  | atomic_unaligned_notify {at_ : AddrType} {i : Num_ at_.toNumType} {k : Num_ NumType.I32} {x : Idx} {ao : MemArg} :
      ¬ Spec.aligned ((cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat) 32 = true →
      Spec.Step_pure P [Instr.CONST at_.toNumType i, Instr.CONST NumType.I32 k, Instr.MEMORY_NOTIFY x ao] [Instr.TRAP]
  | atomic_unaligned_wait {at_ : AddrType} {i : Num_ at_.toNumType} {inn : Inn} {c : Num_ inn.toNumType}
      {k : Num_ NumType.I64} {x : Idx} {ao : MemArg} :
      ¬ Spec.aligned ((cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat) (Spec.size inn.toNumType) = true →
      Spec.Step_pure P [Instr.CONST at_.toNumType i, Instr.CONST inn.toNumType c, Instr.CONST NumType.I64 k, Instr.MEMORY_WAIT inn.toNumType x ao] [Instr.TRAP]

def Spec.blocktype_ : State → BlockType → Option InstrType
  | z, BlockType.IDX x => do
    let deftype ← Spec.type z x
    let subtype ← Spec.unrolldt deftype
    let (SubType.SUB final? typeuses (CompType.FUNC t_1s t_2s)) := subtype | none
    some (InstrType.mk t_1s [] t_2s)
  | z, BlockType.RESULT t? => some (InstrType.mk [] [] t?.toList)

theorem Num__of_AddrType_2 (addrtype : AddrType) : uN (Spec.size addrtype.toNumType) = Num_ addrtype.toNumType := by cases addrtype <;> rfl

theorem Num__of_Inn (v : Inn) : uN (Spec.size v.toNumType) = Num_ v.toNumType := by cases v <;> rfl

theorem Lane__of_Jnn_2 (v : Jnn) : List (uN (Spec.lsize v.toLaneType)) = List (Lane_ v.toLaneType) := by cases v <;> rfl

theorem Lane__of_Jnn_3 (v : Jnn) : uN (Spec.lsize v.toLaneType) = Lane_ v.toLaneType := by cases v <;> rfl

/-- Something before `br_on_cast_fail` applies. -/
inductive Spec.Step_read.before_br_on_cast_fail : Config → Prop where
  | br_on_cast_succeed {s : Store} {f : Frame} {ref : Ref} {l : LabelIdx} {rt_1 rt_2 reftype : RefType} :
      Spec.inst_reftype f.MODULE rt_2 = some reftype →
      Spec.Ref_ok s ref reftype →
      Spec.Step_read.before_br_on_cast_fail (Config.mk (State.mk s f) [ref.toInstr, Instr.BR_ON_CAST l rt_1 rt_2])

/-- Something before `br_on_cast_fail_fail` applies. -/
inductive Spec.Step_read.before_br_on_cast_fail_fail : Config → Prop where
  | br_on_cast_fail_succeed {s : Store} {f : Frame} {ref : Ref} {l : LabelIdx} {rt_1 rt_2 reftype : RefType} :
      Spec.inst_reftype f.MODULE rt_2 = some reftype →
      Spec.Ref_ok s ref reftype →
      Spec.Step_read.before_br_on_cast_fail_fail (Config.mk (State.mk s f) [ref.toInstr, Instr.BR_ON_CAST_FAIL l rt_1 rt_2])

/-- Something before `throw_ref_handler_next` applies. -/
inductive Spec.Step_read.before_throw_ref_handler_next : Config → Prop where
  | throw_ref_handler_catch {z : State} {n : Nat} {x : Idx} {l : LabelIdx} {catch's : List Catch} {a : Addr}
      {vals : List Val} {exninst : ExnInst} {tagaddr : TagAddr} :
      (Spec.s z).EXNS[a]? = some exninst →
      (Spec.f z).MODULE.TAGS[x.toNat]? = some tagaddr →
      exninst.TAG = tagaddr →
      vals = exninst.FIELDS →
      Spec.Step_read.before_throw_ref_handler_next (Config.mk z [Instr.HANDLER n ([Catch.CATCH x l] ++ catch's) [Instr.REF_EXN_ADDR a, Instr.THROW_REF]])
  | throw_ref_handler_catch_ref {z : State} {n : Nat} {x : Idx} {l : LabelIdx} {catch's : List Catch} {a : Addr}
      {vals : List Val} {exninst : ExnInst} {tagaddr : TagAddr} :
      (Spec.s z).EXNS[a]? = some exninst →
      (Spec.f z).MODULE.TAGS[x.toNat]? = some tagaddr →
      exninst.TAG = tagaddr →
      vals = exninst.FIELDS →
      Spec.Step_read.before_throw_ref_handler_next (Config.mk z [Instr.HANDLER n ([Catch.CATCH_REF x l] ++ catch's) [Instr.REF_EXN_ADDR a, Instr.THROW_REF]])
  | throw_ref_handler_catch_all {z : State} {n : Nat} {l : LabelIdx} {catch's : List Catch} {a : Addr} :
      Spec.Step_read.before_throw_ref_handler_next (Config.mk z [Instr.HANDLER n ([Catch.CATCH_ALL l] ++ catch's) [Instr.REF_EXN_ADDR a, Instr.THROW_REF]])
  | throw_ref_handler_catch_all_ref {z : State} {n : Nat} {l : LabelIdx} {catch's : List Catch} {a : Addr} :
      Spec.Step_read.before_throw_ref_handler_next (Config.mk z [Instr.HANDLER n ([Catch.CATCH_ALL_REF l] ++ catch's) [Instr.REF_EXN_ADDR a, Instr.THROW_REF]])

/-- Something before `throw_ref_legacy_next` applies. -/
inductive Spec.Step_read.before_throw_ref_legacy_next : Config → Prop where
  | throw_ref_legacy_catch {z : State} {n : Nat} {x : Idx} {instrs : List Instr} {clause's : List Clause} {a : Addr}
      {vals : List Val} {exninst : ExnInst} {tagaddr : TagAddr} :
      (Spec.s z).EXNS[a]? = some exninst →
      (Spec.f z).MODULE.TAGS[x.toNat]? = some tagaddr →
      exninst.TAG = tagaddr →
      vals = exninst.FIELDS →
      Spec.Step_read.before_throw_ref_legacy_next (Config.mk z [Instr.LEGACY n ([Clause.CATCH x instrs] ++ clause's) [Instr.REF_EXN_ADDR a, Instr.THROW_REF]])
  | throw_ref_legacy_catch_all {z : State} {n : Nat} {instrs : List Instr} {clause's : List Clause} {a : Addr} :
      Spec.Step_read.before_throw_ref_legacy_next (Config.mk z [Instr.LEGACY n ([Clause.CATCH_ALL instrs] ++ clause's) [Instr.REF_EXN_ADDR a, Instr.THROW_REF]])

/-- Something before `table_fill_zero` applies. -/
inductive Spec.Step_read.before_table_fill_zero : Config → Prop where
  | table_fill_oob {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {val : Val} {n : uN (Spec.size at_.toNumType)}
      {x : Idx} {tableinst : TableInst} :
      Spec.table z x = some tableinst →
      (cast (Num__of_AddrType at_) i).toNat + n.toNat > tableinst.REFS.length →
      Spec.Step_read.before_table_fill_zero (Config.mk z [Instr.CONST at_.toNumType i, val.toInstr, Instr.CONST at_.toNumType (cast (Num__of_AddrType_2 at_) n), Instr.TABLE_FILL x])

/-- Something before `table_fill_succ` applies. -/
inductive Spec.Step_read.before_table_fill_succ : Config → Prop where
  | table_fill_oob {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {val : Val} {n : uN (Spec.size at_.toNumType)}
      {x : Idx} {tableinst : TableInst} :
      Spec.table z x = some tableinst →
      (cast (Num__of_AddrType at_) i).toNat + n.toNat > tableinst.REFS.length →
      Spec.Step_read.before_table_fill_succ (Config.mk z [Instr.CONST at_.toNumType i, val.toInstr, Instr.CONST at_.toNumType (cast (Num__of_AddrType_2 at_) n), Instr.TABLE_FILL x])
  | table_fill_zero {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {val : Val} {n : uN (Spec.size at_.toNumType)}
      {x : Idx} :
      n.toNat = 0 →
      Spec.Step_read.before_table_fill_succ (Config.mk z [Instr.CONST at_.toNumType i, val.toInstr, Instr.CONST at_.toNumType (cast (Num__of_AddrType_2 at_) n), Instr.TABLE_FILL x])

/-- Something before `table_copy_zero` applies. -/
inductive Spec.Step_read.before_table_copy_zero : Config → Prop where
  | table_copy_oob {z : State} {at_1 : AddrType} {i_1 : Num_ at_1.toNumType} {at_2 : AddrType}
      {i_2 : Num_ at_2.toNumType} {at' : AddrType} {n : uN (Spec.size at'.toNumType)} {x_1 x_2 : Idx}
      {tableinst tableinst_1 : TableInst} :
      Spec.table z x_1 = some tableinst →
      Spec.table z x_2 = some tableinst_1 →
      (cast (Num__of_AddrType at_1) i_1).toNat + n.toNat > tableinst.REFS.length ∨ (cast (Num__of_AddrType at_2) i_2).toNat + n.toNat > tableinst_1.REFS.length →
      Spec.Step_read.before_table_copy_zero (Config.mk z [Instr.CONST at_1.toNumType i_1, Instr.CONST at_2.toNumType i_2, Instr.CONST at'.toNumType (cast (Num__of_AddrType_2 at') n), Instr.TABLE_COPY x_1 x_2])

/-- Something before `table_copy_le` applies. -/
inductive Spec.Step_read.before_table_copy_le : Config → Prop where
  | table_copy_oob {z : State} {at_1 : AddrType} {i_1 : Num_ at_1.toNumType} {at_2 : AddrType}
      {i_2 : Num_ at_2.toNumType} {at' : AddrType} {n : uN (Spec.size at'.toNumType)} {x_1 x_2 : Idx}
      {tableinst tableinst_1 : TableInst} :
      Spec.table z x_1 = some tableinst →
      Spec.table z x_2 = some tableinst_1 →
      (cast (Num__of_AddrType at_1) i_1).toNat + n.toNat > tableinst.REFS.length ∨ (cast (Num__of_AddrType at_2) i_2).toNat + n.toNat > tableinst_1.REFS.length →
      Spec.Step_read.before_table_copy_le (Config.mk z [Instr.CONST at_1.toNumType i_1, Instr.CONST at_2.toNumType i_2, Instr.CONST at'.toNumType (cast (Num__of_AddrType_2 at') n), Instr.TABLE_COPY x_1 x_2])
  | table_copy_zero {z : State} {at_1 : AddrType} {i_1 : Num_ at_1.toNumType} {at_2 : AddrType}
      {i_2 : Num_ at_2.toNumType} {at' : AddrType} {n : uN (Spec.size at'.toNumType)} {x y : Idx} :
      n.toNat = 0 →
      Spec.Step_read.before_table_copy_le (Config.mk z [Instr.CONST at_1.toNumType i_1, Instr.CONST at_2.toNumType i_2, Instr.CONST at'.toNumType (cast (Num__of_AddrType_2 at') n), Instr.TABLE_COPY x y])

/-- Something before `table_copy_gt` applies. -/
inductive Spec.Step_read.before_table_copy_gt : Config → Prop where
  | table_copy_oob {z : State} {at_1 : AddrType} {i_1 : Num_ at_1.toNumType} {at_2 : AddrType}
      {i_2 : Num_ at_2.toNumType} {at' : AddrType} {n : uN (Spec.size at'.toNumType)} {x_1 x_2 : Idx}
      {tableinst tableinst_1 : TableInst} :
      Spec.table z x_1 = some tableinst →
      Spec.table z x_2 = some tableinst_1 →
      (cast (Num__of_AddrType at_1) i_1).toNat + n.toNat > tableinst.REFS.length ∨ (cast (Num__of_AddrType at_2) i_2).toNat + n.toNat > tableinst_1.REFS.length →
      Spec.Step_read.before_table_copy_gt (Config.mk z [Instr.CONST at_1.toNumType i_1, Instr.CONST at_2.toNumType i_2, Instr.CONST at'.toNumType (cast (Num__of_AddrType_2 at') n), Instr.TABLE_COPY x_1 x_2])
  | table_copy_zero {z : State} {at_1 : AddrType} {i_1 : Num_ at_1.toNumType} {at_2 : AddrType}
      {i_2 : Num_ at_2.toNumType} {at' : AddrType} {n : uN (Spec.size at'.toNumType)} {x y : Idx} :
      n.toNat = 0 →
      Spec.Step_read.before_table_copy_gt (Config.mk z [Instr.CONST at_1.toNumType i_1, Instr.CONST at_2.toNumType i_2, Instr.CONST at'.toNumType (cast (Num__of_AddrType_2 at') n), Instr.TABLE_COPY x y])
  | table_copy_le {z : State} {at_1 : AddrType} {i_1 : Num_ at_1.toNumType} {at_2 : AddrType} {i_2 : Num_ at_2.toNumType}
      {at' : AddrType} {n : uN (Spec.size at'.toNumType)} {x y : Idx} :
      (cast (Num__of_AddrType at_1) i_1).toNat ≤ (cast (Num__of_AddrType at_2) i_2).toNat →
      Spec.Step_read.before_table_copy_gt (Config.mk z [Instr.CONST at_1.toNumType i_1, Instr.CONST at_2.toNumType i_2, Instr.CONST at'.toNumType (cast (Num__of_AddrType_2 at') n), Instr.TABLE_COPY x y])

/-- Something before `table_init_zero` applies. -/
inductive Spec.Step_read.before_table_init_zero : Config → Prop where
  | table_init_oob {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {j : Num_ NumType.I32} {n : uN 32} {x y : Idx}
      {tableinst : TableInst} {eleminst : ElemInst} :
      Spec.table z x = some tableinst →
      Spec.elem z y = some eleminst →
      (cast (Num__of_AddrType at_) i).toNat + n.toNat > tableinst.REFS.length ∨ j.toNat + n.toNat > eleminst.REFS.length →
      Spec.Step_read.before_table_init_zero (Config.mk z [Instr.CONST at_.toNumType i, Instr.CONST NumType.I32 j, Instr.CONST NumType.I32 n, Instr.TABLE_INIT x y])

/-- Something before `table_init_succ` applies. -/
inductive Spec.Step_read.before_table_init_succ : Config → Prop where
  | table_init_oob {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {j : Num_ NumType.I32} {n : uN 32} {x y : Idx}
      {tableinst : TableInst} {eleminst : ElemInst} :
      Spec.table z x = some tableinst →
      Spec.elem z y = some eleminst →
      (cast (Num__of_AddrType at_) i).toNat + n.toNat > tableinst.REFS.length ∨ j.toNat + n.toNat > eleminst.REFS.length →
      Spec.Step_read.before_table_init_succ (Config.mk z [Instr.CONST at_.toNumType i, Instr.CONST NumType.I32 j, Instr.CONST NumType.I32 n, Instr.TABLE_INIT x y])
  | table_init_zero {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {j : Num_ NumType.I32} {n : uN 32} {x y : Idx} :
      n.toNat = 0 →
      Spec.Step_read.before_table_init_succ (Config.mk z [Instr.CONST at_.toNumType i, Instr.CONST NumType.I32 j, Instr.CONST NumType.I32 n, Instr.TABLE_INIT x y])

/-- Something before `memory_fill_zero` applies. -/
inductive Spec.Step_read.before_memory_fill_zero : Config → Prop where
  | memory_fill_oob {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {val : Val} {n : uN (Spec.size at_.toNumType)}
      {x : Idx} {meminst : MemInst} :
      Spec.mem z x = some meminst →
      (cast (Num__of_AddrType at_) i).toNat + n.toNat > meminst.BYTES.length →
      Spec.Step_read.before_memory_fill_zero (Config.mk z [Instr.CONST at_.toNumType i, val.toInstr, Instr.CONST at_.toNumType (cast (Num__of_AddrType_2 at_) n), Instr.MEMORY_FILL x])

/-- Something before `memory_fill_succ` applies. -/
inductive Spec.Step_read.before_memory_fill_succ : Config → Prop where
  | memory_fill_oob {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {val : Val} {n : uN (Spec.size at_.toNumType)}
      {x : Idx} {meminst : MemInst} :
      Spec.mem z x = some meminst →
      (cast (Num__of_AddrType at_) i).toNat + n.toNat > meminst.BYTES.length →
      Spec.Step_read.before_memory_fill_succ (Config.mk z [Instr.CONST at_.toNumType i, val.toInstr, Instr.CONST at_.toNumType (cast (Num__of_AddrType_2 at_) n), Instr.MEMORY_FILL x])
  | memory_fill_zero {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {val : Val} {n : uN (Spec.size at_.toNumType)}
      {x : Idx} {b : Bool} :
      Spec.is_shared z x = some b →
      ¬ b = true →
      n.toNat = 0 →
      Spec.Step_read.before_memory_fill_succ (Config.mk z [Instr.CONST at_.toNumType i, val.toInstr, Instr.CONST at_.toNumType (cast (Num__of_AddrType_2 at_) n), Instr.MEMORY_FILL x])

/-- Something before `memory_copy_zero` applies. -/
inductive Spec.Step_read.before_memory_copy_zero : Config → Prop where
  | memory_copy_oob {z : State} {at_1 : AddrType} {i_1 : Num_ at_1.toNumType} {at_2 : AddrType}
      {i_2 : Num_ at_2.toNumType} {at' : AddrType} {n : uN (Spec.size at'.toNumType)} {x_1 x_2 : Idx}
      {meminst meminst_1 : MemInst} :
      Spec.mem z x_1 = some meminst →
      Spec.mem z x_2 = some meminst_1 →
      (cast (Num__of_AddrType at_1) i_1).toNat + n.toNat > meminst.BYTES.length ∨ (cast (Num__of_AddrType at_2) i_2).toNat + n.toNat > meminst_1.BYTES.length →
      Spec.Step_read.before_memory_copy_zero (Config.mk z [Instr.CONST at_1.toNumType i_1, Instr.CONST at_2.toNumType i_2, Instr.CONST at'.toNumType (cast (Num__of_AddrType_2 at') n), Instr.MEMORY_COPY x_1 x_2])

/-- Something before `memory_copy_le` applies. -/
inductive Spec.Step_read.before_memory_copy_le : Config → Prop where
  | memory_copy_oob {z : State} {at_1 : AddrType} {i_1 : Num_ at_1.toNumType} {at_2 : AddrType}
      {i_2 : Num_ at_2.toNumType} {at' : AddrType} {n : uN (Spec.size at'.toNumType)} {x_1 x_2 : Idx}
      {meminst meminst_1 : MemInst} :
      Spec.mem z x_1 = some meminst →
      Spec.mem z x_2 = some meminst_1 →
      (cast (Num__of_AddrType at_1) i_1).toNat + n.toNat > meminst.BYTES.length ∨ (cast (Num__of_AddrType at_2) i_2).toNat + n.toNat > meminst_1.BYTES.length →
      Spec.Step_read.before_memory_copy_le (Config.mk z [Instr.CONST at_1.toNumType i_1, Instr.CONST at_2.toNumType i_2, Instr.CONST at'.toNumType (cast (Num__of_AddrType_2 at') n), Instr.MEMORY_COPY x_1 x_2])
  | memory_copy_zero {z : State} {at_1 : AddrType} {i_1 : Num_ at_1.toNumType} {at_2 : AddrType}
      {i_2 : Num_ at_2.toNumType} {at' : AddrType} {n : uN (Spec.size at'.toNumType)} {x_1 x_2 : Idx} {b b_1 : Bool} :
      Spec.is_shared z x_1 = some b →
      ¬ b = true →
      Spec.is_shared z x_2 = some b_1 →
      ¬ b_1 = true →
      n.toNat = 0 →
      Spec.Step_read.before_memory_copy_le (Config.mk z [Instr.CONST at_1.toNumType i_1, Instr.CONST at_2.toNumType i_2, Instr.CONST at'.toNumType (cast (Num__of_AddrType_2 at') n), Instr.MEMORY_COPY x_1 x_2])

/-- Something before `memory_copy_gt` applies. -/
inductive Spec.Step_read.before_memory_copy_gt : Config → Prop where
  | memory_copy_oob {z : State} {at_1 : AddrType} {i_1 : Num_ at_1.toNumType} {at_2 : AddrType}
      {i_2 : Num_ at_2.toNumType} {at' : AddrType} {n : uN (Spec.size at'.toNumType)} {x_1 x_2 : Idx}
      {meminst meminst_1 : MemInst} :
      Spec.mem z x_1 = some meminst →
      Spec.mem z x_2 = some meminst_1 →
      (cast (Num__of_AddrType at_1) i_1).toNat + n.toNat > meminst.BYTES.length ∨ (cast (Num__of_AddrType at_2) i_2).toNat + n.toNat > meminst_1.BYTES.length →
      Spec.Step_read.before_memory_copy_gt (Config.mk z [Instr.CONST at_1.toNumType i_1, Instr.CONST at_2.toNumType i_2, Instr.CONST at'.toNumType (cast (Num__of_AddrType_2 at') n), Instr.MEMORY_COPY x_1 x_2])
  | memory_copy_zero {z : State} {at_1 : AddrType} {i_1 : Num_ at_1.toNumType} {at_2 : AddrType}
      {i_2 : Num_ at_2.toNumType} {at' : AddrType} {n : uN (Spec.size at'.toNumType)} {x_1 x_2 : Idx} {b b_1 : Bool} :
      Spec.is_shared z x_1 = some b →
      ¬ b = true →
      Spec.is_shared z x_2 = some b_1 →
      ¬ b_1 = true →
      n.toNat = 0 →
      Spec.Step_read.before_memory_copy_gt (Config.mk z [Instr.CONST at_1.toNumType i_1, Instr.CONST at_2.toNumType i_2, Instr.CONST at'.toNumType (cast (Num__of_AddrType_2 at') n), Instr.MEMORY_COPY x_1 x_2])
  | memory_copy_le {z : State} {at_1 : AddrType} {i_1 : Num_ at_1.toNumType} {at_2 : AddrType}
      {i_2 : Num_ at_2.toNumType} {at' : AddrType} {n : uN (Spec.size at'.toNumType)} {x_1 x_2 : Idx} {b b_1 : Bool} :
      Spec.is_shared z x_1 = some b →
      ¬ b = true →
      Spec.is_shared z x_2 = some b_1 →
      ¬ b_1 = true →
      (cast (Num__of_AddrType at_1) i_1).toNat ≤ (cast (Num__of_AddrType at_2) i_2).toNat →
      Spec.Step_read.before_memory_copy_gt (Config.mk z [Instr.CONST at_1.toNumType i_1, Instr.CONST at_2.toNumType i_2, Instr.CONST at'.toNumType (cast (Num__of_AddrType_2 at') n), Instr.MEMORY_COPY x_1 x_2])

/-- Something before `memory_init_zero` applies. -/
inductive Spec.Step_read.before_memory_init_zero : Config → Prop where
  | memory_init_oob {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {j : Num_ NumType.I32} {n : uN 32} {x y : Idx}
      {meminst : MemInst} {datainst : DataInst} :
      Spec.mem z x = some meminst →
      Spec.data z y = some datainst →
      (cast (Num__of_AddrType at_) i).toNat + n.toNat > meminst.BYTES.length ∨ j.toNat + n.toNat > datainst.BYTES.length →
      Spec.Step_read.before_memory_init_zero (Config.mk z [Instr.CONST at_.toNumType i, Instr.CONST NumType.I32 j, Instr.CONST NumType.I32 n, Instr.MEMORY_INIT x y])

/-- Something before `memory_init_succ` applies. -/
inductive Spec.Step_read.before_memory_init_succ : Config → Prop where
  | memory_init_oob {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {j : Num_ NumType.I32} {n : uN 32} {x y : Idx}
      {meminst : MemInst} {datainst : DataInst} :
      Spec.mem z x = some meminst →
      Spec.data z y = some datainst →
      (cast (Num__of_AddrType at_) i).toNat + n.toNat > meminst.BYTES.length ∨ j.toNat + n.toNat > datainst.BYTES.length →
      Spec.Step_read.before_memory_init_succ (Config.mk z [Instr.CONST at_.toNumType i, Instr.CONST NumType.I32 j, Instr.CONST NumType.I32 n, Instr.MEMORY_INIT x y])
  | memory_init_zero {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {j : Num_ NumType.I32} {n : uN 32} {x y : Idx}
      {b : Bool} :
      Spec.is_shared z x = some b →
      ¬ b = true →
      n.toNat = 0 →
      Spec.Step_read.before_memory_init_succ (Config.mk z [Instr.CONST at_.toNumType i, Instr.CONST NumType.I32 j, Instr.CONST NumType.I32 n, Instr.MEMORY_INIT x y])

/-- Something before `ref_test_false` applies. -/
inductive Spec.Step_read.before_ref_test_false : Config → Prop where
  | ref_test_true {s : Store} {f : Frame} {ref : Ref} {rt reftype : RefType} :
      Spec.inst_reftype f.MODULE rt = some reftype →
      Spec.Ref_ok s ref reftype →
      Spec.Step_read.before_ref_test_false (Config.mk (State.mk s f) [ref.toInstr, Instr.REF_TEST rt])

/-- Something before `ref_cast_fail` applies. -/
inductive Spec.Step_read.before_ref_cast_fail : Config → Prop where
  | ref_cast_succeed {s : Store} {f : Frame} {ref : Ref} {rt reftype : RefType} :
      Spec.inst_reftype f.MODULE rt = some reftype →
      Spec.Ref_ok s ref reftype →
      Spec.Step_read.before_ref_cast_fail (Config.mk (State.mk s f) [ref.toInstr, Instr.REF_CAST rt])

/-- Something before `array_fill_zero` applies. -/
inductive Spec.Step_read.before_array_fill_zero : Config → Prop where
  | array_fill_oob {z : State} {a : Addr} {i : Num_ NumType.I32} {val : Val} {n : uN 32} {x : Idx}
      {arrayinst : ArrayInst} :
      (Spec.s z).ARRAYS[a]? = some arrayinst →
      i.toNat + n.toNat > arrayinst.FIELDS.length →
      Spec.Step_read.before_array_fill_zero (Config.mk z [Instr.REF_ARRAY_ADDR a, Instr.CONST NumType.I32 i, val.toInstr, Instr.CONST NumType.I32 n, Instr.ARRAY_FILL x])

/-- Something before `array_fill_succ` applies. -/
inductive Spec.Step_read.before_array_fill_succ : Config → Prop where
  | array_fill_oob {z : State} {a : Addr} {i : Num_ NumType.I32} {val : Val} {n : uN 32} {x : Idx}
      {arrayinst : ArrayInst} :
      (Spec.s z).ARRAYS[a]? = some arrayinst →
      i.toNat + n.toNat > arrayinst.FIELDS.length →
      Spec.Step_read.before_array_fill_succ (Config.mk z [Instr.REF_ARRAY_ADDR a, Instr.CONST NumType.I32 i, val.toInstr, Instr.CONST NumType.I32 n, Instr.ARRAY_FILL x])
  | array_fill_zero {z : State} {a : Addr} {i : Num_ NumType.I32} {val : Val} {n : uN 32} {x : Idx} :
      n.toNat = 0 →
      Spec.Step_read.before_array_fill_succ (Config.mk z [Instr.REF_ARRAY_ADDR a, Instr.CONST NumType.I32 i, val.toInstr, Instr.CONST NumType.I32 n, Instr.ARRAY_FILL x])

/-- Something before `array_copy_zero` applies. -/
inductive Spec.Step_read.before_array_copy_zero : Config → Prop where
  | array_copy_oob1 {z : State} {a_1 : Addr} {i_1 : Num_ NumType.I32} {a_2 : Addr} {i_2 : Num_ NumType.I32} {n : uN 32}
      {x_1 x_2 : Idx} {arrayinst : ArrayInst} :
      (Spec.s z).ARRAYS[a_1]? = some arrayinst →
      i_1.toNat + n.toNat > arrayinst.FIELDS.length →
      Spec.Step_read.before_array_copy_zero (Config.mk z [Instr.REF_ARRAY_ADDR a_1, Instr.CONST NumType.I32 i_1, Instr.REF_ARRAY_ADDR a_2, Instr.CONST NumType.I32 i_2, Instr.CONST NumType.I32 n, Instr.ARRAY_COPY x_1 x_2])
  | array_copy_oob2 {z : State} {a_1 : Addr} {i_1 : Num_ NumType.I32} {a_2 : Addr} {i_2 : Num_ NumType.I32} {n : uN 32}
      {x_1 x_2 : Idx} {arrayinst : ArrayInst} :
      (Spec.s z).ARRAYS[a_2]? = some arrayinst →
      i_2.toNat + n.toNat > arrayinst.FIELDS.length →
      Spec.Step_read.before_array_copy_zero (Config.mk z [Instr.REF_ARRAY_ADDR a_1, Instr.CONST NumType.I32 i_1, Instr.REF_ARRAY_ADDR a_2, Instr.CONST NumType.I32 i_2, Instr.CONST NumType.I32 n, Instr.ARRAY_COPY x_1 x_2])

/-- Something before `array_copy_le` applies. -/
inductive Spec.Step_read.before_array_copy_le : Config → Prop where
  | array_copy_oob1 {z : State} {a_1 : Addr} {i_1 : Num_ NumType.I32} {a_2 : Addr} {i_2 : Num_ NumType.I32} {n : uN 32}
      {x_1 x_2 : Idx} {arrayinst : ArrayInst} :
      (Spec.s z).ARRAYS[a_1]? = some arrayinst →
      i_1.toNat + n.toNat > arrayinst.FIELDS.length →
      Spec.Step_read.before_array_copy_le (Config.mk z [Instr.REF_ARRAY_ADDR a_1, Instr.CONST NumType.I32 i_1, Instr.REF_ARRAY_ADDR a_2, Instr.CONST NumType.I32 i_2, Instr.CONST NumType.I32 n, Instr.ARRAY_COPY x_1 x_2])
  | array_copy_oob2 {z : State} {a_1 : Addr} {i_1 : Num_ NumType.I32} {a_2 : Addr} {i_2 : Num_ NumType.I32} {n : uN 32}
      {x_1 x_2 : Idx} {arrayinst : ArrayInst} :
      (Spec.s z).ARRAYS[a_2]? = some arrayinst →
      i_2.toNat + n.toNat > arrayinst.FIELDS.length →
      Spec.Step_read.before_array_copy_le (Config.mk z [Instr.REF_ARRAY_ADDR a_1, Instr.CONST NumType.I32 i_1, Instr.REF_ARRAY_ADDR a_2, Instr.CONST NumType.I32 i_2, Instr.CONST NumType.I32 n, Instr.ARRAY_COPY x_1 x_2])
  | array_copy_zero {z : State} {a_1 : Addr} {i_1 : Num_ NumType.I32} {a_2 : Addr} {i_2 : Num_ NumType.I32} {n : uN 32}
      {x_1 x_2 : Idx} :
      n.toNat = 0 →
      Spec.Step_read.before_array_copy_le (Config.mk z [Instr.REF_ARRAY_ADDR a_1, Instr.CONST NumType.I32 i_1, Instr.REF_ARRAY_ADDR a_2, Instr.CONST NumType.I32 i_2, Instr.CONST NumType.I32 n, Instr.ARRAY_COPY x_1 x_2])

/-- Something before `array_copy_gt` applies. -/
inductive Spec.Step_read.before_array_copy_gt : Config → Prop where
  | array_copy_oob1 {z : State} {a_1 : Addr} {i_1 : Num_ NumType.I32} {a_2 : Addr} {i_2 : Num_ NumType.I32} {n : uN 32}
      {x_1 x_2 : Idx} {arrayinst : ArrayInst} :
      (Spec.s z).ARRAYS[a_1]? = some arrayinst →
      i_1.toNat + n.toNat > arrayinst.FIELDS.length →
      Spec.Step_read.before_array_copy_gt (Config.mk z [Instr.REF_ARRAY_ADDR a_1, Instr.CONST NumType.I32 i_1, Instr.REF_ARRAY_ADDR a_2, Instr.CONST NumType.I32 i_2, Instr.CONST NumType.I32 n, Instr.ARRAY_COPY x_1 x_2])
  | array_copy_oob2 {z : State} {a_1 : Addr} {i_1 : Num_ NumType.I32} {a_2 : Addr} {i_2 : Num_ NumType.I32} {n : uN 32}
      {x_1 x_2 : Idx} {arrayinst : ArrayInst} :
      (Spec.s z).ARRAYS[a_2]? = some arrayinst →
      i_2.toNat + n.toNat > arrayinst.FIELDS.length →
      Spec.Step_read.before_array_copy_gt (Config.mk z [Instr.REF_ARRAY_ADDR a_1, Instr.CONST NumType.I32 i_1, Instr.REF_ARRAY_ADDR a_2, Instr.CONST NumType.I32 i_2, Instr.CONST NumType.I32 n, Instr.ARRAY_COPY x_1 x_2])
  | array_copy_zero {z : State} {a_1 : Addr} {i_1 : Num_ NumType.I32} {a_2 : Addr} {i_2 : Num_ NumType.I32} {n : uN 32}
      {x_1 x_2 : Idx} :
      n.toNat = 0 →
      Spec.Step_read.before_array_copy_gt (Config.mk z [Instr.REF_ARRAY_ADDR a_1, Instr.CONST NumType.I32 i_1, Instr.REF_ARRAY_ADDR a_2, Instr.CONST NumType.I32 i_2, Instr.CONST NumType.I32 n, Instr.ARRAY_COPY x_1 x_2])
  | array_copy_le {z : State} {a_1 : Addr} {i_1 : Num_ NumType.I32} {a_2 : Addr} {i_2 : Num_ NumType.I32} {n : uN 32}
      {x_1 x_2 : Idx} {sx? : Option Sx} {mut? : Option Mut} {zt_2 : StorageType} {deftype : DefType} :
      Spec.type z x_2 = some deftype →
      Spec.Expand deftype (CompType.ARRAY (FieldType.mk mut? zt_2)) →
      i_1.toNat ≤ i_2.toNat →
      sx? = Spec.sx zt_2 →
      Spec.Step_read.before_array_copy_gt (Config.mk z [Instr.REF_ARRAY_ADDR a_1, Instr.CONST NumType.I32 i_1, Instr.REF_ARRAY_ADDR a_2, Instr.CONST NumType.I32 i_2, Instr.CONST NumType.I32 n, Instr.ARRAY_COPY x_1 x_2])

/-- Something before `array_init_elem_zero` applies. -/
inductive Spec.Step_read.before_array_init_elem_zero : Config → Prop where
  | array_init_elem_oob1 {z : State} {a : Addr} {i j : Num_ NumType.I32} {n : uN 32} {x y : Idx} {arrayinst : ArrayInst} :
      (Spec.s z).ARRAYS[a]? = some arrayinst →
      i.toNat + n.toNat > arrayinst.FIELDS.length →
      Spec.Step_read.before_array_init_elem_zero (Config.mk z [Instr.REF_ARRAY_ADDR a, Instr.CONST NumType.I32 i, Instr.CONST NumType.I32 j, Instr.CONST NumType.I32 n, Instr.ARRAY_INIT_ELEM x y])
  | array_init_elem_oob2 {z : State} {a : Addr} {i j : Num_ NumType.I32} {n : uN 32} {x y : Idx} {eleminst : ElemInst} :
      Spec.elem z y = some eleminst →
      j.toNat + n.toNat > eleminst.REFS.length →
      Spec.Step_read.before_array_init_elem_zero (Config.mk z [Instr.REF_ARRAY_ADDR a, Instr.CONST NumType.I32 i, Instr.CONST NumType.I32 j, Instr.CONST NumType.I32 n, Instr.ARRAY_INIT_ELEM x y])

/-- Something before `array_init_elem_succ` applies. -/
inductive Spec.Step_read.before_array_init_elem_succ : Config → Prop where
  | array_init_elem_oob1 {z : State} {a : Addr} {i j : Num_ NumType.I32} {n : uN 32} {x y : Idx} {arrayinst : ArrayInst} :
      (Spec.s z).ARRAYS[a]? = some arrayinst →
      i.toNat + n.toNat > arrayinst.FIELDS.length →
      Spec.Step_read.before_array_init_elem_succ (Config.mk z [Instr.REF_ARRAY_ADDR a, Instr.CONST NumType.I32 i, Instr.CONST NumType.I32 j, Instr.CONST NumType.I32 n, Instr.ARRAY_INIT_ELEM x y])
  | array_init_elem_oob2 {z : State} {a : Addr} {i j : Num_ NumType.I32} {n : uN 32} {x y : Idx} {eleminst : ElemInst} :
      Spec.elem z y = some eleminst →
      j.toNat + n.toNat > eleminst.REFS.length →
      Spec.Step_read.before_array_init_elem_succ (Config.mk z [Instr.REF_ARRAY_ADDR a, Instr.CONST NumType.I32 i, Instr.CONST NumType.I32 j, Instr.CONST NumType.I32 n, Instr.ARRAY_INIT_ELEM x y])
  | array_init_elem_zero {z : State} {a : Addr} {i j : Num_ NumType.I32} {n : uN 32} {x y : Idx} :
      n.toNat = 0 →
      Spec.Step_read.before_array_init_elem_succ (Config.mk z [Instr.REF_ARRAY_ADDR a, Instr.CONST NumType.I32 i, Instr.CONST NumType.I32 j, Instr.CONST NumType.I32 n, Instr.ARRAY_INIT_ELEM x y])

/-- Something before `array_init_data_zero` applies. -/
inductive Spec.Step_read.before_array_init_data_zero : Config → Prop where
  | array_init_data_oob1 {z : State} {a : Addr} {i j : Num_ NumType.I32} {n : uN 32} {x y : Idx} {arrayinst : ArrayInst} :
      (Spec.s z).ARRAYS[a]? = some arrayinst →
      i.toNat + n.toNat > arrayinst.FIELDS.length →
      Spec.Step_read.before_array_init_data_zero (Config.mk z [Instr.REF_ARRAY_ADDR a, Instr.CONST NumType.I32 i, Instr.CONST NumType.I32 j, Instr.CONST NumType.I32 n, Instr.ARRAY_INIT_DATA x y])
  | array_init_data_oob2 {z : State} {a : Addr} {i j : Num_ NumType.I32} {n : uN 32} {x y : Idx} {mut? : Option Mut}
      {zt : StorageType} {deftype : DefType} {n_1 : Nat} {datainst : DataInst} :
      Spec.type z x = some deftype →
      Spec.Expand deftype (CompType.ARRAY (FieldType.mk mut? zt)) →
      Spec.zsize zt = some n_1 →
      Spec.data z y = some datainst →
      (j.toNat : Rat) + ((n.toNat * n_1 : Nat) : Rat) / (8 : Rat) > (datainst.BYTES.length : Rat) →
      Spec.Step_read.before_array_init_data_zero (Config.mk z [Instr.REF_ARRAY_ADDR a, Instr.CONST NumType.I32 i, Instr.CONST NumType.I32 j, Instr.CONST NumType.I32 n, Instr.ARRAY_INIT_DATA x y])

/-- Something before `array_init_data_num` applies. -/
inductive Spec.Step_read.before_array_init_data_num : Config → Prop where
  | array_init_data_oob1 {z : State} {a : Addr} {i j : Num_ NumType.I32} {n : uN 32} {x y : Idx} {arrayinst : ArrayInst} :
      (Spec.s z).ARRAYS[a]? = some arrayinst →
      i.toNat + n.toNat > arrayinst.FIELDS.length →
      Spec.Step_read.before_array_init_data_num (Config.mk z [Instr.REF_ARRAY_ADDR a, Instr.CONST NumType.I32 i, Instr.CONST NumType.I32 j, Instr.CONST NumType.I32 n, Instr.ARRAY_INIT_DATA x y])
  | array_init_data_oob2 {z : State} {a : Addr} {i j : Num_ NumType.I32} {n : uN 32} {x y : Idx} {mut? : Option Mut}
      {zt : StorageType} {deftype : DefType} {n_1 : Nat} {datainst : DataInst} :
      Spec.type z x = some deftype →
      Spec.Expand deftype (CompType.ARRAY (FieldType.mk mut? zt)) →
      Spec.zsize zt = some n_1 →
      Spec.data z y = some datainst →
      (j.toNat : Rat) + ((n.toNat * n_1 : Nat) : Rat) / (8 : Rat) > (datainst.BYTES.length : Rat) →
      Spec.Step_read.before_array_init_data_num (Config.mk z [Instr.REF_ARRAY_ADDR a, Instr.CONST NumType.I32 i, Instr.CONST NumType.I32 j, Instr.CONST NumType.I32 n, Instr.ARRAY_INIT_DATA x y])
  | array_init_data_zero {z : State} {a : Addr} {i j : Num_ NumType.I32} {n : uN 32} {x y : Idx} :
      n.toNat = 0 →
      Spec.Step_read.before_array_init_data_num (Config.mk z [Instr.REF_ARRAY_ADDR a, Instr.CONST NumType.I32 i, Instr.CONST NumType.I32 j, Instr.CONST NumType.I32 n, Instr.ARRAY_INIT_DATA x y])

/-- `%~>%` -/
inductive Spec.Step_read : Config → List Instr → Prop where
  | block {z : State} {m : Nat} {vals : List Val} {bt : BlockType} {instrs : List Instr} {n : Nat}
      {t_1s t_2s : List ValType} :
      vals.length = m →
      t_1s.length = m →
      t_2s.length = n →
      Spec.blocktype_ z bt = some (InstrType.mk t_1s [] t_2s) →
      Spec.Step_read (Config.mk z (vals.map Val.toInstr ++ [Instr.BLOCK bt instrs])) [Instr.LABEL n [] (vals.map Val.toInstr ++ instrs)]
  | loop {z : State} {m : Nat} {vals : List Val} {bt : BlockType} {instrs : List Instr} {t_1s : List ValType} {n : Nat}
      {t_2s : List ValType} :
      vals.length = m →
      t_1s.length = m →
      t_2s.length = n →
      Spec.blocktype_ z bt = some (InstrType.mk t_1s [] t_2s) →
      Spec.Step_read (Config.mk z (vals.map Val.toInstr ++ [Instr.LOOP bt instrs])) [Instr.LABEL m [Instr.LOOP bt instrs] (vals.map Val.toInstr ++ instrs)]
  | br_on_cast_succeed {s : Store} {f : Frame} {ref : Ref} {l : LabelIdx} {rt_1 rt_2 reftype : RefType} :
      Spec.inst_reftype f.MODULE rt_2 = some reftype →
      Spec.Ref_ok s ref reftype →
      Spec.Step_read (Config.mk (State.mk s f) [ref.toInstr, Instr.BR_ON_CAST l rt_1 rt_2]) [ref.toInstr, Instr.BR l]
  | br_on_cast_fail {s : Store} {f : Frame} {ref : Ref} {l : LabelIdx} {rt_1 rt_2 : RefType} :
      ¬ Spec.Step_read.before_br_on_cast_fail (Config.mk (State.mk s f) [ref.toInstr, Instr.BR_ON_CAST l rt_1 rt_2]) →
      Spec.Step_read (Config.mk (State.mk s f) [ref.toInstr, Instr.BR_ON_CAST l rt_1 rt_2]) [ref.toInstr]
  | br_on_cast_fail_succeed {s : Store} {f : Frame} {ref : Ref} {l : LabelIdx} {rt_1 rt_2 reftype : RefType} :
      Spec.inst_reftype f.MODULE rt_2 = some reftype →
      Spec.Ref_ok s ref reftype →
      Spec.Step_read (Config.mk (State.mk s f) [ref.toInstr, Instr.BR_ON_CAST_FAIL l rt_1 rt_2]) [ref.toInstr]
  | br_on_cast_fail_fail {s : Store} {f : Frame} {ref : Ref} {l : LabelIdx} {rt_1 rt_2 : RefType} :
      ¬ Spec.Step_read.before_br_on_cast_fail_fail (Config.mk (State.mk s f) [ref.toInstr, Instr.BR_ON_CAST_FAIL l rt_1 rt_2]) →
      Spec.Step_read (Config.mk (State.mk s f) [ref.toInstr, Instr.BR_ON_CAST_FAIL l rt_1 rt_2]) [ref.toInstr, Instr.BR l]
  | call {z : State} {x : Idx} {a : Addr} {funcaddr : FuncAddr} {funcinst : FuncInst} :
      (Spec.f z).MODULE.FUNCS[x.toNat]? = some funcaddr →
      funcaddr = a →
      (Spec.s z).FUNCS[a]? = some funcinst →
      Spec.Step_read (Config.mk z [Instr.CALL x]) [Instr.REF_FUNC_ADDR a, Instr.CALL_REF funcinst.TYPE.toTypeUse]
  | return_call {z : State} {x : Idx} {a : Addr} {funcaddr : FuncAddr} {funcinst : FuncInst} :
      (Spec.f z).MODULE.FUNCS[x.toNat]? = some funcaddr →
      funcaddr = a →
      (Spec.s z).FUNCS[a]? = some funcinst →
      Spec.Step_read (Config.mk z [Instr.RETURN_CALL x]) [Instr.REF_FUNC_ADDR a, Instr.RETURN_CALL_REF funcinst.TYPE.toTypeUse]
  | return_call_ref_label {z : State} {k : Nat} {instr's : List Instr} {vals : List Val} {yy : TypeUse}
      {instrs : List Instr} :
      Spec.Step_read (Config.mk z [Instr.LABEL k instr's (vals.map Val.toInstr ++ [Instr.RETURN_CALL_REF yy] ++ instrs)]) (vals.map Val.toInstr ++ [Instr.RETURN_CALL_REF yy])
  | return_call_ref_handler {z : State} {k : Nat} {catchs : List Catch} {vals : List Val} {yy : TypeUse}
      {instrs : List Instr} :
      Spec.Step_read (Config.mk z [Instr.HANDLER k catchs (vals.map Val.toInstr ++ [Instr.RETURN_CALL_REF yy] ++ instrs)]) (vals.map Val.toInstr ++ [Instr.RETURN_CALL_REF yy])
  | return_call_ref_legacy {z : State} {k : Nat} {clauses : List Clause} {vals : List Val} {yy : TypeUse}
      {instrs : List Instr} :
      Spec.Step_read (Config.mk z [Instr.LEGACY k clauses (vals.map Val.toInstr ++ [Instr.RETURN_CALL_REF yy] ++ instrs)]) (vals.map Val.toInstr ++ [Instr.RETURN_CALL_REF yy])
  | return_call_ref_delegate {z : State} {k : Nat} {l : LabelIdx} {vals : List Val} {yy : TypeUse} {instrs : List Instr} :
      Spec.Step_read (Config.mk z [Instr.DELEGATE k l (vals.map Val.toInstr ++ [Instr.RETURN_CALL_REF yy] ++ instrs)]) (vals.map Val.toInstr ++ [Instr.RETURN_CALL_REF yy])
  | return_call_ref_caught {z : State} {k : Nat} {a : Addr} {vals : List Val} {yy : TypeUse} {instrs : List Instr} :
      Spec.Step_read (Config.mk z [Instr.CAUGHT k a (vals.map Val.toInstr ++ [Instr.RETURN_CALL_REF yy] ++ instrs)]) (vals.map Val.toInstr ++ [Instr.RETURN_CALL_REF yy])
  | return_call_ref_frame_null {z : State} {k : Nat} {f : Frame} {vals : List Val} {yy : TypeUse} {instrs : List Instr} :
      Spec.Step_read (Config.mk z [Instr.FRAME k f (vals.map Val.toInstr ++ [Instr.REF_NULL_ADDR] ++ [Instr.RETURN_CALL_REF yy] ++ instrs)]) [Instr.TRAP]
  | return_call_ref_frame_addr {z : State} {k : Nat} {f : Frame} {val's : List Val} {n : Nat} {vals : List Val}
      {a : Addr} {yy : TypeUse} {instrs : List Instr} {t_1s : List ValType} {m : Nat} {t_2s : List ValType}
      {funcinst : FuncInst} :
      vals.length = n →
      (Spec.s z).FUNCS[a]? = some funcinst →
      t_1s.length = n →
      t_2s.length = m →
      Spec.Expand funcinst.TYPE (CompType.FUNC t_1s t_2s) →
      Spec.Step_read (Config.mk z [Instr.FRAME k f (val's.map Val.toInstr ++ vals.map Val.toInstr ++ [Instr.REF_FUNC_ADDR a] ++ [Instr.RETURN_CALL_REF yy] ++ instrs)]) (vals.map Val.toInstr ++ [Instr.REF_FUNC_ADDR a, Instr.CALL_REF yy])
  | throw_ref_null {z : State} :
      Spec.Step_read (Config.mk z [Instr.REF_NULL_ADDR, Instr.THROW_REF]) [Instr.TRAP]
  | throw_ref_instrs {z : State} {vals : List Val} {a : Addr} {instrs : List Instr} :
      vals ≠ [] ∨ instrs ≠ [] →
      Spec.Step_read (Config.mk z (vals.map Val.toInstr ++ ([Instr.REF_EXN_ADDR a] ++ ([Instr.THROW_REF] ++ instrs)))) [Instr.REF_EXN_ADDR a, Instr.THROW_REF]
  | throw_ref_label {z : State} {n : Nat} {instr's : List Instr} {a : Addr} :
      Spec.Step_read (Config.mk z [Instr.LABEL n instr's [Instr.REF_EXN_ADDR a, Instr.THROW_REF]]) [Instr.REF_EXN_ADDR a, Instr.THROW_REF]
  | throw_ref_frame {z : State} {n : Nat} {f : Frame} {a : Addr} :
      Spec.Step_read (Config.mk z [Instr.FRAME n f [Instr.REF_EXN_ADDR a, Instr.THROW_REF]]) [Instr.REF_EXN_ADDR a, Instr.THROW_REF]
  | throw_ref_handler_empty {z : State} {n : Nat} {a : Addr} :
      Spec.Step_read (Config.mk z [Instr.HANDLER n [] [Instr.REF_EXN_ADDR a, Instr.THROW_REF]]) [Instr.REF_EXN_ADDR a, Instr.THROW_REF]
  | throw_ref_handler_catch {z : State} {n : Nat} {x : Idx} {l : LabelIdx} {catch's : List Catch} {a : Addr}
      {vals : List Val} {exninst : ExnInst} {tagaddr : TagAddr} :
      (Spec.s z).EXNS[a]? = some exninst →
      (Spec.f z).MODULE.TAGS[x.toNat]? = some tagaddr →
      exninst.TAG = tagaddr →
      vals = exninst.FIELDS →
      Spec.Step_read (Config.mk z [Instr.HANDLER n ([Catch.CATCH x l] ++ catch's) [Instr.REF_EXN_ADDR a, Instr.THROW_REF]]) (vals.map Val.toInstr ++ [Instr.BR l])
  | throw_ref_handler_catch_ref {z : State} {n : Nat} {x : Idx} {l : LabelIdx} {catch's : List Catch} {a : Addr}
      {vals : List Val} {exninst : ExnInst} {tagaddr : TagAddr} :
      (Spec.s z).EXNS[a]? = some exninst →
      (Spec.f z).MODULE.TAGS[x.toNat]? = some tagaddr →
      exninst.TAG = tagaddr →
      vals = exninst.FIELDS →
      Spec.Step_read (Config.mk z [Instr.HANDLER n ([Catch.CATCH_REF x l] ++ catch's) [Instr.REF_EXN_ADDR a, Instr.THROW_REF]]) (vals.map Val.toInstr ++ [Instr.REF_EXN_ADDR a, Instr.BR l])
  | throw_ref_handler_catch_all {z : State} {n : Nat} {l : LabelIdx} {catch's : List Catch} {a : Addr} :
      Spec.Step_read (Config.mk z [Instr.HANDLER n ([Catch.CATCH_ALL l] ++ catch's) [Instr.REF_EXN_ADDR a, Instr.THROW_REF]]) [Instr.BR l]
  | throw_ref_handler_catch_all_ref {z : State} {n : Nat} {l : LabelIdx} {catch's : List Catch} {a : Addr} :
      Spec.Step_read (Config.mk z [Instr.HANDLER n ([Catch.CATCH_ALL_REF l] ++ catch's) [Instr.REF_EXN_ADDR a, Instr.THROW_REF]]) [Instr.REF_EXN_ADDR a, Instr.BR l]
  | throw_ref_handler_next {z : State} {n : Nat} {catch_ : Catch} {catch's : List Catch} {a : Addr} :
      ¬ Spec.Step_read.before_throw_ref_handler_next (Config.mk z [Instr.HANDLER n ([catch_] ++ catch's) [Instr.REF_EXN_ADDR a, Instr.THROW_REF]]) →
      Spec.Step_read (Config.mk z [Instr.HANDLER n ([catch_] ++ catch's) [Instr.REF_EXN_ADDR a, Instr.THROW_REF]]) [Instr.HANDLER n catch's [Instr.REF_EXN_ADDR a, Instr.THROW_REF]]
  | try_table {z : State} {m : Nat} {vals : List Val} {bt : BlockType} {catchs : List Catch} {instrs : List Instr}
      {n : Nat} {t_1s t_2s : List ValType} :
      vals.length = m →
      t_1s.length = m →
      t_2s.length = n →
      Spec.blocktype_ z bt = some (InstrType.mk t_1s [] t_2s) →
      Spec.Step_read (Config.mk z (vals.map Val.toInstr ++ [Instr.TRY_TABLE bt catchs instrs])) [Instr.HANDLER n catchs [Instr.LABEL n [] (vals.map Val.toInstr ++ instrs)]]
  | try_ {z : State} {m : Nat} {vals : List Val} {bt : BlockType} {instrs : List Instr} {clauses : List Clause} {n : Nat}
      {t_1s t_2s : List ValType} :
      vals.length = m →
      t_1s.length = m →
      t_2s.length = n →
      Spec.blocktype_ z bt = some (InstrType.mk t_1s [] t_2s) →
      Spec.Step_read (Config.mk z (vals.map Val.toInstr ++ [Instr.TRY bt instrs clauses])) [Instr.LABEL n [] [Instr.LEGACY n clauses (vals.map Val.toInstr ++ instrs)]]
  | try_delegate {z : State} {m : Nat} {vals : List Val} {bt : BlockType} {instrs : List Instr} {l : LabelIdx} {n : Nat}
      {t_1s t_2s : List ValType} :
      vals.length = m →
      t_1s.length = m →
      t_2s.length = n →
      Spec.blocktype_ z bt = some (InstrType.mk t_1s [] t_2s) →
      Spec.Step_read (Config.mk z (vals.map Val.toInstr ++ [Instr.TRY_DELEGATE bt instrs l])) [Instr.LABEL n [] [Instr.DELEGATE n l (vals.map Val.toInstr ++ instrs)]]
  | throw_ref_caught {z : State} {n : Nat} {a' a : Addr} :
      Spec.Step_read (Config.mk z [Instr.CAUGHT n a' [Instr.REF_EXN_ADDR a, Instr.THROW_REF]]) [Instr.REF_EXN_ADDR a, Instr.THROW_REF]
  | throw_ref_legacy_empty {z : State} {n : Nat} {a : Addr} :
      Spec.Step_read (Config.mk z [Instr.LEGACY n [] [Instr.REF_EXN_ADDR a, Instr.THROW_REF]]) [Instr.REF_EXN_ADDR a, Instr.THROW_REF]
  | throw_ref_legacy_catch {z : State} {n : Nat} {x : Idx} {instrs : List Instr} {clause's : List Clause} {a : Addr}
      {vals : List Val} {exninst : ExnInst} {tagaddr : TagAddr} :
      (Spec.s z).EXNS[a]? = some exninst →
      (Spec.f z).MODULE.TAGS[x.toNat]? = some tagaddr →
      exninst.TAG = tagaddr →
      vals = exninst.FIELDS →
      Spec.Step_read (Config.mk z [Instr.LEGACY n ([Clause.CATCH x instrs] ++ clause's) [Instr.REF_EXN_ADDR a, Instr.THROW_REF]]) [Instr.CAUGHT n a (vals.map Val.toInstr ++ instrs)]
  | throw_ref_legacy_catch_all {z : State} {n : Nat} {instrs : List Instr} {clause's : List Clause} {a : Addr} :
      Spec.Step_read (Config.mk z [Instr.LEGACY n ([Clause.CATCH_ALL instrs] ++ clause's) [Instr.REF_EXN_ADDR a, Instr.THROW_REF]]) [Instr.CAUGHT n a instrs]
  | throw_ref_legacy_next {z : State} {n : Nat} {clause : Clause} {clause's : List Clause} {a : Addr} :
      ¬ Spec.Step_read.before_throw_ref_legacy_next (Config.mk z [Instr.LEGACY n ([clause] ++ clause's) [Instr.REF_EXN_ADDR a, Instr.THROW_REF]]) →
      Spec.Step_read (Config.mk z [Instr.LEGACY n ([clause] ++ clause's) [Instr.REF_EXN_ADDR a, Instr.THROW_REF]]) [Instr.LEGACY n clause's [Instr.REF_EXN_ADDR a, Instr.THROW_REF]]
  | throw_ref_delegate {z : State} {n : Nat} {l : LabelIdx} {a : Addr} :
      Spec.Step_read (Config.mk z [Instr.DELEGATE n l [Instr.REF_EXN_ADDR a, Instr.THROW_REF]]) [Instr.REF_EXN_ADDR a, Instr.DELEGATING l.toNat]
  | local_get {z : State} {x : Idx} {val : Val} :
      Spec.local_ z x = some (some val) →
      Spec.Step_read (Config.mk z [Instr.LOCAL_GET x]) [val.toInstr]
  | global_get {z : State} {x : Idx} {val : Val} {globalinst : GlobalInst} :
      Spec.global_ z x = some globalinst →
      globalinst.VALUE = val →
      Spec.Step_read (Config.mk z [Instr.GLOBAL_GET x]) [val.toInstr]
  | table_get_oob {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {x : Idx} {tableinst : TableInst} :
      Spec.table z x = some tableinst →
      (cast (Num__of_AddrType at_) i).toNat ≥ tableinst.REFS.length →
      Spec.Step_read (Config.mk z [Instr.CONST at_.toNumType i, Instr.TABLE_GET x]) [Instr.TRAP]
  | table_get_val {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {x : Idx} {tableinst : TableInst} {ref : Ref} :
      Spec.table z x = some tableinst →
      (cast (Num__of_AddrType at_) i).toNat < tableinst.REFS.length →
      tableinst.REFS[(cast (Num__of_AddrType at_) i).toNat]? = some ref →
      Spec.Step_read (Config.mk z [Instr.CONST at_.toNumType i, Instr.TABLE_GET x]) [ref.toInstr]
  | table_size {z : State} {x : Idx} {at_ : AddrType} {n : uN (Spec.size at_.toNumType)} {lim : Limits} {rt : RefType}
      {tableinst : TableInst} :
      Spec.table z x = some tableinst →
      tableinst.REFS.length = n.toNat →
      tableinst.TYPE = TableType.mk at_ lim rt →
      Spec.Step_read (Config.mk z [Instr.TABLE_SIZE x]) [Instr.CONST at_.toNumType (cast (Num__of_AddrType_2 at_) n)]
  | table_fill_oob {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {val : Val} {n : uN (Spec.size at_.toNumType)}
      {x : Idx} {tableinst : TableInst} :
      Spec.table z x = some tableinst →
      (cast (Num__of_AddrType at_) i).toNat + n.toNat > tableinst.REFS.length →
      Spec.Step_read (Config.mk z [Instr.CONST at_.toNumType i, val.toInstr, Instr.CONST at_.toNumType (cast (Num__of_AddrType_2 at_) n), Instr.TABLE_FILL x]) [Instr.TRAP]
  | table_fill_zero {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {val : Val} {n : uN (Spec.size at_.toNumType)}
      {x : Idx} :
      ¬ Spec.Step_read.before_table_fill_zero (Config.mk z [Instr.CONST at_.toNumType i, val.toInstr, Instr.CONST at_.toNumType (cast (Num__of_AddrType_2 at_) n), Instr.TABLE_FILL x]) →
      n.toNat = 0 →
      Spec.Step_read (Config.mk z [Instr.CONST at_.toNumType i, val.toInstr, Instr.CONST at_.toNumType (cast (Num__of_AddrType_2 at_) n), Instr.TABLE_FILL x]) []
  | table_fill_succ {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {val : Val} {n : uN (Spec.size at_.toNumType)}
      {x : Idx} {c c_1 : uN (Spec.size at_.toNumType)} :
      ¬ Spec.Step_read.before_table_fill_succ (Config.mk z [Instr.CONST at_.toNumType i, val.toInstr, Instr.CONST at_.toNumType (cast (Num__of_AddrType_2 at_) n), Instr.TABLE_FILL x]) →
      uN.mk? (Spec.size at_.toNumType) ((cast (Num__of_AddrType at_) i).toNat + 1) = some c →
      1 ≤ n.toNat →
      uN.mk? (Spec.size at_.toNumType) (n.toNat - 1) = some c_1 →
      Spec.Step_read (Config.mk z [Instr.CONST at_.toNumType i, val.toInstr, Instr.CONST at_.toNumType (cast (Num__of_AddrType_2 at_) n), Instr.TABLE_FILL x]) [Instr.CONST at_.toNumType i, val.toInstr, Instr.TABLE_SET x, Instr.CONST at_.toNumType (cast (Num__of_AddrType_2 at_) c), val.toInstr, Instr.CONST at_.toNumType (cast (Num__of_AddrType_2 at_) c_1), Instr.TABLE_FILL x]
  | table_copy_oob {z : State} {at_1 : AddrType} {i_1 : Num_ at_1.toNumType} {at_2 : AddrType}
      {i_2 : Num_ at_2.toNumType} {at' : AddrType} {n : uN (Spec.size at'.toNumType)} {x_1 x_2 : Idx}
      {tableinst tableinst_1 : TableInst} :
      Spec.table z x_1 = some tableinst →
      Spec.table z x_2 = some tableinst_1 →
      (cast (Num__of_AddrType at_1) i_1).toNat + n.toNat > tableinst.REFS.length ∨ (cast (Num__of_AddrType at_2) i_2).toNat + n.toNat > tableinst_1.REFS.length →
      Spec.Step_read (Config.mk z [Instr.CONST at_1.toNumType i_1, Instr.CONST at_2.toNumType i_2, Instr.CONST at'.toNumType (cast (Num__of_AddrType_2 at') n), Instr.TABLE_COPY x_1 x_2]) [Instr.TRAP]
  | table_copy_zero {z : State} {at_1 : AddrType} {i_1 : Num_ at_1.toNumType} {at_2 : AddrType}
      {i_2 : Num_ at_2.toNumType} {at' : AddrType} {n : uN (Spec.size at'.toNumType)} {x y : Idx} :
      ¬ Spec.Step_read.before_table_copy_zero (Config.mk z [Instr.CONST at_1.toNumType i_1, Instr.CONST at_2.toNumType i_2, Instr.CONST at'.toNumType (cast (Num__of_AddrType_2 at') n), Instr.TABLE_COPY x y]) →
      n.toNat = 0 →
      Spec.Step_read (Config.mk z [Instr.CONST at_1.toNumType i_1, Instr.CONST at_2.toNumType i_2, Instr.CONST at'.toNumType (cast (Num__of_AddrType_2 at') n), Instr.TABLE_COPY x y]) []
  | table_copy_le {z : State} {at_1 : AddrType} {i_1 : Num_ at_1.toNumType} {at_2 : AddrType} {i_2 : Num_ at_2.toNumType}
      {at' : AddrType} {n : uN (Spec.size at'.toNumType)} {x y : Idx} {c : uN (Spec.size at_1.toNumType)}
      {c_1 : uN (Spec.size at_2.toNumType)} {c_2 : uN (Spec.size at'.toNumType)} :
      ¬ Spec.Step_read.before_table_copy_le (Config.mk z [Instr.CONST at_1.toNumType i_1, Instr.CONST at_2.toNumType i_2, Instr.CONST at'.toNumType (cast (Num__of_AddrType_2 at') n), Instr.TABLE_COPY x y]) →
      (cast (Num__of_AddrType at_1) i_1).toNat ≤ (cast (Num__of_AddrType at_2) i_2).toNat →
      uN.mk? (Spec.size at_1.toNumType) ((cast (Num__of_AddrType at_1) i_1).toNat + 1) = some c →
      uN.mk? (Spec.size at_2.toNumType) ((cast (Num__of_AddrType at_2) i_2).toNat + 1) = some c_1 →
      1 ≤ n.toNat →
      uN.mk? (Spec.size at'.toNumType) (n.toNat - 1) = some c_2 →
      Spec.Step_read (Config.mk z [Instr.CONST at_1.toNumType i_1, Instr.CONST at_2.toNumType i_2, Instr.CONST at'.toNumType (cast (Num__of_AddrType_2 at') n), Instr.TABLE_COPY x y]) [Instr.CONST at_1.toNumType i_1, Instr.CONST at_2.toNumType i_2, Instr.TABLE_GET y, Instr.TABLE_SET x, Instr.CONST at_1.toNumType (cast (Num__of_AddrType_2 at_1) c), Instr.CONST at_2.toNumType (cast (Num__of_AddrType_2 at_2) c_1), Instr.CONST at'.toNumType (cast (Num__of_AddrType_2 at') c_2), Instr.TABLE_COPY x y]
  | table_copy_gt {z : State} {at_1 : AddrType} {i_1 : Num_ at_1.toNumType} {at_2 : AddrType} {i_2 : Num_ at_2.toNumType}
      {at' : AddrType} {n : uN (Spec.size at'.toNumType)} {x y : Idx} {c : uN (Spec.size at_1.toNumType)}
      {c_1 : uN (Spec.size at_2.toNumType)} {c_2 : uN (Spec.size at'.toNumType)} :
      ¬ Spec.Step_read.before_table_copy_gt (Config.mk z [Instr.CONST at_1.toNumType i_1, Instr.CONST at_2.toNumType i_2, Instr.CONST at'.toNumType (cast (Num__of_AddrType_2 at') n), Instr.TABLE_COPY x y]) →
      1 ≤ (cast (Num__of_AddrType at_1) i_1).toNat + n.toNat →
      uN.mk? (Spec.size at_1.toNumType) (((cast (Num__of_AddrType at_1) i_1).toNat + n.toNat) - 1) = some c →
      1 ≤ (cast (Num__of_AddrType at_2) i_2).toNat + n.toNat →
      uN.mk? (Spec.size at_2.toNumType) (((cast (Num__of_AddrType at_2) i_2).toNat + n.toNat) - 1) = some c_1 →
      1 ≤ n.toNat →
      uN.mk? (Spec.size at'.toNumType) (n.toNat - 1) = some c_2 →
      Spec.Step_read (Config.mk z [Instr.CONST at_1.toNumType i_1, Instr.CONST at_2.toNumType i_2, Instr.CONST at'.toNumType (cast (Num__of_AddrType_2 at') n), Instr.TABLE_COPY x y]) [Instr.CONST at_1.toNumType (cast (Num__of_AddrType_2 at_1) c), Instr.CONST at_2.toNumType (cast (Num__of_AddrType_2 at_2) c_1), Instr.TABLE_GET y, Instr.TABLE_SET x, Instr.CONST at_1.toNumType i_1, Instr.CONST at_2.toNumType i_2, Instr.CONST at'.toNumType (cast (Num__of_AddrType_2 at') c_2), Instr.TABLE_COPY x y]
  | table_init_oob {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {j : Num_ NumType.I32} {n : uN 32} {x y : Idx}
      {tableinst : TableInst} {eleminst : ElemInst} :
      Spec.table z x = some tableinst →
      Spec.elem z y = some eleminst →
      (cast (Num__of_AddrType at_) i).toNat + n.toNat > tableinst.REFS.length ∨ j.toNat + n.toNat > eleminst.REFS.length →
      Spec.Step_read (Config.mk z [Instr.CONST at_.toNumType i, Instr.CONST NumType.I32 j, Instr.CONST NumType.I32 n, Instr.TABLE_INIT x y]) [Instr.TRAP]
  | table_init_zero {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {j : Num_ NumType.I32} {n : uN 32} {x y : Idx} :
      ¬ Spec.Step_read.before_table_init_zero (Config.mk z [Instr.CONST at_.toNumType i, Instr.CONST NumType.I32 j, Instr.CONST NumType.I32 n, Instr.TABLE_INIT x y]) →
      n.toNat = 0 →
      Spec.Step_read (Config.mk z [Instr.CONST at_.toNumType i, Instr.CONST NumType.I32 j, Instr.CONST NumType.I32 n, Instr.TABLE_INIT x y]) []
  | table_init_succ {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {j : Num_ NumType.I32} {n : uN 32} {x y : Idx}
      {eleminst : ElemInst} {ref : Ref} {c : uN (Spec.size at_.toNumType)} {c_1 c_2 : uN 32} :
      ¬ Spec.Step_read.before_table_init_succ (Config.mk z [Instr.CONST at_.toNumType i, Instr.CONST NumType.I32 j, Instr.CONST NumType.I32 n, Instr.TABLE_INIT x y]) →
      Spec.elem z y = some eleminst →
      eleminst.REFS[j.toNat]? = some ref →
      uN.mk? (Spec.size at_.toNumType) ((cast (Num__of_AddrType at_) i).toNat + 1) = some c →
      uN.mk? 32 (j.toNat + 1) = some c_1 →
      1 ≤ n.toNat →
      uN.mk? 32 (n.toNat - 1) = some c_2 →
      Spec.Step_read (Config.mk z [Instr.CONST at_.toNumType i, Instr.CONST NumType.I32 j, Instr.CONST NumType.I32 n, Instr.TABLE_INIT x y]) [Instr.CONST at_.toNumType i, ref.toInstr, Instr.TABLE_SET x, Instr.CONST at_.toNumType (cast (Num__of_AddrType_2 at_) c), Instr.CONST NumType.I32 c_1, Instr.CONST NumType.I32 c_2, Instr.TABLE_INIT x y]
  | load_num_oob {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {nt : NumType} {x : Idx} {ao : MemArg}
      {meminst : MemInst} :
      Spec.mem z x = some meminst →
      (((cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat : Nat) : Rat) + (Spec.size nt : Rat) / (8 : Rat) > (meminst.BYTES.length : Rat) →
      Spec.Step_read (Config.mk z [Instr.CONST at_.toNumType i, Instr.LOAD nt none x ao]) [Instr.TRAP]
  | load_num_val {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {nt : NumType} {x : Idx} {ao : MemArg}
      {c : Num_ nt} {meminst : MemInst} :
      Spec.mem z x = some meminst →
      8 ∣ Spec.size nt →
      (cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat + Spec.size nt / 8 ≤ meminst.BYTES.length →
      Spec.nbytes_ nt c = some ((meminst.BYTES.drop ((cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat)).take (Spec.size nt / 8)) →
      Spec.Step_read (Config.mk z [Instr.CONST at_.toNumType i, Instr.LOAD nt none x ao]) [Instr.CONST nt c]
  | load_pack_oob {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {inn : Inn} {n : Nat} {sx : Sx} {x : Idx}
      {ao : MemArg} (h : Sz.mk_ok n) (h_1 : LoadOp.Inn.mk_ok inn (Sz.mk n h) sx) {meminst : MemInst} :
      Spec.mem z x = some meminst →
      (((cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat : Nat) : Rat) + (n : Rat) / (8 : Rat) > (meminst.BYTES.length : Rat) →
      Spec.Step_read (Config.mk z [Instr.CONST at_.toNumType i, Instr.LOAD inn.toNumType (some (cast (LoadOp_of_Inn inn) (LoadOp.Inn.mk (Sz.mk n h) sx h_1))) x ao]) [Instr.TRAP]
  | load_pack_val {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {inn : Inn} {n : Nat} {sx : Sx} {x : Idx}
      {ao : MemArg} {c : iN n} (h : Sz.mk_ok n) (h_1 : LoadOp.Inn.mk_ok inn (Sz.mk n h) sx) {meminst : MemInst}
      {i_1 : iN (Spec.size inn.toNumType)} :
      Spec.mem z x = some meminst →
      8 ∣ n →
      (cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat + n / 8 ≤ meminst.BYTES.length →
      Spec.ibytes_ n c = some ((meminst.BYTES.drop ((cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat)).take (n / 8)) →
      Spec.extend__ n (Spec.size inn.toNumType) sx c = some i_1 →
      Spec.Step_read (Config.mk z [Instr.CONST at_.toNumType i, Instr.LOAD inn.toNumType (some (cast (LoadOp_of_Inn inn) (LoadOp.Inn.mk (Sz.mk n h) sx h_1))) x ao]) [Instr.CONST inn.toNumType (cast (Num__of_Inn inn) i_1)]
  | vload_num_oob {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {x : Idx} {ao : MemArg} {meminst : MemInst} :
      Spec.mem z x = some meminst →
      (((cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat : Nat) : Rat) + (Spec.vsize VecType.V128 : Rat) / (8 : Rat) > (meminst.BYTES.length : Rat) →
      Spec.Step_read (Config.mk z [Instr.CONST at_.toNumType i, Instr.VLOAD VecType.V128 none x ao]) [Instr.TRAP]
  | vload_num_val {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {x : Idx} {ao : MemArg} {c : Vec_ VecType.V128}
      {meminst : MemInst} :
      Spec.mem z x = some meminst →
      8 ∣ Spec.vsize VecType.V128 →
      (cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat + Spec.vsize VecType.V128 / 8 ≤ meminst.BYTES.length →
      Spec.vbytes_ VecType.V128 c = some ((meminst.BYTES.drop ((cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat)).take (Spec.vsize VecType.V128 / 8)) →
      Spec.Step_read (Config.mk z [Instr.CONST at_.toNumType i, Instr.VLOAD VecType.V128 none x ao]) [Instr.VCONST VecType.V128 c]
  | vload_pack_oob {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {K : Nat} {M : Dim} {sx : Sx} {x : Idx}
      {ao : MemArg} (h : Sz.mk_ok K) (h_1 : VLoadOp.SHAPE_X_ok VecType.V128 (Sz.mk K h) M sx) {meminst : MemInst} :
      Spec.mem z x = some meminst →
      (((cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat : Nat) : Rat) + ((K * M.i : Nat) : Rat) / (8 : Rat) > (meminst.BYTES.length : Rat) →
      Spec.Step_read (Config.mk z [Instr.CONST at_.toNumType i, Instr.VLOAD VecType.V128 (some (VLoadOp.SHAPE_X (Sz.mk K h) M sx h_1)) x ao]) [Instr.TRAP]
  | vload_pack_val {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {K : Nat} {M : Dim} {sx : Sx} {x : Idx}
      {ao : MemArg} {c : Vec_ VecType.V128} {js : List (iN K)} {jnn : Jnn} (h : Sz.mk_ok K)
      (h_1 : VLoadOp.SHAPE_X_ok VecType.V128 (Sz.mk K h) M sx) (h_2 : Shape.X_ok jnn.toLaneType M)
      {is : List (iN (Spec.jsizenn jnn))} :
      js.length = M.i →
      (∀ j k, (j, k) ∈ js.zipIdx → ∃ meminst ∈ Spec.mem z x, ∃ n ∈ Rat.toNat? ((((cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat : Nat) : Rat) + ((k * K : Nat) : Rat) / (8 : Rat)), 8 ∣ K ∧ (n + K / 8 ≤ meminst.BYTES.length ∧ Spec.ibytes_ K j = some ((meminst.BYTES.drop n).take (K / 8)))) →
      (js.mapM fun j_1 => Spec.extend__ K (Spec.jsizenn jnn) sx j_1) = some is →
      Spec.inv_lanes_ (Shape.X jnn.toLaneType M h_2) (cast (Lane__of_Jnn_2 jnn) is) = some c →
      Spec.jsizenn jnn = K * 2 →
      Spec.Step_read (Config.mk z [Instr.CONST at_.toNumType i, Instr.VLOAD VecType.V128 (some (VLoadOp.SHAPE_X (Sz.mk K h) M sx h_1)) x ao]) [Instr.VCONST VecType.V128 c]
  | vload_splat_oob {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {N : Nat} {x : Idx} {ao : MemArg}
      (h : Sz.mk_ok N) {meminst : MemInst} :
      Spec.mem z x = some meminst →
      (((cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat : Nat) : Rat) + (N : Rat) / (8 : Rat) > (meminst.BYTES.length : Rat) →
      Spec.Step_read (Config.mk z [Instr.CONST at_.toNumType i, Instr.VLOAD VecType.V128 (some (VLoadOp.SPLAT (Sz.mk N h))) x ao]) [Instr.TRAP]
  | vload_splat_val {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {N : Nat} {x : Idx} {ao : MemArg}
      {c : Vec_ VecType.V128} {j : iN N} {jnn : Jnn} {M : Dim} (h : Sz.mk_ok N) {meminst : MemInst}
      (h_1 : Shape.X_ok jnn.toLaneType M) {c_1 : uN (Spec.lsize jnn.toLaneType)} :
      Spec.mem z x = some meminst →
      8 ∣ N →
      (cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat + N / 8 ≤ meminst.BYTES.length →
      Spec.ibytes_ N j = some ((meminst.BYTES.drop ((cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat)).take (N / 8)) →
      N = Spec.jsize jnn →
      N ≠ 0 →
      (M.i : Rat) = (128 : Rat) / (N : Rat) →
      uN.mk? (Spec.lsize jnn.toLaneType) j.toNat = some c_1 →
      Spec.inv_lanes_ (Shape.X jnn.toLaneType M h_1) (cast (Lane__of_Jnn_2 jnn) (List.replicate M.i c_1)) = some c →
      Spec.Step_read (Config.mk z [Instr.CONST at_.toNumType i, Instr.VLOAD VecType.V128 (some (VLoadOp.SPLAT (Sz.mk N h))) x ao]) [Instr.VCONST VecType.V128 c]
  | vload_zero_oob {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {N : Nat} {x : Idx} {ao : MemArg}
      (h : Sz.mk_ok N) (h_1 : VLoadOp.ZERO_ok VecType.V128 (Sz.mk N h)) {meminst : MemInst} :
      Spec.mem z x = some meminst →
      (((cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat : Nat) : Rat) + (N : Rat) / (8 : Rat) > (meminst.BYTES.length : Rat) →
      Spec.Step_read (Config.mk z [Instr.CONST at_.toNumType i, Instr.VLOAD VecType.V128 (some (VLoadOp.ZERO (Sz.mk N h) h_1)) x ao]) [Instr.TRAP]
  | vload_zero_val {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {N : Nat} {x : Idx} {ao : MemArg}
      {c : Vec_ VecType.V128} {j : iN N} (h : Sz.mk_ok N) (h_1 : VLoadOp.ZERO_ok VecType.V128 (Sz.mk N h))
      {meminst : MemInst} :
      Spec.mem z x = some meminst →
      8 ∣ N →
      (cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat + N / 8 ≤ meminst.BYTES.length →
      Spec.ibytes_ N j = some ((meminst.BYTES.drop ((cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat)).take (N / 8)) →
      Spec.extend__ N 128 Sx.U j = some c →
      Spec.Step_read (Config.mk z [Instr.CONST at_.toNumType i, Instr.VLOAD VecType.V128 (some (VLoadOp.ZERO (Sz.mk N h) h_1)) x ao]) [Instr.VCONST VecType.V128 c]
  | vload_lane_oob {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {c_1 : Vec_ VecType.V128} {N : Nat} {x : Idx}
      {ao : MemArg} {j : LaneIdx} (h : Sz.mk_ok N) {meminst : MemInst} :
      Spec.mem z x = some meminst →
      (((cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat : Nat) : Rat) + (N : Rat) / (8 : Rat) > (meminst.BYTES.length : Rat) →
      Spec.Step_read (Config.mk z [Instr.CONST at_.toNumType i, Instr.VCONST VecType.V128 c_1, Instr.VLOAD_LANE VecType.V128 (Sz.mk N h) x ao j]) [Instr.TRAP]
  | vload_lane_val {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {c_1 : Vec_ VecType.V128} {N : Nat} {x : Idx}
      {ao : MemArg} {j : LaneIdx} {c : Vec_ VecType.V128} {k : iN N} {jnn : Jnn} {M : Dim} (h : Sz.mk_ok N)
      {meminst : MemInst} (h_1 : Shape.X_ok jnn.toLaneType M)
      {lanes : List (Lane_ (Spec.lanetype (Shape.X jnn.toLaneType M h_1)))} {c_2 : uN (Spec.lsize jnn.toLaneType)} :
      Spec.mem z x = some meminst →
      8 ∣ N →
      (cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat + N / 8 ≤ meminst.BYTES.length →
      Spec.ibytes_ N k = some ((meminst.BYTES.drop ((cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat)).take (N / 8)) →
      N = Spec.jsize jnn →
      N ≠ 0 →
      (M.i : Rat) = (Spec.vsize VecType.V128 : Rat) / (N : Rat) →
      Spec.lanes_ (Shape.X jnn.toLaneType M h_1) c_1 = some lanes →
      j.toNat < lanes.length →
      uN.mk? (Spec.lsize jnn.toLaneType) k.toNat = some c_2 →
      Spec.inv_lanes_ (Shape.X jnn.toLaneType M h_1) (lanes.set j.toNat (cast (Lane__of_Jnn_3 jnn) c_2)) = some c →
      Spec.Step_read (Config.mk z [Instr.CONST at_.toNumType i, Instr.VCONST VecType.V128 c_1, Instr.VLOAD_LANE VecType.V128 (Sz.mk N h) x ao j]) [Instr.VCONST VecType.V128 c]
  | memory_size {z : State} {x : Idx} {at_ : AddrType} {n : uN (Spec.size at_.toNumType)} {lim : Limits}
      {meminst : MemInst} :
      Spec.mem z x = some meminst →
      n.toNat * (64 * Spec.Ki) = meminst.BYTES.length →
      meminst.TYPE = MemType.PAGE at_ lim none →
      Spec.Step_read (Config.mk z [Instr.MEMORY_SIZE x]) [Instr.CONST at_.toNumType (cast (Num__of_AddrType_2 at_) n)]
  | memory_fill_oob {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {val : Val} {n : uN (Spec.size at_.toNumType)}
      {x : Idx} {meminst : MemInst} :
      Spec.mem z x = some meminst →
      (cast (Num__of_AddrType at_) i).toNat + n.toNat > meminst.BYTES.length →
      Spec.Step_read (Config.mk z [Instr.CONST at_.toNumType i, val.toInstr, Instr.CONST at_.toNumType (cast (Num__of_AddrType_2 at_) n), Instr.MEMORY_FILL x]) [Instr.TRAP]
  | memory_fill_zero {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {val : Val} {n : uN (Spec.size at_.toNumType)}
      {x : Idx} {b : Bool} :
      ¬ Spec.Step_read.before_memory_fill_zero (Config.mk z [Instr.CONST at_.toNumType i, val.toInstr, Instr.CONST at_.toNumType (cast (Num__of_AddrType_2 at_) n), Instr.MEMORY_FILL x]) →
      Spec.is_shared z x = some b →
      ¬ b = true →
      n.toNat = 0 →
      Spec.Step_read (Config.mk z [Instr.CONST at_.toNumType i, val.toInstr, Instr.CONST at_.toNumType (cast (Num__of_AddrType_2 at_) n), Instr.MEMORY_FILL x]) []
  | memory_fill_succ {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {val : Val} {n : uN (Spec.size at_.toNumType)}
      {x : Idx} {b : Bool} (h : Sz.mk_ok 8) (h_1 : StoreOp.Inn.mk_ok AddrType.I32 (Sz.mk 8 h))
      {c c_1 c_2 c_3 : uN (Spec.size at_.toNumType)} :
      ¬ Spec.Step_read.before_memory_fill_succ (Config.mk z [Instr.CONST at_.toNumType i, val.toInstr, Instr.CONST at_.toNumType (cast (Num__of_AddrType_2 at_) n), Instr.MEMORY_FILL x]) →
      Spec.is_shared z x = some b →
      ¬ b = true →
      uN.mk? (Spec.size at_.toNumType) (cast (Num__of_AddrType at_) i).toNat = some c →
      uN.mk? (Spec.size at_.toNumType) 1 = some c_1 →
      uN.mk? (Spec.size at_.toNumType) (Spec.iadd_ (Spec.size at_.toNumType) c c_1).toNat = some c_2 →
      1 ≤ n.toNat →
      uN.mk? (Spec.size at_.toNumType) (n.toNat - 1) = some c_3 →
      Spec.Step_read (Config.mk z [Instr.CONST at_.toNumType i, val.toInstr, Instr.CONST at_.toNumType (cast (Num__of_AddrType_2 at_) n), Instr.MEMORY_FILL x]) [Instr.CONST at_.toNumType i, val.toInstr, Instr.STORE NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 8 h) h_1)) x Spec.memarg0, Instr.CONST at_.toNumType (cast (Num__of_AddrType_2 at_) c_2), val.toInstr, Instr.CONST at_.toNumType (cast (Num__of_AddrType_2 at_) c_3), Instr.MEMORY_FILL x]
  | memory_copy_oob {z : State} {at_1 : AddrType} {i_1 : Num_ at_1.toNumType} {at_2 : AddrType}
      {i_2 : Num_ at_2.toNumType} {at' : AddrType} {n : uN (Spec.size at'.toNumType)} {x_1 x_2 : Idx}
      {meminst meminst_1 : MemInst} :
      Spec.mem z x_1 = some meminst →
      Spec.mem z x_2 = some meminst_1 →
      (cast (Num__of_AddrType at_1) i_1).toNat + n.toNat > meminst.BYTES.length ∨ (cast (Num__of_AddrType at_2) i_2).toNat + n.toNat > meminst_1.BYTES.length →
      Spec.Step_read (Config.mk z [Instr.CONST at_1.toNumType i_1, Instr.CONST at_2.toNumType i_2, Instr.CONST at'.toNumType (cast (Num__of_AddrType_2 at') n), Instr.MEMORY_COPY x_1 x_2]) [Instr.TRAP]
  | memory_copy_zero {z : State} {at_1 : AddrType} {i_1 : Num_ at_1.toNumType} {at_2 : AddrType}
      {i_2 : Num_ at_2.toNumType} {at' : AddrType} {n : uN (Spec.size at'.toNumType)} {x_1 x_2 : Idx} {b b_1 : Bool} :
      ¬ Spec.Step_read.before_memory_copy_zero (Config.mk z [Instr.CONST at_1.toNumType i_1, Instr.CONST at_2.toNumType i_2, Instr.CONST at'.toNumType (cast (Num__of_AddrType_2 at') n), Instr.MEMORY_COPY x_1 x_2]) →
      Spec.is_shared z x_1 = some b →
      ¬ b = true →
      Spec.is_shared z x_2 = some b_1 →
      ¬ b_1 = true →
      n.toNat = 0 →
      Spec.Step_read (Config.mk z [Instr.CONST at_1.toNumType i_1, Instr.CONST at_2.toNumType i_2, Instr.CONST at'.toNumType (cast (Num__of_AddrType_2 at') n), Instr.MEMORY_COPY x_1 x_2]) []
  | memory_copy_le {z : State} {at_1 : AddrType} {i_1 : Num_ at_1.toNumType} {at_2 : AddrType}
      {i_2 : Num_ at_2.toNumType} {at' : AddrType} {n : uN (Spec.size at'.toNumType)} {x_1 x_2 : Idx} {b b_1 : Bool}
      (h : Sz.mk_ok 8) (h_1 : LoadOp.Inn.mk_ok AddrType.I32 (Sz.mk 8 h) Sx.U)
      (h_2 : StoreOp.Inn.mk_ok AddrType.I32 (Sz.mk 8 h)) {c c_1 c_2 : uN (Spec.size at_1.toNumType)}
      {c_3 c_4 c_5 : uN (Spec.size at_2.toNumType)} {c_6 : uN (Spec.size at'.toNumType)} :
      ¬ Spec.Step_read.before_memory_copy_le (Config.mk z [Instr.CONST at_1.toNumType i_1, Instr.CONST at_2.toNumType i_2, Instr.CONST at'.toNumType (cast (Num__of_AddrType_2 at') n), Instr.MEMORY_COPY x_1 x_2]) →
      Spec.is_shared z x_1 = some b →
      ¬ b = true →
      Spec.is_shared z x_2 = some b_1 →
      ¬ b_1 = true →
      (cast (Num__of_AddrType at_1) i_1).toNat ≤ (cast (Num__of_AddrType at_2) i_2).toNat →
      uN.mk? (Spec.size at_1.toNumType) (cast (Num__of_AddrType at_1) i_1).toNat = some c →
      uN.mk? (Spec.size at_1.toNumType) 1 = some c_1 →
      uN.mk? (Spec.size at_1.toNumType) (Spec.iadd_ (Spec.size at_1.toNumType) c c_1).toNat = some c_2 →
      uN.mk? (Spec.size at_2.toNumType) (cast (Num__of_AddrType at_2) i_2).toNat = some c_3 →
      uN.mk? (Spec.size at_2.toNumType) 1 = some c_4 →
      uN.mk? (Spec.size at_2.toNumType) (Spec.iadd_ (Spec.size at_2.toNumType) c_3 c_4).toNat = some c_5 →
      1 ≤ n.toNat →
      uN.mk? (Spec.size at'.toNumType) (n.toNat - 1) = some c_6 →
      Spec.Step_read (Config.mk z [Instr.CONST at_1.toNumType i_1, Instr.CONST at_2.toNumType i_2, Instr.CONST at'.toNumType (cast (Num__of_AddrType_2 at') n), Instr.MEMORY_COPY x_1 x_2]) [Instr.CONST at_1.toNumType i_1, Instr.CONST at_2.toNumType i_2, Instr.LOAD NumType.I32 (some (LoadOp.Inn.mk (Sz.mk 8 h) Sx.U h_1)) x_2 Spec.memarg0, Instr.STORE NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 8 h) h_2)) x_1 Spec.memarg0, Instr.CONST at_1.toNumType (cast (Num__of_AddrType_2 at_1) c_2), Instr.CONST at_2.toNumType (cast (Num__of_AddrType_2 at_2) c_5), Instr.CONST at'.toNumType (cast (Num__of_AddrType_2 at') c_6), Instr.MEMORY_COPY x_1 x_2]
  | memory_copy_gt {z : State} {at_1 : AddrType} {i_1 : Num_ at_1.toNumType} {at_2 : AddrType}
      {i_2 : Num_ at_2.toNumType} {at' : AddrType} {n : uN (Spec.size at'.toNumType)} {x_1 x_2 : Idx} {b b_1 : Bool}
      {c : uN (Spec.size at_1.toNumType)} {c_1 : uN (Spec.size at_2.toNumType)} (h : Sz.mk_ok 8)
      (h_1 : LoadOp.Inn.mk_ok AddrType.I32 (Sz.mk 8 h) Sx.U) (h_2 : StoreOp.Inn.mk_ok AddrType.I32 (Sz.mk 8 h))
      {c_2 : uN (Spec.size at'.toNumType)} :
      ¬ Spec.Step_read.before_memory_copy_gt (Config.mk z [Instr.CONST at_1.toNumType i_1, Instr.CONST at_2.toNumType i_2, Instr.CONST at'.toNumType (cast (Num__of_AddrType_2 at') n), Instr.MEMORY_COPY x_1 x_2]) →
      Spec.is_shared z x_1 = some b →
      ¬ b = true →
      Spec.is_shared z x_2 = some b_1 →
      ¬ b_1 = true →
      1 ≤ (cast (Num__of_AddrType at_1) i_1).toNat + n.toNat →
      uN.mk? (Spec.size at_1.toNumType) (((cast (Num__of_AddrType at_1) i_1).toNat + n.toNat) - 1) = some c →
      1 ≤ (cast (Num__of_AddrType at_2) i_2).toNat + n.toNat →
      uN.mk? (Spec.size at_2.toNumType) (((cast (Num__of_AddrType at_2) i_2).toNat + n.toNat) - 1) = some c_1 →
      1 ≤ n.toNat →
      uN.mk? (Spec.size at'.toNumType) (n.toNat - 1) = some c_2 →
      Spec.Step_read (Config.mk z [Instr.CONST at_1.toNumType i_1, Instr.CONST at_2.toNumType i_2, Instr.CONST at'.toNumType (cast (Num__of_AddrType_2 at') n), Instr.MEMORY_COPY x_1 x_2]) [Instr.CONST at_1.toNumType (cast (Num__of_AddrType_2 at_1) c), Instr.CONST at_2.toNumType (cast (Num__of_AddrType_2 at_2) c_1), Instr.LOAD NumType.I32 (some (LoadOp.Inn.mk (Sz.mk 8 h) Sx.U h_1)) x_2 Spec.memarg0, Instr.STORE NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 8 h) h_2)) x_1 Spec.memarg0, Instr.CONST at_1.toNumType i_1, Instr.CONST at_2.toNumType i_2, Instr.CONST at'.toNumType (cast (Num__of_AddrType_2 at') c_2), Instr.MEMORY_COPY x_1 x_2]
  | memory_init_oob {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {j : Num_ NumType.I32} {n : uN 32} {x y : Idx}
      {meminst : MemInst} {datainst : DataInst} :
      Spec.mem z x = some meminst →
      Spec.data z y = some datainst →
      (cast (Num__of_AddrType at_) i).toNat + n.toNat > meminst.BYTES.length ∨ j.toNat + n.toNat > datainst.BYTES.length →
      Spec.Step_read (Config.mk z [Instr.CONST at_.toNumType i, Instr.CONST NumType.I32 j, Instr.CONST NumType.I32 n, Instr.MEMORY_INIT x y]) [Instr.TRAP]
  | memory_init_zero {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {j : Num_ NumType.I32} {n : uN 32} {x y : Idx}
      {b : Bool} :
      ¬ Spec.Step_read.before_memory_init_zero (Config.mk z [Instr.CONST at_.toNumType i, Instr.CONST NumType.I32 j, Instr.CONST NumType.I32 n, Instr.MEMORY_INIT x y]) →
      Spec.is_shared z x = some b →
      ¬ b = true →
      n.toNat = 0 →
      Spec.Step_read (Config.mk z [Instr.CONST at_.toNumType i, Instr.CONST NumType.I32 j, Instr.CONST NumType.I32 n, Instr.MEMORY_INIT x y]) []
  | memory_init_succ {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {j : Num_ NumType.I32} {n : uN 32} {x y : Idx}
      {b : Bool} {datainst : DataInst} {byte : Byte} {c : uN 32} (h : Sz.mk_ok 8)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I32 (Sz.mk 8 h)) {c_1 c_2 c_3 : uN (Spec.size at_.toNumType)} {c_4 : uN 32} :
      ¬ Spec.Step_read.before_memory_init_succ (Config.mk z [Instr.CONST at_.toNumType i, Instr.CONST NumType.I32 j, Instr.CONST NumType.I32 n, Instr.MEMORY_INIT x y]) →
      Spec.is_shared z x = some b →
      ¬ b = true →
      Spec.data z y = some datainst →
      datainst.BYTES[j.toNat]? = some byte →
      uN.mk? 32 byte.toNat = some c →
      uN.mk? (Spec.size at_.toNumType) (cast (Num__of_AddrType at_) i).toNat = some c_1 →
      uN.mk? (Spec.size at_.toNumType) 1 = some c_2 →
      uN.mk? (Spec.size at_.toNumType) (Spec.iadd_ (Spec.size at_.toNumType) c_1 c_2).toNat = some c_3 →
      1 ≤ n.toNat →
      uN.mk? 32 (n.toNat - 1) = some c_4 →
      Spec.Step_read (Config.mk z [Instr.CONST at_.toNumType i, Instr.CONST NumType.I32 j, Instr.CONST NumType.I32 n, Instr.MEMORY_INIT x y]) [Instr.CONST at_.toNumType i, Instr.CONST NumType.I32 c, Instr.STORE NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 8 h) h_1)) x Spec.memarg0, Instr.CONST at_.toNumType (cast (Num__of_AddrType_2 at_) c_3), Instr.CONST NumType.I32 (Spec.iadd_ 32 j (BitVec.ofNat 32 1)), Instr.CONST NumType.I32 c_4, Instr.MEMORY_INIT x y]
  | ref_null {z : State} {ht : HeapType} :
      Spec.Step_read (Config.mk z [Instr.REF_NULL ht]) [Instr.REF_NULL_ADDR]
  | ref_func {z : State} {x : Idx} {funcaddr : FuncAddr} :
      (Spec.f z).MODULE.FUNCS[x.toNat]? = some funcaddr →
      Spec.Step_read (Config.mk z [Instr.REF_FUNC x]) [Instr.REF_FUNC_ADDR funcaddr]
  | ref_test_true {s : Store} {f : Frame} {ref : Ref} {rt reftype : RefType} :
      Spec.inst_reftype f.MODULE rt = some reftype →
      Spec.Ref_ok s ref reftype →
      Spec.Step_read (Config.mk (State.mk s f) [ref.toInstr, Instr.REF_TEST rt]) [Instr.CONST NumType.I32 (BitVec.ofNat 32 1)]
  | ref_test_false {s : Store} {f : Frame} {ref : Ref} {rt : RefType} :
      ¬ Spec.Step_read.before_ref_test_false (Config.mk (State.mk s f) [ref.toInstr, Instr.REF_TEST rt]) →
      Spec.Step_read (Config.mk (State.mk s f) [ref.toInstr, Instr.REF_TEST rt]) [Instr.CONST NumType.I32 (BitVec.ofNat 32 0)]
  | ref_cast_succeed {s : Store} {f : Frame} {ref : Ref} {rt reftype : RefType} :
      Spec.inst_reftype f.MODULE rt = some reftype →
      Spec.Ref_ok s ref reftype →
      Spec.Step_read (Config.mk (State.mk s f) [ref.toInstr, Instr.REF_CAST rt]) [ref.toInstr]
  | ref_cast_fail {s : Store} {f : Frame} {ref : Ref} {rt : RefType} :
      ¬ Spec.Step_read.before_ref_cast_fail (Config.mk (State.mk s f) [ref.toInstr, Instr.REF_CAST rt]) →
      Spec.Step_read (Config.mk (State.mk s f) [ref.toInstr, Instr.REF_CAST rt]) [Instr.TRAP]
  | struct_new_default {z : State} {x : Idx} {vals : List Val} {mut?s : List (Option Mut)} {zts : List StorageType}
      {deftype : DefType} :
      Spec.type z x = some deftype →
      mut?s.length = zts.length →
      Spec.Expand deftype (CompType.STRUCT ((List.zip mut?s zts).map fun (mut?, zt) => FieldType.mk mut? zt)) →
      vals.length = zts.length →
      (∀ val zt_1, (val, zt_1) ∈ List.zip vals zts → Spec.default_ (Spec.unpack zt_1) = some (some val)) →
      Spec.Step_read (Config.mk z [Instr.STRUCT_NEW_DEFAULT x]) (vals.map Val.toInstr ++ [Instr.STRUCT_NEW x])
  | struct_get_null {z : State} {sx? : Option Sx} {x : Idx} {i : FieldIdx} :
      Spec.Step_read (Config.mk z [Instr.REF_NULL_ADDR, Instr.STRUCT_GET sx? x i]) [Instr.TRAP]
  | struct_get_struct {z : State} {a : Addr} {sx? : Option Sx} {x : Idx} {i : FieldIdx} {zts : List StorageType}
      {mut?s : List (Option Mut)} {deftype : DefType} {storagetype : StorageType} {structinst : StructInst}
      {fieldval : FieldVal} {val : Val} :
      Spec.type z x = some deftype →
      mut?s.length = zts.length →
      Spec.Expand deftype (CompType.STRUCT ((List.zip mut?s zts).map fun (mut?, zt) => FieldType.mk mut? zt)) →
      zts[i.toNat]? = some storagetype →
      (Spec.s z).STRUCTS[a]? = some structinst →
      structinst.FIELDS[i.toNat]? = some fieldval →
      Spec.unpackfield_ storagetype sx? fieldval = some val →
      Spec.Step_read (Config.mk z [Instr.REF_STRUCT_ADDR a, Instr.STRUCT_GET sx? x i]) [val.toInstr]
  | array_new_default {z : State} {n : uN 32} {x : Idx} {val : Val} {mut? : Option Mut} {zt : StorageType}
      {deftype : DefType} :
      Spec.type z x = some deftype →
      Spec.Expand deftype (CompType.ARRAY (FieldType.mk mut? zt)) →
      Spec.default_ (Spec.unpack zt) = some (some val) →
      Spec.Step_read (Config.mk z [Instr.CONST NumType.I32 n, Instr.ARRAY_NEW_DEFAULT x]) (List.replicate n.toNat val.toInstr ++ [Instr.ARRAY_NEW_FIXED x n])
  | array_new_elem_oob {z : State} {i : Num_ NumType.I32} {n : uN 32} {x y : Idx} {eleminst : ElemInst} :
      Spec.elem z y = some eleminst →
      i.toNat + n.toNat > eleminst.REFS.length →
      Spec.Step_read (Config.mk z [Instr.CONST NumType.I32 i, Instr.CONST NumType.I32 n, Instr.ARRAY_NEW_ELEM x y]) [Instr.TRAP]
  | array_new_elem_alloc {z : State} {i : Num_ NumType.I32} {n : uN 32} {x y : Idx} {refs : List Ref}
      {eleminst : ElemInst} :
      refs.length = n.toNat →
      Spec.elem z y = some eleminst →
      i.toNat + n.toNat ≤ eleminst.REFS.length →
      refs = (eleminst.REFS.drop i.toNat).take n.toNat →
      Spec.Step_read (Config.mk z [Instr.CONST NumType.I32 i, Instr.CONST NumType.I32 n, Instr.ARRAY_NEW_ELEM x y]) (refs.map Ref.toInstr ++ [Instr.ARRAY_NEW_FIXED x n])
  | array_new_data_oob {z : State} {i : Num_ NumType.I32} {n : uN 32} {x y : Idx} {mut? : Option Mut} {zt : StorageType}
      {deftype : DefType} {n_1 : Nat} {datainst : DataInst} :
      Spec.type z x = some deftype →
      Spec.Expand deftype (CompType.ARRAY (FieldType.mk mut? zt)) →
      Spec.zsize zt = some n_1 →
      Spec.data z y = some datainst →
      (i.toNat : Rat) + ((n.toNat * n_1 : Nat) : Rat) / (8 : Rat) > (datainst.BYTES.length : Rat) →
      Spec.Step_read (Config.mk z [Instr.CONST NumType.I32 i, Instr.CONST NumType.I32 n, Instr.ARRAY_NEW_DATA x y]) [Instr.TRAP]
  | array_new_data_num {z : State} {i : Num_ NumType.I32} {n : uN 32} {x y : Idx} {zt : StorageType}
      {cs : List (Lit_ zt)} {mut? : Option Mut} {deftype : DefType} {bytess : List (List Byte)} {n_1 : Nat}
      {datainst : DataInst} {instrs : List Instr} :
      Spec.type z x = some deftype →
      Spec.Expand deftype (CompType.ARRAY (FieldType.mk mut? zt)) →
      cs.length = n.toNat →
      (cs.mapM fun c => Spec.zbytes_ zt c) = some bytess →
      Spec.zsize zt = some n_1 →
      8 ∣ n_1 →
      Spec.data z y = some datainst →
      8 ∣ n.toNat * n_1 →
      i.toNat + (n.toNat * n_1) / 8 ≤ datainst.BYTES.length →
      Spec.concatn_ bytess (n_1 / 8) = some ((datainst.BYTES.drop i.toNat).take ((n.toNat * n_1) / 8)) →
      (cs.mapM fun c_1 => do let consttype ← Spec.cunpack zt; let lit ← Spec.cunpacknum_ zt c_1 consttype; some (Spec.const consttype lit)) = some instrs →
      Spec.Step_read (Config.mk z [Instr.CONST NumType.I32 i, Instr.CONST NumType.I32 n, Instr.ARRAY_NEW_DATA x y]) (instrs ++ [Instr.ARRAY_NEW_FIXED x n])
  | array_get_null {z : State} {i : Num_ NumType.I32} {sx? : Option Sx} {x : Idx} :
      Spec.Step_read (Config.mk z [Instr.REF_NULL_ADDR, Instr.CONST NumType.I32 i, Instr.ARRAY_GET sx? x]) [Instr.TRAP]
  | array_get_oob {z : State} {a : Addr} {i : Num_ NumType.I32} {sx? : Option Sx} {x : Idx} {arrayinst : ArrayInst} :
      (Spec.s z).ARRAYS[a]? = some arrayinst →
      i.toNat ≥ arrayinst.FIELDS.length →
      Spec.Step_read (Config.mk z [Instr.REF_ARRAY_ADDR a, Instr.CONST NumType.I32 i, Instr.ARRAY_GET sx? x]) [Instr.TRAP]
  | array_get_array {z : State} {a : Addr} {i : Num_ NumType.I32} {sx? : Option Sx} {x : Idx} {zt : StorageType}
      {mut? : Option Mut} {deftype : DefType} {arrayinst : ArrayInst} {fieldval : FieldVal} {val : Val} :
      Spec.type z x = some deftype →
      Spec.Expand deftype (CompType.ARRAY (FieldType.mk mut? zt)) →
      (Spec.s z).ARRAYS[a]? = some arrayinst →
      arrayinst.FIELDS[i.toNat]? = some fieldval →
      Spec.unpackfield_ zt sx? fieldval = some val →
      Spec.Step_read (Config.mk z [Instr.REF_ARRAY_ADDR a, Instr.CONST NumType.I32 i, Instr.ARRAY_GET sx? x]) [val.toInstr]
  | array_len_null {z : State} :
      Spec.Step_read (Config.mk z [Instr.REF_NULL_ADDR, Instr.ARRAY_LEN]) [Instr.TRAP]
  | array_len_array {z : State} {a : Addr} {arrayinst : ArrayInst} {c : uN 32} :
      (Spec.s z).ARRAYS[a]? = some arrayinst →
      uN.mk? 32 arrayinst.FIELDS.length = some c →
      Spec.Step_read (Config.mk z [Instr.REF_ARRAY_ADDR a, Instr.ARRAY_LEN]) [Instr.CONST NumType.I32 c]
  | array_fill_null {z : State} {i : Num_ NumType.I32} {val : Val} {n : uN 32} {x : Idx} :
      Spec.Step_read (Config.mk z [Instr.REF_NULL_ADDR, Instr.CONST NumType.I32 i, val.toInstr, Instr.CONST NumType.I32 n, Instr.ARRAY_FILL x]) [Instr.TRAP]
  | array_fill_oob {z : State} {a : Addr} {i : Num_ NumType.I32} {val : Val} {n : uN 32} {x : Idx}
      {arrayinst : ArrayInst} :
      (Spec.s z).ARRAYS[a]? = some arrayinst →
      i.toNat + n.toNat > arrayinst.FIELDS.length →
      Spec.Step_read (Config.mk z [Instr.REF_ARRAY_ADDR a, Instr.CONST NumType.I32 i, val.toInstr, Instr.CONST NumType.I32 n, Instr.ARRAY_FILL x]) [Instr.TRAP]
  | array_fill_zero {z : State} {a : Addr} {i : Num_ NumType.I32} {val : Val} {n : uN 32} {x : Idx} :
      ¬ Spec.Step_read.before_array_fill_zero (Config.mk z [Instr.REF_ARRAY_ADDR a, Instr.CONST NumType.I32 i, val.toInstr, Instr.CONST NumType.I32 n, Instr.ARRAY_FILL x]) →
      n.toNat = 0 →
      Spec.Step_read (Config.mk z [Instr.REF_ARRAY_ADDR a, Instr.CONST NumType.I32 i, val.toInstr, Instr.CONST NumType.I32 n, Instr.ARRAY_FILL x]) []
  | array_fill_succ {z : State} {a : Addr} {i : Num_ NumType.I32} {val : Val} {n : uN 32} {x : Idx} {c c_1 : uN 32} :
      ¬ Spec.Step_read.before_array_fill_succ (Config.mk z [Instr.REF_ARRAY_ADDR a, Instr.CONST NumType.I32 i, val.toInstr, Instr.CONST NumType.I32 n, Instr.ARRAY_FILL x]) →
      uN.mk? 32 (i.toNat + 1) = some c →
      1 ≤ n.toNat →
      uN.mk? 32 (n.toNat - 1) = some c_1 →
      Spec.Step_read (Config.mk z [Instr.REF_ARRAY_ADDR a, Instr.CONST NumType.I32 i, val.toInstr, Instr.CONST NumType.I32 n, Instr.ARRAY_FILL x]) [Instr.REF_ARRAY_ADDR a, Instr.CONST NumType.I32 i, val.toInstr, Instr.ARRAY_SET x, Instr.REF_ARRAY_ADDR a, Instr.CONST NumType.I32 c, val.toInstr, Instr.CONST NumType.I32 c_1, Instr.ARRAY_FILL x]
  | array_copy_null1 {z : State} {i_1 : Num_ NumType.I32} {ref : Ref} {i_2 : Num_ NumType.I32} {n : uN 32}
      {x_1 x_2 : Idx} :
      Spec.Step_read (Config.mk z [Instr.REF_NULL_ADDR, Instr.CONST NumType.I32 i_1, ref.toInstr, Instr.CONST NumType.I32 i_2, Instr.CONST NumType.I32 n, Instr.ARRAY_COPY x_1 x_2]) [Instr.TRAP]
  | array_copy_null2 {z : State} {ref : Ref} {i_1 i_2 : Num_ NumType.I32} {n : uN 32} {x_1 x_2 : Idx} :
      Spec.Step_read (Config.mk z [ref.toInstr, Instr.CONST NumType.I32 i_1, Instr.REF_NULL_ADDR, Instr.CONST NumType.I32 i_2, Instr.CONST NumType.I32 n, Instr.ARRAY_COPY x_1 x_2]) [Instr.TRAP]
  | array_copy_oob1 {z : State} {a_1 : Addr} {i_1 : Num_ NumType.I32} {a_2 : Addr} {i_2 : Num_ NumType.I32} {n : uN 32}
      {x_1 x_2 : Idx} {arrayinst : ArrayInst} :
      (Spec.s z).ARRAYS[a_1]? = some arrayinst →
      i_1.toNat + n.toNat > arrayinst.FIELDS.length →
      Spec.Step_read (Config.mk z [Instr.REF_ARRAY_ADDR a_1, Instr.CONST NumType.I32 i_1, Instr.REF_ARRAY_ADDR a_2, Instr.CONST NumType.I32 i_2, Instr.CONST NumType.I32 n, Instr.ARRAY_COPY x_1 x_2]) [Instr.TRAP]
  | array_copy_oob2 {z : State} {a_1 : Addr} {i_1 : Num_ NumType.I32} {a_2 : Addr} {i_2 : Num_ NumType.I32} {n : uN 32}
      {x_1 x_2 : Idx} {arrayinst : ArrayInst} :
      (Spec.s z).ARRAYS[a_2]? = some arrayinst →
      i_2.toNat + n.toNat > arrayinst.FIELDS.length →
      Spec.Step_read (Config.mk z [Instr.REF_ARRAY_ADDR a_1, Instr.CONST NumType.I32 i_1, Instr.REF_ARRAY_ADDR a_2, Instr.CONST NumType.I32 i_2, Instr.CONST NumType.I32 n, Instr.ARRAY_COPY x_1 x_2]) [Instr.TRAP]
  | array_copy_zero {z : State} {a_1 : Addr} {i_1 : Num_ NumType.I32} {a_2 : Addr} {i_2 : Num_ NumType.I32} {n : uN 32}
      {x_1 x_2 : Idx} :
      ¬ Spec.Step_read.before_array_copy_zero (Config.mk z [Instr.REF_ARRAY_ADDR a_1, Instr.CONST NumType.I32 i_1, Instr.REF_ARRAY_ADDR a_2, Instr.CONST NumType.I32 i_2, Instr.CONST NumType.I32 n, Instr.ARRAY_COPY x_1 x_2]) →
      n.toNat = 0 →
      Spec.Step_read (Config.mk z [Instr.REF_ARRAY_ADDR a_1, Instr.CONST NumType.I32 i_1, Instr.REF_ARRAY_ADDR a_2, Instr.CONST NumType.I32 i_2, Instr.CONST NumType.I32 n, Instr.ARRAY_COPY x_1 x_2]) []
  | array_copy_le {z : State} {a_1 : Addr} {i_1 : Num_ NumType.I32} {a_2 : Addr} {i_2 : Num_ NumType.I32} {n : uN 32}
      {x_1 x_2 : Idx} {sx? : Option Sx} {mut? : Option Mut} {zt_2 : StorageType} {deftype : DefType} {c c_1 c_2 : uN 32} :
      ¬ Spec.Step_read.before_array_copy_le (Config.mk z [Instr.REF_ARRAY_ADDR a_1, Instr.CONST NumType.I32 i_1, Instr.REF_ARRAY_ADDR a_2, Instr.CONST NumType.I32 i_2, Instr.CONST NumType.I32 n, Instr.ARRAY_COPY x_1 x_2]) →
      Spec.type z x_2 = some deftype →
      Spec.Expand deftype (CompType.ARRAY (FieldType.mk mut? zt_2)) →
      i_1.toNat ≤ i_2.toNat →
      sx? = Spec.sx zt_2 →
      uN.mk? 32 (i_1.toNat + 1) = some c →
      uN.mk? 32 (i_2.toNat + 1) = some c_1 →
      1 ≤ n.toNat →
      uN.mk? 32 (n.toNat - 1) = some c_2 →
      Spec.Step_read (Config.mk z [Instr.REF_ARRAY_ADDR a_1, Instr.CONST NumType.I32 i_1, Instr.REF_ARRAY_ADDR a_2, Instr.CONST NumType.I32 i_2, Instr.CONST NumType.I32 n, Instr.ARRAY_COPY x_1 x_2]) [Instr.REF_ARRAY_ADDR a_1, Instr.CONST NumType.I32 i_1, Instr.REF_ARRAY_ADDR a_2, Instr.CONST NumType.I32 i_2, Instr.ARRAY_GET sx? x_2, Instr.ARRAY_SET x_1, Instr.REF_ARRAY_ADDR a_1, Instr.CONST NumType.I32 c, Instr.REF_ARRAY_ADDR a_2, Instr.CONST NumType.I32 c_1, Instr.CONST NumType.I32 c_2, Instr.ARRAY_COPY x_1 x_2]
  | array_copy_gt {z : State} {a_1 : Addr} {i_1 : Num_ NumType.I32} {a_2 : Addr} {i_2 : Num_ NumType.I32} {n : uN 32}
      {x_1 x_2 : Idx} {sx? : Option Sx} {mut? : Option Mut} {zt_2 : StorageType} {deftype : DefType} {c c_1 c_2 : uN 32} :
      ¬ Spec.Step_read.before_array_copy_gt (Config.mk z [Instr.REF_ARRAY_ADDR a_1, Instr.CONST NumType.I32 i_1, Instr.REF_ARRAY_ADDR a_2, Instr.CONST NumType.I32 i_2, Instr.CONST NumType.I32 n, Instr.ARRAY_COPY x_1 x_2]) →
      Spec.type z x_2 = some deftype →
      Spec.Expand deftype (CompType.ARRAY (FieldType.mk mut? zt_2)) →
      sx? = Spec.sx zt_2 →
      1 ≤ i_1.toNat + n.toNat →
      uN.mk? 32 ((i_1.toNat + n.toNat) - 1) = some c →
      1 ≤ i_2.toNat + n.toNat →
      uN.mk? 32 ((i_2.toNat + n.toNat) - 1) = some c_1 →
      1 ≤ n.toNat →
      uN.mk? 32 (n.toNat - 1) = some c_2 →
      Spec.Step_read (Config.mk z [Instr.REF_ARRAY_ADDR a_1, Instr.CONST NumType.I32 i_1, Instr.REF_ARRAY_ADDR a_2, Instr.CONST NumType.I32 i_2, Instr.CONST NumType.I32 n, Instr.ARRAY_COPY x_1 x_2]) [Instr.REF_ARRAY_ADDR a_1, Instr.CONST NumType.I32 c, Instr.REF_ARRAY_ADDR a_2, Instr.CONST NumType.I32 c_1, Instr.ARRAY_GET sx? x_2, Instr.ARRAY_SET x_1, Instr.REF_ARRAY_ADDR a_1, Instr.CONST NumType.I32 i_1, Instr.REF_ARRAY_ADDR a_2, Instr.CONST NumType.I32 i_2, Instr.CONST NumType.I32 c_2, Instr.ARRAY_COPY x_1 x_2]
  | array_init_elem_null {z : State} {i j : Num_ NumType.I32} {n : uN 32} {x y : Idx} :
      Spec.Step_read (Config.mk z [Instr.REF_NULL_ADDR, Instr.CONST NumType.I32 i, Instr.CONST NumType.I32 j, Instr.CONST NumType.I32 n, Instr.ARRAY_INIT_ELEM x y]) [Instr.TRAP]
  | array_init_elem_oob1 {z : State} {a : Addr} {i j : Num_ NumType.I32} {n : uN 32} {x y : Idx} {arrayinst : ArrayInst} :
      (Spec.s z).ARRAYS[a]? = some arrayinst →
      i.toNat + n.toNat > arrayinst.FIELDS.length →
      Spec.Step_read (Config.mk z [Instr.REF_ARRAY_ADDR a, Instr.CONST NumType.I32 i, Instr.CONST NumType.I32 j, Instr.CONST NumType.I32 n, Instr.ARRAY_INIT_ELEM x y]) [Instr.TRAP]
  | array_init_elem_oob2 {z : State} {a : Addr} {i j : Num_ NumType.I32} {n : uN 32} {x y : Idx} {eleminst : ElemInst} :
      Spec.elem z y = some eleminst →
      j.toNat + n.toNat > eleminst.REFS.length →
      Spec.Step_read (Config.mk z [Instr.REF_ARRAY_ADDR a, Instr.CONST NumType.I32 i, Instr.CONST NumType.I32 j, Instr.CONST NumType.I32 n, Instr.ARRAY_INIT_ELEM x y]) [Instr.TRAP]
  | array_init_elem_zero {z : State} {a : Addr} {i j : Num_ NumType.I32} {n : uN 32} {x y : Idx} :
      ¬ Spec.Step_read.before_array_init_elem_zero (Config.mk z [Instr.REF_ARRAY_ADDR a, Instr.CONST NumType.I32 i, Instr.CONST NumType.I32 j, Instr.CONST NumType.I32 n, Instr.ARRAY_INIT_ELEM x y]) →
      n.toNat = 0 →
      Spec.Step_read (Config.mk z [Instr.REF_ARRAY_ADDR a, Instr.CONST NumType.I32 i, Instr.CONST NumType.I32 j, Instr.CONST NumType.I32 n, Instr.ARRAY_INIT_ELEM x y]) []
  | array_init_elem_succ {z : State} {a : Addr} {i j : Num_ NumType.I32} {n : uN 32} {x y : Idx} {ref : Ref}
      {eleminst : ElemInst} {c c_1 c_2 : uN 32} :
      ¬ Spec.Step_read.before_array_init_elem_succ (Config.mk z [Instr.REF_ARRAY_ADDR a, Instr.CONST NumType.I32 i, Instr.CONST NumType.I32 j, Instr.CONST NumType.I32 n, Instr.ARRAY_INIT_ELEM x y]) →
      Spec.elem z y = some eleminst →
      eleminst.REFS[j.toNat]? = some ref →
      uN.mk? 32 (i.toNat + 1) = some c →
      uN.mk? 32 (j.toNat + 1) = some c_1 →
      1 ≤ n.toNat →
      uN.mk? 32 (n.toNat - 1) = some c_2 →
      Spec.Step_read (Config.mk z [Instr.REF_ARRAY_ADDR a, Instr.CONST NumType.I32 i, Instr.CONST NumType.I32 j, Instr.CONST NumType.I32 n, Instr.ARRAY_INIT_ELEM x y]) [Instr.REF_ARRAY_ADDR a, Instr.CONST NumType.I32 i, ref.toInstr, Instr.ARRAY_SET x, Instr.REF_ARRAY_ADDR a, Instr.CONST NumType.I32 c, Instr.CONST NumType.I32 c_1, Instr.CONST NumType.I32 c_2, Instr.ARRAY_INIT_ELEM x y]
  | array_init_data_null {z : State} {i j : Num_ NumType.I32} {n : uN 32} {x y : Idx} :
      Spec.Step_read (Config.mk z [Instr.REF_NULL_ADDR, Instr.CONST NumType.I32 i, Instr.CONST NumType.I32 j, Instr.CONST NumType.I32 n, Instr.ARRAY_INIT_DATA x y]) [Instr.TRAP]
  | array_init_data_oob1 {z : State} {a : Addr} {i j : Num_ NumType.I32} {n : uN 32} {x y : Idx} {arrayinst : ArrayInst} :
      (Spec.s z).ARRAYS[a]? = some arrayinst →
      i.toNat + n.toNat > arrayinst.FIELDS.length →
      Spec.Step_read (Config.mk z [Instr.REF_ARRAY_ADDR a, Instr.CONST NumType.I32 i, Instr.CONST NumType.I32 j, Instr.CONST NumType.I32 n, Instr.ARRAY_INIT_DATA x y]) [Instr.TRAP]
  | array_init_data_oob2 {z : State} {a : Addr} {i j : Num_ NumType.I32} {n : uN 32} {x y : Idx} {mut? : Option Mut}
      {zt : StorageType} {deftype : DefType} {n_1 : Nat} {datainst : DataInst} :
      Spec.type z x = some deftype →
      Spec.Expand deftype (CompType.ARRAY (FieldType.mk mut? zt)) →
      Spec.zsize zt = some n_1 →
      Spec.data z y = some datainst →
      (j.toNat : Rat) + ((n.toNat * n_1 : Nat) : Rat) / (8 : Rat) > (datainst.BYTES.length : Rat) →
      Spec.Step_read (Config.mk z [Instr.REF_ARRAY_ADDR a, Instr.CONST NumType.I32 i, Instr.CONST NumType.I32 j, Instr.CONST NumType.I32 n, Instr.ARRAY_INIT_DATA x y]) [Instr.TRAP]
  | array_init_data_zero {z : State} {a : Addr} {i j : Num_ NumType.I32} {n : uN 32} {x y : Idx} :
      ¬ Spec.Step_read.before_array_init_data_zero (Config.mk z [Instr.REF_ARRAY_ADDR a, Instr.CONST NumType.I32 i, Instr.CONST NumType.I32 j, Instr.CONST NumType.I32 n, Instr.ARRAY_INIT_DATA x y]) →
      n.toNat = 0 →
      Spec.Step_read (Config.mk z [Instr.REF_ARRAY_ADDR a, Instr.CONST NumType.I32 i, Instr.CONST NumType.I32 j, Instr.CONST NumType.I32 n, Instr.ARRAY_INIT_DATA x y]) []
  | array_init_data_num {z : State} {a : Addr} {i j : Num_ NumType.I32} {n : uN 32} {x y : Idx} {zt : StorageType}
      {c : Lit_ zt} {mut? : Option Mut} {deftype : DefType} {datainst : DataInst} {n_1 : Nat} {consttype : ConstType}
      {lit : Lit_ consttype.toStorageType} {c_1 : uN 32} {n_2 : Nat} {c_2 c_3 : uN 32} :
      ¬ Spec.Step_read.before_array_init_data_num (Config.mk z [Instr.REF_ARRAY_ADDR a, Instr.CONST NumType.I32 i, Instr.CONST NumType.I32 j, Instr.CONST NumType.I32 n, Instr.ARRAY_INIT_DATA x y]) →
      Spec.type z x = some deftype →
      Spec.Expand deftype (CompType.ARRAY (FieldType.mk mut? zt)) →
      Spec.data z y = some datainst →
      Spec.zsize zt = some n_1 →
      8 ∣ n_1 →
      j.toNat + n_1 / 8 ≤ datainst.BYTES.length →
      Spec.zbytes_ zt c = some ((datainst.BYTES.drop j.toNat).take (n_1 / 8)) →
      Spec.cunpack zt = some consttype →
      Spec.cunpacknum_ zt c consttype = some lit →
      uN.mk? 32 (i.toNat + 1) = some c_1 →
      Rat.toNat? ((j.toNat : Rat) + (n_1 : Rat) / (8 : Rat)) = some n_2 →
      uN.mk? 32 n_2 = some c_2 →
      1 ≤ n.toNat →
      uN.mk? 32 (n.toNat - 1) = some c_3 →
      Spec.Step_read (Config.mk z [Instr.REF_ARRAY_ADDR a, Instr.CONST NumType.I32 i, Instr.CONST NumType.I32 j, Instr.CONST NumType.I32 n, Instr.ARRAY_INIT_DATA x y]) [Instr.REF_ARRAY_ADDR a, Instr.CONST NumType.I32 i, Spec.const consttype lit, Instr.ARRAY_SET x, Instr.REF_ARRAY_ADDR a, Instr.CONST NumType.I32 c_1, Instr.CONST NumType.I32 c_2, Instr.CONST NumType.I32 c_3, Instr.ARRAY_INIT_DATA x y]
  | atomic_load_oob {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {inn : Inn}
      {storeop? : Option (StoreOp inn.toNumType)} {x : Idx} {ao : MemArg} {N n : Nat} {meminst : MemInst} :
      Spec.atomicsize inn.toNumType storeop? = some n →
      N = n →
      Spec.mem z x = some meminst →
      (((cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat : Nat) : Rat) + (N : Rat) / (8 : Rat) > (meminst.BYTES.length : Rat) →
      Spec.Step_read (Config.mk z [Instr.CONST at_.toNumType i, Instr.ATOMIC_LOAD inn.toNumType storeop? x ao]) [Instr.TRAP]
  | atomic_load_val {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {inn : Inn}
      {storeop? : Option (StoreOp inn.toNumType)} {x : Idx} {ao : MemArg} {N : Nat} {c : iN N} {n : Nat}
      {meminst : MemInst} {i_1 : iN (Spec.size inn.toNumType)} :
      Spec.atomicsize inn.toNumType storeop? = some n →
      N = n →
      Spec.aligned ((cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat) N = true →
      Spec.mem z x = some meminst →
      8 ∣ N →
      (cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat + N / 8 ≤ meminst.BYTES.length →
      Spec.ibytes_ N c = some ((meminst.BYTES.drop ((cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat)).take (N / 8)) →
      Spec.extend__ N (Spec.size inn.toNumType) Sx.U c = some i_1 →
      Spec.Step_read (Config.mk z [Instr.CONST at_.toNumType i, Instr.ATOMIC_LOAD inn.toNumType storeop? x ao]) [Instr.CONST inn.toNumType (cast (Num__of_Inn inn) i_1)]
  | memory_notify_oob {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {k : Num_ NumType.I32} {x : Idx}
      {ao : MemArg} {meminst : MemInst} :
      Spec.mem z x = some meminst →
      (cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat + 4 > meminst.BYTES.length →
      Spec.Step_read (Config.mk z [Instr.CONST at_.toNumType i, Instr.CONST NumType.I32 k, Instr.MEMORY_NOTIFY x ao]) [Instr.TRAP]
  | memory_notify_none {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {k : Num_ NumType.I32} {x : Idx}
      {ao : MemArg} {meminst : MemInst} :
      Spec.aligned ((cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat) 32 = true →
      Spec.mem z x = some meminst →
      (cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat + 4 ≤ meminst.BYTES.length →
      Spec.Step_read (Config.mk z [Instr.CONST at_.toNumType i, Instr.CONST NumType.I32 k, Instr.MEMORY_NOTIFY x ao]) [Instr.CONST NumType.I32 (BitVec.ofNat 32 0)]
  | memory_wait_unshared {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {inn : Inn} {c : Num_ inn.toNumType}
      {k : Num_ NumType.I64} {x : Idx} {ao : MemArg} {mi : MemInst} :
      Spec.mem z x = some mi →
      Spec.Step_read (Config.mk z [Instr.CONST at_.toNumType i, Instr.CONST inn.toNumType c, Instr.CONST NumType.I64 k, Instr.MEMORY_WAIT inn.toNumType x ao]) [Instr.TRAP]

theorem Num__of_Inn_2 (v : Inn) : Num_ v.toNumType = uN (Spec.size v.toNumType) := by cases v <;> rfl

/-- `%~>%` -/
inductive Spec.Step (H : Host) (P : Choices) : Config → Config → Prop where
  | pure {z : State} {instrs instr's : List Instr} :
      Spec.Step_pure P instrs instr's →
      Spec.Step H P (Config.mk z instrs) (Config.mk z instr's)
  | read {z : State} {instrs instr's : List Instr} :
      Spec.Step_read (Config.mk z instrs) instr's →
      Spec.Step H P (Config.mk z instrs) (Config.mk z instr's)
  | ctxt_instrs {z : State} {vals : List Val} {instrs instr_1s : List Instr} {z' : State} {instr's : List Instr} :
      Spec.Step H P (Config.mk z instrs) (Config.mk z' instr's) →
      vals ≠ [] ∨ instr_1s ≠ [] →
      Spec.Step H P (Config.mk z (vals.map Val.toInstr ++ (instrs ++ instr_1s))) (Config.mk z' (vals.map Val.toInstr ++ (instr's ++ instr_1s)))
  | ctxt_label {z : State} {n : Nat} {instr_0s instrs : List Instr} {z' : State} {instr's : List Instr} :
      Spec.Step H P (Config.mk z instrs) (Config.mk z' instr's) →
      Spec.Step H P (Config.mk z [Instr.LABEL n instr_0s instrs]) (Config.mk z' [Instr.LABEL n instr_0s instr's])
  | ctxt_handler {z : State} {n : Nat} {catchs : List Catch} {instrs : List Instr} {z' : State} {instr's : List Instr} :
      Spec.Step H P (Config.mk z instrs) (Config.mk z' instr's) →
      Spec.Step H P (Config.mk z [Instr.HANDLER n catchs instrs]) (Config.mk z' [Instr.HANDLER n catchs instr's])
  | ctxt_legacy {z : State} {n : Nat} {clauses : List Clause} {instrs : List Instr} {z' : State} {instr's : List Instr} :
      Spec.Step H P (Config.mk z instrs) (Config.mk z' instr's) →
      Spec.Step H P (Config.mk z [Instr.LEGACY n clauses instrs]) (Config.mk z' [Instr.LEGACY n clauses instr's])
  | ctxt_delegate {z : State} {n : Nat} {l : LabelIdx} {instrs : List Instr} {z' : State} {instr's : List Instr} :
      Spec.Step H P (Config.mk z instrs) (Config.mk z' instr's) →
      Spec.Step H P (Config.mk z [Instr.DELEGATE n l instrs]) (Config.mk z' [Instr.DELEGATE n l instr's])
  | ctxt_caught {z : State} {n : Nat} {a : Addr} {instrs : List Instr} {z' : State} {instr's : List Instr} :
      Spec.Step H P (Config.mk z instrs) (Config.mk z' instr's) →
      Spec.Step H P (Config.mk z [Instr.CAUGHT n a instrs]) (Config.mk z' [Instr.CAUGHT n a instr's])
  | ctxt_frame {s : Store} {f : Frame} {n : Nat} {f' : Frame} {instrs : List Instr} {s' : Store} {f'' : Frame}
      {instr's : List Instr} :
      Spec.Step H P (Config.mk (State.mk s f') instrs) (Config.mk (State.mk s' f'') instr's) →
      Spec.Step H P (Config.mk (State.mk s f) [Instr.FRAME n f' instrs]) (Config.mk (State.mk s' f) [Instr.FRAME n f'' instr's])
  | call_ref_null {z : State} {yy : TypeUse} :
      Spec.Step H P (Config.mk z [Instr.REF_NULL_ADDR, Instr.CALL_REF yy]) (Config.mk z [Instr.TRAP])
  | call_ref_func {z : State} {n : Nat} {vals : List Val} {a : Addr} {yy : TypeUse} {m : Nat} {f : Frame}
      {instrs : List Instr} {fi : FuncInst} {t_1s t_2s : List ValType} {x : Idx} {ts : List ValType}
      {val?s : List (Option Val)} :
      vals.length = n →
      (Spec.s z).FUNCS[a]? = some fi →
      t_1s.length = n →
      t_2s.length = m →
      Spec.Expand fi.TYPE (CompType.FUNC t_1s t_2s) →
      fi.CODE = FuncCode.FUNC x (ts.map Local.LOCAL) instrs →
      (ts.mapM fun t_1 => Spec.default_ t_1) = some val?s →
      f = { LOCALS := vals.map some ++ val?s, MODULE := fi.MODULE : Frame } →
      Spec.Step H P (Config.mk z (vals.map Val.toInstr ++ [Instr.REF_FUNC_ADDR a, Instr.CALL_REF yy])) (Config.mk z [Instr.FRAME m f [Instr.LABEL m [] instrs]])
  | call_ref_hostfunc_res {s : Store} {f : Frame} {n : Nat} {vals : List Val} {a : Addr} {yy : TypeUse} {s' : Store}
      {result : Result} {fi : FuncInst} {t_1s : List ValType} {m : Nat} {t_2s : List ValType} {hf : String} :
      vals.length = n →
      s.FUNCS[a]? = some fi →
      t_1s.length = n →
      t_2s.length = m →
      Spec.Expand fi.TYPE (CompType.FUNC t_1s t_2s) →
      fi.CODE = FuncCode.HOSTFUNC hf →
      H.hostcall (HostFunc.HOSTFUNC hf) s vals (HostCallResult.RES s' result) →
      Spec.Step H P (Config.mk (State.mk s f) (vals.map Val.toInstr ++ [Instr.REF_FUNC_ADDR a, Instr.CALL_REF yy])) (Config.mk (State.mk s' f) (Spec.lift_result result))
  | call_ref_hostfunc_div {s : Store} {f : Frame} {n : Nat} {vals : List Val} {a : Addr} {yy : TypeUse} {fi : FuncInst}
      {t_1s : List ValType} {m : Nat} {t_2s : List ValType} {hf : String} :
      vals.length = n →
      s.FUNCS[a]? = some fi →
      t_1s.length = n →
      t_2s.length = m →
      Spec.Expand fi.TYPE (CompType.FUNC t_1s t_2s) →
      fi.CODE = FuncCode.HOSTFUNC hf →
      H.hostcall (HostFunc.HOSTFUNC hf) s vals HostCallResult.BOT →
      Spec.Step H P (Config.mk (State.mk s f) (vals.map Val.toInstr ++ [Instr.REF_FUNC_ADDR a, Instr.CALL_REF yy])) (Config.mk (State.mk s f) (vals.map Val.toInstr ++ [Instr.REF_FUNC_ADDR a, Instr.CALL_REF yy]))
  | throw {z : State} {n : Nat} {vals : List Val} {x : Idx} {exn : ExnInst} {a : Addr} {ts : List ValType}
      {taginst : TagInst} {deftype : DefType} {tagaddr : TagAddr} :
      vals.length = n →
      Spec.tag z x = some taginst →
      Spec.as_deftype taginst.TYPE = some deftype →
      ts.length = n →
      Spec.Expand deftype (CompType.FUNC ts []) →
      a = (Spec.s z).EXNS.length →
      (Spec.f z).MODULE.TAGS[x.toNat]? = some tagaddr →
      exn = { TAG := tagaddr, FIELDS := vals : ExnInst } →
      Spec.Step H P (Config.mk z (vals.map Val.toInstr ++ [Instr.THROW x])) (Config.mk (Spec.add_exninst z exn) [Instr.REF_EXN_ADDR a, Instr.THROW_REF])
  | local_set {z : State} {val : Val} {x : Idx} {state : State} :
      Spec.with_local z x val = some state →
      Spec.Step H P (Config.mk z [val.toInstr, Instr.LOCAL_SET x]) (Config.mk state [])
  | global_set {z : State} {val : Val} {x : Idx} {state : State} :
      Spec.with_global z x val = some state →
      Spec.Step H P (Config.mk z [val.toInstr, Instr.GLOBAL_SET x]) (Config.mk state [])
  | table_set_oob {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {ref : Ref} {x : Idx} {tableinst : TableInst} :
      Spec.table z x = some tableinst →
      (cast (Num__of_AddrType at_) i).toNat ≥ tableinst.REFS.length →
      Spec.Step H P (Config.mk z [Instr.CONST at_.toNumType i, ref.toInstr, Instr.TABLE_SET x]) (Config.mk z [Instr.TRAP])
  | table_set_val {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {ref : Ref} {x : Idx} {tableinst : TableInst}
      {state : State} :
      Spec.table z x = some tableinst →
      (cast (Num__of_AddrType at_) i).toNat < tableinst.REFS.length →
      Spec.with_table z x (cast (Num__of_AddrType at_) i).toNat ref = some state →
      Spec.Step H P (Config.mk z [Instr.CONST at_.toNumType i, ref.toInstr, Instr.TABLE_SET x]) (Config.mk state [])
  | table_grow_succeed {z : State} {ref : Ref} {at_ : AddrType} {n : uN (Spec.size at_.toNumType)} {x : Idx}
      {ti tableinst : TableInst} {state : State} {c : uN (Spec.size at_.toNumType)} :
      Spec.table z x = some tableinst →
      Spec.growtable tableinst n.toNat ref = some ti →
      Spec.with_tableinst z x ti = some state →
      uN.mk? (Spec.size at_.toNumType) tableinst.REFS.length = some c →
      Spec.Step H P (Config.mk z [ref.toInstr, Instr.CONST at_.toNumType (cast (Num__of_AddrType_2 at_) n), Instr.TABLE_GROW x]) (Config.mk state [Instr.CONST at_.toNumType (cast (Num__of_AddrType_2 at_) c)])
  | table_grow_fail {z : State} {ref : Ref} {at_ : AddrType} {n : uN (Spec.size at_.toNumType)} {x : Idx} {n_1 : Nat}
      {c : uN (Spec.size at_.toNumType)} :
      Spec.inv_signed_ (Spec.size at_.toNumType) (-1) = some n_1 →
      uN.mk? (Spec.size at_.toNumType) n_1 = some c →
      Spec.Step H P (Config.mk z [ref.toInstr, Instr.CONST at_.toNumType (cast (Num__of_AddrType_2 at_) n), Instr.TABLE_GROW x]) (Config.mk z [Instr.CONST at_.toNumType (cast (Num__of_AddrType_2 at_) c)])
  | elem_drop {z : State} {x : Idx} {state : State} :
      Spec.with_elem z x [] = some state →
      Spec.Step H P (Config.mk z [Instr.ELEM_DROP x]) (Config.mk state [])
  | store_num_oob {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {nt : NumType} {c : Num_ nt} {x : Idx}
      {ao : MemArg} {meminst : MemInst} :
      Spec.mem z x = some meminst →
      (((cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat : Nat) : Rat) + (Spec.size nt : Rat) / (8 : Rat) > (meminst.BYTES.length : Rat) →
      Spec.Step H P (Config.mk z [Instr.CONST at_.toNumType i, Instr.CONST nt c, Instr.STORE nt none x ao]) (Config.mk z [Instr.TRAP])
  | store_num_val {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {nt : NumType} {c : Num_ nt} {x : Idx}
      {ao : MemArg} {bs : List Byte} {state : State} :
      Spec.nbytes_ nt c = some bs →
      8 ∣ Spec.size nt →
      Spec.with_mem z x ((cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat) (Spec.size nt / 8) bs = some state →
      Spec.Step H P (Config.mk z [Instr.CONST at_.toNumType i, Instr.CONST nt c, Instr.STORE nt none x ao]) (Config.mk state [])
  | store_pack_oob {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {inn : Inn} {c : Num_ inn.toNumType} {n : Nat}
      {x : Idx} {ao : MemArg} (h : Sz.mk_ok n) (h_1 : StoreOp.Inn.mk_ok inn (Sz.mk n h)) {meminst : MemInst} :
      Spec.mem z x = some meminst →
      (((cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat : Nat) : Rat) + (n : Rat) / (8 : Rat) > (meminst.BYTES.length : Rat) →
      Spec.Step H P (Config.mk z [Instr.CONST at_.toNumType i, Instr.CONST inn.toNumType c, Instr.STORE inn.toNumType (some (cast (StoreOp_of_Inn inn) (StoreOp.Inn.mk (Sz.mk n h) h_1))) x ao]) (Config.mk z [Instr.TRAP])
  | store_pack_val {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {inn : Inn} {c : Num_ inn.toNumType} {n : Nat}
      {x : Idx} {ao : MemArg} {bs : List Byte} (h : Sz.mk_ok n) (h_1 : StoreOp.Inn.mk_ok inn (Sz.mk n h)) {state : State} :
      Spec.ibytes_ n (Spec.wrap__ (Spec.size inn.toNumType) n (cast (Num__of_Inn_2 inn) c)) = some bs →
      8 ∣ n →
      Spec.with_mem z x ((cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat) (n / 8) bs = some state →
      Spec.Step H P (Config.mk z [Instr.CONST at_.toNumType i, Instr.CONST inn.toNumType c, Instr.STORE inn.toNumType (some (cast (StoreOp_of_Inn inn) (StoreOp.Inn.mk (Sz.mk n h) h_1))) x ao]) (Config.mk state [])
  | vstore_oob {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {c : Vec_ VecType.V128} {x : Idx} {ao : MemArg}
      {meminst : MemInst} :
      Spec.mem z x = some meminst →
      (((cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat : Nat) : Rat) + (Spec.vsize VecType.V128 : Rat) / (8 : Rat) > (meminst.BYTES.length : Rat) →
      Spec.Step H P (Config.mk z [Instr.CONST at_.toNumType i, Instr.VCONST VecType.V128 c, Instr.VSTORE VecType.V128 x ao]) (Config.mk z [Instr.TRAP])
  | vstore_val {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {c : Vec_ VecType.V128} {x : Idx} {ao : MemArg}
      {bs : List Byte} {state : State} :
      Spec.vbytes_ VecType.V128 c = some bs →
      8 ∣ Spec.vsize VecType.V128 →
      Spec.with_mem z x ((cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat) (Spec.vsize VecType.V128 / 8) bs = some state →
      Spec.Step H P (Config.mk z [Instr.CONST at_.toNumType i, Instr.VCONST VecType.V128 c, Instr.VSTORE VecType.V128 x ao]) (Config.mk state [])
  | vstore_lane_oob {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {c : Vec_ VecType.V128} {N : Nat} {x : Idx}
      {ao : MemArg} {j : LaneIdx} (h : Sz.mk_ok N) {meminst : MemInst} :
      Spec.mem z x = some meminst →
      (((cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat : Nat) : Rat) + (N : Rat) / (8 : Rat) > (meminst.BYTES.length : Rat) →
      Spec.Step H P (Config.mk z [Instr.CONST at_.toNumType i, Instr.VCONST VecType.V128 c, Instr.VSTORE_LANE VecType.V128 (Sz.mk N h) x ao j]) (Config.mk z [Instr.TRAP])
  | vstore_lane_val {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {c : Vec_ VecType.V128} {N : Nat} {x : Idx}
      {ao : MemArg} {j : LaneIdx} {bs : List Byte} {jnn : Jnn} {M : Dim} (h : Sz.mk_ok N)
      (h_1 : Shape.X_ok jnn.toLaneType M) {lanes : List (Lane_ (Spec.lanetype (Shape.X jnn.toLaneType M h_1)))}
      {lane : Lane_ (Spec.lanetype (Shape.X jnn.toLaneType M h_1))} {c_1 : uN N} {state : State} :
      N = Spec.jsize jnn →
      N ≠ 0 →
      (M.i : Rat) = (128 : Rat) / (N : Rat) →
      Spec.lanes_ (Shape.X jnn.toLaneType M h_1) c = some lanes →
      lanes[j.toNat]? = some lane →
      uN.mk? N (cast (Lane__of_Jnn jnn) lane).toNat = some c_1 →
      Spec.ibytes_ N c_1 = some bs →
      8 ∣ N →
      Spec.with_mem z x ((cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat) (N / 8) bs = some state →
      Spec.Step H P (Config.mk z [Instr.CONST at_.toNumType i, Instr.VCONST VecType.V128 c, Instr.VSTORE_LANE VecType.V128 (Sz.mk N h) x ao j]) (Config.mk state [])
  | memory_grow_succeed {z : State} {at_ : AddrType} {n : uN (Spec.size at_.toNumType)} {x : Idx} {mi meminst : MemInst}
      {state : State} {c : uN (Spec.size at_.toNumType)} :
      Spec.mem z x = some meminst →
      Spec.growmem meminst n.toNat = some mi →
      Spec.with_meminst z x mi = some state →
      64 * Spec.Ki ≠ 0 →
      64 * Spec.Ki ∣ meminst.BYTES.length →
      uN.mk? (Spec.size at_.toNumType) (meminst.BYTES.length / (64 * Spec.Ki)) = some c →
      Spec.Step H P (Config.mk z [Instr.CONST at_.toNumType (cast (Num__of_AddrType_2 at_) n), Instr.MEMORY_GROW x]) (Config.mk state [Instr.CONST at_.toNumType (cast (Num__of_AddrType_2 at_) c)])
  | memory_grow_fail {z : State} {at_ : AddrType} {n : uN (Spec.size at_.toNumType)} {x : Idx} {b : Bool} {n_1 : Nat}
      {c : uN (Spec.size at_.toNumType)} :
      Spec.is_shared z x = some b →
      ¬ b = true →
      Spec.inv_signed_ (Spec.size at_.toNumType) (-1) = some n_1 →
      uN.mk? (Spec.size at_.toNumType) n_1 = some c →
      Spec.Step H P (Config.mk z [Instr.CONST at_.toNumType (cast (Num__of_AddrType_2 at_) n), Instr.MEMORY_GROW x]) (Config.mk z [Instr.CONST at_.toNumType (cast (Num__of_AddrType_2 at_) c)])
  | data_drop {z : State} {x : Idx} {state : State} :
      Spec.with_data z x [] = some state →
      Spec.Step H P (Config.mk z [Instr.DATA_DROP x]) (Config.mk state [])
  | struct_new {z : State} {n : Nat} {vals : List Val} {x : Idx} {si : StructInst} {a : Addr} {mut?s : List (Option Mut)}
      {zts : List StorageType} {deftype : DefType} {fieldvals : List FieldVal} :
      vals.length = n →
      Spec.type z x = some deftype →
      mut?s.length = n →
      mut?s.length = zts.length →
      Spec.Expand deftype (CompType.STRUCT ((List.zip mut?s zts).map fun (mut?, zt) => FieldType.mk mut? zt)) →
      a = (Spec.s z).STRUCTS.length →
      vals.length = zts.length →
      ((List.zip vals zts).mapM fun (val_1, zt_1) => Spec.packfield_ zt_1 val_1) = some fieldvals →
      si = { TYPE := deftype, FIELDS := fieldvals : StructInst } →
      Spec.Step H P (Config.mk z (vals.map Val.toInstr ++ [Instr.STRUCT_NEW x])) (Config.mk (Spec.add_structinst z si) [Instr.REF_STRUCT_ADDR a])
  | struct_set_null {z : State} {val : Val} {x : Idx} {i : FieldIdx} :
      Spec.Step H P (Config.mk z [Instr.REF_NULL_ADDR, val.toInstr, Instr.STRUCT_SET x i]) (Config.mk z [Instr.TRAP])
  | struct_set_struct {z : State} {a : Addr} {val : Val} {x : Idx} {i : FieldIdx} {zts : List StorageType}
      {mut?s : List (Option Mut)} {deftype : DefType} {storagetype : StorageType} {fieldval : FieldVal} {state : State} :
      Spec.type z x = some deftype →
      mut?s.length = zts.length →
      Spec.Expand deftype (CompType.STRUCT ((List.zip mut?s zts).map fun (mut?, zt) => FieldType.mk mut? zt)) →
      zts[i.toNat]? = some storagetype →
      Spec.packfield_ storagetype val = some fieldval →
      Spec.with_struct z a i.toNat fieldval = some state →
      Spec.Step H P (Config.mk z [Instr.REF_STRUCT_ADDR a, val.toInstr, Instr.STRUCT_SET x i]) (Config.mk state [])
  | array_new_fixed {z : State} {n : uN 32} {vals : List Val} {x : Idx} {ai : ArrayInst} {a : Addr} {mut? : Option Mut}
      {zt : StorageType} {deftype : DefType} {fieldvals : List FieldVal} :
      vals.length = n.toNat →
      Spec.type z x = some deftype →
      Spec.Expand deftype (CompType.ARRAY (FieldType.mk mut? zt)) →
      a = (Spec.s z).ARRAYS.length →
      (vals.mapM fun val_1 => Spec.packfield_ zt val_1) = some fieldvals →
      ai = { TYPE := deftype, FIELDS := fieldvals : ArrayInst } →
      Spec.Step H P (Config.mk z (vals.map Val.toInstr ++ [Instr.ARRAY_NEW_FIXED x n])) (Config.mk (Spec.add_arrayinst z ai) [Instr.REF_ARRAY_ADDR a])
  | array_set_null {z : State} {i : Num_ NumType.I32} {val : Val} {x : Idx} :
      Spec.Step H P (Config.mk z [Instr.REF_NULL_ADDR, Instr.CONST NumType.I32 i, val.toInstr, Instr.ARRAY_SET x]) (Config.mk z [Instr.TRAP])
  | array_set_oob {z : State} {a : Addr} {i : Num_ NumType.I32} {val : Val} {x : Idx} {arrayinst : ArrayInst} :
      (Spec.s z).ARRAYS[a]? = some arrayinst →
      i.toNat ≥ arrayinst.FIELDS.length →
      Spec.Step H P (Config.mk z [Instr.REF_ARRAY_ADDR a, Instr.CONST NumType.I32 i, val.toInstr, Instr.ARRAY_SET x]) (Config.mk z [Instr.TRAP])
  | array_set_array {z : State} {a : Addr} {i : Num_ NumType.I32} {val : Val} {x : Idx} {zt : StorageType}
      {mut? : Option Mut} {deftype : DefType} {fieldval : FieldVal} {state : State} :
      Spec.type z x = some deftype →
      Spec.Expand deftype (CompType.ARRAY (FieldType.mk mut? zt)) →
      Spec.packfield_ zt val = some fieldval →
      Spec.with_array z a i.toNat fieldval = some state →
      Spec.Step H P (Config.mk z [Instr.REF_ARRAY_ADDR a, Instr.CONST NumType.I32 i, val.toInstr, Instr.ARRAY_SET x]) (Config.mk state [])
  | atomic_store_oob {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {inn : Inn} {c : Num_ inn.toNumType}
      {storeop? : Option (StoreOp inn.toNumType)} {x : Idx} {ao : MemArg} {N n : Nat} {meminst : MemInst} :
      Spec.atomicsize inn.toNumType storeop? = some n →
      N = n →
      Spec.mem z x = some meminst →
      (((cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat : Nat) : Rat) + (N : Rat) / (8 : Rat) > (meminst.BYTES.length : Rat) →
      Spec.Step H P (Config.mk z [Instr.CONST at_.toNumType i, Instr.CONST inn.toNumType c, Instr.ATOMIC_STORE inn.toNumType storeop? x ao]) (Config.mk z [Instr.TRAP])
  | atomic_store_val {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {inn : Inn} {c : Num_ inn.toNumType}
      {storeop? : Option (StoreOp inn.toNumType)} {x : Idx} {ao : MemArg} {N : Nat} {bs : List Byte} {n : Nat}
      {state : State} :
      Spec.atomicsize inn.toNumType storeop? = some n →
      N = n →
      Spec.aligned ((cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat) N = true →
      Spec.ibytes_ N (Spec.wrap__ (Spec.size inn.toNumType) N (cast (Num__of_Inn_2 inn) c)) = some bs →
      8 ∣ N →
      Spec.with_mem z x ((cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat) (N / 8) bs = some state →
      Spec.Step H P (Config.mk z [Instr.CONST at_.toNumType i, Instr.CONST inn.toNumType c, Instr.ATOMIC_STORE inn.toNumType storeop? x ao]) (Config.mk state [])
  | atomic_rmw_oob {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {inn : Inn} {c : Num_ inn.toNumType}
      {storeop? : Option (StoreOp inn.toNumType)} {atop : Atop} {x : Idx} {ao : MemArg} {N n : Nat} {meminst : MemInst} :
      Spec.atomicsize inn.toNumType storeop? = some n →
      N = n →
      Spec.mem z x = some meminst →
      (((cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat : Nat) : Rat) + (N : Rat) / (8 : Rat) > (meminst.BYTES.length : Rat) →
      Spec.Step H P (Config.mk z [Instr.CONST at_.toNumType i, Instr.CONST inn.toNumType c, Instr.ATOMIC_RMW inn.toNumType storeop? atop x ao]) (Config.mk z [Instr.TRAP])
  | atomic_rmw_val {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {inn : Inn} {c_2 : Num_ inn.toNumType}
      {storeop? : Option (StoreOp inn.toNumType)} {atop : Atop} {x : Idx} {ao : MemArg} {N : Nat} {bs : List Byte}
      {c_1 : Num_ inn.toNumType} {c_r : iN N} {n : Nat} {meminst : MemInst} {i_1 i_2 : iN (Spec.size inn.toNumType)}
      {state : State} :
      Spec.atomicsize inn.toNumType storeop? = some n →
      N = n →
      Spec.aligned ((cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat) N = true →
      Spec.mem z x = some meminst →
      8 ∣ N →
      (cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat + N / 8 ≤ meminst.BYTES.length →
      Spec.ibytes_ N c_r = some ((meminst.BYTES.drop ((cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat)).take (N / 8)) →
      Spec.extend__ N (Spec.size inn.toNumType) Sx.U c_r = some i_1 →
      c_1 = cast (Num__of_Inn inn) i_1 →
      Spec.atop_ (Spec.size inn.toNumType) atop (cast (Num__of_Inn_2 inn) c_1) (cast (Num__of_Inn_2 inn) c_2) = some i_2 →
      Spec.ibytes_ N (Spec.wrap__ (Spec.size inn.toNumType) N i_2) = some bs →
      Spec.with_mem z x ((cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat) (N / 8) bs = some state →
      Spec.Step H P (Config.mk z [Instr.CONST at_.toNumType i, Instr.CONST inn.toNumType c_2, Instr.ATOMIC_RMW inn.toNumType storeop? atop x ao]) (Config.mk state [Instr.CONST inn.toNumType c_1])
  | atomic_cmpxchg_oob {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {inn : Inn} {c_2 c_3 : Num_ inn.toNumType}
      {storeop? : Option (StoreOp inn.toNumType)} {x : Idx} {ao : MemArg} {N n : Nat} {meminst : MemInst} :
      Spec.atomicsize inn.toNumType storeop? = some n →
      N = n →
      Spec.mem z x = some meminst →
      (((cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat : Nat) : Rat) + (N : Rat) / (8 : Rat) > (meminst.BYTES.length : Rat) →
      Spec.Step H P (Config.mk z [Instr.CONST at_.toNumType i, Instr.CONST inn.toNumType c_2, Instr.CONST inn.toNumType c_3, Instr.ATOMIC_CMPXCHG inn.toNumType storeop? x ao]) (Config.mk z [Instr.TRAP])
  | atomic_cmpxchg_same {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {inn : Inn} {c_2 c_3 : Num_ inn.toNumType}
      {storeop? : Option (StoreOp inn.toNumType)} {x : Idx} {ao : MemArg} {N : Nat} {bs : List Byte} {c_r : iN N}
      {n : Nat} {meminst : MemInst} {state : State} {i_1 : iN (Spec.size inn.toNumType)} :
      Spec.atomicsize inn.toNumType storeop? = some n →
      N = n →
      Spec.aligned ((cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat) N = true →
      Spec.mem z x = some meminst →
      8 ∣ N →
      (cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat + N / 8 ≤ meminst.BYTES.length →
      Spec.ibytes_ N c_r = some ((meminst.BYTES.drop ((cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat)).take (N / 8)) →
      c_r = Spec.wrap__ (Spec.size inn.toNumType) N (cast (Num__of_Inn_2 inn) c_2) →
      Spec.ibytes_ N (Spec.wrap__ (Spec.size inn.toNumType) N (cast (Num__of_Inn_2 inn) c_3)) = some bs →
      Spec.with_mem z x ((cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat) (N / 8) bs = some state →
      Spec.extend__ N (Spec.size inn.toNumType) Sx.U c_r = some i_1 →
      Spec.Step H P (Config.mk z [Instr.CONST at_.toNumType i, Instr.CONST inn.toNumType c_2, Instr.CONST inn.toNumType c_3, Instr.ATOMIC_CMPXCHG inn.toNumType storeop? x ao]) (Config.mk state [Instr.CONST inn.toNumType (cast (Num__of_Inn inn) i_1)])
  | atomic_cmpxchg_other {z : State} {at_ : AddrType} {i : Num_ at_.toNumType} {inn : Inn} {c_2 c_3 : Num_ inn.toNumType}
      {storeop? : Option (StoreOp inn.toNumType)} {x : Idx} {ao : MemArg} {N : Nat} {c_r : iN N} {n : Nat}
      {meminst : MemInst} {i_1 : iN (Spec.size inn.toNumType)} :
      Spec.atomicsize inn.toNumType storeop? = some n →
      N = n →
      Spec.aligned ((cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat) N = true →
      Spec.mem z x = some meminst →
      8 ∣ N →
      (cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat + N / 8 ≤ meminst.BYTES.length →
      Spec.ibytes_ N c_r = some ((meminst.BYTES.drop ((cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat)).take (N / 8)) →
      c_r ≠ Spec.wrap__ (Spec.size inn.toNumType) N (cast (Num__of_Inn_2 inn) c_2) →
      Spec.extend__ N (Spec.size inn.toNumType) Sx.U c_r = some i_1 →
      Spec.Step H P (Config.mk z [Instr.CONST at_.toNumType i, Instr.CONST inn.toNumType c_2, Instr.CONST inn.toNumType c_3, Instr.ATOMIC_CMPXCHG inn.toNumType storeop? x ao]) (Config.mk z [Instr.CONST inn.toNumType (cast (Num__of_Inn inn) i_1)])

/-- `%~>*%` -/
inductive Spec.Steps (H : Host) (P : Choices) : Config → Config → Prop where
  | refl {z : State} {instrs : List Instr} :
      Spec.Steps H P (Config.mk z instrs) (Config.mk z instrs)
  | trans {z : State} {instrs : List Instr} {z'' : State} {instr''s : List Instr} {z' : State} {instr's : List Instr} :
      Spec.Step H P (Config.mk z instrs) (Config.mk z' instr's) →
      Spec.Steps H P (Config.mk z' instr's) (Config.mk z'' instr''s) →
      Spec.Steps H P (Config.mk z instrs) (Config.mk z'' instr''s)

def Spec.vloadbits : Option (VLoadOp VecType.V128) → Nat
  | none => Spec.vsize VecType.V128
  | some (VLoadOp.SHAPE_X (Sz.mk K h) M sx h_1) => K * M.i
  | some (VLoadOp.SPLAT (Sz.mk N h)) => N
  | some (VLoadOp.ZERO (Sz.mk N h) h_1) => N

def Spec.alone (bs : List Byte) : State :=
  State.mk { TAGS := [], GLOBALS := [], MEMS := [{ TYPE := MemType.PAGE AddrType.I32 (Limits.mk (BitVec.ofNat 64 0) none) none, BYTES := bs : MemInst }], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], STRUCTS := [], ARRAYS := [], EXNS := [] : Store } { LOCALS := [], MODULE := { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [0], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], EXPORTS := [] : ModuleInst } : Frame }

def Spec.tearing : NumType → Nat → Nat → Option Notears
  | NumType.I32, N, i =>
    if N ≠ 0 ∧ (8 * i) % N = 0 ∧ N ≤ 32 then some Notears.NOTEARS
    else none
  | NumType.I64, N, i =>
    if N ≠ 0 ∧ (8 * i) % N = 0 ∧ N ≤ 32 then some Notears.NOTEARS
    else none
  | nt, N, i => none

/-- `%;%|-%:%` -/
inductive Spec.Memlength : State → List Act → MemIdx → Nat → Prop where
  | unshared {z : State} {x : Idx} {meminst : MemInst} :
      Spec.mem z x = some meminst →
      Spec.Memlength z [] x meminst.BYTES.length
  | shared {z : State} {a : Addr} {m : Nat} {x : Idx} {memaddr : MemAddr} :
      Spec.sharedmem z x = some memaddr →
      a = memaddr →
      Spec.Memlength z [Act.ARD Ord.UNORD (Location.LOC (Region.LEN a) 0) (StoreVal.LENGTH m) none] x m

/-- `%;%|-%%:%%` -/
inductive Spec.Memlengths : State → List Act → MemIdx → MemIdx → Nat → Nat → Prop where
  | one {z : State} {acts : List Act} {x : Idx} {m : Nat} :
      Spec.Memlength z acts x m →
      Spec.Memlengths z acts x x m m
  | two {z : State} {act_1s act_2s : List Act} {x_1 x_2 : Idx} {m_1 m_2 : Nat} :
      x_1 ≠ x_2 →
      Spec.Memlength z act_1s x_1 m_1 →
      Spec.Memlength z act_2s x_2 m_2 →
      Spec.Memlengths z (act_1s ++ act_2s) x_1 x_2 m_1 m_2

/-- `%;%|-%~>%` -/
inductive Spec.Step_shared : State → List Act → List Instr → List Instr → Prop where
  | load_num_oob {z : State} {a : Addr} {m : Nat} {at_ : AddrType} {i : Num_ at_.toNumType} {nt : NumType} {x : Idx}
      {ao : MemArg} {ead : Nat} {memaddr : MemAddr} :
      Spec.sharedmem z x = some memaddr →
      a = memaddr →
      ead = (cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat →
      (ead : Rat) + (Spec.size nt : Rat) / (8 : Rat) > (m : Rat) →
      Spec.Step_shared z [Act.ARD Ord.UNORD (Location.LOC (Region.LEN a) 0) (StoreVal.LENGTH m) none] [Instr.CONST at_.toNumType i, Instr.LOAD nt none x ao] [Instr.TRAP]
  | load_num_val {z : State} {a : Addr} {m ead : Nat} {bs : List Byte} {notears? : Option Notears} {at_ : AddrType}
      {i : Num_ at_.toNumType} {nt : NumType} {x : Idx} {ao : MemArg} {c : Num_ nt} {memaddr : MemAddr} :
      Spec.sharedmem z x = some memaddr →
      a = memaddr →
      ead = (cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat →
      (ead : Rat) + (Spec.size nt : Rat) / (8 : Rat) ≤ (m : Rat) →
      notears? = Spec.tearing nt (Spec.size nt) ead →
      Spec.nbytes_ nt c = some bs →
      Spec.Step_shared z [Act.ARD Ord.UNORD (Location.LOC (Region.LEN a) 0) (StoreVal.LENGTH m) none, Act.ARD Ord.UNORD (Location.LOC (Region.DATA a) ead) (StoreVal.CONTENT bs) notears?] [Instr.CONST at_.toNumType i, Instr.LOAD nt none x ao] [Instr.CONST nt c]
  | load_pack_oob {z : State} {a : Addr} {m : Nat} {at_ : AddrType} {i : Num_ at_.toNumType} {inn : Inn} {n : Nat}
      {sx : Sx} {x : Idx} {ao : MemArg} {ead : Nat} (h : Sz.mk_ok n) (h_1 : LoadOp.Inn.mk_ok inn (Sz.mk n h) sx)
      {memaddr : MemAddr} :
      Spec.sharedmem z x = some memaddr →
      a = memaddr →
      ead = (cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat →
      (ead : Rat) + (n : Rat) / (8 : Rat) > (m : Rat) →
      Spec.Step_shared z [Act.ARD Ord.UNORD (Location.LOC (Region.LEN a) 0) (StoreVal.LENGTH m) none] [Instr.CONST at_.toNumType i, Instr.LOAD inn.toNumType (some (cast (LoadOp_of_Inn inn) (LoadOp.Inn.mk (Sz.mk n h) sx h_1))) x ao] [Instr.TRAP]
  | load_pack_val {z : State} {a : Addr} {m ead : Nat} {bs : List Byte} {notears? : Option Notears} {at_ : AddrType}
      {i : Num_ at_.toNumType} {inn : Inn} {n : Nat} {sx : Sx} {x : Idx} {ao : MemArg} {c : iN n} (h : Sz.mk_ok n)
      (h_1 : LoadOp.Inn.mk_ok inn (Sz.mk n h) sx) {memaddr : MemAddr} {i_1 : iN (Spec.size inn.toNumType)} :
      Spec.sharedmem z x = some memaddr →
      a = memaddr →
      ead = (cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat →
      (ead : Rat) + (n : Rat) / (8 : Rat) ≤ (m : Rat) →
      notears? = Spec.tearing inn.toNumType n ead →
      Spec.ibytes_ n c = some bs →
      Spec.extend__ n (Spec.size inn.toNumType) sx c = some i_1 →
      Spec.Step_shared z [Act.ARD Ord.UNORD (Location.LOC (Region.LEN a) 0) (StoreVal.LENGTH m) none, Act.ARD Ord.UNORD (Location.LOC (Region.DATA a) ead) (StoreVal.CONTENT bs) notears?] [Instr.CONST at_.toNumType i, Instr.LOAD inn.toNumType (some (cast (LoadOp_of_Inn inn) (LoadOp.Inn.mk (Sz.mk n h) sx h_1))) x ao] [Instr.CONST inn.toNumType (cast (Num__of_Inn inn) i_1)]
  | vload_oob {z : State} {a : Addr} {m : Nat} {at_ : AddrType} {i : Num_ at_.toNumType}
      {vloadop? : Option (VLoadOp VecType.V128)} {x : Idx} {ao : MemArg} {ead N : Nat} {memaddr : MemAddr} :
      Spec.sharedmem z x = some memaddr →
      a = memaddr →
      ead = (cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat →
      N = Spec.vloadbits vloadop? →
      (ead : Rat) + (N : Rat) / (8 : Rat) > (m : Rat) →
      Spec.Step_shared z [Act.ARD Ord.UNORD (Location.LOC (Region.LEN a) 0) (StoreVal.LENGTH m) none] [Instr.CONST at_.toNumType i, Instr.VLOAD VecType.V128 vloadop? x ao] [Instr.TRAP]
  | vload_val {z : State} {a : Addr} {m ead : Nat} {bs : List Byte} {at_ : AddrType} {i : Num_ at_.toNumType}
      {vloadop? : Option (VLoadOp VecType.V128)} {x : Idx} {ao : MemArg} {c : Vec_ VecType.V128} {N : Nat}
      {memaddr : MemAddr} :
      Spec.sharedmem z x = some memaddr →
      a = memaddr →
      ead = (cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat →
      N = Spec.vloadbits vloadop? →
      (ead : Rat) + (N : Rat) / (8 : Rat) ≤ (m : Rat) →
      8 * bs.length = N →
      Spec.Step_read (Config.mk (Spec.alone bs) [Instr.CONST NumType.I32 (BitVec.ofNat 32 0), Instr.VLOAD VecType.V128 vloadop? (BitVec.ofNat 32 0) Spec.memarg0]) [Instr.VCONST VecType.V128 c] →
      Spec.Step_shared z [Act.ARD Ord.UNORD (Location.LOC (Region.LEN a) 0) (StoreVal.LENGTH m) none, Act.ARD Ord.UNORD (Location.LOC (Region.DATA a) ead) (StoreVal.CONTENT bs) none] [Instr.CONST at_.toNumType i, Instr.VLOAD VecType.V128 vloadop? x ao] [Instr.VCONST VecType.V128 c]
  | vload_lane_oob {z : State} {a : Addr} {m : Nat} {at_ : AddrType} {i : Num_ at_.toNumType} {c_1 : Vec_ VecType.V128}
      {N : Nat} {x : Idx} {ao : MemArg} {j : LaneIdx} {ead : Nat} (h : Sz.mk_ok N) {memaddr : MemAddr} :
      Spec.sharedmem z x = some memaddr →
      a = memaddr →
      ead = (cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat →
      (ead : Rat) + (N : Rat) / (8 : Rat) > (m : Rat) →
      Spec.Step_shared z [Act.ARD Ord.UNORD (Location.LOC (Region.LEN a) 0) (StoreVal.LENGTH m) none] [Instr.CONST at_.toNumType i, Instr.VCONST VecType.V128 c_1, Instr.VLOAD_LANE VecType.V128 (Sz.mk N h) x ao j] [Instr.TRAP]
  | vload_lane_val {z : State} {a : Addr} {m ead : Nat} {bs : List Byte} {at_ : AddrType} {i : Num_ at_.toNumType}
      {c_1 : Vec_ VecType.V128} {N : Nat} {x : Idx} {ao : MemArg} {j : LaneIdx} {c : Vec_ VecType.V128} (h : Sz.mk_ok N)
      {memaddr : MemAddr} :
      Spec.sharedmem z x = some memaddr →
      a = memaddr →
      ead = (cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat →
      (ead : Rat) + (N : Rat) / (8 : Rat) ≤ (m : Rat) →
      8 * bs.length = N →
      Spec.Step_read (Config.mk (Spec.alone bs) [Instr.CONST NumType.I32 (BitVec.ofNat 32 0), Instr.VCONST VecType.V128 c_1, Instr.VLOAD_LANE VecType.V128 (Sz.mk N h) (BitVec.ofNat 32 0) Spec.memarg0 j]) [Instr.VCONST VecType.V128 c] →
      Spec.Step_shared z [Act.ARD Ord.UNORD (Location.LOC (Region.LEN a) 0) (StoreVal.LENGTH m) none, Act.ARD Ord.UNORD (Location.LOC (Region.DATA a) ead) (StoreVal.CONTENT bs) none] [Instr.CONST at_.toNumType i, Instr.VCONST VecType.V128 c_1, Instr.VLOAD_LANE VecType.V128 (Sz.mk N h) x ao j] [Instr.VCONST VecType.V128 c]
  | store_num_oob {z : State} {a : Addr} {m : Nat} {at_ : AddrType} {i : Num_ at_.toNumType} {nt : NumType} {c : Num_ nt}
      {x : Idx} {ao : MemArg} {ead : Nat} {memaddr : MemAddr} :
      Spec.sharedmem z x = some memaddr →
      a = memaddr →
      ead = (cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat →
      (ead : Rat) + (Spec.size nt : Rat) / (8 : Rat) > (m : Rat) →
      Spec.Step_shared z [Act.ARD Ord.UNORD (Location.LOC (Region.LEN a) 0) (StoreVal.LENGTH m) none] [Instr.CONST at_.toNumType i, Instr.CONST nt c, Instr.STORE nt none x ao] [Instr.TRAP]
  | store_num_val {z : State} {a : Addr} {m ead : Nat} {bs : List Byte} {notears? : Option Notears} {at_ : AddrType}
      {i : Num_ at_.toNumType} {nt : NumType} {c : Num_ nt} {x : Idx} {ao : MemArg} {memaddr : MemAddr} :
      Spec.sharedmem z x = some memaddr →
      a = memaddr →
      ead = (cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat →
      (ead : Rat) + (Spec.size nt : Rat) / (8 : Rat) ≤ (m : Rat) →
      notears? = Spec.tearing nt (Spec.size nt) ead →
      Spec.nbytes_ nt c = some bs →
      Spec.Step_shared z [Act.ARD Ord.UNORD (Location.LOC (Region.LEN a) 0) (StoreVal.LENGTH m) none, Act.AWR Ord.UNORD (Location.LOC (Region.DATA a) ead) (StoreVal.CONTENT bs) notears?] [Instr.CONST at_.toNumType i, Instr.CONST nt c, Instr.STORE nt none x ao] []
  | store_pack_oob {z : State} {a : Addr} {m : Nat} {at_ : AddrType} {i : Num_ at_.toNumType} {inn : Inn}
      {c : Num_ inn.toNumType} {n : Nat} {x : Idx} {ao : MemArg} {ead : Nat} (h : Sz.mk_ok n)
      (h_1 : StoreOp.Inn.mk_ok inn (Sz.mk n h)) {memaddr : MemAddr} :
      Spec.sharedmem z x = some memaddr →
      a = memaddr →
      ead = (cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat →
      (ead : Rat) + (n : Rat) / (8 : Rat) > (m : Rat) →
      Spec.Step_shared z [Act.ARD Ord.UNORD (Location.LOC (Region.LEN a) 0) (StoreVal.LENGTH m) none] [Instr.CONST at_.toNumType i, Instr.CONST inn.toNumType c, Instr.STORE inn.toNumType (some (cast (StoreOp_of_Inn inn) (StoreOp.Inn.mk (Sz.mk n h) h_1))) x ao] [Instr.TRAP]
  | store_pack_val {z : State} {a : Addr} {m ead : Nat} {bs : List Byte} {notears? : Option Notears} {at_ : AddrType}
      {i : Num_ at_.toNumType} {inn : Inn} {c : Num_ inn.toNumType} {n : Nat} {x : Idx} {ao : MemArg} (h : Sz.mk_ok n)
      (h_1 : StoreOp.Inn.mk_ok inn (Sz.mk n h)) {memaddr : MemAddr} :
      Spec.sharedmem z x = some memaddr →
      a = memaddr →
      ead = (cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat →
      (ead : Rat) + (n : Rat) / (8 : Rat) ≤ (m : Rat) →
      notears? = Spec.tearing inn.toNumType n ead →
      Spec.ibytes_ n (Spec.wrap__ (Spec.size inn.toNumType) n (cast (Num__of_Inn_2 inn) c)) = some bs →
      Spec.Step_shared z [Act.ARD Ord.UNORD (Location.LOC (Region.LEN a) 0) (StoreVal.LENGTH m) none, Act.AWR Ord.UNORD (Location.LOC (Region.DATA a) ead) (StoreVal.CONTENT bs) notears?] [Instr.CONST at_.toNumType i, Instr.CONST inn.toNumType c, Instr.STORE inn.toNumType (some (cast (StoreOp_of_Inn inn) (StoreOp.Inn.mk (Sz.mk n h) h_1))) x ao] []
  | vstore_oob {z : State} {a : Addr} {m : Nat} {at_ : AddrType} {i : Num_ at_.toNumType} {c : Vec_ VecType.V128}
      {x : Idx} {ao : MemArg} {ead : Nat} {memaddr : MemAddr} :
      Spec.sharedmem z x = some memaddr →
      a = memaddr →
      ead = (cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat →
      (ead : Rat) + (Spec.vsize VecType.V128 : Rat) / (8 : Rat) > (m : Rat) →
      Spec.Step_shared z [Act.ARD Ord.UNORD (Location.LOC (Region.LEN a) 0) (StoreVal.LENGTH m) none] [Instr.CONST at_.toNumType i, Instr.VCONST VecType.V128 c, Instr.VSTORE VecType.V128 x ao] [Instr.TRAP]
  | vstore_val {z : State} {a : Addr} {m ead : Nat} {bs : List Byte} {at_ : AddrType} {i : Num_ at_.toNumType}
      {c : Vec_ VecType.V128} {x : Idx} {ao : MemArg} {memaddr : MemAddr} :
      Spec.sharedmem z x = some memaddr →
      a = memaddr →
      ead = (cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat →
      (ead : Rat) + (Spec.vsize VecType.V128 : Rat) / (8 : Rat) ≤ (m : Rat) →
      Spec.vbytes_ VecType.V128 c = some bs →
      Spec.Step_shared z [Act.ARD Ord.UNORD (Location.LOC (Region.LEN a) 0) (StoreVal.LENGTH m) none, Act.AWR Ord.UNORD (Location.LOC (Region.DATA a) ead) (StoreVal.CONTENT bs) none] [Instr.CONST at_.toNumType i, Instr.VCONST VecType.V128 c, Instr.VSTORE VecType.V128 x ao] []
  | vstore_lane_oob {z : State} {a : Addr} {m : Nat} {at_ : AddrType} {i : Num_ at_.toNumType} {c : Vec_ VecType.V128}
      {N : Nat} {x : Idx} {ao : MemArg} {j : LaneIdx} {ead : Nat} (h : Sz.mk_ok N) {memaddr : MemAddr} :
      Spec.sharedmem z x = some memaddr →
      a = memaddr →
      ead = (cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat →
      (ead : Rat) + (N : Rat) / (8 : Rat) > (m : Rat) →
      Spec.Step_shared z [Act.ARD Ord.UNORD (Location.LOC (Region.LEN a) 0) (StoreVal.LENGTH m) none] [Instr.CONST at_.toNumType i, Instr.VCONST VecType.V128 c, Instr.VSTORE_LANE VecType.V128 (Sz.mk N h) x ao j] [Instr.TRAP]
  | vstore_lane_val {z : State} {a : Addr} {m ead : Nat} {bs : List Byte} {at_ : AddrType} {i : Num_ at_.toNumType}
      {c : Vec_ VecType.V128} {N : Nat} {x : Idx} {ao : MemArg} {j : LaneIdx} {jnn : Jnn} {M : Dim} (h : Sz.mk_ok N)
      {memaddr : MemAddr} (h_1 : Shape.X_ok jnn.toLaneType M)
      {lanes : List (Lane_ (Spec.lanetype (Shape.X jnn.toLaneType M h_1)))}
      {lane : Lane_ (Spec.lanetype (Shape.X jnn.toLaneType M h_1))} {c_1 : uN N} :
      Spec.sharedmem z x = some memaddr →
      a = memaddr →
      ead = (cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat →
      (ead : Rat) + (N : Rat) / (8 : Rat) ≤ (m : Rat) →
      N = Spec.jsize jnn →
      N ≠ 0 →
      (M.i : Rat) = (128 : Rat) / (N : Rat) →
      Spec.lanes_ (Shape.X jnn.toLaneType M h_1) c = some lanes →
      lanes[j.toNat]? = some lane →
      uN.mk? N (cast (Lane__of_Jnn jnn) lane).toNat = some c_1 →
      Spec.ibytes_ N c_1 = some bs →
      Spec.Step_shared z [Act.ARD Ord.UNORD (Location.LOC (Region.LEN a) 0) (StoreVal.LENGTH m) none, Act.AWR Ord.UNORD (Location.LOC (Region.DATA a) ead) (StoreVal.CONTENT bs) none] [Instr.CONST at_.toNumType i, Instr.VCONST VecType.V128 c, Instr.VSTORE_LANE VecType.V128 (Sz.mk N h) x ao j] []
  | memory_size {z : State} {a : Addr} {m : Nat} {x : Idx} {at_ : AddrType} {n : uN (Spec.size at_.toNumType)}
      {lim : Limits} {share? : Option Share} {memaddr : MemAddr} {meminst : MemInst} :
      Spec.sharedmem z x = some memaddr →
      a = memaddr →
      (Spec.sof z).MEMS[a]? = some meminst →
      meminst.TYPE = MemType.PAGE at_ lim share? →
      n.toNat * (64 * Spec.Ki) = m →
      Spec.Step_shared z [Act.ARD Ord.SEQCST (Location.LOC (Region.LEN a) 0) (StoreVal.LENGTH m) none] [Instr.MEMORY_SIZE x] [Instr.CONST at_.toNumType (cast (Num__of_AddrType_2 at_) n)]
  | memory_grow_succeed {z : State} {a : Addr} {m m' : Nat} {bs : List Byte} {at_ : AddrType}
      {n : uN (Spec.size at_.toNumType)} {x : Idx} {k : Num_ at_.toNumType} {i j : U64} {share? : Option Share}
      {memaddr : MemAddr} {meminst : MemInst} :
      Spec.sharedmem z x = some memaddr →
      a = memaddr →
      m' = m + n.toNat * (64 * Spec.Ki) →
      (bs.map fun b => b.toNat) = List.replicate (n.toNat * (64 * Spec.Ki)) 0 →
      (cast (Num__of_AddrType at_) k).toNat * (64 * Spec.Ki) = m →
      (Spec.sof z).MEMS[a]? = some meminst →
      meminst.TYPE = MemType.PAGE at_ (Limits.mk i (some j)) share? →
      (cast (Num__of_AddrType at_) k).toNat + n.toNat ≤ j.toNat →
      Spec.Step_shared z [Act.ARMW (Location.LOC (Region.LEN a) 0) (StoreVal.LENGTH m) (StoreVal.LENGTH m'), Act.AWR Ord.UNORD (Location.LOC (Region.DATA a) m) (StoreVal.CONTENT bs) none] [Instr.CONST at_.toNumType (cast (Num__of_AddrType_2 at_) n), Instr.MEMORY_GROW x] [Instr.CONST at_.toNumType k]
  | memory_grow_fail {z : State} {a : Addr} {m : Nat} {at_ : AddrType} {n : uN (Spec.size at_.toNumType)} {x : Idx}
      {memaddr : MemAddr} {n_1 : Nat} {c : uN (Spec.size at_.toNumType)} :
      Spec.sharedmem z x = some memaddr →
      a = memaddr →
      Spec.inv_signed_ (Spec.size at_.toNumType) (-1) = some n_1 →
      uN.mk? (Spec.size at_.toNumType) n_1 = some c →
      Spec.Step_shared z [Act.ARD Ord.SEQCST (Location.LOC (Region.LEN a) 0) (StoreVal.LENGTH m) none] [Instr.CONST at_.toNumType (cast (Num__of_AddrType_2 at_) n), Instr.MEMORY_GROW x] [Instr.CONST at_.toNumType (cast (Num__of_AddrType_2 at_) c)]
  | memory_fill_oob {z : State} {a : Addr} {m : Nat} {at_ : AddrType} {i : Num_ at_.toNumType} {val : Val}
      {n : uN (Spec.size at_.toNumType)} {x : Idx} {memaddr : MemAddr} :
      Spec.sharedmem z x = some memaddr →
      a = memaddr →
      (cast (Num__of_AddrType at_) i).toNat + n.toNat > m →
      Spec.Step_shared z [Act.ARD Ord.UNORD (Location.LOC (Region.LEN a) 0) (StoreVal.LENGTH m) none] [Instr.CONST at_.toNumType i, val.toInstr, Instr.CONST at_.toNumType (cast (Num__of_AddrType_2 at_) n), Instr.MEMORY_FILL x] [Instr.TRAP]
  | memory_fill_zero {z : State} {a : Addr} {m : Nat} {at_ : AddrType} {i : Num_ at_.toNumType} {val : Val}
      {n : uN (Spec.size at_.toNumType)} {x : Idx} {memaddr : MemAddr} :
      Spec.sharedmem z x = some memaddr →
      a = memaddr →
      (cast (Num__of_AddrType at_) i).toNat + n.toNat ≤ m →
      n.toNat = 0 →
      Spec.Step_shared z [Act.ARD Ord.UNORD (Location.LOC (Region.LEN a) 0) (StoreVal.LENGTH m) none] [Instr.CONST at_.toNumType i, val.toInstr, Instr.CONST at_.toNumType (cast (Num__of_AddrType_2 at_) n), Instr.MEMORY_FILL x] []
  | memory_fill_succ {z : State} {a : Addr} {m : Nat} {at_ : AddrType} {i : Num_ at_.toNumType} {val : Val}
      {n : uN (Spec.size at_.toNumType)} {x : Idx} {memaddr : MemAddr} (h : Sz.mk_ok 8)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I32 (Sz.mk 8 h)) {c c_1 c_2 c_3 : uN (Spec.size at_.toNumType)} :
      Spec.sharedmem z x = some memaddr →
      a = memaddr →
      (cast (Num__of_AddrType at_) i).toNat + n.toNat ≤ m →
      n.toNat > 0 →
      uN.mk? (Spec.size at_.toNumType) (cast (Num__of_AddrType at_) i).toNat = some c →
      uN.mk? (Spec.size at_.toNumType) 1 = some c_1 →
      uN.mk? (Spec.size at_.toNumType) (Spec.iadd_ (Spec.size at_.toNumType) c c_1).toNat = some c_2 →
      1 ≤ n.toNat →
      uN.mk? (Spec.size at_.toNumType) (n.toNat - 1) = some c_3 →
      Spec.Step_shared z [Act.ARD Ord.UNORD (Location.LOC (Region.LEN a) 0) (StoreVal.LENGTH m) none] [Instr.CONST at_.toNumType i, val.toInstr, Instr.CONST at_.toNumType (cast (Num__of_AddrType_2 at_) n), Instr.MEMORY_FILL x] [Instr.CONST at_.toNumType i, val.toInstr, Instr.STORE NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 8 h) h_1)) x Spec.memarg0, Instr.CONST at_.toNumType (cast (Num__of_AddrType_2 at_) c_2), val.toInstr, Instr.CONST at_.toNumType (cast (Num__of_AddrType_2 at_) c_3), Instr.MEMORY_FILL x]
  | memory_copy_oob {z : State} {acts : List Act} {at_1 : AddrType} {i_1 : Num_ at_1.toNumType} {at_2 : AddrType}
      {i_2 : Num_ at_2.toNumType} {at' : AddrType} {n : uN (Spec.size at'.toNumType)} {x_1 x_2 : Idx} {m_1 m_2 : Nat}
      {b b_1 : Bool} :
      Spec.is_shared z x_1 = some b →
      Spec.is_shared z x_2 = some b_1 →
      b = true ∨ b_1 = true →
      Spec.Memlengths z acts x_1 x_2 m_1 m_2 →
      (cast (Num__of_AddrType at_1) i_1).toNat + n.toNat > m_1 ∨ (cast (Num__of_AddrType at_2) i_2).toNat + n.toNat > m_2 →
      Spec.Step_shared z acts [Instr.CONST at_1.toNumType i_1, Instr.CONST at_2.toNumType i_2, Instr.CONST at'.toNumType (cast (Num__of_AddrType_2 at') n), Instr.MEMORY_COPY x_1 x_2] [Instr.TRAP]
  | memory_copy_zero {z : State} {acts : List Act} {at_1 : AddrType} {i_1 : Num_ at_1.toNumType} {at_2 : AddrType}
      {i_2 : Num_ at_2.toNumType} {at' : AddrType} {n : uN (Spec.size at'.toNumType)} {x_1 x_2 : Idx} {m_1 m_2 : Nat}
      {b b_1 : Bool} :
      Spec.is_shared z x_1 = some b →
      Spec.is_shared z x_2 = some b_1 →
      b = true ∨ b_1 = true →
      Spec.Memlengths z acts x_1 x_2 m_1 m_2 →
      (cast (Num__of_AddrType at_1) i_1).toNat + n.toNat ≤ m_1 →
      (cast (Num__of_AddrType at_2) i_2).toNat + n.toNat ≤ m_2 →
      n.toNat = 0 →
      Spec.Step_shared z acts [Instr.CONST at_1.toNumType i_1, Instr.CONST at_2.toNumType i_2, Instr.CONST at'.toNumType (cast (Num__of_AddrType_2 at') n), Instr.MEMORY_COPY x_1 x_2] []
  | memory_copy_le {z : State} {acts : List Act} {at_1 : AddrType} {i_1 : Num_ at_1.toNumType} {at_2 : AddrType}
      {i_2 : Num_ at_2.toNumType} {at' : AddrType} {n : uN (Spec.size at'.toNumType)} {x_1 x_2 : Idx} {m_1 m_2 : Nat}
      {b b_1 : Bool} (h : Sz.mk_ok 8) (h_1 : LoadOp.Inn.mk_ok AddrType.I32 (Sz.mk 8 h) Sx.U)
      (h_2 : StoreOp.Inn.mk_ok AddrType.I32 (Sz.mk 8 h)) {c c_1 c_2 : uN (Spec.size at_1.toNumType)}
      {c_3 c_4 c_5 : uN (Spec.size at_2.toNumType)} {c_6 : uN (Spec.size at'.toNumType)} :
      Spec.is_shared z x_1 = some b →
      Spec.is_shared z x_2 = some b_1 →
      b = true ∨ b_1 = true →
      Spec.Memlengths z acts x_1 x_2 m_1 m_2 →
      (cast (Num__of_AddrType at_1) i_1).toNat + n.toNat ≤ m_1 →
      (cast (Num__of_AddrType at_2) i_2).toNat + n.toNat ≤ m_2 →
      n.toNat > 0 →
      (cast (Num__of_AddrType at_1) i_1).toNat ≤ (cast (Num__of_AddrType at_2) i_2).toNat →
      uN.mk? (Spec.size at_1.toNumType) (cast (Num__of_AddrType at_1) i_1).toNat = some c →
      uN.mk? (Spec.size at_1.toNumType) 1 = some c_1 →
      uN.mk? (Spec.size at_1.toNumType) (Spec.iadd_ (Spec.size at_1.toNumType) c c_1).toNat = some c_2 →
      uN.mk? (Spec.size at_2.toNumType) (cast (Num__of_AddrType at_2) i_2).toNat = some c_3 →
      uN.mk? (Spec.size at_2.toNumType) 1 = some c_4 →
      uN.mk? (Spec.size at_2.toNumType) (Spec.iadd_ (Spec.size at_2.toNumType) c_3 c_4).toNat = some c_5 →
      1 ≤ n.toNat →
      uN.mk? (Spec.size at'.toNumType) (n.toNat - 1) = some c_6 →
      Spec.Step_shared z acts [Instr.CONST at_1.toNumType i_1, Instr.CONST at_2.toNumType i_2, Instr.CONST at'.toNumType (cast (Num__of_AddrType_2 at') n), Instr.MEMORY_COPY x_1 x_2] [Instr.CONST at_1.toNumType i_1, Instr.CONST at_2.toNumType i_2, Instr.LOAD NumType.I32 (some (LoadOp.Inn.mk (Sz.mk 8 h) Sx.U h_1)) x_2 Spec.memarg0, Instr.STORE NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 8 h) h_2)) x_1 Spec.memarg0, Instr.CONST at_1.toNumType (cast (Num__of_AddrType_2 at_1) c_2), Instr.CONST at_2.toNumType (cast (Num__of_AddrType_2 at_2) c_5), Instr.CONST at'.toNumType (cast (Num__of_AddrType_2 at') c_6), Instr.MEMORY_COPY x_1 x_2]
  | memory_copy_gt {z : State} {acts : List Act} {at_1 : AddrType} {i_1 : Num_ at_1.toNumType} {at_2 : AddrType}
      {i_2 : Num_ at_2.toNumType} {at' : AddrType} {n : uN (Spec.size at'.toNumType)} {x_1 x_2 : Idx} {m_1 m_2 : Nat}
      {b b_1 : Bool} {c : uN (Spec.size at_1.toNumType)} {c_1 : uN (Spec.size at_2.toNumType)} (h : Sz.mk_ok 8)
      (h_1 : LoadOp.Inn.mk_ok AddrType.I32 (Sz.mk 8 h) Sx.U) (h_2 : StoreOp.Inn.mk_ok AddrType.I32 (Sz.mk 8 h))
      {c_2 : uN (Spec.size at'.toNumType)} :
      Spec.is_shared z x_1 = some b →
      Spec.is_shared z x_2 = some b_1 →
      b = true ∨ b_1 = true →
      Spec.Memlengths z acts x_1 x_2 m_1 m_2 →
      (cast (Num__of_AddrType at_1) i_1).toNat + n.toNat ≤ m_1 →
      (cast (Num__of_AddrType at_2) i_2).toNat + n.toNat ≤ m_2 →
      n.toNat > 0 →
      (cast (Num__of_AddrType at_1) i_1).toNat > (cast (Num__of_AddrType at_2) i_2).toNat →
      1 ≤ (cast (Num__of_AddrType at_1) i_1).toNat + n.toNat →
      uN.mk? (Spec.size at_1.toNumType) (((cast (Num__of_AddrType at_1) i_1).toNat + n.toNat) - 1) = some c →
      1 ≤ (cast (Num__of_AddrType at_2) i_2).toNat + n.toNat →
      uN.mk? (Spec.size at_2.toNumType) (((cast (Num__of_AddrType at_2) i_2).toNat + n.toNat) - 1) = some c_1 →
      1 ≤ n.toNat →
      uN.mk? (Spec.size at'.toNumType) (n.toNat - 1) = some c_2 →
      Spec.Step_shared z acts [Instr.CONST at_1.toNumType i_1, Instr.CONST at_2.toNumType i_2, Instr.CONST at'.toNumType (cast (Num__of_AddrType_2 at') n), Instr.MEMORY_COPY x_1 x_2] [Instr.CONST at_1.toNumType (cast (Num__of_AddrType_2 at_1) c), Instr.CONST at_2.toNumType (cast (Num__of_AddrType_2 at_2) c_1), Instr.LOAD NumType.I32 (some (LoadOp.Inn.mk (Sz.mk 8 h) Sx.U h_1)) x_2 Spec.memarg0, Instr.STORE NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 8 h) h_2)) x_1 Spec.memarg0, Instr.CONST at_1.toNumType i_1, Instr.CONST at_2.toNumType i_2, Instr.CONST at'.toNumType (cast (Num__of_AddrType_2 at') c_2), Instr.MEMORY_COPY x_1 x_2]
  | memory_init_oob {z : State} {a : Addr} {m : Nat} {at_ : AddrType} {i : Num_ at_.toNumType} {j : Num_ NumType.I32}
      {n : uN 32} {x y : Idx} {memaddr : MemAddr} {datainst : DataInst} :
      Spec.sharedmem z x = some memaddr →
      a = memaddr →
      Spec.data z y = some datainst →
      (cast (Num__of_AddrType at_) i).toNat + n.toNat > m ∨ j.toNat + n.toNat > datainst.BYTES.length →
      Spec.Step_shared z [Act.ARD Ord.UNORD (Location.LOC (Region.LEN a) 0) (StoreVal.LENGTH m) none] [Instr.CONST at_.toNumType i, Instr.CONST NumType.I32 j, Instr.CONST NumType.I32 n, Instr.MEMORY_INIT x y] [Instr.TRAP]
  | memory_init_zero {z : State} {a : Addr} {m : Nat} {at_ : AddrType} {i : Num_ at_.toNumType} {j : Num_ NumType.I32}
      {n : uN 32} {x y : Idx} {memaddr : MemAddr} {datainst : DataInst} :
      Spec.sharedmem z x = some memaddr →
      a = memaddr →
      (cast (Num__of_AddrType at_) i).toNat + n.toNat ≤ m →
      Spec.data z y = some datainst →
      j.toNat + n.toNat ≤ datainst.BYTES.length →
      n.toNat = 0 →
      Spec.Step_shared z [Act.ARD Ord.UNORD (Location.LOC (Region.LEN a) 0) (StoreVal.LENGTH m) none] [Instr.CONST at_.toNumType i, Instr.CONST NumType.I32 j, Instr.CONST NumType.I32 n, Instr.MEMORY_INIT x y] []
  | memory_init_succ {z : State} {a : Addr} {m : Nat} {at_ : AddrType} {i : Num_ at_.toNumType} {j : Num_ NumType.I32}
      {n : uN 32} {x y : Idx} {memaddr : MemAddr} {datainst : DataInst} {byte : Byte} {c : uN 32} (h : Sz.mk_ok 8)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I32 (Sz.mk 8 h)) {c_1 c_2 c_3 : uN (Spec.size at_.toNumType)} {c_4 : uN 32} :
      Spec.sharedmem z x = some memaddr →
      a = memaddr →
      (cast (Num__of_AddrType at_) i).toNat + n.toNat ≤ m →
      Spec.data z y = some datainst →
      j.toNat + n.toNat ≤ datainst.BYTES.length →
      n.toNat > 0 →
      datainst.BYTES[j.toNat]? = some byte →
      uN.mk? 32 byte.toNat = some c →
      uN.mk? (Spec.size at_.toNumType) (cast (Num__of_AddrType at_) i).toNat = some c_1 →
      uN.mk? (Spec.size at_.toNumType) 1 = some c_2 →
      uN.mk? (Spec.size at_.toNumType) (Spec.iadd_ (Spec.size at_.toNumType) c_1 c_2).toNat = some c_3 →
      1 ≤ n.toNat →
      uN.mk? 32 (n.toNat - 1) = some c_4 →
      Spec.Step_shared z [Act.ARD Ord.UNORD (Location.LOC (Region.LEN a) 0) (StoreVal.LENGTH m) none] [Instr.CONST at_.toNumType i, Instr.CONST NumType.I32 j, Instr.CONST NumType.I32 n, Instr.MEMORY_INIT x y] [Instr.CONST at_.toNumType i, Instr.CONST NumType.I32 c, Instr.STORE NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 8 h) h_1)) x Spec.memarg0, Instr.CONST at_.toNumType (cast (Num__of_AddrType_2 at_) c_3), Instr.CONST NumType.I32 (Spec.iadd_ 32 j (BitVec.ofNat 32 1)), Instr.CONST NumType.I32 c_4, Instr.MEMORY_INIT x y]
  | atomic_load_oob {z : State} {a : Addr} {m : Nat} {at_ : AddrType} {i : Num_ at_.toNumType} {inn : Inn}
      {storeop? : Option (StoreOp inn.toNumType)} {x : Idx} {ao : MemArg} {ead N : Nat} {memaddr : MemAddr} {n : Nat} :
      Spec.sharedmem z x = some memaddr →
      a = memaddr →
      ead = (cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat →
      Spec.atomicsize inn.toNumType storeop? = some n →
      N = n →
      (ead : Rat) + (N : Rat) / (8 : Rat) > (m : Rat) →
      Spec.Step_shared z [Act.ARD Ord.UNORD (Location.LOC (Region.LEN a) 0) (StoreVal.LENGTH m) none] [Instr.CONST at_.toNumType i, Instr.ATOMIC_LOAD inn.toNumType storeop? x ao] [Instr.TRAP]
  | atomic_load_val {z : State} {a : Addr} {m ead : Nat} {bs : List Byte} {notears? : Option Notears} {at_ : AddrType}
      {i : Num_ at_.toNumType} {inn : Inn} {storeop? : Option (StoreOp inn.toNumType)} {x : Idx} {ao : MemArg} {N : Nat}
      {c : iN N} {memaddr : MemAddr} {n : Nat} {i_1 : iN (Spec.size inn.toNumType)} :
      Spec.sharedmem z x = some memaddr →
      a = memaddr →
      ead = (cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat →
      Spec.atomicsize inn.toNumType storeop? = some n →
      N = n →
      Spec.aligned ead N = true →
      (ead : Rat) + (N : Rat) / (8 : Rat) ≤ (m : Rat) →
      notears? = Spec.tearing inn.toNumType N ead →
      Spec.ibytes_ N c = some bs →
      Spec.extend__ N (Spec.size inn.toNumType) Sx.U c = some i_1 →
      Spec.Step_shared z [Act.ARD Ord.UNORD (Location.LOC (Region.LEN a) 0) (StoreVal.LENGTH m) none, Act.ARD Ord.SEQCST (Location.LOC (Region.DATA a) ead) (StoreVal.CONTENT bs) notears?] [Instr.CONST at_.toNumType i, Instr.ATOMIC_LOAD inn.toNumType storeop? x ao] [Instr.CONST inn.toNumType (cast (Num__of_Inn inn) i_1)]
  | atomic_store_oob {z : State} {a : Addr} {m : Nat} {at_ : AddrType} {i : Num_ at_.toNumType} {inn : Inn}
      {c : Num_ inn.toNumType} {storeop? : Option (StoreOp inn.toNumType)} {x : Idx} {ao : MemArg} {ead N : Nat}
      {memaddr : MemAddr} {n : Nat} :
      Spec.sharedmem z x = some memaddr →
      a = memaddr →
      ead = (cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat →
      Spec.atomicsize inn.toNumType storeop? = some n →
      N = n →
      (ead : Rat) + (N : Rat) / (8 : Rat) > (m : Rat) →
      Spec.Step_shared z [Act.ARD Ord.UNORD (Location.LOC (Region.LEN a) 0) (StoreVal.LENGTH m) none] [Instr.CONST at_.toNumType i, Instr.CONST inn.toNumType c, Instr.ATOMIC_STORE inn.toNumType storeop? x ao] [Instr.TRAP]
  | atomic_store_val {z : State} {a : Addr} {m ead : Nat} {bs : List Byte} {notears? : Option Notears} {at_ : AddrType}
      {i : Num_ at_.toNumType} {inn : Inn} {c : Num_ inn.toNumType} {storeop? : Option (StoreOp inn.toNumType)} {x : Idx}
      {ao : MemArg} {N : Nat} {memaddr : MemAddr} {n : Nat} :
      Spec.sharedmem z x = some memaddr →
      a = memaddr →
      ead = (cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat →
      Spec.atomicsize inn.toNumType storeop? = some n →
      N = n →
      Spec.aligned ead N = true →
      (ead : Rat) + (N : Rat) / (8 : Rat) ≤ (m : Rat) →
      notears? = Spec.tearing inn.toNumType N ead →
      Spec.ibytes_ N (Spec.wrap__ (Spec.size inn.toNumType) N (cast (Num__of_Inn_2 inn) c)) = some bs →
      Spec.Step_shared z [Act.ARD Ord.UNORD (Location.LOC (Region.LEN a) 0) (StoreVal.LENGTH m) none, Act.AWR Ord.SEQCST (Location.LOC (Region.DATA a) ead) (StoreVal.CONTENT bs) notears?] [Instr.CONST at_.toNumType i, Instr.CONST inn.toNumType c, Instr.ATOMIC_STORE inn.toNumType storeop? x ao] []
  | atomic_rmw_oob {z : State} {a : Addr} {m : Nat} {at_ : AddrType} {i : Num_ at_.toNumType} {inn : Inn}
      {c : Num_ inn.toNumType} {storeop? : Option (StoreOp inn.toNumType)} {atop : Atop} {x : Idx} {ao : MemArg}
      {ead N : Nat} {memaddr : MemAddr} {n : Nat} :
      Spec.sharedmem z x = some memaddr →
      a = memaddr →
      ead = (cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat →
      Spec.atomicsize inn.toNumType storeop? = some n →
      N = n →
      (ead : Rat) + (N : Rat) / (8 : Rat) > (m : Rat) →
      Spec.Step_shared z [Act.ARD Ord.UNORD (Location.LOC (Region.LEN a) 0) (StoreVal.LENGTH m) none] [Instr.CONST at_.toNumType i, Instr.CONST inn.toNumType c, Instr.ATOMIC_RMW inn.toNumType storeop? atop x ao] [Instr.TRAP]
  | atomic_rmw_val {z : State} {a : Addr} {m ead : Nat} {b_rs b_ws : List Byte} {at_ : AddrType} {i : Num_ at_.toNumType}
      {inn : Inn} {c_2 : Num_ inn.toNumType} {storeop? : Option (StoreOp inn.toNumType)} {atop : Atop} {x : Idx}
      {ao : MemArg} {c_1 : Num_ inn.toNumType} {N : Nat} {c_r : iN N} {memaddr : MemAddr} {n : Nat}
      {i_1 i_2 : iN (Spec.size inn.toNumType)} :
      Spec.sharedmem z x = some memaddr →
      a = memaddr →
      ead = (cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat →
      Spec.atomicsize inn.toNumType storeop? = some n →
      N = n →
      Spec.aligned ead N = true →
      (ead : Rat) + (N : Rat) / (8 : Rat) ≤ (m : Rat) →
      Spec.ibytes_ N c_r = some b_rs →
      Spec.extend__ N (Spec.size inn.toNumType) Sx.U c_r = some i_1 →
      c_1 = cast (Num__of_Inn inn) i_1 →
      Spec.atop_ (Spec.size inn.toNumType) atop (cast (Num__of_Inn_2 inn) c_1) (cast (Num__of_Inn_2 inn) c_2) = some i_2 →
      Spec.ibytes_ N (Spec.wrap__ (Spec.size inn.toNumType) N i_2) = some b_ws →
      Spec.Step_shared z [Act.ARD Ord.UNORD (Location.LOC (Region.LEN a) 0) (StoreVal.LENGTH m) none, Act.ARMW (Location.LOC (Region.DATA a) ead) (StoreVal.CONTENT b_rs) (StoreVal.CONTENT b_ws)] [Instr.CONST at_.toNumType i, Instr.CONST inn.toNumType c_2, Instr.ATOMIC_RMW inn.toNumType storeop? atop x ao] [Instr.CONST inn.toNumType c_1]
  | atomic_cmpxchg_oob {z : State} {a : Addr} {m : Nat} {at_ : AddrType} {i : Num_ at_.toNumType} {inn : Inn}
      {c_2 c_3 : Num_ inn.toNumType} {storeop? : Option (StoreOp inn.toNumType)} {x : Idx} {ao : MemArg} {ead N : Nat}
      {memaddr : MemAddr} {n : Nat} :
      Spec.sharedmem z x = some memaddr →
      a = memaddr →
      ead = (cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat →
      Spec.atomicsize inn.toNumType storeop? = some n →
      N = n →
      (ead : Rat) + (N : Rat) / (8 : Rat) > (m : Rat) →
      Spec.Step_shared z [Act.ARD Ord.UNORD (Location.LOC (Region.LEN a) 0) (StoreVal.LENGTH m) none] [Instr.CONST at_.toNumType i, Instr.CONST inn.toNumType c_2, Instr.CONST inn.toNumType c_3, Instr.ATOMIC_CMPXCHG inn.toNumType storeop? x ao] [Instr.TRAP]
  | atomic_cmpxchg_same {z : State} {a : Addr} {m ead : Nat} {b_rs b_ws : List Byte} {at_ : AddrType}
      {i : Num_ at_.toNumType} {inn : Inn} {c_2 c_3 : Num_ inn.toNumType} {storeop? : Option (StoreOp inn.toNumType)}
      {x : Idx} {ao : MemArg} {N : Nat} {c_r : iN N} {memaddr : MemAddr} {n : Nat} {i_1 : iN (Spec.size inn.toNumType)} :
      Spec.sharedmem z x = some memaddr →
      a = memaddr →
      ead = (cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat →
      Spec.atomicsize inn.toNumType storeop? = some n →
      N = n →
      Spec.aligned ead N = true →
      (ead : Rat) + (N : Rat) / (8 : Rat) ≤ (m : Rat) →
      Spec.ibytes_ N c_r = some b_rs →
      c_r = Spec.wrap__ (Spec.size inn.toNumType) N (cast (Num__of_Inn_2 inn) c_2) →
      Spec.ibytes_ N (Spec.wrap__ (Spec.size inn.toNumType) N (cast (Num__of_Inn_2 inn) c_3)) = some b_ws →
      Spec.extend__ N (Spec.size inn.toNumType) Sx.U c_r = some i_1 →
      Spec.Step_shared z [Act.ARD Ord.UNORD (Location.LOC (Region.LEN a) 0) (StoreVal.LENGTH m) none, Act.ARMW (Location.LOC (Region.DATA a) ead) (StoreVal.CONTENT b_rs) (StoreVal.CONTENT b_ws)] [Instr.CONST at_.toNumType i, Instr.CONST inn.toNumType c_2, Instr.CONST inn.toNumType c_3, Instr.ATOMIC_CMPXCHG inn.toNumType storeop? x ao] [Instr.CONST inn.toNumType (cast (Num__of_Inn inn) i_1)]
  | atomic_cmpxchg_other {z : State} {a : Addr} {m ead : Nat} {b_rs : List Byte} {at_ : AddrType}
      {i : Num_ at_.toNumType} {inn : Inn} {c_2 c_3 : Num_ inn.toNumType} {storeop? : Option (StoreOp inn.toNumType)}
      {x : Idx} {ao : MemArg} {N : Nat} {c_r : iN N} {memaddr : MemAddr} {n : Nat} {i_1 : iN (Spec.size inn.toNumType)} :
      Spec.sharedmem z x = some memaddr →
      a = memaddr →
      ead = (cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat →
      Spec.atomicsize inn.toNumType storeop? = some n →
      N = n →
      Spec.aligned ead N = true →
      (ead : Rat) + (N : Rat) / (8 : Rat) ≤ (m : Rat) →
      Spec.ibytes_ N c_r = some b_rs →
      c_r ≠ Spec.wrap__ (Spec.size inn.toNumType) N (cast (Num__of_Inn_2 inn) c_2) →
      Spec.extend__ N (Spec.size inn.toNumType) Sx.U c_r = some i_1 →
      Spec.Step_shared z [Act.ARD Ord.UNORD (Location.LOC (Region.LEN a) 0) (StoreVal.LENGTH m) none, Act.ARD Ord.SEQCST (Location.LOC (Region.DATA a) ead) (StoreVal.CONTENT b_rs) none] [Instr.CONST at_.toNumType i, Instr.CONST inn.toNumType c_2, Instr.CONST inn.toNumType c_3, Instr.ATOMIC_CMPXCHG inn.toNumType storeop? x ao] [Instr.CONST inn.toNumType (cast (Num__of_Inn inn) i_1)]
  | memory_notify_oob {z : State} {a : Addr} {m : Nat} {at_ : AddrType} {i : Num_ at_.toNumType} {k : Num_ NumType.I32}
      {x : Idx} {ao : MemArg} {ead : Nat} {memaddr : MemAddr} :
      Spec.sharedmem z x = some memaddr →
      a = memaddr →
      ead = (cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat →
      ead + 4 > m →
      Spec.Step_shared z [Act.ARD Ord.UNORD (Location.LOC (Region.LEN a) 0) (StoreVal.LENGTH m) none] [Instr.CONST at_.toNumType i, Instr.CONST NumType.I32 k, Instr.MEMORY_NOTIFY x ao] [Instr.TRAP]
  | memory_notify_some {z : State} {a : Addr} {m ead : Nat} {n n' : uN 32} {at_ : AddrType} {i : Num_ at_.toNumType}
      {x : Idx} {ao : MemArg} {memaddr : MemAddr} :
      Spec.sharedmem z x = some memaddr →
      a = memaddr →
      ead = (cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat →
      Spec.aligned ead 32 = true →
      ead + 4 ≤ m →
      n.toNat ≤ n'.toNat →
      Spec.Step_shared z [Act.ARD Ord.UNORD (Location.LOC (Region.LEN a) 0) (StoreVal.LENGTH m) none, Act.ANOTIFY (Location.LOC (Region.DATA a) ead) n.toNat n'.toNat] [Instr.CONST at_.toNumType i, Instr.CONST NumType.I32 n', Instr.MEMORY_NOTIFY x ao] [Instr.CONST NumType.I32 n]
  | memory_wait_oob {z : State} {a : Addr} {m : Nat} {at_ : AddrType} {i : Num_ at_.toNumType} {inn : Inn}
      {c : Num_ inn.toNumType} {k : Num_ NumType.I64} {x : Idx} {ao : MemArg} {ead N : Nat} {memaddr : MemAddr} :
      Spec.sharedmem z x = some memaddr →
      a = memaddr →
      ead = (cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat →
      N = Spec.size inn.toNumType →
      (ead : Rat) + (N : Rat) / (8 : Rat) > (m : Rat) →
      Spec.Step_shared z [Act.ARD Ord.UNORD (Location.LOC (Region.LEN a) 0) (StoreVal.LENGTH m) none] [Instr.CONST at_.toNumType i, Instr.CONST inn.toNumType c, Instr.CONST NumType.I64 k, Instr.MEMORY_WAIT inn.toNumType x ao] [Instr.TRAP]
  | memory_wait_same {z : State} {a : Addr} {m ead : Nat} {bs : List Byte} {n : uN 64} {at_ : AddrType}
      {i : Num_ at_.toNumType} {inn : Inn} {c : Num_ inn.toNumType} {x : Idx} {ao : MemArg} {N : Nat} {n_1 : Int}
      {memaddr : MemAddr} {c_1 : uN N} :
      Spec.signed_ 64 n.toNat = some n_1 →
      Spec.sharedmem z x = some memaddr →
      a = memaddr →
      ead = (cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat →
      N = Spec.size inn.toNumType →
      Spec.aligned ead N = true →
      (ead : Rat) + (N : Rat) / (8 : Rat) ≤ (m : Rat) →
      uN.mk? N (cast (Num__of_Inn_2 inn) c).toNat = some c_1 →
      Spec.ibytes_ N c_1 = some bs →
      Spec.Step_shared z [Act.ARD Ord.UNORD (Location.LOC (Region.LEN a) 0) (StoreVal.LENGTH m) none, Act.ARD Ord.SEQCST (Location.LOC (Region.DATA a) ead) (StoreVal.CONTENT bs) none, Act.AWAIT (Location.LOC (Region.DATA a) ead) n_1] [Instr.CONST at_.toNumType i, Instr.CONST inn.toNumType c, Instr.CONST NumType.I64 n, Instr.MEMORY_WAIT inn.toNumType x ao] [Instr.WAITX (Location.LOC (Region.DATA a) ead) n]
  | memory_wait_other {z : State} {a : Addr} {m ead : Nat} {bs : List Byte} {at_ : AddrType} {i : Num_ at_.toNumType}
      {inn : Inn} {c : Num_ inn.toNumType} {k : Num_ NumType.I64} {x : Idx} {ao : MemArg} {N : Nat} {memaddr : MemAddr}
      {c_1 : uN N} {bytes : List Byte} :
      Spec.sharedmem z x = some memaddr →
      a = memaddr →
      ead = (cast (Num__of_AddrType at_) i).toNat + ao.OFFSET.toNat →
      N = Spec.size inn.toNumType →
      Spec.aligned ead N = true →
      (ead : Rat) + (N : Rat) / (8 : Rat) ≤ (m : Rat) →
      8 * bs.length = N →
      uN.mk? N (cast (Num__of_Inn_2 inn) c).toNat = some c_1 →
      Spec.ibytes_ N c_1 = some bytes →
      bs ≠ bytes →
      Spec.Step_shared z [Act.ARD Ord.UNORD (Location.LOC (Region.LEN a) 0) (StoreVal.LENGTH m) none, Act.ARD Ord.SEQCST (Location.LOC (Region.DATA a) ead) (StoreVal.CONTENT bs) none] [Instr.CONST at_.toNumType i, Instr.CONST inn.toNumType c, Instr.CONST NumType.I64 k, Instr.MEMORY_WAIT inn.toNumType x ao] [Instr.CONST NumType.I32 (BitVec.ofNat 32 1)]
  | waitx_woken {z : State} {location : Location} {k : U64} :
      Spec.Step_shared z [Act.AWOKEN location] [Instr.WAITX location k] [Instr.CONST NumType.I32 (BitVec.ofNat 32 0)]
  | waitx_timeout {z : State} {location : Location} {k : U64} {n : Int} :
      Spec.signed_ 64 k.toNat = some n →
      n ≥ (0 : Int) →
      Spec.Step_shared z [Act.ATIMEOUT location] [Instr.WAITX location k] [Instr.CONST NumType.I32 (BitVec.ofNat 32 2)]
  | waitx_stay {z : State} {location : Location} {k : U64} :
      Spec.Step_shared z [] [Instr.WAITX location k] [Instr.WAITX location k]
  | atomic_fence {z : State} :
      Spec.Step_shared z [Act.AFENCE] [Instr.ATOMIC_FENCE] []
  | perform {z : State} {acts : List Act} :
      Spec.Step_shared z acts [Instr.PERFORM acts] []

/-- `%;%~>*%;%` -/
inductive Spec.Eval_expr (H : Host) (P : Choices) : State → Expr → State → List Val → Prop where
  | mk {z : State} {instrs : List Instr} {z' : State} {vals : List Val} :
      Spec.Steps H P (Config.mk z instrs) (Config.mk z' (vals.map Val.toInstr)) →
      Spec.Eval_expr H P z instrs z' vals

end Wasm
