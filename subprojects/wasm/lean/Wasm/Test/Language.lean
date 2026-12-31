import Wasm.Gen.BinaryModules
import Wasm.Gen.ExecutionInstructions
import Wasm.Gen.SoundnessContexts
import Wasm.Tactic.Compute

/-!
# Examples of what the generated language says

What a small program means by the generated relations, and what they do not say. The functions have their examples in
`Wasm.Gen.Examples1` and the modules after it.
-/

namespace Wasm.Test

/-! ## Typing -/

/-- A context where nothing is declared. -/
def nothing : Context :=
  { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [],
    LABELS := [], RETURN := none, REFS := [], CATCHES := [], RECS := [] }

/-- One with two local variables that are numbers. -/
def twoLocals : Context := { nothing with LOCALS := [⟨.SET, .I32⟩, ⟨.SET, .I32⟩] }

/-- spec 016 FR1: the sum of two local variables is a number: the rules for one instruction, for a sequence, and for operands
that stay below. -/
theorem sum_is_typed :
    Spec.Instrs_ok twoLocals [.LOCAL_GET 0, .LOCAL_GET 1, .BINOP .I32 .ADD] ⟨[], [], [.I32]⟩ := by
  have get (x : Idx) (h : twoLocals.LOCALS[x.toNat]? = some ⟨.SET, .I32⟩) :
      Spec.Instrs_ok twoLocals [.LOCAL_GET x] ⟨[], [], [.I32]⟩ := .instr (.local_get h)
  have second : Spec.Instrs_ok twoLocals [.LOCAL_GET 1] ⟨[.I32], [], [.I32, .I32]⟩ :=
    .frame (ts := [.I32]) (t_1s := []) (t_2s := [.I32]) (get 1 rfl)
      (.mk fun _ h => by simp only [List.mem_singleton] at h; exact h ▸ .num (numtype := .I32) .mk)
  have sum : Spec.Instrs_ok twoLocals [.BINOP .I32 .ADD] ⟨[.I32, .I32], [], [.I32]⟩ := .instr (.binop (nt := .I32))
  exact .seq (instr_1s := [_]) (inits := []) (ts := []) (get 0 rfl) rfl rfl (by simp) rfl
    (.seq (instr_1s := [_]) (inits := []) (ts := []) second rfl rfl (by simp) rfl sum)

/-- spec 016 FR1: a local variable that is not declared has no type. -/
theorem unknown_local_is_not_typed (t : InstrType) : ¬Spec.Instr_ok twoLocals (.LOCAL_GET 2) t := by
  intro h
  cases h with
  | local_get h => simp [twoLocals] at h

/-- The module with nothing in it. -/
def emptyModule : Module :=
  { types := [], imports := [], tags := [], globals := [], mems := [], tables := [], funcs := [], datas := [], elems := [],
    start? := none, exports := [] }

/-- spec 016 FR1: the empty module is valid; it imports and exports nothing. -/
theorem empty_module_is_valid : Spec.Module_ok emptyModule ⟨[], []⟩ :=
  .mk (C := nothing) (C' := nothing) (xt_Is := []) (xt_Es := []) (jts := []) (mts := []) (tts := []) (dts := []) (oks := [])
    (rts := []) (nms := []) (xs := []) rfl .empty rfl (by simp) rfl (by simp) .empty rfl (by simp) rfl (by simp) rfl (by simp)
    rfl (by simp) rfl (by simp) (by simp) rfl rfl (by simp) rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-! ## Steps -/

variable {H : Host} {P : Choices} {z : State}

/-- spec 016 FR1: 1 + 2 = 3, and dividing by 0 traps. -/
theorem numbers_are_computed :
    Spec.Steps H P ⟨z, [.CONST .I32 (1 : BitVec 32), .CONST .I32 (2 : BitVec 32), .BINOP .I32 .ADD]⟩
        ⟨z, [.CONST .I32 (3 : BitVec 32)]⟩ ∧
      Spec.Steps H P ⟨z, [.CONST .I32 (1 : BitVec 32), .CONST .I32 (0 : BitVec 32), .BINOP .I32 (.DIV .U)]⟩ ⟨z, [.TRAP]⟩ :=
  ⟨.trans (.pure (.binop_val (nt := .I32) rfl (List.mem_singleton_self _))) .refl,
   .trans (.pure (.binop_trap (nt := .I32) rfl)) .refl⟩

/-- spec 016 FR1: what is below and after an instruction stays while it runs. -/
theorem steps_in_context :
    Spec.Step H P ⟨z, [.CONST .I32 (7 : BitVec 32), .NOP, .DROP]⟩ ⟨z, [.CONST .I32 (7 : BitVec 32), .DROP]⟩ :=
  .ctxt_instrs (vals := [.CONST .I32 (7 : BitVec 32)]) (instrs := [.NOP]) (instr_1s := [.DROP]) (instr's := []) (.pure .nop)
    (by simp)

/-- spec 016 FR1: a local variable gets its value, and one that is not there none. -/
theorem local_is_set (s : Store) (m : ModuleInst) (v : Val) :
    Spec.Step H P ⟨⟨s, { LOCALS := [none], MODULE := m }⟩, [v.toInstr, .LOCAL_SET 0]⟩
        ⟨⟨s, { LOCALS := [some v], MODULE := m }⟩, []⟩ ∧
      Spec.with_local ⟨s, { LOCALS := [none], MODULE := m }⟩ 1 v = none :=
  ⟨.local_set rfl, rfl⟩

/-- spec 016 FR1: `nop` only goes away. -/
theorem nop_goes_away {is : List Instr} (h : Spec.Step_pure P [.NOP] is) : is = [] := by
  generalize start : [Instr.NOP] = from_ at h
  cases h with
  | trap_instrs around =>
    have length := congrArg List.length start
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] at length
    rcases around with some | some <;> exact absurd (List.eq_nil_of_length_eq_zero (by omega)) some
  | delegating_instrs around =>
    have length := congrArg List.length start
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] at length
    omega
  | _ => simp_all

/-- spec 016 FR1: `ref.is_null` gives 1 for the null reference and 0 for any other, which is the rule with `otherwise`. -/
theorem is_null (r : Ref) :
    Spec.Step_pure P [r.toInstr, .REF_IS_NULL] [.CONST .I32 (if r = .REF_NULL_ADDR then 1 else 0 : BitVec 32)] := by
  by_cases null : r = .REF_NULL_ADDR
  · simpa [null] using Spec.Step_pure.ref_is_null_true null
  · simp only [null, ite_false]
    refine .ref_is_null_false fun before => ?_
    generalize start : [r.toInstr, Instr.REF_IS_NULL] = from_ at before
    cases before with
    | ref_is_null_true other => subst other; cases r <;> simp_all [Ref.toInstr]

/-- An instance of a module with a table, a memory, and a data and an element segment. -/
def smallModule : ModuleInst :=
  { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [0], TABLES := [0], FUNCS := [], DATAS := [0], ELEMS := [0], EXPORTS := [] }

/-- A table of two null references, a memory of three bytes, and the segments with one element each. -/
def smallStore : Store :=
  { TAGS := [], GLOBALS := [], MEMS := [⟨.PAGE .I32 ⟨0, none⟩ none, [1, 2, 3]⟩],
    TABLES := [⟨⟨.I32, ⟨2, none⟩, .REF (some .NULL) .FUNC⟩, [.REF_NULL_ADDR, .REF_NULL_ADDR]⟩], FUNCS := [], DATAS := [⟨[9]⟩],
    ELEMS := [⟨.REF (some .NULL) .FUNC, [.REF_NULL_ADDR]⟩], STRUCTS := [], ARRAYS := [], EXNS := [] }

def small : State := ⟨smallStore, { LOCALS := [], MODULE := smallModule }⟩

/-- An instruction with its three operands. -/
def three (a b c : BitVec 32) (i : Instr) : List Instr := [.CONST .I32 a, .CONST .I32 b, .CONST .I32 c, i]

/-- spec 016 FR1: a copy traps when it is out of bounds on one side only: on the second for `table.copy` and both `init`s, on the
first for `memory.copy`. -/
theorem copies_trap :
    Spec.Step_read ⟨small, three 0 2 1 (.TABLE_COPY 0 0)⟩ [.TRAP] ∧ Spec.Step_read ⟨small, three 0 1 1 (.TABLE_INIT 0 0)⟩ [.TRAP] ∧
      Spec.Step_read ⟨small, three 3 0 1 (.MEMORY_COPY 0 0)⟩ [.TRAP] ∧ Spec.Step_read ⟨small, three 0 1 1 (.MEMORY_INIT 0 0)⟩ [.TRAP] :=
  ⟨.table_copy_oob (at_1 := .I32) (at_2 := .I32) (at' := .I32) (n := (1 : BitVec 32)) rfl rfl (.inr (by decide)),
   .table_init_oob (at_ := .I32) (n := (1 : BitVec 32)) rfl rfl (.inr (by decide)),
   .memory_copy_oob (at_1 := .I32) (at_2 := .I32) (at' := .I32) (n := (1 : BitVec 32)) rfl rfl (.inl (by decide)),
   .memory_init_oob (at_ := .I32) (n := (1 : BitVec 32)) rfl rfl (.inr (by decide))⟩

/-- spec 016 FR1: an `or` is undefined where either side is: a copy between two tables, memories or segments of which one is not
there does not trap, whatever the bounds of the other are. Validation refuses such a copy. -/
theorem copies_need_both (a b c : BitVec 32) (x y : Idx) :
    (Spec.table z x = none ∨ Spec.table z y = none → ¬Spec.Step_read ⟨z, three a b c (.TABLE_COPY x y)⟩ [.TRAP]) ∧
      (Spec.table z x = none ∨ Spec.elem z y = none → ¬Spec.Step_read ⟨z, three a b c (.TABLE_INIT x y)⟩ [.TRAP]) ∧
      (Spec.mem z x = none ∨ Spec.mem z y = none → ¬Spec.Step_read ⟨z, three a b c (.MEMORY_COPY x y)⟩ [.TRAP]) ∧
      (Spec.mem z x = none ∨ Spec.data z y = none → ¬Spec.Step_read ⟨z, three a b c (.MEMORY_INIT x y)⟩ [.TRAP]) := by
  refine ⟨fun h step => ?_, fun h step => ?_, fun h step => ?_, fun h step => ?_⟩
  · generalize start : (⟨z, three a b c (.TABLE_COPY x y)⟩ : Config) = from_ at step
    generalize stop : [Instr.TRAP] = to at step
    cases step <;> simp_all [three]
  · generalize start : (⟨z, three a b c (.TABLE_INIT x y)⟩ : Config) = from_ at step
    generalize stop : [Instr.TRAP] = to at step
    cases step <;> simp_all [three]
  · generalize start : (⟨z, three a b c (.MEMORY_COPY x y)⟩ : Config) = from_ at step
    generalize stop : [Instr.TRAP] = to at step
    cases step <;> simp_all [three]
  · generalize start : (⟨z, three a b c (.MEMORY_INIT x y)⟩ : Config) = from_ at step
    generalize stop : [Instr.TRAP] = to at step
    cases step <;> simp_all [three]

/-! ## The binary format -/

/-- spec 016 FR1, FR2: 624485 in LEB128, as it is short and with a byte more. -/
theorem leb128 : Spec.BuN 32 [0xE5, 0x8E, 0x26] 624485 ∧ Spec.BuN 32 [0xE5, 0x8E, 0xA6, 0x00] 624485 := by
  have low (N : Nat) (b : Byte) (h : b.toNat < 2 ^ 7) (h' : b.toNat < 2 ^ N) : Spec.BuN N [b] (BitVec.ofNat N b.toNat) :=
    .byte .mk h h' (by simp [uN.mk?, h'])
  have more (N : Nat) (b : Byte) (bs : List Byte) (m : uN (N - 7)) (n : Nat) (c : uN N) (h : Spec.BuN (N - 7) bs m) (hN : 7 < N)
      (hb : 2 ^ 7 ≤ b.toNat) (hn : Int.toNat? ((2 ^ 7 * m.toNat : Nat) + ((b.toNat : Int) - (2 ^ 7 : Nat))) = some n)
      (hc : uN.mk? N n = some c) : Spec.BuN N (b :: bs) c := .uN (bs := [b]) (by omega) .mk h hb hN hn hc
  constructor
  · exact more 32 0xE5 _ 4878 624485 _ (more 25 0x8E _ 38 4878 _ (low 18 0x26 (by decide) (by decide))
      (by decide) (by decide) (by compute) (by compute)) (by decide) (by decide) (by compute) (by compute)
  · exact more 32 0xE5 _ 4878 624485 _ (more 25 0x8E _ 38 4878 _ (more 18 0xA6 _ 0 38 _ (low 11 0 (by decide) (by decide))
      (by decide) (by decide) (by compute) (by compute)) (by decide) (by decide) (by compute) (by compute))
      (by decide) (by decide) (by compute) (by compute)

/-- A number in LEB128 is its first byte, or that byte and the rest of the number. -/
theorem buN_cons {N : Nat} {b : Byte} {bs : List Byte} {c : uN N} (h : Spec.BuN N (b :: bs) c) :
    bs = [] ∧ b.toNat < 2 ^ 7 ∧ b.toNat < 2 ^ N ∨ 2 ^ 7 ≤ b.toNat ∧ 7 < N ∧ ∃ m, Spec.BuN (N - 7) bs m := by
  generalize start : b :: bs = from_ at h
  cases h with
  | byte first low fits => cases first; simp_all
  | uN _ first rest high more =>
    cases first
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at start
    obtain ⟨rfl, rfl⟩ := start
    exact .inr ⟨high, more, _, rest⟩

/-- spec 016 FR1, FR2: five bytes with a bit past the 32nd are no number of 32 bits, and neither is 0 in six bytes. -/
theorem leb128_is_refused (c : uN 32) :
    ¬Spec.BuN 32 [0x80, 0x80, 0x80, 0x80, 0x10] c ∧ ¬Spec.BuN 32 [0x80, 0x80, 0x80, 0x80, 0x80, 0x00] c := by
  constructor <;> intro h
  · rcases buN_cons h with h | ⟨_, _, _, h⟩
    · simp at h
    rcases buN_cons h with h | ⟨_, _, _, h⟩
    · simp at h
    rcases buN_cons h with h | ⟨_, _, _, h⟩
    · simp at h
    rcases buN_cons h with h | ⟨_, _, _, h⟩
    · simp at h
    rcases buN_cons h with ⟨_, _, h⟩ | ⟨h, _⟩ <;> revert h <;> decide
  · rcases buN_cons h with h | ⟨_, _, _, h⟩
    · simp at h
    rcases buN_cons h with h | ⟨_, _, _, h⟩
    · simp at h
    rcases buN_cons h with h | ⟨_, _, _, h⟩
    · simp at h
    rcases buN_cons h with h | ⟨_, _, _, h⟩
    · simp at h
    rcases buN_cons h with h | ⟨_, h, _⟩
    · simp at h
    · revert h; decide

/-- spec 016 FR1, FR2: the empty module is the magic number and the version, with every section left out. -/
theorem empty_module : Spec.Bmodule [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00] emptyModule := by
  have none (bs : List Byte) (h : bs ∈ []) : Spec.Bcustomsec bs := nomatch h
  have h := Spec.Bmodule_.mk (BIM := Spec.Bimportsec) (typeidxs := []) (n? := .none) (exprs := []) (localss := []) (u? := .none) .mk .mk none (.mk .mk) none
    (.mk .mk) none (.mk .mk) none (.mk .mk) none (.mk .mk) none (.mk .mk) none (.mk .mk) none (.mk .mk) none (.mk .mk rfl) none
    (.mk .mk) none rfl (.mk .mk rfl) none rfl (.mk .mk) none (.mk .mk) none (by simp) (dataidxs := []) rfl (.inr rfl) (funcs := []) rfl rfl
    (by simp)
  exact .mk (by simpa [emptyModule] using h)

/-- spec 016 FR1, FR2: what the production of modules says of data indices, `n? =/= eps \/ $dataidx_funcs(func*) = eps`, is only
defined where the function is, so bytes are only a module where it is: with a data count too. -/
theorem data_indices_are_defined {bs : List Byte} {m : Module} (h : Spec.Bmodule bs m) :
    (Spec.dataidx_funcs m.funcs).isSome := by
  obtain ⟨h⟩ := h
  cases h
  rename Spec.dataidx_funcs _ = some _ => indices
  exact Option.isSome_iff_exists.mpr ⟨_, indices⟩

/-- spec 016 FR1, FR2: every module starts with the magic number and the version. -/
theorem modules_start {bs : List Byte} {m : Module} (h : Spec.Bmodule bs m) :
    bs.take 8 = [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00] := by
  obtain ⟨h⟩ := h
  cases h with
  | mk magic version => cases magic; cases version; simp [List.append_assoc]

/-! ## Contexts of the appendix on soundness -/

theorem mem_zip3 {α β γ : Type} : ∀ {a : List α} {b : List β} {c : List γ}, a.length = b.length → a.length = c.length → ∀ x ∈ a,
    ∃ y z, (x, y, z) ∈ List.zip a (List.zip b c)
  | [], _, _, _, _, _, h => by simp at h
  | a :: as, [], _, h, _, _, _ => by simp at h
  | a :: as, _ :: _, [], _, h, _, _ => by simp at h
  | a :: as, b :: bs, c :: cs, h, h', x, m => by
    simp only [List.length_cons, Nat.succ.injEq] at h h'
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨b, c, by simp⟩
    · obtain ⟨y, z, k⟩ := mem_zip3 h h' x m
      exact ⟨y, z, by simp only [List.zip_cons_cons, List.mem_cons]; exact Or.inr k⟩

/-- spec 016 FR1: `Context_ok`, which nothing in the source uses, holds only for a context whose functions all take one value and give
one (`docs/spec-issues/wasm-context-of-functions.md`). -/
theorem one_value_to_one {C : Context} (h : Spec.Context_ok C) {dt : DefType} (m : dt ∈ C.FUNCS) :
    ∃ t_1 t_2, Spec.Expand dt (CompType.FUNC [t_1] [t_2]) := by
  cases h with
  | mk _ _ e _ _ _ _ _ _ _ _ _ a b each =>
    subst e
    obtain ⟨y, z, k⟩ := mem_zip3 a b dt m
    exact ⟨y, z, each _ _ _ k⟩

end Wasm.Test
