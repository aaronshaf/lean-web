import Wasm.Gen.TextModules
import Wasm.Test.Text

/-!
# What a reader derives with the grammars of the text format

Written by the reader of these grammars and not by who generated them: what ought to be derived, and what ought not. A numeral has
one value, arguments keep their order, and what is left out has its default.
-/

namespace Wasm.Test.Reading

variable {I : IdCtxt}

/-- `4` as an index, a number of 32 bits, and a token. -/
theorem four : Lexeme Spec.Tu32 ["4"] (4 : U32) := .token (by decide) (.mk (.num (.digit .mk_5) (by decide) rfl))

/-- spec 016 FR2: `i32.const -1` is the constant 0xFFFFFFFF. -/
theorem minus_one :
    Spec.Tplaininstr_ I ["i32.const", "-1"] (.CONST .I32 (0xFFFFFFFF : U32)) :=
  .CONST_I32 (bs := ["-1"]) (.token (by decide) (.mk (.sN (bs := "-1".toList) (i := BitVec.ofInt 32 (-1)) (n := 0xFFFFFFFF)
    (.mk (bs := "-".toList) (bs_1 := "1".toList) .mk_3 (.num (.digit .mk_2) (by decide) rfl) (by decide) (by decide) (by decide) (by decide))
    (by decide) rfl)))

/-- spec 016 FR2: `br_table 4 4`: all labels but the last one, and the last one. -/
theorem br_table : Spec.Tplaininstr_ I ["br_table", "4", "4"] (.BR_TABLE [(4 : U32)] (4 : U32)) :=
  .BR_TABLE (bss := [["4"]]) (bs_1 := ["4"]) rfl (by
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
    rintro _ _ ⟨rfl, rfl⟩
    exact .mk (.u32 four)) (.mk (.u32 four))

/-- spec 016 FR2: `br_table` alone is nothing: it has a last label. -/
theorem br_table_has_a_label {instr : Instr} : ¬ Spec.Tplaininstr_ I ["br_table"] instr := by
  have nonempty {s : List String} {x : LabelIdx} (h : Spec.Tlabelidx_ I s x) : s ≠ [] := by
    cases h with | mk h => cases h with
      | u32 h => cases h with
        | nothing h => cases h with | mk h => cases h with
          | num h _ _ => exact absurd rfl (Test.numbers_start_with_a_digit h).2
        | token _ _ => simp
      | id h _ => cases h with
        | nothing h => cases h
        | token _ _ => simp
  intro h
  generalize e : ["br_table"] = s at h
  cases h <;> simp at e
  case BR_TABLE h => exact nonempty h e.2

/-- spec 016 FR2: An alignment is a power of two. -/
theorem align_three {n : U32} : ¬ Spec.Talign_ 4 "align=3".toList n := by
  intro h
  generalize e : "align=3".toList = s at h
  cases h with
  | mk _ _ => simp at e
  | @u64 n m bs _ h hm _ =>
    have e : bs = "3".toList := by simpa using e.symm
    subst e
    cases h with | mk h =>
    have three : m.toNat = 3 := by
      generalize e : "3".toList = s at h
      cases h with
      | num h _ g =>
        subst e
        generalize e : "3".toList = s at h
        cases h with
        | digit h => subst e; cases h; simp [uN.mk?] at g; simp [← g]
        | digit_2 h k h' =>
          have := congrArg List.length e
          have a := (Test.numbers_start_with_a_digit h).2
          have b := (Test.digit_is_a_digit h').2
          rename_i s' _ t' _
          cases s' <;> cases t' <;> simp_all <;> omega
      | hexnum _ _ _ => simp at e
    rw [three] at hm
    rcases n with _ | _ | n
    · simp at hm
    · simp at hm
    · rw [Nat.pow_succ, Nat.pow_succ] at hm; omega

/-- spec 016 FR2: `offset=` and its number are one token. -/
theorem offset_is_one_token {n : U64} : ¬ Lexeme Spec.Toffset ["offset=", "4"] n := by
  intro h; cases h

/-- spec 016 FR2: `i32.load offset=4` is `i32.load 0 offset=4`, aligned to 4 bytes. -/
theorem load : Spec.Tplaininstr_ I ["i32.load", "offset=4"] (.LOAD .I32 none (0 : U32) { ALIGN := (2 : U32), OFFSET := (4 : U64) }) := by
  have memarg : Spec.Tmemarg_ 4 ["offset=4"] { ALIGN := (2 : U32), OFFSET := (4 : U64) } :=
    .mk (bs := ["offset=4"]) (bs_1 := [])
      (.token (by decide) (.u64 (bs := "4".toList) (.mk (.num (.digit .mk_5) (by decide) rfl)))) (.nothing (.mk (n := 2) rfl rfl))
  exact .abbrev_i32_load memarg (.LOAD_I32 (bs := ["0"]) (.mk (.u32 (.token (by decide) (.mk (.num (.digit .mk) (by decide) rfl))))) memarg)

/-- spec 016 FR2: `(result)` without a type stands for no phrase, so `(result) (result i32)` is one result. -/
theorem params :
    Spec.Tresult_.many I ["(", "result", ")", "(", "result", "i32", ")"] [.I32] :=
  .abbrev_result (bss := []) (valtypes := []) (rest := ["(", "result", "i32", ")"]) rfl (by simp)
    (.cons (first := ["(", "result", "i32", ")"]) (rest := []) (.mk (.numtype (nt := .I32) .I32)) .nil)

/-- What digits stand for, with `_` anywhere. -/
def step (n : Nat) (c : Char) : Nat := if c = '_' then n else 10 * n + (c.toNat - 48)
def number (s : List Char) : Nat := s.foldl step 0

theorem step_digit {s : List Char} {d : Nat} (h : Spec.Tdigit s d) (n : Nat) : s.foldl step n = 10 * n + d := by
  cases h <;> rfl

/-- spec 016 FR2: A decimal numeral has one value, the one that everybody expects. -/
theorem one_value {s : List Char} {n : Nat} (h : Spec.Tnum s n) : n = number s := by
  induction h with
  | digit h => simp [number, step_digit h]
  | @digit_2 n d bs k bs_1 _ hk h ih =>
    have skip : ∀ m, ((List.replicate k "_".toList).flatten).foldl step m = m := by
      rcases k with _ | _ | k
      · intro m; rfl
      · intro m; rfl
      · omega
    rw [number, List.foldl_append, List.foldl_append, skip, step_digit h, ih, number]

/-- spec 016 FR2: An unsigned number in decimal is the number of its digits, and below 2 ^ N. -/
theorem unsigned {N : Nat} {s : List Char} {n : uN N} (h : Spec.TuN N s n) (dec : s.take 2 ≠ "0x".toList) :
    n.toNat = number s ∧ number s < 2 ^ N := by
  cases h with
  | num h lt g =>
    have e := one_value h
    subst e
    simp only [uN.mk?] at g
    split at g <;> simp_all
    subst g
    exact Nat.mod_eq_of_lt (by assumption)
  | hexnum h _ _ => simp at dec

/-- An index is one token, a number or a name. -/
theorem index_is_a_token {names : List (Option Name)} {s : List String} {x : Idx} (h : Spec.Tidx_ names s x) : ∃ t, s = [t] ∧
    (t.toList.head? ≠ some '$' → Spec.TuN 32 t.toList x) := by
  cases h with
  | u32 h => cases h with
    | nothing h => cases h with | mk h => cases h with
      | num h _ _ => exact absurd rfl (Test.numbers_start_with_a_digit h).2
    | token _ h => cases h with | mk h => exact ⟨_, rfl, fun _ => h⟩
  | id h _ => cases h with
    | nothing h => cases h
    | @token t _ _ h => exact ⟨t, rfl, fun no => by generalize t.toList = l at h no; cases h <;> simp_all⟩

/-- spec 016 FR2: The arguments of `memory.copy` are first where to and then from where. -/
theorem copy_order {I : IdCtxt} {x y : Idx} (h : Spec.Tplaininstr_ I ["memory.copy", "4", "0"] (.MEMORY_COPY x y)) : x = 4 ∧ y = 0 := by
  generalize e : ["memory.copy", "4", "0"] = s at h
  generalize ei : Instr.MEMORY_COPY x y = instr at h
  cases h <;> simp at e ei
  case MEMORY_COPY h h' =>
    obtain ⟨rfl, rfl⟩ := ei
    cases h with | mk h => cases h' with | mk h' =>
    obtain ⟨t, rfl, a⟩ := index_is_a_token h
    obtain ⟨t', rfl, b⟩ := index_is_a_token h'
    simp at e
    obtain ⟨rfl, rfl⟩ := e
    have a := (unsigned (a (by decide)) (by decide)).1
    have b := (unsigned (b (by decide)) (by decide)).1
    exact ⟨BitVec.eq_of_toNat_eq (by rw [a]; rfl), BitVec.eq_of_toNat_eq (by rw [b]; rfl)⟩

/-- spec 016 FR2: `local.get` alone is nothing. -/
theorem local_get_has_an_index {instr : Instr} : ¬ Spec.Tplaininstr_ I ["local.get"] instr := by
  have nonempty {s : List String} {x : Idx} (h : Spec.Tlocalidx_ I s x) : s ≠ [] := by
    cases h with | mk h => cases h with
      | u32 h => cases h with
        | nothing h => cases h with | mk h => cases h with
          | num h _ _ => exact absurd rfl (Test.numbers_start_with_a_digit h).2
        | token _ _ => simp
      | id h _ => cases h with
        | nothing h => cases h
        | token _ _ => simp
  intro h
  generalize e : ["local.get"] = s at h
  cases h <;> simp at e
  case LOCAL_GET h => exact nonempty h e

/-- spec 016 FR2: `i32.const 4294967296` is no constant: a number of 32 bits is below 2 ^ 32. -/
theorem numbers_are_in_range {n : U32} : ¬ Spec.TuN 32 "4294967296".toList n := fun h =>
  absurd (unsigned h (by decide)).2 (by decide)

end Wasm.Test.Reading
