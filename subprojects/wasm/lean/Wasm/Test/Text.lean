import Wasm.Gen.TextModules

/-!
# Examples of the text format

What the generated grammars of the text format derive, construct by construct: characters and tokens, texts that are there several
times, alternatives, and equations for one phrase and for several. And what they do not derive.
-/

namespace Wasm.Test

variable {I : IdCtxt}

/-- Every character is one of the source text. -/
theorem char_is_read (c : Char) : Spec.Tchar [c] c := by
  rcases c.valid with h | h
  · exact .mk (Nat.le_of_lt_succ h)
  · exact .mk_2 (Nat.succ_le_of_lt h.1)

/-! ## Characters -/

/-- spec 016 FR2: digits can have `_` between them. -/
theorem numbers_have_separators : Spec.Tnum "1_0".toList 10 := .digit_2 (k := 1) (.digit .mk_2) (by decide) .mk

/-- spec 016 FR2: an integer can be hexadecimal, with letters of both kinds. -/
theorem numbers_can_be_hexadecimal : Spec.TuN 32 "0x1f".toList 31 :=
  .hexnum (bs := "1f".toList) (.hexdigit_2 (k := 0) (.hexdigit (.digit .mk_2)) (by decide) .mk_12) (by decide) rfl

/-- spec 016 FR2: a number with a point is computed in the rationals: `1.5`. -/
theorem numbers_have_fractions : Spec.Tmant "1.5".toList (3 / 2) := by
  have all := Spec.Tmant.frac (.digit .mk_2) (Spec.Tfrac.digit .mk_6)
  have e : ((1 : Nat) : Rat) + ((5 : Nat) : Rat) / 10 = 3 / 2 := by decide +kernel
  exact e ▸ all

theorem digit_is_a_digit {s : List Char} {n : Nat} (h : Spec.Tdigit s n) : s.head? ≠ some '_' ∧ s ≠ [] := by
  cases h <;> decide

/-- spec 016 FR2: a number does not start with `_`, and is not empty. -/
theorem numbers_start_with_a_digit {s : List Char} {n : Nat} (h : Spec.Tnum s n) : s.head? ≠ some '_' ∧ s ≠ [] := by
  induction h with
  | digit h => exact digit_is_a_digit h
  | @digit_2 _ _ s _ _ _ _ _ before =>
    cases s with
    | nil => exact absurd rfl before.2
    | cons c cs => exact ⟨before.1, by simp⟩

/-- spec 016 FR2: a string is the bytes of its characters, with escapes. -/
theorem strings_are_bytes : Spec.Tstring "\"a\\n\"".toList [0x61, 0x0A] :=
  .mk (bss := [[0x61], [0x0A]]) (bs_1s := ["a".toList, "\\n".toList]) rfl (by
    intro bs bs_1 h
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .stringchar (.char (char_is_read 'a') (by decide) (by decide) (by decide) (by decide))
    · exact .stringchar .mk_2) (by decide)

/-- spec 016 FR2: a comment in a comment. -/
theorem comments_can_be_nested : Spec.Tblockcomment "(;a(;b;);)".toList :=
  .mk (bss := ["a".toList, "(;b;)".toList]) (k := 0) (by
    have char (c : Char) (h : c ≠ ';') (h' : c ≠ '(') : Spec.Tblockchar [c] := .char (char_is_read c) h h'
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨char 'a' (by decide) (by decide), .blockcomment (k := 0) (k_1 := 0) (.mk (bss := ["b".toList]) (k := 0) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
      exact char 'b' (by decide) (by decide)))⟩)

/-- spec 016 FR2: a comment starts with `(;`. -/
theorem comments_start_with_a_bracket {s : List Char} (h : Spec.Tblockcomment s) : ∃ t, s = '(' :: ';' :: t := by
  cases h with
  | mk _ => exact ⟨_, rfl⟩

/-! ## Tokens -/

/-- spec 016 FR2: a token is what a grammar of characters derives, and never empty. -/
theorem offsets_can_be_left_out : Lexeme Spec.Toffset [] (0 : U64) ∧ Lexeme Spec.Toffset ["offset=8"] (8 : U64) :=
  ⟨.nothing .mk, .token (by decide) (.u64 (bs := "8".toList) (.mk (.num (.digit .mk_9) (by decide) rfl)))⟩

/-- spec 016 FR2: an abbreviation stands for one phrase: `anyref` is `(ref null any)`. -/
theorem types_have_short_forms : Spec.Treftype_ I ["anyref"] (.REF (some .NULL) .ANY) :=
  .abbrev_anyref (.mk (null? := some .NULL) (bs? := some ["null"]) (bs_1 := ["any"]) rfl (by
    intro _ _ h
    simp only [zip?, Option.mem_some_iff, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact .mk) (.absheaptype .ANY))

/-- spec 016 FR2: an abbreviation stands for several phrases: `(result i32 i64)` is `(result i32) (result i64)`. -/
theorem several_results_in_one : Spec.Tresult_.many I ["(", "result", "i32", "i64", ")"] [.I32, .I64] :=
  .abbrev_result (bss := [["i32"], ["i64"]]) (valtypes := [.I32, .I64]) (rest := []) rfl (by
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
    rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact .numtype (nt := .I32) .I32
    · exact .numtype (nt := .I64) .I64)
    (.cons (first := ["(", "result", "i32", ")"]) (.mk (.numtype (nt := .I32) .I32))
      (.cons (first := ["(", "result", "i64", ")"]) (rest := []) (.mk (.numtype (nt := .I64) .I64)) .nil))

/-- spec 016 FR2: one phrase of the grammar itself has one type, so `(result)` and `(result i32 i64)` are none. -/
theorem one_result_has_one_type {s : List String} {t : ValType} (h : Spec.Tresult_ I s t) :
    ∃ u, s = ["(", "result"] ++ u ++ [")"] ∧ Spec.Tvaltype_ I u t := by
  cases h with
  | mk h => exact ⟨_, rfl, h⟩

/-- Instructions that are written one after the other. -/
theorem plain_instructions {s : List String} {instr : Instr} (h : Spec.Tplaininstr_ I s instr) : Spec.Tinstrs_ I s [instr] := by
  have all := Spec.Tinstrs_.instr (I := I) (ins := [instr]) (bss := [s]) rfl (by
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
    rintro _ _ ⟨rfl, rfl⟩
    exact .plaininstr h)
  simpa using all

/-- spec 016 FR2: a folded instruction stands for the instruction in it: `(unreachable)`. -/
theorem instructions_can_be_folded : Spec.Tfoldedinstr_ I ["(", "unreachable", ")"] [.UNREACHABLE] :=
  .abbrev_plaininstr (bs := ["unreachable"]) (bs_1 := []) .UNREACHABLE (.instr (ins := []) (bss := []) rfl (by simp))
    (plain_instructions .UNREACHABLE)

/-- spec 016 FR2: a folded instruction is in brackets. -/
theorem folded_instructions_have_brackets {s : List String} {instrs : List Instr} (h : Spec.Tfoldedinstr_ I s instrs) :
    s.head? = some "(" ∧ s.getLast? = some ")" := by
  cases h <;> first | exact ⟨rfl, List.getLast?_concat ..⟩ | exact ⟨rfl, by rw [List.getLast?_append]; rfl⟩

end Wasm.Test
