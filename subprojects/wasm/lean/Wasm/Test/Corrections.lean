import Wasm.Test.TextReading
import Wasm.Gen.TextModules

/-!
# What the corrections of the source change

A derivation for each correction in `spec-data/wasm/20261211/corrections.txt` that the source as it is written does not have, and
what it has and should not. The pages in `docs/spec-issues/` say more.
-/

namespace Wasm.Test.Corrections

variable {I : IdCtxt}

/-! ## Comments -/

/-- spec 016 FR2 (`wasm-block-comments`): `(;;;)` is a comment. -/
theorem comments_can_end_with_semicolons : Spec.Tblockcomment "(;;;)".toList := .mk (bss := []) (k := 1) (by simp)

/-- spec 016 FR2 (`wasm-block-comments`): a comment in a comment can follow a semicolon: `(;;(;a;);)`. -/
theorem comments_nest_after_a_semicolon : Spec.Tblockcomment "(;;(;a;);)".toList :=
  .mk (bss := [";(;a;)".toList]) (k := 0) (by
    simp only [List.mem_singleton, forall_eq]
    exact .blockcomment (k := 1) (k_1 := 0) (.mk (bss := ["a".toList]) (k := 0) (by
      simp only [List.mem_singleton, forall_eq]
      exact .char (char_is_read 'a') (by decide) (by decide))))

theorem last_of_both {a b : List Char} (ha : a.getLast? ≠ some '(') (hb : b.getLast? ≠ some '(') :
    (a ++ b).getLast? ≠ some '(' := by
  rw [List.getLast?_append]
  cases h : b.getLast? with
  | none => simpa using ha
  | some c => simpa [h] using hb

theorem no_bracket_is_last {s : List Char} (h : Spec.Tblockchar s) : s.getLast? ≠ some '(' := by
  have last {c : Char} {s : List Char} (h : Spec.Tchar s c) (hc : c ≠ '(') (before : List Char) :
      (before ++ s).getLast? ≠ some '(' := by
    cases h <;> simpa using hc
  cases h with
  | char h _ hc => exact last h hc []
  | char_2 _ h _ _ hc => exact last h hc _
  | char_3 _ h _ hc => exact last h hc _
  | blockcomment h =>
    cases h with
    | mk _ =>
      have e (a b : List Char) : (a ++ (b ++ ";)".toList)).getLast? = some ')' := by
        rw [← List.append_assoc, List.getLast?_append]
        rfl
      rw [e]
      decide

theorem no_bracket_is_last_of_all : (bss : List (List Char)) → (∀ bs ∈ bss, Spec.Tblockchar bs) → bss.flatten.getLast? ≠ some '('
  | [], _ => by simp
  | bs :: bss, h => by
    rw [List.flatten_cons]
    exact last_of_both (no_bracket_is_last (h bs (by simp))) (no_bracket_is_last_of_all bss fun b hb => h b (by simp [hb]))

/-- spec 016 FR2 (`wasm-block-comments`): a comment in a comment has an end of its own: neither `(;(;)` nor `(;;(;)` is one. -/
theorem comments_are_closed (s : List Char) : ¬Spec.Tblockcomment (s ++ "(;)".toList) := by
  intro h
  generalize e : s ++ "(;)".toList = all at h
  cases h with
  | @mk bss k inside =>
    have e : (s ++ ['(']) ++ [';', ')'] = ("(;".toList ++ bss.flatten ++ (List.replicate k ";".toList).flatten) ++ [';', ')'] := by
      simpa using e
    have e := congrArg List.getLast? (List.append_cancel_right e)
    have semicolons : (List.replicate k ";".toList).flatten.getLast? ≠ some '(' := by
      cases k <;> simp [List.getLast?_replicate]
    refine last_of_both (last_of_both (a := "(;".toList) (by decide) (no_bracket_is_last_of_all bss inside)) semicolons ?_
    rw [← e]
    simp

/-! ## Annotations -/

/-- A character of an identifier is one letter, and no quotation mark or bracket. -/
theorem idchar_is_one_letter {s : List Char} {c : Char} (h : Spec.Tidchar s c) : ∃ x, s = [x] ∧ x ≠ '"' ∧ x ≠ '(' ∧ x ≠ ')' := by
  have above {v : Char} {n : Nat} (h : n ≤ v.toNat) (hn : 0x30 ≤ n) : v ≠ '"' ∧ v ≠ '(' ∧ v ≠ ')' := by
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd (Nat.le_trans hn h) (by decide)
  cases h with
  | mk h _ => exact ⟨_, rfl, above h (by decide)⟩
  | mk_2 h _ => exact ⟨_, rfl, above h (by decide)⟩
  | mk_3 h _ => exact ⟨_, rfl, above h (by decide)⟩
  | _ => exact ⟨_, rfl, by decide⟩

theorem element_has_characters {s : List Char} {bs : List Byte} (h : Spec.Tstringelem s bs) : s ≠ [] := by
  cases h with
  | stringchar h =>
    cases h with
    | char h _ _ _ _ => cases h <;> simp
    | _ => simp
  | _ => simp

theorem empty_string {bs : List Byte} (h : Spec.Tstring "\"\"".toList bs) : bs = [] := by
  generalize e : "\"\"".toList = s at h
  cases h with
  | @mk bss bs_1s long each _ =>
    have none : bs_1s.flatten = [] := by simpa using e
    cases bs_1s with
    | nil => rw [List.length_nil, List.length_eq_zero_iff] at long; subst long; rfl
    | cons s rest =>
      cases bss with
      | nil => simp at long
      | cons bs _ => exact absurd (List.append_eq_nil_iff.mp none).1 (element_has_characters (each bs s (by simp)))

/-- spec 016 FR2 (`wasm-annotation-ids`): the id of an annotation is not the empty string, so `(@"")` is no annotation. -/
theorem ids_are_not_empty : ¬Spec.Tannotid "\"\"".toList := by
  intro h
  generalize e : "\"\"".toList = s at h
  cases h with
  | @idchar bss chars some long each =>
    cases bss with
    | nil => exact some rfl
    | cons b rest =>
      cases chars with
      | nil => simp at long
      | cons c cs =>
        obtain ⟨x, rfl, hx⟩ := idchar_is_one_letter (each b c (by simp))
        simp at e
        exact hx.1 e.1.symm
  | @name cs _ h long =>
    subst e
    cases h with
    | mk h bytes =>
      rw [empty_string h] at bytes
      cases cs with
      | nil => simp at long
      | cons c cs =>
        have some : Spec.utf8single c ≠ [] := by
          unfold Spec.utf8single String.utf8EncodeChar
          simp only
          split <;> (try split) <;> (try split) <;> simp
        simp [Spec.utf8, Spec.concat_] at bytes
        exact some bytes.1

theorem x_is_an_id : Spec.Tannotid "x".toList :=
  .idchar (bss := [['x']]) (chars := ['x']) (by simp) rfl (by
    intro bs c h
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .mk_3 (by decide) (by decide))

/-- spec 016 FR2 (`wasm-annotation-ids`): a string that is not empty is an id: `(@"a")`. -/
theorem ids_can_be_strings : Spec.Tannotid "\"a\"".toList :=
  .name (cs := ['a']) (.mk (.mk (bss := [[0x61]]) (bs_1s := ["a".toList]) rfl (by
    intro bs bs_1 h
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .stringchar (.char (char_is_read 'a') (by decide) (by decide) (by decide) (by decide))) (by decide)) (by decide)) (by decide)

/-- spec 016 FR2 (`wasm-nested-annotations`): an annotation can have brackets with anything in them, also an annotation without an id, as
the core suite has it: `(@x (@) ())`. -/
theorem annotations_can_have_brackets : Spec.Tannot "(@x (@) ())".toList := by
  have space : Spec.Tannotitem " ".toList := .space (.mk (bss := [" ".toList]) (by
    simp only [List.mem_singleton, forall_eq]
    exact .case_1))
  have sign : Spec.Tannotitem "@".toList := .reserved (.mk (bss := ["@".toList]) (by simp) (by
    simp only [List.mem_singleton, forall_eq]
    exact .case_1 (char := '@') (.mk_20 (v := 64) rfl (by decide))))
  refine .mk (bs := "x".toList) (bs_1s := [" ".toList, "(@)".toList, " ".toList, "()".toList]) x_is_an_id ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨space, .annotitem (bss := ["@".toList]) (by simpa using sign), space, .annotitem (bss := []) (by simp)⟩

/-- As many brackets open as close. -/
def Balanced (s : List Char) : Prop := s.count '(' = s.count ')'
deriving Decidable

/-- A text without strings and comments, in which brackets are text. -/
def Plain (s : List Char) : Prop := '"' ∉ s ∧ ';' ∉ s
deriving Decidable

theorem Balanced.append {a b : List Char} (ha : Balanced a) (hb : Balanced b) : Balanced (a ++ b) := by
  unfold Balanced at *
  rw [List.count_append, List.count_append, ha, hb]

theorem all_balanced : (bss : List (List Char)) → (∀ bs ∈ bss, Balanced bs) → Balanced bss.flatten
  | [], _ => rfl
  | bs :: bss, h => .append (h bs (by simp)) (all_balanced bss fun b hb => h b (by simp [hb]))

theorem Plain.part {bss : List (List Char)} (h : Plain bss.flatten) {bs : List Char} (hb : bs ∈ bss) : Plain bs :=
  ⟨fun q => h.1 (List.mem_flatten.mpr ⟨bs, hb, q⟩), fun q => h.2 (List.mem_flatten.mpr ⟨bs, hb, q⟩)⟩

theorem idchar_is_balanced {s : List Char} {c : Char} (h : Spec.Tidchar s c) : Balanced s := by
  obtain ⟨x, rfl, -, a, b⟩ := idchar_is_one_letter h
  simp [Balanced, a, b]

theorem idchars_are_balanced {bss : List (List Char)} {chars : List Char} (long : bss.length = chars.length)
    (each : ∀ bs c, (bs, c) ∈ List.zip bss chars → Spec.Tidchar bs c) : Balanced bss.flatten :=
  all_balanced bss fun bs hb => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    refine idchar_is_balanced (each _ (chars[i]'(long ▸ hi)) ?_)
    exact List.mem_iff_getElem.mpr ⟨i, by rw [List.length_zip, ← long, Nat.min_self]; exact hi, by simp⟩

theorem string_has_quotes {s : List Char} {bs : List Byte} (h : Spec.Tstring s bs) : '"' ∈ s := by
  cases h; simp

theorem comment_has_semicolon {s : List Char} (h : Spec.Tcomment s) : ';' ∈ s := by
  cases h with
  | linecomment h => cases h; simp
  | blockcomment h => cases h; simp

theorem id_is_balanced {s : List Char} (h : Spec.Tannotid s) (p : Plain s) : Balanced s := by
  cases h with
  | idchar _ long each => exact idchars_are_balanced long each
  | name h _ => cases h with | mk h _ => exact absurd (string_has_quotes h) p.1

theorem reserved_is_balanced {s : List Char} (h : Spec.Treserved s) (p : Plain s) : Balanced s := by
  cases h with
  | mk _ each =>
    refine all_balanced _ fun bs hb => ?_
    cases each bs hb with
    | case_1 h => exact idchar_is_balanced h
    | case_2 h => exact absurd (string_has_quotes h) (p.part hb).1
    | _ => decide

mutual
/-- White space with what is in the annotations in it. -/
theorem space_is_balanced {s : List Char} : Spec.Tspace s → Plain s → Balanced s
  | .mk h, p => all_balanced _ fun bs hb => part_is_balanced (h bs hb) (p.part hb)

theorem part_is_balanced {s : List Char} : Spec.Tspace.or1 s → Plain s → Balanced s
  | .case_1, _ => by decide
  | .case_2 h, _ => by cases h with | newline h => cases h <;> decide | mk => decide
  | .case_3 h, p => absurd (comment_has_semicolon h) p.2
  | .case_4 h, p => annotation_is_balanced h p

/-- spec 016 FR2 (`wasm-nested-annotations`): in every annotation without quotation marks and semicolons, as many brackets open as close. -/
theorem annotation_is_balanced {s : List Char} : Spec.Tannot s → Plain s → Balanced s
  | .mk (bs := bs) (bs_1s := items) id each, p => by
    have pid : Plain bs := ⟨fun h => p.1 (by simp [h]), fun h => p.2 (by simp [h])⟩
    have pitems : Plain items.flatten := by
      constructor
      · exact fun h => p.1 (List.mem_append_left _ (List.mem_append_right _ h))
      · exact fun h => p.2 (List.mem_append_left _ (List.mem_append_right _ h))
    have a := id_is_balanced id pid
    have b := all_balanced _ fun b hb => item_is_balanced (each b hb) (pitems.part hb)
    unfold Balanced at *
    simp only [List.count_append, a, b]
    have : "(@".toList.count '(' = 1 ∧ "(@".toList.count ')' = 0 ∧ ")".toList.count '(' = 0 ∧ ")".toList.count ')' = 1 := by decide
    omega

theorem item_is_balanced {s : List Char} : Spec.Tannotitem s → Plain s → Balanced s
  | .space h, p => space_is_balanced h p
  | .keyword h, _ => by
    cases h with
    | @mk b _ _ low _ long each =>
      refine .append (a := [b]) ?_ (idchars_are_balanced long each)
      have hb : b ≠ '(' ∧ b ≠ ')' := by
        constructor <;> rintro rfl <;> exact absurd low (by decide)
      simp [Balanced, hb.1, hb.2]
  | .uNplain h, _ => by cases h; decide
  | .sNplain h, _ => by cases h; decide
  | .fNplain h, _ => by cases h; decide
  | .string h, p => absurd (string_has_quotes h) p.1
  | .id h, p => by
    cases h with
    | idchar _ long each => exact .append (a := "$".toList) (by decide) (idchars_are_balanced long.symm fun bs c h => each c bs (by
      obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp h
      simp only [List.getElem_zip, Prod.mk.injEq] at e
      exact List.mem_iff_getElem.mpr ⟨i, by simpa [Nat.min_comm] using hi, by simp [e.1, e.2]⟩))
    | name h _ => cases h with | mk h _ => exact absurd (by simp [string_has_quotes h]) p.1
  | .reserved h, p => reserved_is_balanced h p
  | .annotitem (bss := items) each, p => by
    have pitems : Plain items.flatten :=
      ⟨fun h => p.1 (List.mem_append_left _ (List.mem_append_right _ h)), fun h => p.2 (List.mem_append_left _ (List.mem_append_right _ h))⟩
    have b := all_balanced _ fun b hb => item_is_balanced (each b hb) (pitems.part hb)
    unfold Balanced at *
    simp only [List.count_append, b]
    have : "(".toList.count '(' = 1 ∧ "(".toList.count ')' = 0 ∧ ")".toList.count '(' = 0 ∧ ")".toList.count ')' = 1 := by decide
    omega
end

/-- spec 016 FR2 (`wasm-nested-annotations`): the brackets in an annotation are nested, so `(@x ()` and `(@x))` are none. Those in strings
and comments are text, and do not count. -/
theorem annotations_are_nested : ¬Spec.Tannot "(@x ()".toList ∧ ¬Spec.Tannot "(@x))".toList :=
  ⟨fun h => absurd (annotation_is_balanced h (by decide)) (by decide), fun h => absurd (annotation_is_balanced h (by decide)) (by decide)⟩

/-! ## Numbers -/

/-- spec 016 FR2 (`wasm-fraction-digits`): the digits `25` after a point are a quarter. -/
theorem two_digits_are_hundredths : Spec.Tfrac "25".toList (1 / 4) := by
  have five : Spec.Tfrac "5".toList (((5 : Nat) : Rat) / 10) := .digit .mk_6
  have all := Spec.Tfrac.frac (k := 0) (bs := "2".toList) .mk_3 (by decide) five
  have e : (((2 : Nat) : Rat) + ((5 : Nat) : Rat) / 10) / 10 = 1 / 4 := by decide +kernel
  exact e ▸ all

/-- spec 016 FR2 (`wasm-fraction-digits`): so are the digits `18` in a hexadecimal number 24 parts of 256. -/
theorem two_hexadecimal_digits : Spec.Thexfrac "18".toList (24 / 256) := by
  have eight : Spec.Thexfrac "8".toList (((8 : Nat) : Rat) / 16) := .hexdigit (.digit .mk_9)
  have all := Spec.Thexfrac.hexfrac (k := 0) (bs := "1".toList) (.digit .mk_2) (by decide) eight
  have e : (((1 : Nat) : Rat) + ((8 : Nat) : Rat) / 16) / 16 = 24 / 256 := by decide +kernel
  exact e ▸ all

/-- spec 016 FR2 (`wasm-negative-exponents`): `1e-3` is a number that is no integer. -/
theorem exponents_can_be_negative : Spec.Tfloat "1e-3".toList (1 / 1000) := by
  have one : Spec.Tmant "1".toList ((1 : Nat) : Rat) := .num (k := 0) (.digit .mk_2) (by decide)
  have all := Spec.Tfloat.num_2 one .case_2 .mk_3 (.digit .mk_4) (by decide)
  have e : ((1 : Nat) : Rat) / ((10 ^ 3 : Nat) : Rat) = 1 / 1000 := by decide +kernel
  exact e ▸ all

/-- spec 016 FR2 (`wasm-negative-exponents`): so is `0x1p-1`, and with a positive exponent nothing changes: `1e2` and `0x1p+1`. -/
theorem exponents_have_signs :
    Spec.Thexfloat "0x1p-1".toList (1 / 2) ∧ Spec.Tfloat "1e2".toList 100 ∧ Spec.Thexfloat "0x1p+1".toList 2 := by
  have one : Spec.Tmant "1".toList ((1 : Nat) : Rat) := .num (k := 0) (.digit .mk_2) (by decide)
  have hexadecimal : Spec.Thexmant "1".toList ((1 : Nat) : Rat) := .hexnum (k := 0) (.hexdigit (.digit .mk_2)) (by decide)
  refine ⟨?_, ?_, ?_⟩
  · have all := Spec.Thexfloat.num_2 hexadecimal .case_2 .mk_3 (.digit .mk_2) (by decide)
    have e : ((1 : Nat) : Rat) / ((2 ^ 1 : Nat) : Rat) = 1 / 2 := by decide +kernel
    exact e ▸ all
  · have all := Spec.Tfloat.num one .case_2 .mk (.digit .mk_3)
    have e : ((1 : Nat) : Rat) * ((10 ^ 2 : Nat) : Rat) = 100 := by decide +kernel
    exact e ▸ all
  · have all := Spec.Thexfloat.num hexadecimal .case_2 .mk_2 (.digit .mk_2)
    have e : ((1 : Nat) : Rat) * ((2 ^ 1 : Nat) : Rat) = 2 := by decide +kernel
    exact e ▸ all

/-- spec 016 FR2 (`wasm-optional-exponent`): a number needs no exponent. -/
theorem exponents_can_be_left_out : Spec.Tfloat "1".toList 1 :=
  .mant (.num (k := 0) (.digit .mk_2) (by decide))

/-- spec 016 FR2 (`wasm-optional-exponent`): nor does a hexadecimal one: `0x1`. -/
theorem hexadecimal_exponents_can_be_left_out : Spec.Thexfloat "0x1".toList 1 :=
  .hexmant (.hexnum (k := 0) (.hexdigit (.digit .mk_2)) (by decide))

/-! ## Contexts -/

/-- A context where nothing is declared. -/
def nothing : IdCtxt := Spec.concat_idctxt []

/-- spec 016 FR2 (`wasm-identifiers-are-names`): the context of `(module)` is well-formed. -/
theorem empty_context_is_ok : Spec.Idctxt_ok nothing :=
  .mk (fieldss := []) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp) rfl

/-- spec 016 FR2 (`wasm-identifiers-are-names`): two types can have fields of one name, and one type cannot. -/
theorem fields_are_unique_in_a_type (x : Name) :
    Spec.Idctxt_ok { nothing with FIELDS := [[some x, none], [some x]] } ∧
      ¬Spec.Idctxt_ok { nothing with FIELDS := [[some x, some x]] } := by
  constructor
  · exact .mk (fieldss := [[some x, none], [some x]]) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by simp [Spec.concatopt_, Spec.concat_, Spec.disjoint_]) rfl
  · intro h
    cases h with
    | mk _ _ _ _ _ _ _ _ _ _ each e => subst e; simp [Spec.concatopt_, Spec.concat_, Spec.disjoint_] at each

/-- spec 016 FR2 (`wasm-identifiers-are-names`): what has no name has none, and not an empty one: `(memory 1)`. -/
theorem unnamed_memory : ∃ mt, Spec.Tmem_ I ["(", "memory", "1", ")"] (.MEMORY mt, { nothing with MEMS := [none] }) := by
  have one : Lexeme Spec.Tu64 ["1"] (1 : U64) := .token (by decide) (.mk (.num (.digit .mk_2) (by decide) rfl))
  exact ⟨_, .mk (id? := none) (bs? := none) (bs_1 := ["1"]) rfl (by simp [zip?]) (.mk (bs := []) (.abbrev .I32) (.u64 one))⟩

/-- The type of a function from two integers to nothing. -/
def ofTwo : CompType := .FUNC [.I32, .I32] []

/-- A context with that type alone, which has no name. -/
def oneType (final? : Option Final) : IdCtxt :=
  { nothing with TYPES := [none], TYPEDEFS := [some (.DEF (.REC [.SUB final? [] ofTwo]) 0)] }

theorem zero_is_read (ids : List (Option Name)) : Spec.Tidx_ ids ["0"] 0 :=
  .u32 (.token (by decide) (.mk (.num (.digit .mk) (by decide) rfl)))

/-- spec 016 FR2 (`wasm-unnamed-locals`): the parameters that a type use only counts have no names, so two of them are no names twice:
`(type 0)` for a function of two integers. -/
theorem counted_parameters_have_no_names :
    ∃ I', Spec.Ttypeuse_ (oneType (some .FINAL)) ["(", "type", "0", ")"] (0, I') ∧ I'.LOCALS = [none, none] ∧ Spec.Idctxt_ok I' :=
  ⟨_, .typeidx (bs := ["0"]) (.mk (zero_is_read _)) rfl rfl rfl, rfl,
    .mk (fieldss := []) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp) rfl⟩

/-- spec 016 FR2 (`wasm-unnamed-locals`): a block can have such a type, whose parameters have no names. -/
theorem blocks_can_have_parameters (final? : Option Final) :
    Spec.Tblocktype_ (oneType final?) ["(", "type", "0", ")"] (.IDX 0) :=
  .IDX (id?s := [none, none]) (.typeidx (bs := ["0"]) (.mk (zero_is_read _)) rfl rfl rfl) rfl (by simp)

/-- spec 016 FR2 (`wasm-unnamed-locals`): so can the function that a call finds in a table. -/
theorem calls_can_have_parameters (final? : Option Final) :
    Spec.Tplaininstr_ (oneType final?) ["call_indirect", "0", "(", "type", "0", ")"] (.CALL_INDIRECT 0 (.IDX 0)) ∧
      Spec.Tplaininstr_ (oneType final?) ["return_call_indirect", "0", "(", "type", "0", ")"] (.RETURN_CALL_INDIRECT 0 (.IDX 0)) :=
  ⟨.CALL_INDIRECT_IDX (id?s := [none, none]) (bs := ["0"]) (.mk (zero_is_read _))
      (.typeidx (bs := ["0"]) (.mk (zero_is_read _)) rfl rfl rfl) rfl (by simp),
    .RETURN_CALL_INDIRECT_IDX (id?s := [none, none]) (bs := ["0"]) (.mk (zero_is_read _))
      (.typeidx (bs := ["0"]) (.mk (zero_is_read _)) rfl rfl rfl) rfl (by simp)⟩

/-- spec 016 FR2 (`wasm-any-function-type`): a type use can name a type that is not final. -/
theorem open_types_can_be_used : ∃ I', Spec.Ttypeuse_ (oneType none) ["(", "type", "0", ")"] (0, I') :=
  ⟨_, .typeidx (bs := ["0"]) (.mk (zero_is_read _)) rfl rfl rfl⟩

theorem parameter_is_read : Spec.Tparam_.many I ["(", "param", "i32", ")"] [(.I32, none)] :=
  .cons (rest := []) (.mk (id? := none) (bs? := none) (bs_1 := ["i32"]) rfl (by simp [zip?]) (.numtype (nt := .I32) .I32)) .nil

/-- spec 016 FR2 (`wasm-any-function-type`): so it can with its parameters beside it. -/
theorem open_types_can_have_parameters :
    ∃ I', Spec.Ttypeuse_ (oneType none) ["(", "type", "0", ")", "(", "param", "i32", ")", "(", "param", "i32", ")"] (0, I') :=
  ⟨_, .result (id?s := [none, none]) (t_1s := [.I32, .I32]) (t_2s := []) (bs := ["0"])
    (bs_1 := ["(", "param", "i32", ")"] ++ (["(", "param", "i32", ")"] ++ [])) (bs_2 := []) (.mk (zero_is_read _)) rfl
    (.cons (.mk (id? := none) (bs? := none) (bs_1 := ["i32"]) rfl (by simp [zip?]) (.numtype (nt := .I32) .I32)) parameter_is_read) .nil
    rfl rfl rfl (.mk (fieldss := []) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp) rfl)⟩

end Wasm.Test.Corrections
