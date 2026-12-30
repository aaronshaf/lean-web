import Unicode.Casing.Laws
import Unicode.Text

/-!
# The case of strings

The functions of `Unicode.Casing.Mappings` for a `String`, by the newest version of Unicode unless another one is given:

```
open Unicode
#eval "Straße".uppercase
#eval "ILIK".lowercase "tr"
```
-/

namespace Unicode

/-- A string in upper case. A language that `SpecialCasing.txt` has rules of its own for is `"lt"`, `"tr"` or `"az"`: the
subtag of the language alone. Any other text, also `"tr-TR"`, stands for no language here. -/
def String.uppercase (s : String) (language : Option String := none) (db : Database := reference) : String :=
  ofCodePoints (db.toUppercase (codePoints s) language)

/-- A string in lower case. The language is as for `uppercase`. -/
def String.lowercase (s : String) (language : Option String := none) (db : Database := reference) : String :=
  ofCodePoints (db.toLowercase (codePoints s) language)

/-- What a string is folded to, so that strings that differ in their case alone become one. -/
def String.casefold (s : String) (isTurkic : Bool := false) (db : Database := reference) : String :=
  ofCodePoints (db.toCasefold (codePoints s) isTurkic)

/-- Whether two strings match without regard to case. -/
def String.isCaselessMatch (s t : String) (matching : CaselessMatching := .default) (isTurkic : Bool := false)
    (db : Database := reference) : Bool :=
  db.isCaselessMatch matching (codePoints s) (codePoints t) isTurkic

/-! ## Characters are mapped to characters -/

namespace Database

/-- What is checked of the case mappings, so that no string loses anything by them. -/
def caseHasChars (db : Database) : Bool :=
  let hasChars (t : Table) : Bool := t.isMapping fun _ text => text.all isChar
  hasChars db.uppercaseMappingTable && hasChars db.lowercaseMappingTable && hasChars db.titlecaseMappingTable &&
    hasChars db.caseFoldingTable && (db.specialCases.all fun s => (s.upper ++ s.lower ++ s.title).all isChar) &&
    db.turkicFoldings.all fun (_, text) => text.all isChar

set_option maxRecDepth 4000 in
theorem cases_have_chars : ∀ db ∈ editions, db.caseHasChars = true := of_editions (by decide +kernel) (by decide +kernel)

variable {db : Database}

theorem isChar_mapped (h : db ∈ editions) {to : LetterCase} {language : Option String} {before after : List Nat} {c : Nat}
    (hc : isChar c = true) : ∀ d ∈ db.mapped to language before c after, isChar d = true := by
  have hr := cases_have_chars db h
  simp only [caseHasChars, Bool.and_eq_true] at hr
  unfold mapped
  split
  · next s hs =>
    have hs := List.all_eq_true.1 hr.1.2 s (List.mem_of_find?_eq_some hs)
    simp only [List.all_append, Bool.and_eq_true, List.all_eq_true] at hs
    cases to with
    | upper => exact hs.1.1
    | lower => exact hs.1.2
    | title => exact hs.2
  · have key {t : Table} (ht : t.isMapping (fun _ text => text.all isChar) = true) :
        ∀ d ∈ (t.sequence Gen.sequences c).getD [c], isChar d = true := by
      rcases Table.isMapping_spec ht c with he | hp
      · rw [he]; intro d hd; exact List.mem_singleton.1 hd ▸ hc
      · exact List.all_eq_true.1 hp
    cases to with
    | upper => exact key hr.1.1.1.1.1
    | lower => exact key hr.1.1.1.1.2
    | title => exact key hr.1.1.1.2

theorem isChar_convertAfter (h : db ∈ editions) {to : LetterCase} {language : Option String} {text : List Nat}
    (ht : ∀ c ∈ text, isChar c = true) (before : List Nat) : ∀ d ∈ db.convertAfter to language before text, isChar d = true := by
  induction text generalizing before with
  | nil => exact List.forall_mem_nil _
  | cons c rest ih =>
    intro d hd
    rw [convertAfter] at hd
    exact (List.mem_append.1 hd).elim (isChar_mapped h (ht c List.mem_cons_self) d)
      (ih (fun e he => ht e (List.mem_cons_of_mem _ he)) _ d)

theorem isChar_toCasefold (h : db ∈ editions) {isTurkic : Bool} {text : List Nat} (ht : ∀ c ∈ text, isChar c = true) :
    ∀ d ∈ db.toCasefold text isTurkic, isChar d = true := by
  have hr := cases_have_chars db h
  simp only [caseHasChars, Bool.and_eq_true] at hr
  intro d hd
  obtain ⟨c, hc, hm⟩ := List.mem_flatMap.1 hd
  unfold folding at hm
  split at hm
  · next hl => exact List.all_eq_true.1 (List.all_eq_true.1 hr.2 _ (mem_of_lookup hl)) d hm
  · rcases Table.isMapping_spec hr.1.1.2 c with he | hp
    · have : db.caseFolding c = [c] := he
      rw [this, List.mem_singleton] at hm
      exact hm ▸ ht c hc
    · exact List.all_eq_true.1 hp d hm

end Database

/-! ## The laws, for strings -/

variable {db : Database}

/-- spec 061 FR8: the code points of a string in upper case are the upper case of its code points: nothing is lost. -/
theorem codePoints_uppercase (h : db ∈ editions) (s : String) (language : Option String) :
    String.codePoints (String.uppercase s language db) = db.toUppercase (String.codePoints s) language :=
  codePoints_ofCodePoints (Database.isChar_convertAfter h (isChar_codePoints s) [])

/-- spec 061 FR8: the same of lower case. -/
theorem codePoints_lowercase (h : db ∈ editions) (s : String) (language : Option String) :
    String.codePoints (String.lowercase s language db) = db.toLowercase (String.codePoints s) language :=
  codePoints_ofCodePoints (Database.isChar_convertAfter h (isChar_codePoints s) [])

/-- spec 061 FR8: and of folding. -/
theorem codePoints_casefold (h : db ∈ editions) (s : String) (isTurkic : Bool) :
    String.codePoints (String.casefold s isTurkic db) = db.toCasefold (String.codePoints s) isTurkic :=
  codePoints_ofCodePoints (Database.isChar_toCasefold h (isChar_codePoints s))

/-- spec 061 FR8, FR20: folding a string again changes nothing. -/
theorem casefold_casefold (h : db ∈ editions) (s : String) (isTurkic : Bool) :
    String.casefold (String.casefold s isTurkic db) isTurkic db = String.casefold s isTurkic db := by
  rw [String.casefold, codePoints_casefold h, Database.toCasefold_idempotent h]
  rfl

/-- spec 061 FR8: two strings match by default exactly when they are folded to the same string (D144). -/
theorem isCaselessMatch_iff (h : db ∈ editions) (s t : String) (isTurkic : Bool) :
    String.isCaselessMatch s t .default isTurkic db = true ↔ String.casefold s isTurkic db = String.casefold t isTurkic db := by
  rw [String.isCaselessMatch, Database.isCaselessMatch_iff]
  show db.toCasefold _ isTurkic = db.toCasefold _ isTurkic ↔ _
  rw [← codePoints_casefold h, ← codePoints_casefold h]
  exact ⟨fun e => by rw [← ofCodePoints_codePoints (String.casefold s isTurkic db), e, ofCodePoints_codePoints], congrArg _⟩

/-- spec 061 FR8, FR20: a string matches its lower case. -/
theorem isCaselessMatch_lowercase (h : db ∈ editions) (s : String) :
    String.isCaselessMatch s (String.lowercase s none db) .default false db = true := by
  rw [String.isCaselessMatch, Database.isCaselessMatch_iff, codePoints_lowercase h]
  exact (Database.toCasefold_toLowercase h _).symm

/-- spec 061 FR8, FR20: and its upper case, if it has no U+0131, the I without a dot. -/
theorem isCaselessMatch_uppercase (h : db ∈ editions) (s : String) (hi : 'ı' ∉ s.toList) :
    String.isCaselessMatch s (String.uppercase s none db) .default false db = true := by
  rw [String.isCaselessMatch, Database.isCaselessMatch_iff, codePoints_uppercase h]
  refine (Database.toCasefold_toUppercase h fun hm => hi ?_).symm
  obtain ⟨c, hc, he⟩ := List.mem_map.1 hm
  have : c = 'ı' := Char.toNat_inj.1 he
  exact this ▸ hc

end Unicode
