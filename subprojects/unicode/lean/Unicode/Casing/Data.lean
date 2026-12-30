import Unicode.Casing.Mappings
import Unicode.Normalization.QuickCheckData

/-!
# What the laws of case ask of the data

The entries of the case mappings of each version are looked at one by one: what a character is folded to is folded already, a
mapping to another case changes nothing that folding keeps, and characters are mapped to characters.
-/

namespace Unicode

/-- Whether something holds of all entries of a table of mappings: of each code point that has one, and what it is mapped
to. -/
def Table.isMapping (t : Table) (p : Nat → List Nat → Bool) : Bool :=
  Nat.blt 0 t.digits && t.root.hasLeaves t.digits (Nat.mul 2 t.half) && t.check fun c number => p c (Database.textOf number)

/-- What a table maps a code point to: what its entry says, or the code point itself. -/
theorem Table.isMapping_spec {t : Table} {p : Nat → List Nat → Bool} (h : t.isMapping p = true) (c : Nat) :
    (t.sequence Gen.sequences c).getD [c] = [c] ∨ p c ((t.sequence Gen.sequences c).getD [c]) = true := by
  simp only [isMapping, Bool.and_eq_true] at h
  obtain ⟨⟨hd, hl⟩, hc⟩ := h
  by_cases h0 : t.get c = 0
  · left
    have : t.sequence Gen.sequences c = none := by
      unfold Table.sequence
      split
      · rfl
      · next hn => exact absurd h0 hn
    rw [this]; rfl
  · right
    have : t.sequence Gen.sequences c = some (Database.textOf (t.get c)) := by
      unfold Table.sequence Database.textOf
      split
      · next hn => exact absurd hn h0
      · split <;> next hb => simp only [hb]
    rw [this]
    exact Table.check_spec hd hl hc h0

namespace Database

variable (db : Database)

/-- Whether folding keeps a character. -/
def isFolded (c : Nat) : Bool := db.caseFolding c == [c]

/-- Folding by the rules for all languages, of the text that a character is mapped to. -/
def foldsLike (c : Nat) (text : List Nat) : Bool := text.flatMap db.caseFolding == db.caseFolding c

/-- U+0131, the small letter I without a dot, is mapped to the capital I, which is folded to an i with a dot. -/
def dotlessI : Nat := 0x131

/-- What is checked of the case mappings. -/
def caseIsRight : Bool :=
  let keepsFolding (c : Nat) (text : List Nat) : Bool := withNumber c fun c => Nat.beq c dotlessI || db.foldsLike c text
  db.caseFoldingTable.isMapping (fun _ text => text.all fun d => withNumber d db.isFolded) &&
    db.simpleCaseFoldingTable.isMapping (fun _ text => text.all fun d => withNumber d fun d => db.simpleCaseFolding d == [d]) &&
    db.lowercaseMappingTable.isMapping (fun c text => withNumber c fun c => db.foldsLike c text) &&
    db.uppercaseMappingTable.isMapping keepsFolding && db.titlecaseMappingTable.isMapping keepsFolding

/-- Whether the mappings with a context but no language have the case of the usual ones, for capitals and titles, and fold
like their characters. -/
def contextsAreRight : Bool :=
  db.specialCases.all fun s => s.language.isSome ||
    (s.upper == db.uppercaseMapping s.point && s.title == db.titlecaseMapping s.point && db.foldsLike s.point s.lower &&
      db.foldsLike s.point s.upper && db.foldsLike s.point s.title)

/-- Whether the foldings of Turkic languages are for characters that are not folded, and to such that are, by their rules
too. -/
def turkicIsRight : Bool :=
  db.turkicFoldings.all fun (c, text) =>
    !db.isFolded c && text.all fun d => db.isFolded d && (db.turkicFoldings.lookup d).isNone

set_option maxRecDepth 4000 in
theorem case_is_right : ∀ db ∈ editions, db.caseIsRight = true := of_editions (by decide +kernel) (by decide +kernel)

theorem contexts_are_right : ∀ db ∈ editions, db.contextsAreRight = true := by decide +kernel

theorem turkic_is_right : ∀ db ∈ editions, db.turkicIsRight = true := by decide +kernel

end Database

end Unicode
