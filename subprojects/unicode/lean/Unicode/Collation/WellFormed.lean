import Unicode.Collation.Laws
import Unicode.Normalization.QuickCheckData

/-!
# The default table is well-formed

UTS #10, §5: what a table has to fulfil so that sort keys compare texts as their elements say (§7.5). The kernel looks at
every entry of the default table of each version for it.
-/

namespace Unicode.Collation

open Database (withNumber)

namespace ElementTable

variable (t : ElementTable)

/-- Whether an element is one of those that the table lists for some string. -/
def Lists (e : CollationElement) : Prop := ∃ text elements, t.find? text = some elements ∧ e ∈ elements

/-- WF1 to WF5, the last one but for some contractions. The first one has an exception (§9.2): the second element of derived
weights, which has only a first weight, that is 8000 or higher. -/
structure IsWellFormed (except : List (List Nat) := []) : Prop where
  /-- WF1: no weight is 0 when the one before it is not. -/
  noGaps : ∀ e, t.Lists e → e.primary ≠ 0 ∧ e.secondary = 0 → e.tertiary = 0 ∧ 0x8000 ≤ e.primary
  noGapsAtLast : ∀ e, t.Lists e → e.secondary ≠ 0 → e.tertiary ≠ 0
  /-- WF2: the second weights of elements that have no first one are above those of all that have one. -/
  secondaries : ∀ e f, t.Lists e → t.Lists f → e.primary = 0 → e.secondary ≠ 0 → f.primary ≠ 0 → f.secondary < e.secondary
  /-- WF2: and in the same way the third weights of elements that have nothing else. -/
  tertiaries : ∀ e f, t.Lists e → t.Lists f → e.primary = 0 → e.secondary = 0 → e.tertiary ≠ 0 → f.secondary ≠ 0 →
    f.tertiary < e.tertiary
  /-- WF3: a variable element has a first weight. -/
  variables : ∀ e, t.Lists e → e.isVariable = true → e.primary ≠ 0
  /-- WF4: between two variable elements are only variable ones. -/
  noInterleaving : ∀ e f g, t.Lists e → t.Lists f → t.Lists g → e.isVariable = true → g.isVariable = true →
    e.primary ≤ f.primary → f.primary ≤ g.primary → f.isVariable = true
  /-- WF5: a contraction of three characters or more that ends with a non-starter comes with the one without its last
  character. -/
  prefixes : ∀ text c, 2 ≤ text.length → (t.find? (text ++ [c])).isSome → t.db.isStarter c = false →
    text ++ [c] ∉ except → (t.find? text).isSome

end ElementTable

/-! ## What is checked of the default tables -/

/-- Whether an element is as WF1 to WF4 ask, with the bounds of the default tables: 20 is the second weight of all elements
with a first one, and the variable ones have first weights from `low` to `high`. No element has only a third weight. -/
def isRight (low high : Nat) (e : CollationElement) : Bool := match e.primary, e.secondary, e.tertiary with
  | 0, 0, 0 => !e.isVariable
  | 0, 0, _ | 0, _, 0 => false
  | 0, secondary, _ => !e.isVariable && Nat.blt 0x20 secondary
  | primary, 0, tertiary => !e.isVariable && Nat.ble 0x8000 primary && Nat.beq tertiary 0 && Nat.blt high primary
  | _, _, 0 => false
  | primary, secondary, _ =>
    Nat.beq secondary 0x20 && (e.isVariable == (Nat.ble low primary && Nat.ble primary high))

/-- The lowest and the highest first weight of a variable element in the default table of a version: those of the tabulation
and of U+FFFC, the first and the last character that has one. -/
def variableBounds (db : Database) : Nat × Nat := match db.collationEntry? [9], db.collationEntry? [0xFFFC] with
  | some [first], some [last] => (first.primary, last.primary)
  | _, _ => (0, 0)

/-- The contractions of the default table that WF5 asks others for that it does not have: two of Tibetan in 17.0.0 (§6.7
there), and none in 18.0.0. -/
def withoutPrefixes (db : Database) : List (List Nat) :=
  [[0xFB2, 0xF71, 0xF80], [0xFB3, 0xF71, 0xF80]].filter fun text => (db.collationEntry? text.dropLast).isNone

/-- The same of the number that a table has for an element. The kernel calculates with numbers quickly, and takes them out of
an element once. -/
def isRightNumber (low high number : Nat) : Bool :=
  withNumber (Nat.mod (Nat.div number 2) 0x10000) fun primary => withNumber (Nat.mod (Nat.div number 0x20000) 0x200) fun secondary =>
    withNumber (Nat.mod (Nat.div number 0x4000000) 0x20) fun tertiary =>
      isRight low high { isVariable := Nat.beq (Nat.mod number 2) 1, primary, secondary, tertiary }

/-- What is checked of the elements: of those that are in a table for themselves, and of the pool that has the others. A
number from 80000000 on says where in the pool. -/
def elementsAreRight (db : Database) : Bool := match variableBounds db with
  | (low, high) =>
    let isWhole (t : Table) : Bool := Nat.blt 0 t.digits && t.root.hasLeaves t.digits (Nat.mul 2 t.half)
    isWhole db.collationTable && isWhole db.collationPoolTable &&
      db.collationTable.check (fun _ number => Nat.ble 0x80000000 number || isRightNumber low high number) &&
      db.collationPoolTable.check (fun _ number => isRightNumber low high number)

/-- What is checked of the contractions. -/
def contractionsAreRight (db : Database) : Bool := match variableBounds db with
  | (low, high) => db.contractions.toList.all fun (text, number) =>
    (Nat.ble 0x80000000 number || isRightNumber low high number) &&
      (Nat.ble text.length 2 || db.isStarter (text.getLast?.getD 0) || (withoutPrefixes db).contains text ||
        !Nat.beq (db.contractions.find text.dropLast) 0)

set_option maxRecDepth 4000 in
theorem elements_are_right : ∀ db ∈ editions, elementsAreRight db = true := Database.of_editions (by decide +kernel) (by decide +kernel)

theorem contractions_are_right : ∀ db ∈ editions, contractionsAreRight db = true := by decide +kernel

/-! ## What follows -/

variable {db : Database}

theorem withNumber_eq {α : Type} (n : Nat) (f : Nat → α) : withNumber n f = f n := by cases n <;> rfl

theorem isRight_ofNumber {low high number : Nat} (h : isRightNumber low high number = true) :
    isRight low high (.ofNumber number) = true := by
  unfold isRightNumber at h
  rw [withNumber_eq, withNumber_eq, withNumber_eq] at h
  rw [← h]
  congr 1
  show ({ isVariable := number.testBit 0, .. } : CollationElement) = _
  rw [Nat.testBit_zero]
  congr 1

/-- What is so of the elements of the table when it is so of every number: `q` is asked of those that stand for an element, and `p` of the elements. -/
theorem of_numbers {p : CollationElement → Prop} {q : Nat → Bool} (hq : ∀ number, q number = true → p (.ofNumber number)) (h0 : p (.ofNumber 0))
    (hw : Nat.blt 0 db.collationPoolTable.digits = true ∧ db.collationPoolTable.root.hasLeaves db.collationPoolTable.digits (Nat.mul 2 db.collationPoolTable.half) = true)
    (hc : db.collationPoolTable.check (fun _ number => q number) = true) {number : Nat} (hn : (Nat.ble 0x80000000 number || q number) = true) :
    ∀ e ∈ db.collationElements number, p e := by
  intro e he
  unfold Database.collationElements at he
  split at he
  · next hb =>
    rw [List.mem_singleton.1 he]
    rw [Bool.or_eq_true, Nat.ble_eq] at hn
    rw [Nat.blt_eq] at hb
    exact hq _ (hn.resolve_left (by omega))
  · obtain ⟨n, hm, rfl⟩ := List.mem_map.1 he
    obtain ⟨i, rfl⟩ : ∃ i, db.collationPoolTable.get i = n := by
      generalize Nat.mod _ 32 = count at hm
      generalize Nat.div _ 32 = start at hm
      induction count generalizing start with
      | zero => cases hm
      | succ count ih =>
        rcases List.mem_cons.1 hm with rfl | hm
        · exact ⟨start, rfl⟩
        · exact ih _ hm
    by_cases h0' : db.collationPoolTable.get i = 0
    · rw [h0']; exact h0
    · exact hq _ (Table.check_spec hw.1 hw.2 hc h0')

/-- The same of every element that the default table lists, by its three parts: the characters, the pool and the contractions. -/
theorem of_tables (h : db ∈ editions) {p : CollationElement → Prop} {q : Nat → Bool} (hq : ∀ number, q number = true → p (.ofNumber number)) (h0 : p (.ofNumber 0))
    (ht : db.collationTable.check (fun _ number => Nat.ble 0x80000000 number || q number) = true)
    (hc : db.collationPoolTable.check (fun _ number => q number) = true)
    (hs : (db.contractions.toList.all fun (_, number) => Nat.ble 0x80000000 number || q number) = true) {e : CollationElement} (he : (ofDatabase db).Lists e) : p e := by
  obtain ⟨text, elements, hf, he⟩ := he
  have hr := elements_are_right db h
  simp only [elementsAreRight, Bool.and_eq_true] at hr
  have hf : db.collationEntry? text = some elements := hf
  unfold Database.collationEntry? at hf
  split at hf
  · cases hf
  · split at hf
    · cases hf
    · next hn =>
      cases hf
      exact of_numbers hq h0 hr.1.1.2 hc (Table.check_spec hr.1.1.1.1 hr.1.1.1.2 ht hn) e he
  · split at hf
    · cases hf
    · next hn =>
      cases hf
      have hm := (Strings.find_iff (Database.strings_are_ordered db h).1 _ hn).1 rfl
      exact of_numbers hq h0 hr.1.1.2 hc (List.all_eq_true.1 hs _ hm) e he

/-- Every element of the default table is as `isRight` asks. -/
theorem isRight_of_lists (h : db ∈ editions) {e : CollationElement} (he : (ofDatabase db).Lists e) :
    isRight (variableBounds db).1 (variableBounds db).2 e = true := by
  have hr := elements_are_right db h
  have hs := contractions_are_right db h
  simp only [elementsAreRight, Bool.and_eq_true] at hr
  simp only [contractionsAreRight, List.all_eq_true, Bool.and_eq_true] at hs
  exact of_tables h (p := fun e => isRight (variableBounds db).1 (variableBounds db).2 e = true) (fun _ => isRight_ofNumber) rfl hr.1.2 hr.2 (List.all_eq_true.2 fun x hx => (hs x hx).1) he

/-- What `isRight` says, one by one. -/
theorem of_isRight {low high : Nat} {e : CollationElement} (h : isRight low high e = true) :
    (e.primary ≠ 0 → e.secondary = 0 → e.tertiary = 0 ∧ 0x8000 ≤ e.primary) ∧ (e.secondary ≠ 0 → e.tertiary ≠ 0) ∧
    (e.primary = 0 → e.secondary ≠ 0 → 0x20 < e.secondary) ∧ (e.primary ≠ 0 → e.secondary ≤ 0x20) ∧
    (e.primary = 0 → e.secondary = 0 → e.tertiary = 0) ∧ (e.isVariable = true → e.primary ≠ 0) ∧
    (e.primary ≠ 0 → (e.isVariable = true ↔ low ≤ e.primary ∧ e.primary ≤ high)) := by
  obtain ⟨isVariable, primary, secondary, tertiary⟩ := e
  unfold isRight at h
  split at h <;> simp_all [Nat.blt_eq, Nat.beq_eq] <;> omega

/-- The entry for a string of two characters or more. -/
theorem isSome_collationEntry? {text : List Nat} (hl : 2 ≤ text.length) :
    (db.collationEntry? text).isSome = !Nat.beq (db.contractions.find text) 0 := by
  match text, hl with
  | a :: b :: rest, _ =>
    unfold Database.collationEntry?
    simp only
    split
    · next hn => rw [hn]; rfl
    · next hn => rw [Option.isSome_some, eq_comm, Bool.not_eq_true']; exact Bool.eq_false_iff.2 fun h => hn (Nat.eq_of_beq_eq_true h)

/-- spec 061 FR5: the default table of each version is well-formed (WF1 to WF5), but for what 17.0.0 says of two contractions
of Tibetan (§6.7 there): it does not have the shorter ones that WF5 asks for. -/
theorem isWellFormed_ofDatabase (h : db ∈ editions) : (ofDatabase db).IsWellFormed (withoutPrefixes db) := by
  have key {e : CollationElement} (he : (ofDatabase db).Lists e) := of_isRight (isRight_of_lists h he)
  refine ⟨fun e he hn => (key he).1 hn.1 hn.2, fun e he => (key he).2.1, fun e f he hf h1 h2 h3 => ?_, fun e f he _ h1 h2 h3 => ?_,
    fun e he => (key he).2.2.2.2.2.1, fun e f g he hf hg h1 h3 h12 h23 => ?_, fun text c hl hs hc hw => ?_⟩
  · have := (key he).2.2.1 h1 h2
    have := (key hf).2.2.2.1 h3
    omega
  · exact absurd ((key he).2.2.2.2.1 h1 h2) h3
  · have h1' := (key he).2.2.2.2.2.1 h1
    have := ((key he).2.2.2.2.2.2 h1').1 h1
    have := ((key hg).2.2.2.2.2.2 ((key hg).2.2.2.2.2.1 h3)).1 h3
    exact ((key hf).2.2.2.2.2.2 (by omega)).2 ⟨by omega, by omega⟩
  · -- The contraction is in the list that is checked, and so is what it is without its last character.
    have hs : (db.collationEntry? (text ++ [c])).isSome = true := hs
    show (db.collationEntry? text).isSome = true
    rw [isSome_collationEntry? (by rw [List.length_append]; simp; omega), Bool.not_eq_true', Bool.eq_false_iff] at hs
    have hn : db.contractions.find (text ++ [c]) ≠ 0 := fun hz => hs (by rw [hz]; rfl)
    have hm := (Strings.find_iff (Database.strings_are_ordered db h).1 _ hn).1 rfl
    have hc' := contractions_are_right db h
    simp only [contractionsAreRight, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true] at hc'
    have hc : db.isStarter c = false := hc
    rcases (hc' _ hm).2 with ((h1 | h1) | h1) | h1
    · rw [List.length_append] at h1
      simp at h1
      omega
    · rw [List.getLast?_append] at h1
      simp [hc] at h1
    · exact absurd (List.contains_iff_mem.1 h1) hw
    · rwa [isSome_collationEntry? hl, ← List.dropLast_concat (l₁ := text) (b := c)]

end Unicode.Collation
