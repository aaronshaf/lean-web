import Unicode.Collation.Keys
import Unicode.Normalization.Data

/-!
# Laws of collation

Of every table and all settings: the comparison of texts is a total preorder that agrees with their sort keys, a difference at
one level counts only where the levels before have none, canonically equivalent texts are equal, and when the text itself is a
level no others are.
-/

namespace Unicode.Collation

/-! ## The comparison is a total preorder -/

/-- spec 061 FR5, FR20: every text is equal to itself. -/
theorem Collator.compare_self (c : Collator) (a : List Nat) : c.compare a a = .eq :=
  Std.ReflCmp.compare_self (cmp := (Ord.compare : List Nat → List Nat → Ordering))

/-- spec 061 FR5, FR20: what comes after in one order comes before in the other. -/
theorem Collator.compare_swap (c : Collator) (a b : List Nat) : (c.compare a b).swap = c.compare b a :=
  (Std.OrientedCmp.eq_swap (cmp := (Ord.compare : List Nat → List Nat → Ordering))).symm

/-- spec 061 FR5, FR20: of two texts one comes first, or both are equal. -/
theorem Collator.le_total (c : Collator) (a b : List Nat) : c.le a b = true ∨ c.le b a = true := by
  unfold Collator.le
  rw [← c.compare_swap a b]
  cases c.compare a b <;> simp

/-- spec 061 FR5, FR20: texts can be sorted: what comes before what comes before a text comes before it. -/
theorem Collator.le_trans (c : Collator) {a b d : List Nat} (h : c.le a b = true) (h' : c.le b d = true) : c.le a d = true :=
  Std.TransCmp.isLE_trans (cmp := (Ord.compare : List Nat → List Nat → Ordering)) h h'

/-- spec 061 FR5, FR20: texts are equal exactly when their sort keys are the same. -/
theorem Collator.compare_eq_iff (c : Collator) (a b : List Nat) :
    c.compare a b = .eq ↔ sortKey c.table c.settings a = sortKey c.table c.settings b :=
  Std.LawfulEqCmp.compare_eq_iff_eq (cmp := (Ord.compare : List Nat → List Nat → Ordering))

/-! ## Levels -/

theorem not_mem_forwardWeights (level : Nat) (weights : List Weights) : 0 ∉ forwardWeights level weights := by
  simp [forwardWeights]

theorem not_mem_backwardWeights (level : Nat) (separator : Option Nat) {found : List Nat} (hf : 0 ∉ found)
    (weights : List Weights) : 0 ∉ backwardWeights level separator found weights := by
  induction weights generalizing found with
  | nil => exact hf
  | cons w rest ih =>
    -- What this element adds has no 0.
    have key {own : List Nat} (hown : 0 ∉ own) : 0 ∉ (if separator = some w.primary then
        found ++ own ++ backwardWeights level separator [] rest else backwardWeights level separator (own ++ found) rest) := by
      split
      · simp only [List.mem_append, not_or]
        exact ⟨⟨hf, hown⟩, ih (List.not_mem_nil)⟩
      · refine ih ?_
        simp only [List.mem_append, not_or]
        exact ⟨hown, hf⟩
    unfold backwardWeights
    split
    · exact key List.not_mem_nil
    · next hn => exact key fun h => hn (List.mem_singleton.1 h).symm

theorem not_mem_levelKey (t : ElementTable) (s : Settings) (weights : List Weights) (level : Nat) :
    0 ∉ levelKey t s weights level := by
  have hall : 0 ∉ orderedWeights t s weights level := by
    unfold orderedWeights
    split
    · exact not_mem_backwardWeights _ _ List.not_mem_nil _
    · exact not_mem_forwardWeights _ _
  unfold levelKey
  split
  · unfold trimmed
    rw [List.mem_reverse]
    exact fun h => hall (List.mem_reverse.1 ((List.dropWhile_sublist _).subset h))
  · exact hall

theorem not_mem_identicalWeight (separator : Option Nat) (text : List Nat) : 0 ∉ text.map (identicalWeight separator) := by
  rw [List.mem_map]
  rintro ⟨c, _, h⟩
  unfold identicalWeight at h
  split at h <;> omega

theorem not_mem_keyLevels (t : ElementTable) (s : Settings) (text : List Nat) : ∀ level ∈ keyLevels t s text, 0 ∉ level := by
  intro level h
  unfold keyLevels at h
  rw [List.mem_append] at h
  rcases h with h | h
  · obtain ⟨i, _, rfl⟩ := List.mem_map.1 h
    exact not_mem_levelKey _ _ _ _
  · split at h
    · rw [List.mem_singleton.1 h]; exact not_mem_identicalWeight _ _
    · cases h

theorem length_keyLevels (t : ElementTable) (s : Settings) (a b : List Nat) :
    (keyLevels t s a).length = (keyLevels t s b).length := by
  unfold keyLevels
  cases s.isIdentical <;> simp

/-- Two lists of weights that a 0 ends, each with something behind it: what is behind counts when the weights are the same. -/
theorem compare_separated {a b : List Nat} (ha : 0 ∉ a) (hb : 0 ∉ b) (x y : List Nat) :
    compare (a ++ 0 :: x) (b ++ 0 :: y) = (compare a b).then (compare x y) := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp [List.compare_cons_cons]
    | cons n b =>
      have : 0 < n := Nat.pos_of_ne_zero fun h => hb (h ▸ List.mem_cons_self)
      rw [List.nil_append, List.cons_append, List.compare_cons_cons, List.compare_nil_cons, Nat.compare_eq_lt.2 this]
      rfl
  | cons m a ih =>
    cases b with
    | nil =>
      have : 0 < m := Nat.pos_of_ne_zero fun h => ha (h ▸ List.mem_cons_self)
      rw [List.nil_append, List.cons_append, List.compare_cons_cons, List.compare_cons_nil, Nat.compare_eq_gt.2 this]
      rfl
    | cons n b =>
      rw [List.cons_append, List.cons_append, List.compare_cons_cons, List.compare_cons_cons,
        ih (fun h => ha (List.mem_cons_of_mem _ h)) (fun h => hb (List.mem_cons_of_mem _ h)), Ordering.then_assoc]

theorem compare_intercalate {a b : List (List Nat)} (hl : a.length = b.length) (ha : ∀ x ∈ a, 0 ∉ x) (hb : ∀ x ∈ b, 0 ∉ x) :
    compare ([0].intercalate a) ([0].intercalate b) = compare a b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => simp at hl
  | cons x a ih => cases b with
    | nil => simp at hl
    | cons y b =>
      have hx := ha x List.mem_cons_self
      have hy := hb y List.mem_cons_self
      have ih := ih (Nat.succ.inj hl) (fun z hz => ha z (List.mem_cons_of_mem _ hz)) fun z hz => hb z (List.mem_cons_of_mem _ hz)
      rw [List.compare_cons_cons]
      match a, b, hl with
      | [], [], _ => simp
      | z :: a, w :: b, _ =>
        rw [List.intercalate_cons_cons, List.intercalate_cons_cons, List.append_assoc, List.append_assoc, List.singleton_append,
          List.singleton_append, compare_separated hx hy, ih]

/-- spec 061 FR5, FR20: a difference at one level counts only where there is none at the levels before, and the text itself
only where all weights are the same (§7.4). -/
theorem Collator.compare_eq_levels (c : Collator) (a b : List Nat) :
    c.compare a b = Ord.compare (keyLevels c.table c.settings a) (keyLevels c.table c.settings b) :=
  compare_intercalate (length_keyLevels _ _ _ _) (not_mem_keyLevels _ _ _) (not_mem_keyLevels _ _ _)

/-! ## Equivalent texts are equal -/

theorem elements_of_areEquivalent {t : ElementTable} (h : t.db ∈ editions) {a b : List Nat}
    (he : t.db.areEquivalent false a b = true) : t.db.normalize .nfd a = t.db.normalize .nfd b ∧ t.elements a = t.elements b := by
  have hn := (Database.areEquivalent_iff h .nfd a b).1 he
  exact ⟨hn, by unfold ElementTable.elements; rw [hn]⟩

/-- spec 061 FR5, FR20: UTS10-C1 asks for it: canonically equivalent texts are equal, by every table and with all settings. -/
theorem Collator.compare_of_areEquivalent {c : Collator} (h : c.table.db ∈ editions) {a b : List Nat}
    (he : c.table.db.areEquivalent false a b = true) : c.compare a b = .eq := by
  obtain ⟨hn, helements⟩ := elements_of_areEquivalent h he
  rw [Collator.compare_eq_iff]
  simp only [sortKey, keyLevels, hn, helements]

theorem identicalWeight_injective {separator : Option Nat} {c d : Nat}
    (h : identicalWeight separator c = identicalWeight separator d) : c = d := by
  unfold identicalWeight at h
  split at h <;> split at h <;> simp_all

theorem map_identicalWeight_injective {separator : Option Nat} {a b : List Nat}
    (h : a.map (identicalWeight separator) = b.map (identicalWeight separator)) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => cases h
  | cons c a ih => cases b with
    | nil => cases h
    | cons d b =>
      rw [List.map_cons, List.map_cons, List.cons.injEq] at h
      rw [identicalWeight_injective h.1, ih h.2]

/-- spec 061 FR5, FR20: where the text itself is a level, no other texts are equal (appendix A.3.2). -/
theorem Collator.compare_identical {c : Collator} (h : c.table.db ∈ editions) (hi : c.settings.isIdentical = true)
    (a b : List Nat) : c.compare a b = .eq ↔ c.table.db.areEquivalent false a b = true := by
  refine ⟨fun he => (Database.areEquivalent_iff h .nfd a b).2 ?_, compare_of_areEquivalent h⟩
  have he : keyLevels c.table c.settings a = keyLevels c.table c.settings b :=
    Std.LawfulEqCmp.compare_eq_iff_eq (cmp := (Ord.compare : List (List Nat) → List (List Nat) → Ordering)) |>.1
      (Collator.compare_eq_levels c a b ▸ he)
  unfold keyLevels at he
  rw [hi] at he
  exact map_identicalWeight_injective (List.cons.inj (List.append_inj' he rfl).2).1

end Unicode.Collation
