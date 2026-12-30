import Unicode.Collation.Elements
import Unicode.Normalization.Ordering

/-!
# Many marks behind one character

S2.1.1 goes over all non-starters behind a match, and it does so again for each of them that has no match with what is before
it: with n marks behind a letter these are n² / 2 steps. In canonical order the marks of one combining class stand together,
and only the first one of a class that is left over can be unblocked. So compiled code has the marks in groups, one for each
class, and looks at the first ones. The theorem at the end says that this gives the same elements, so the definition that
follows the text is the one that counts.
-/

namespace Unicode.Collation

open Database

/-! ## Marks in groups -/

/-- The marks of some groups, one after the other. Each group has a first mark and those behind it. -/
def flat : List (Nat × List Nat) → List Nat
  | [] => []
  | (c, group) :: groups => c :: (group ++ flat groups)

/-- Marks of one class in front of other groups. -/
def put : List Nat → List (Nat × List Nat) → List (Nat × List Nat)
  | [], groups => groups
  | c :: group, groups => (c, group) :: groups

/-- A mark in front of groups: it goes to the first one when it has the same class. -/
def add (db : Database) (c : Nat) : List (Nat × List Nat) → List (Nat × List Nat)
  | [] => [(c, [])]
  | (d, group) :: groups => match Nat.beq (db.canonicalCombiningClass c) (db.canonicalCombiningClass d) with
    | true => (c, d :: group) :: groups
    | false => (c, []) :: (d, group) :: groups

/-- The marks at the beginning of a text in groups, and the text from its first starter on. -/
def split (db : Database) (text : List Nat) : List (Nat × List Nat) × List Nat :=
  ((text.takeWhile (!db.isStarter ·)).foldr (add db) [], text.dropWhile (!db.isStarter ·))

/-- The first characters of marks with a text behind them. -/
def front : (n : Nat) → List (Nat × List Nat) → List Nat → List Nat
  | 0, _, _ => []
  | n + 1, [], text => text.take (n + 1)
  | n + 1, (c, group) :: groups, text => c :: front n (put group groups) text

/-- What is left without them. -/
def behind (db : Database) : (n : Nat) → List (Nat × List Nat) → List Nat → List (Nat × List Nat) × List Nat
  | 0, groups, text => (groups, text)
  | _ + 1, [], [] => ([], [])
  | n + 1, [], _ :: text => behind db n (split db text).1 (split db text).2
  | n + 1, (_, group) :: groups, text => behind db n (put group groups) text

namespace ElementTable

variable (t : ElementTable)

/-- The marks of one group that go to a match, one after the other from the first one on: the longer match with its elements,
and the marks that are left. -/
def extendedIn (own : List Nat) (elements : List CollationElement) : List Nat → List Nat × List CollationElement × List Nat
  | [] => (own, elements, [])
  | c :: group => match t.find? (own ++ [c]) with
    | some elements => extendedIn (own ++ [c]) elements group
    | none => (own, elements, c :: group)

/-- `extended`, for marks in groups. -/
def extendedBy (own : List Nat) (elements : List CollationElement) : List (Nat × List Nat) → List CollationElement × List (Nat × List Nat)
  | [] => (elements, [])
  | (c, group) :: groups =>
    let (own, elements, left) := t.extendedIn own elements (c :: group)
    let (elements, groups) := extendedBy own elements groups
    (elements, put left groups)

/-- `elementsFrom`, for marks in groups and a text behind them, with the elements that are found already in front, the last
one first. -/
def elementsAfter : (fuel : Nat) → (found : List CollationElement) → List (Nat × List Nat) → List Nat → List CollationElement
  | 0, found, _, _ => found.reverse
  | fuel + 1, found, groups, text => match front (t.longest + 1) groups text with
    | [] => found.reverse
    | c :: rest => match t.longestMatch (c :: rest) t.longest with
      | some (own, elements) =>
        let (groups, text) := behind t.db own.length groups text
        let (elements, groups) := t.extendedBy own elements groups
        elementsAfter fuel (elements.reverseAux found) groups text
      | none =>
        let (groups, text) := behind t.db 1 groups text
        elementsAfter fuel ((t.implicit c).reverseAux found) groups text

/-- `elements`, with the marks in groups. -/
def elementsInGroups (text : List Nat) : List CollationElement :=
  let normalized := t.db.normalize .nfd text
  let (groups, text) := split t.db normalized
  t.elementsAfter normalized.length [] groups text

end ElementTable

/-! ## Groups of a text in canonical order -/

/-- Groups with one class each, which rises from one to the next and is above `low` in the first one. -/
def IsRising (db : Database) : (low : Nat) → List (Nat × List Nat) → Prop
  | _, [] => True
  | low, (c, group) :: groups => low < db.canonicalCombiningClass c ∧
      (∀ d ∈ group, db.canonicalCombiningClass d = db.canonicalCombiningClass c) ∧ IsRising db (db.canonicalCombiningClass c) groups

/-- Whether a text begins with a starter, unless it is empty. -/
def BeginsAnew (db : Database) (text : List Nat) : Prop := ∀ c rest, text = c :: rest → db.isStarter c = true

variable {db : Database}

theorem flat_put (group : List Nat) (groups : List (Nat × List Nat)) : flat (put group groups) = group ++ flat groups := by
  cases group <;> simp [put, flat]

theorem isStarter_eq_false {c : Nat} : db.isStarter c = false ↔ 0 < db.canonicalCombiningClass c := by
  rw [isStarter, ← Bool.not_eq_true, Nat.beq_eq]; omega

theorem IsRising.lower {low low' : Nat} {groups : List (Nat × List Nat)} (h : IsRising db low groups) (hl : low' ≤ low) :
    IsRising db low' groups := by
  cases groups with
  | nil => trivial
  | cons g groups => exact ⟨Nat.lt_of_le_of_lt hl h.1, h.2⟩

theorem IsRising.put {low c : Nat} {group : List Nat} {groups : List (Nat × List Nat)} (h : IsRising db low ((c, group) :: groups)) :
    IsRising db low (put group groups) := by
  cases group with
  | nil => exact h.2.2.lower (Nat.le_of_lt h.1)
  | cons d group =>
    have hd := h.2.1 d (by simp)
    exact ⟨hd ▸ h.1, fun e he => (h.2.1 e (by simp [he])).trans hd.symm, hd ▸ h.2.2⟩

theorem isOrdered_tail {c : Nat} {rest : List Nat} (h : db.IsOrdered (c :: rest)) : db.IsOrdered rest := by
  cases rest with
  | nil => trivial
  | cons d rest => exact h.2

/-- The parts of a text in canonical order: together they are the text, the classes of the groups rise, and behind them is a
starter. -/
theorem split_spec : ∀ {text : List Nat}, db.IsOrdered text → flat (split db text).1 ++ (split db text).2 = text ∧
    IsRising db 0 (split db text).1 ∧ db.IsOrdered (split db text).2 ∧ BeginsAnew db (split db text).2
  | [], _ => ⟨rfl, trivial, trivial, fun _ _ h => nomatch h⟩
  | c :: rest, h => by
    cases hc : db.isStarter c with
    | true =>
      have : split db (c :: rest) = ([], c :: rest) := by simp [split, List.takeWhile, List.dropWhile, hc]
      rw [this]
      exact ⟨rfl, trivial, h, fun d _ hd => by cases hd; exact hc⟩
    | false =>
      have : split db (c :: rest) = (add db c (split db rest).1, (split db rest).2) := by simp [split, List.takeWhile, List.dropWhile, hc]
      obtain ⟨h1, h2, h3, h4⟩ := split_spec (isOrdered_tail h)
      rw [this]
      have hc := isStarter_eq_false.mp hc
      cases hg : (split db rest).1 with
      | nil => rw [hg] at h1; exact ⟨by simpa [add, flat] using h1, ⟨hc, by simp, trivial⟩, h3, h4⟩
      | cons g groups =>
        obtain ⟨d, group⟩ := g
        rw [hg] at h1 h2
        -- The class of the next mark is not lower.
        have hle : db.canonicalCombiningClass c ≤ db.canonicalCombiningClass d := by
          rw [← h1] at h
          have := h.1
          rw [← Bool.not_eq_true, isReorderable_iff] at this
          have := h2.1
          omega
        simp only [add]
        split
        · next he =>
          have he := Nat.eq_of_beq_eq_true he
          refine ⟨by simpa [flat] using h1, ⟨hc, fun e he' => ?_, he ▸ h2.2.2⟩, h3, h4⟩
          rcases List.mem_cons.mp he' with rfl | he'
          · exact he.symm
          · exact (h2.2.1 e he').trans he.symm
        · next he =>
          have he : db.canonicalCombiningClass c ≠ db.canonicalCombiningClass d := fun h => by rw [h, Nat.beq_refl] at he; cases he
          exact ⟨by simpa [flat] using h1, ⟨hc, by simp, Nat.lt_of_le_of_ne hle he, h2.2⟩, h3, h4⟩

theorem front_eq (n : Nat) (groups : List (Nat × List Nat)) (text : List Nat) : front n groups text = (flat groups ++ text).take n := by
  induction n generalizing groups with
  | zero => simp [front]
  | succ n ih => cases groups with
    | nil => simp [front, flat]
    | cons g groups => obtain ⟨c, group⟩ := g; simp [front, flat, ih, flat_put]

theorem behind_spec (n : Nat) {groups : List (Nat × List Nat)} {text : List Nat} (hg : IsRising db 0 groups) (ho : db.IsOrdered text)
    (hs : BeginsAnew db text) : flat (behind db n groups text).1 ++ (behind db n groups text).2 = (flat groups ++ text).drop n ∧
      IsRising db 0 (behind db n groups text).1 ∧ db.IsOrdered (behind db n groups text).2 ∧ BeginsAnew db (behind db n groups text).2 := by
  induction n generalizing groups text with
  | zero => exact ⟨by simp [behind], hg, ho, hs⟩
  | succ n ih => cases groups with
    | nil => cases text with
      | nil => exact ⟨by simp [behind, flat], trivial, trivial, fun _ _ h => nomatch h⟩
      | cons c text =>
        obtain ⟨h1, h2, h3, h4⟩ := split_spec (isOrdered_tail ho)
        simpa [behind, flat, h1] using ih h2 h3 h4
    | cons g groups =>
      obtain ⟨c, group⟩ := g
      simpa [behind, flat, flat_put] using ih hg.put ho hs

/-! ## The same elements -/

namespace ElementTable

variable {t : ElementTable}

theorem longestMatch_take (text : List Nat) {length n : Nat} (h : length ≤ n) :
    t.longestMatch (text.take n) length = t.longestMatch text length := by
  induction length with
  | zero => rfl
  | succ length ih =>
    have : (text.take n).take (length + 1) = text.take (length + 1) := by rw [List.take_take, Nat.min_eq_left h]
    simp only [longestMatch, this, ih (by omega)]

/-- Marks behind one of their class stay where they are. -/
theorem extended_blocked (own : List Nat) (elements : List CollationElement) {k : Nat} (hk : 0 < k) (more : List Nat) : ∀ {group passed : List Nat},
    (∃ b ∈ passed, k ≤ t.db.canonicalCombiningClass b) → (∀ d ∈ group, t.db.canonicalCombiningClass d = k) →
      t.extended own elements passed (group ++ more) = t.extended own elements (group.reverse ++ passed) more
  | [], _, _, _ => rfl
  | d :: group, passed, ⟨b, hb, hbk⟩, h => by
    have hd := h d (by simp)
    have hs : t.db.isStarter d = false := isStarter_eq_false.mpr (hd ▸ hk)
    have hu : t.isUnblocked passed d = false := by
      have : t.db.isBlocked passed d = true := List.any_eq_true.mpr ⟨b, hb, by simp [hd, hbk]⟩
      simp [isUnblocked, this]
    simp only [List.cons_append, extended, hs, hu]
    rw [show (if false = true then t.find? (own ++ [d]) else none) = none from rfl]
    simp only
    rw [extended_blocked own elements hk more ⟨b, by simp [hb], hbk⟩ fun e he => h e (by simp [he])]
    simp

/-- What is left of a group is a part of it. -/
theorem mem_extendedIn {b : Nat} : ∀ {group own : List Nat} {elements : List CollationElement}, b ∈ (t.extendedIn own elements group).2.2 → b ∈ group
  | [], _, _, h => nomatch h
  | c :: group, own, elements, h => by
    simp only [extendedIn] at h
    split at h
    · exact List.mem_cons_of_mem _ (mem_extendedIn h)
    · exact h

/-- One group: its marks go to the match as long as there is one, and those behind stay. -/
theorem extended_group {k low : Nat} (hk : low < k) (more : List Nat) {passed : List Nat}
    (hp : ∀ b ∈ passed, 0 < t.db.canonicalCombiningClass b ∧ t.db.canonicalCombiningClass b ≤ low) :
    ∀ {group own : List Nat} {elements : List CollationElement}, (∀ d ∈ group, t.db.canonicalCombiningClass d = k) →
      t.extended own elements passed (group ++ more) =
        t.extended (t.extendedIn own elements group).1 (t.extendedIn own elements group).2.1 ((t.extendedIn own elements group).2.2.reverse ++ passed) more
  | [], _, _, _ => rfl
  | c :: group, own, elements, h => by
    have hc := h c (by simp)
    have hs : t.db.isStarter c = false := isStarter_eq_false.mpr (by omega)
    have hu : t.isUnblocked passed c = true := by
      have : t.db.isBlocked passed c = false := by
        rw [isBlocked, List.any_eq_false]
        intro b hb
        have := hp b hb
        have hb' := isStarter_eq_false.mpr this.1
        simp only [hb', hc, Bool.false_or, Nat.ble_eq]
        omega
      simp [isUnblocked, hs, this]
    simp only [List.cons_append, extended, hs, hu, extendedIn]
    rw [ite_eq_left trivial]
    cases t.find? (own ++ [c]) with
    | some elements => exact extended_group hk more hp fun d hd => h d (by simp [hd])
    | none =>
      simp only
      rw [extended_blocked own elements (k := k) (by omega) more ⟨c, by simp, by omega⟩ fun d hd => h d (by simp [hd])]
      simp

/-- All groups, and the starter behind them. -/
theorem extended_eq {text : List Nat} (hs : BeginsAnew t.db text) : ∀ {groups : List (Nat × List Nat)} {low : Nat} {passed own : List Nat}
    {elements : List CollationElement}, IsRising t.db low groups →
      (∀ b ∈ passed, 0 < t.db.canonicalCombiningClass b ∧ t.db.canonicalCombiningClass b ≤ low) →
      t.extended own elements passed (flat groups ++ text) =
        ((t.extendedBy own elements groups).1, passed.reverse ++ (flat (t.extendedBy own elements groups).2 ++ text))
  | [], _, passed, own, elements, _, _ => by
    cases text with
    | nil => simp [flat, extended, extendedBy]
    | cons c rest => simp [flat, extended, extendedBy, hs c rest rfl]
  | (c, group) :: groups, low, passed, own, elements, h, hp => by
    have hall : ∀ d ∈ c :: group, t.db.canonicalCombiningClass d = t.db.canonicalCombiningClass c := by
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · rfl
      · exact h.2.1 d hd
    rw [show flat ((c, group) :: groups) ++ text = (c :: group) ++ (flat groups ++ text) by simp [flat],
      extended_group h.1 _ hp hall, extended_eq hs h.2.2]
    · simp [extendedBy, flat_put]
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · have := hall b (mem_extendedIn (List.mem_reverse.mp hb))
        have := h.1
        omega
      · have := hp b hb
        have := h.1
        omega

/-- The classes still rise in what is left. -/
theorem isRising_extendedBy : ∀ {groups : List (Nat × List Nat)} {low : Nat} {own : List Nat} {elements : List CollationElement},
    IsRising t.db low groups → IsRising t.db low (t.extendedBy own elements groups).2
  | [], _, _, _, _ => trivial
  | (c, group) :: groups, low, own, elements, h => by
    simp only [extendedBy]
    generalize he : t.extendedIn own elements (c :: group) = e
    obtain ⟨own', elements', left⟩ := e
    have hrest := isRising_extendedBy (own := own') (elements := elements') h.2.2
    have hall : ∀ d ∈ left, t.db.canonicalCombiningClass d = t.db.canonicalCombiningClass c := by
      intro d hd
      have : d ∈ c :: group := mem_extendedIn (t := t) (own := own) (elements := elements) (by rw [he]; exact hd)
      rcases List.mem_cons.mp this with rfl | hd
      · rfl
      · exact h.2.1 d hd
    cases left with
    | nil => exact hrest.lower (Nat.le_of_lt h.1)
    | cons d left =>
      have hd := hall d (by simp)
      exact ⟨hd ▸ h.1, fun e he => (hall e (by simp [he])).trans hd.symm, hd ▸ hrest⟩

/-- The loop has found what the definition finds. -/
theorem elementsAfter_eq (fuel : Nat) : ∀ {found : List CollationElement} {groups : List (Nat × List Nat)} {text : List Nat}, IsRising t.db 0 groups →
    t.db.IsOrdered text → BeginsAnew t.db text →
      t.elementsAfter fuel found groups text = found.reverse ++ t.elementsFrom fuel (flat groups ++ text) := by
  induction fuel with
  | zero => intros; simp [elementsAfter, elementsFrom]
  | succ fuel ih =>
    intro found groups text hg ho hs
    rw [elementsAfter, front_eq]
    cases hw : flat groups ++ text with
    | nil => simp [elementsFrom]
    | cons c rest =>
      have hm : t.longestMatch ((c :: rest).take (t.longest + 1)) t.longest = t.longestMatch (c :: rest) t.longest :=
        longestMatch_take _ (by omega)
      rw [List.take_succ_cons] at hm ⊢
      simp only [hm, elementsFrom, next]
      cases t.longestMatch (c :: rest) t.longest with
      | some found =>
        obtain ⟨own, elements⟩ := found
        obtain ⟨h1, h2, h3, h4⟩ := behind_spec own.length hg ho hs
        rw [hw] at h1
        simp only [← h1]
        rw [ih (isRising_extendedBy h2) h3 h4, extended_eq h4 h2 (by simp)]
        simp [List.reverseAux_eq]
      | none =>
        obtain ⟨h1, h2, h3, h4⟩ := behind_spec 1 hg ho hs
        rw [hw] at h1
        simp only
        rw [ih h2 h3 h4, h1]
        simp [List.reverseAux_eq]

/-- spec 061 FR5 (UTS #10 S2.1.1): the elements of a text are the same when only the first mark of each combining class is
looked at. Compiled code does that. -/
@[csimp] theorem elements_eq : @elements = @elementsInGroups := by
  funext t text
  have ho : t.db.IsOrdered (t.db.normalize .nfd text) := t.db.isOrdered_order _
  obtain ⟨h1, h2, h3, h4⟩ := split_spec ho
  simp only [elements, elementsInGroups]
  rw [elementsAfter_eq _ h2 h3 h4, h1, List.reverse_nil, List.nil_append]

end ElementTable

end Unicode.Collation
