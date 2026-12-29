import Unicode.Normalization.Laws

/-!
# The quick checks are right (UAX #15 §9)

"For NO or YES, the answer is definite." `normalize_of_quickCheck_yes` and `normalize_of_quickCheck_no` say so of every text and
form, for data that fulfills `IsQuick`; `Normalization/QuickCheckData.lean` shows that of the versions that are here.
-/

namespace Unicode.Database

variable {db : Database}

/-- What the quick checks ask of the data of a version. -/
structure IsQuick (db : Database) : Prop where
  normal : db.IsNormalizing
  /-- `No`: "The code point cannot occur in that Normalization Form", for it is decomposed … -/
  ofNo {form : Form} {c : Nat} : db.quickCheckOf form c = .No → db.mapping? form.isCompatible c ≠ none
  /-- … and is not composed again, unless of a first part that cannot occur either. -/
  ofNoComposite {form : Form} {l d p : Nat} : form.isComposed = true → db.composite? l d = some p → db.quickCheckOf form p = .No →
    db.quickCheckOf form l = .No
  /-- `Yes`: "if the Decomposition_Mapping of the character is more than one code point in length, the first code point in that
  Decomposition_Mapping must also have the corresponding Quick_Check value YES", and the two are composed again. -/
  ofYes {form : Form} {c : Nat} {text : List Nat} : db.mapping? form.isCompatible c = some text → db.quickCheckOf form c = .Yes →
    form.isComposed = true ∧ ∃ l d, text = [l, d] ∧ db.composite? l d = some c ∧ db.quickCheckOf form l = .Yes ∧
      db.mapping? form.isCompatible d = none ∧ ∀ e ∈ (db.decompose form.isCompatible l).tail, db.isReorderable e d = false
  /-- "it never composes with a previous character" unless it is `Maybe`. -/
  ofSecond {form : Form} {l d p : Nat} : form.isComposed = true → db.composite? l d = some p → db.quickCheckOf form d = .Maybe
  /-- A composite is a starter, and so is its first part. -/
  ofParts {l d p : Nat} : db.composite? l d = some p → db.isStarter l = true ∧ db.isStarter p = true

/-! ## Texts in order -/

theorem isReorderable_starter {a : Nat} (h : db.isStarter a = true) (b : Nat) : db.isReorderable a b = false := by
  have : db.canonicalCombiningClass a = 0 := Nat.eq_of_beq_eq_true h
  rw [Bool.eq_false_iff]; intro hr; have := db.isReorderable_iff.1 hr; omega

theorem isReorderable_before {b : Nat} (h : db.isStarter b = true) (a : Nat) : db.isReorderable a b = false := by
  have : db.canonicalCombiningClass b = 0 := Nat.eq_of_beq_eq_true h
  rw [Bool.eq_false_iff]; intro hr; have := db.isReorderable_iff.1 hr; omega

/-- Whether something is at the beginning of a text, if the text has one. -/
def Begins (p : Nat → Prop) : List Nat → Prop
  | [] => True
  | c :: _ => p c

theorem isOrdered_cons {a : Nat} {rest : List Nat} :
    db.IsOrdered (a :: rest) ↔ Begins (db.isReorderable a · = false) rest ∧ db.IsOrdered rest := by
  cases rest with
  | nil => exact ⟨fun _ => ⟨trivial, trivial⟩, fun _ => trivial⟩
  | cons b rest => exact Iff.rfl

theorem isOrdered_append {before rest : List Nat} (h : db.IsOrdered before) (h' : db.IsOrdered rest)
    (hs : Begins (db.isStarter · = true) rest) : db.IsOrdered (before ++ rest) := by
  induction before with
  | nil => exact h'
  | cons a before ih =>
    obtain ⟨h1, h2⟩ := isOrdered_cons.1 h
    refine isOrdered_cons.2 ⟨?_, ih h2⟩
    cases before with
    | nil => cases rest with | nil => trivial | cons b _ => exact isReorderable_before hs a
    | cons b _ => exact h1

theorem isOrdered_right {before rest : List Nat} (h : db.IsOrdered (before ++ rest)) : db.IsOrdered rest := by
  induction before with
  | nil => exact h
  | cons a before ih => exact ih (isOrdered_cons.1 h).2

theorem isOrdered_left {before rest : List Nat} (h : db.IsOrdered (before ++ rest)) : db.IsOrdered before := by
  induction before with
  | nil => trivial
  | cons a before ih =>
    obtain ⟨h1, h2⟩ := isOrdered_cons.1 h
    exact isOrdered_cons.2 ⟨by cases before with | nil => trivial | cons => exact h1, ih h2⟩

/-- Without a mark, a text in order is still in order. -/
theorem isOrdered_delete {before rest : List Nat} {c : Nat} (hc : db.isStarter c = false ∨ before = [])
    (h : db.IsOrdered (before ++ c :: rest)) : db.IsOrdered (before ++ rest) := by
  rcases hc with hc | rfl
  · induction before with
    | nil => exact (isOrdered_cons.1 h).2
    | cons a before ih =>
      obtain ⟨h1, h2⟩ := isOrdered_cons.1 h
      refine isOrdered_cons.2 ⟨?_, ih h2⟩
      cases before with
      | cons b _ => exact h1
      | nil =>
        cases rest with
        | nil => trivial
        | cons b rest =>
          have h1 : db.isReorderable a c = false := h1
          have h2 : db.isReorderable c b = false := h2.1
          have hc : db.canonicalCombiningClass c ≠ 0 := fun h0 => by
            rw [isStarter, h0] at hc; cases hc
          rw [Bool.eq_false_iff, Ne, isReorderable_iff] at h1 h2
          show db.isReorderable a b = false
          rw [Bool.eq_false_iff, Ne, isReorderable_iff]
          omega
  · exact (isOrdered_cons.1 h).2

/-! ## What a text in a form is like -/

theorem isBlocked_starter {between : List Nat} {c : Nat} (hc : db.isStarter c = true) (h : db.isBlocked between c = false) :
    between = [] := by
  cases between with
  | nil => rfl
  | cons b between =>
    have : db.canonicalCombiningClass c = 0 := Nat.eq_of_beq_eq_true hc
    rw [isBlocked, List.any_cons, this] at h
    have h0 : Nat.ble 0 (db.canonicalCombiningClass b) = true := Nat.ble_eq.mpr (Nat.zero_le _)
    rw [h0, Bool.or_true, Bool.true_or] at h
    cases h

theorem IsQuick.composeAfter_isOrdered (h : db.IsQuick) {rest : List Nat} {l : Nat} (hl : db.isStarter l = true)
    {between : List Nat} (hr : db.IsOrdered (between.reverse ++ rest)) : db.IsOrdered (db.composeAfter l between rest) ∧
    Begins (db.isStarter · = true) (db.composeAfter l between rest) := by
  have first {text : List Nat} (ht : db.IsOrdered text) : db.IsOrdered (l :: text) :=
    isOrdered_cons.2 ⟨by cases text with | nil => trivial | cons b _ => exact isReorderable_starter hl b, ht⟩
  induction rest generalizing l between with
  | nil => rw [composeAfter]; exact ⟨first (by simpa using hr), hl⟩
  | cons c rest ih =>
    have hnot : db.IsOrdered (match db.isStarter c with
        | true => l :: (between.reverse ++ db.composeAfter c [] rest)
        | false => db.composeAfter l (c :: between) rest) ∧ Begins (db.isStarter · = true) (match db.isStarter c with
        | true => l :: (between.reverse ++ db.composeAfter c [] rest)
        | false => db.composeAfter l (c :: between) rest) := by
      split
      · next hc =>
        have hrest : db.IsOrdered rest := (isOrdered_cons.1 (isOrdered_right hr)).2
        have := ih hc (between := []) hrest fun ht =>
          isOrdered_cons.2 ⟨by rename_i text; cases text with | nil => trivial | cons b _ => exact isReorderable_starter hc b, ht⟩
        exact ⟨first (isOrdered_append (isOrdered_left hr) this.1 this.2), hl⟩
      · exact ih hl (by simpa using hr) first
    rw [composeAfter]
    split
    · next p hb hp =>
      have hs := (h.ofParts hp).2
      refine ih hs (isOrdered_delete ?_ hr) fun ht =>
        isOrdered_cons.2 ⟨by rename_i text; cases text with | nil => trivial | cons b _ => exact isReorderable_starter hs b, ht⟩
      cases hc : db.isStarter c with
      | false => exact .inl rfl
      | true => rw [isBlocked_starter hc hb]; exact .inr rfl
    · exact hnot

theorem IsQuick.composeAfter_ne_no (h : db.IsQuick) {form : Form} (hf : form.isComposed = true) {rest : List Nat}
    (hr : ∀ c ∈ rest, db.quickCheckOf form c ≠ .No) {l : Nat} (hl : db.quickCheckOf form l ≠ .No) {between : List Nat}
    (hb : ∀ c ∈ between, db.quickCheckOf form c ≠ .No) :
    ∀ c ∈ db.composeAfter l between rest, db.quickCheckOf form c ≠ .No := by
  induction rest generalizing l between with
  | nil =>
    intro c hc
    rw [composeAfter, List.mem_cons, List.mem_reverse] at hc
    rcases hc with rfl | hc
    · exact hl
    · exact hb c hc
  | cons c rest ih =>
    have hc := hr c (by simp)
    have hr := fun d hd => hr d (List.mem_cons_of_mem c hd)
    rw [composeAfter]
    split
    · next p _ hp => exact ih hr (fun hno => hl (h.ofNoComposite hf hp hno)) hb
    · split
      · intro d hd
        rw [List.mem_cons, List.mem_append, List.mem_reverse] at hd
        rcases hd with rfl | hd | hd
        · exact hl
        · exact hb d hd
        · exact ih hr hc (by simp) d hd
      · exact ih hr hl fun d hd => by
          rcases List.mem_cons.1 hd with rfl | hd
          · exact hc
          · exact hb d hd

/-- What a form gives is in canonical order, and no character of it is `No`. -/
theorem IsQuick.normalize_spec (h : db.IsQuick) (form : Form) (text : List Nat) :
    db.IsOrdered (db.normalize form text) ∧ ∀ c ∈ db.normalize form text, db.quickCheckOf form c ≠ .No := by
  have hno : ∀ c ∈ db.decomposition form.isCompatible text, db.quickCheckOf form c ≠ .No :=
    fun c hc hn => h.ofNo hn (h.normal.isFull_decomposition c hc)
  have ho : db.IsOrdered (db.decomposition form.isCompatible text) := db.isOrdered_order _
  unfold normalize
  split
  · exact ⟨ho, hno⟩
  · next hf =>
    generalize db.decomposition form.isCompatible text = d at hno ho
    induction d with
    | nil => exact ⟨trivial, by simp [compose]⟩
    | cons c rest ih =>
      have hr := (isOrdered_cons.1 ho).2
      have hn := fun d hd => hno d (List.mem_cons_of_mem c hd)
      rw [compose]
      split
      · next hc => exact ⟨(h.composeAfter_isOrdered hc (between := []) hr).1,
            h.composeAfter_ne_no hf hn (hno c (by simp)) (by simp)⟩
      · obtain ⟨h1, h2⟩ := ih hn hr
        refine ⟨isOrdered_cons.2 ⟨?_, h1⟩, fun d hd => ?_⟩
        · cases rest with
          | nil => trivial
          | cons b rest =>
            rw [compose]
            split
            · next hb =>
              have := (h.composeAfter_isOrdered hb (between := []) (isOrdered_cons.1 hr).2).2
              cases hx : db.composeAfter b [] rest with
              | nil => trivial
              | cons x _ => rw [hx] at this; exact isReorderable_before this c
            · exact ho.1
        · rcases List.mem_cons.1 hd with rfl | hd
          · exact hno d (by simp)
          · exact h2 d hd

/-! ## The answer `No` -/

/-- An answer that is not `No` is of a text in order after a character with the class `last`, whose characters are not `No`. -/
theorem quickCheckAfter_eq {form : Form} {text : List Nat} (hn : ∀ c ∈ text, db.quickCheckOf form c ≠ .No) {last : Nat}
    (ho : Begins (fun c => ¬(db.canonicalCombiningClass c < last ∧ 0 < db.canonicalCombiningClass c)) text)
    (h : db.IsOrdered text) {result : QuickCheck} (hr : result ≠ .No) : db.quickCheckAfter form last result text ≠ .No := by
  induction text generalizing last result with
  | nil => exact hr
  | cons c rest ih =>
    have hc := hn c (by simp)
    have hb : (Nat.blt (db.canonicalCombiningClass c) last && Nat.blt 0 (db.canonicalCombiningClass c)) = false := by
      rw [Bool.eq_false_iff, Ne, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq]; exact ho
    obtain ⟨h1, h2⟩ := isOrdered_cons.1 h
    have hnext : Begins (fun b => ¬(db.canonicalCombiningClass b < db.canonicalCombiningClass c ∧
        0 < db.canonicalCombiningClass b))
        rest := by
      cases rest with
      | nil => trivial
      | cons b _ =>
        have h1 : db.isReorderable c b = false := h1
        rw [Bool.eq_false_iff, Ne, isReorderable_iff] at h1
        exact fun ⟨hx, hy⟩ => h1 ⟨hy, hx⟩
    have hrest := fun d hd => hn d (List.mem_cons_of_mem c hd)
    rw [quickCheckAfter]
    dsimp only
    rw [hb]
    cases hq : db.quickCheckOf form c with
    | No => exact absurd hq hc
    | Maybe => exact ih hrest hnext h2 (by simp)
    | Yes => exact ih hrest hnext h2 hr

/-- "For NO … the answer is definite": the text is not in the form. -/
theorem IsQuick.normalize_of_quickCheck_no (h : db.IsQuick) {form : Form} {text : List Nat}
    (hno : db.quickCheck form text = .No) : db.normalize form text ≠ text := by
  intro he
  obtain ⟨ho, hn⟩ := h.normalize_spec form text
  rw [he] at ho hn
  refine quickCheckAfter_eq hn ?_ ho (last := 0) (result := .Yes) (by simp) hno
  cases text with
  | nil => trivial
  | cons c _ => exact fun ⟨hx, _⟩ => absurd hx (by omega)

/-! ## The answer `Yes` -/

theorem quickCheckAfter_yes {form : Form} {text : List Nat} {last : Nat} {result : QuickCheck}
    (h : db.quickCheckAfter form last result text = .Yes) : result = .Yes ∧ (∀ c ∈ text, db.quickCheckOf form c = .Yes) ∧
      Begins (fun c => ¬(db.canonicalCombiningClass c < last ∧ 0 < db.canonicalCombiningClass c)) text ∧ db.IsOrdered text := by
  induction text generalizing last result with
  | nil => exact ⟨h, by simp, trivial, trivial⟩
  | cons c rest ih =>
    rw [quickCheckAfter] at h
    dsimp only at h
    split at h
    · cases h
    · cases h
    · next hb hq => have := (ih h).1; cases this
    · next hq hb =>
      obtain ⟨h1, h2, h3, h4⟩ := ih h
      have hb : ¬(db.canonicalCombiningClass c < last ∧ 0 < db.canonicalCombiningClass c) := by
        rw [← Nat.blt_eq, ← Nat.blt_eq, ← Bool.and_eq_true]; simpa using hb
      refine ⟨h1, fun d hd => ?_, hb, isOrdered_cons.2 ⟨?_, h4⟩⟩
      · rcases List.mem_cons.1 hd with rfl | hd
        · exact hq
        · exact h2 d hd
      · cases rest with
        | nil => trivial
        | cons b _ =>
          show db.isReorderable c b = false
          rw [Bool.eq_false_iff, Ne, isReorderable_iff]
          exact fun ⟨hx, hy⟩ => h3 ⟨hy, hx⟩

/-- A character that never composes with what is before it. -/
def IsInert (db : Database) (c : Nat) : Prop := ∀ l, db.composite? l c = none

theorem IsQuick.isInert (h : db.IsQuick) {form : Form} (hf : form.isComposed = true) {c : Nat}
    (hc : db.quickCheckOf form c = .Yes) : db.IsInert c := fun l => by
  cases hp : db.composite? l c with
  | none => rfl
  | some p => rw [h.ofSecond hf hp] at hc; cases hc

theorem IsQuick.mapping?_mark (h : db.IsQuick) {form : Form} {c : Nat} (hc : db.quickCheckOf form c = .Yes)
    (hs : db.isStarter c = false) : db.mapping? form.isCompatible c = none := by
  cases hm : db.mapping? form.isCompatible c with
  | none => rfl
  | some text =>
    obtain ⟨_, l, d, _, hp, _⟩ := h.ofYes hm hc
    rw [(h.ofParts hp).2] at hs; cases hs

/-- The step of the composition at a character that never composes. -/
theorem composeAfter_inert {c : Nat} (hi : db.IsInert c) (l : Nat) (between rest : List Nat) :
    db.composeAfter l between (c :: rest) = match db.isStarter c with
      | true => l :: (between.reverse ++ db.composeAfter c [] rest)
      | false => db.composeAfter l (c :: between) rest := by
  rw [composeAfter, hi l]
  cases db.isBlocked between c <;> rfl

/-- Marks that never compose stay between the starter and what comes after them. -/
theorem composeAfter_marks {marks : List Nat} (hs : ∀ m ∈ marks, db.isStarter m = false) (hi : ∀ m ∈ marks, db.IsInert m)
    (l : Nat) (between rest : List Nat) :
    db.composeAfter l between (marks ++ rest) = db.composeAfter l (marks.reverse ++ between) rest := by
  induction marks generalizing between with
  | nil => rfl
  | cons m marks ih =>
    rw [List.cons_append, composeAfter_inert (hi m (by simp)), hs m (by simp)]
    dsimp only
    rw [ih (fun d hd => hs d (List.mem_cons_of_mem m hd)) fun d hd => hi d (List.mem_cons_of_mem m hd)]
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]

/-- A starter that never composes with what is before it begins anew. -/
theorem composeAfter_starter {y : Nat} (hs : db.isStarter y = true) (hi : db.IsInert y) (l : Nat) (between rest : List Nat) :
    db.composeAfter l between (y :: rest) = l :: (between.reverse ++ db.composeAfter y [] rest) := by
  rw [composeAfter_inert hi, hs]

theorem compose_marks {marks : List Nat} (hs : ∀ m ∈ marks, db.isStarter m = false) (rest : List Nat) :
    db.compose (marks ++ rest) = marks ++ db.compose rest := by
  induction marks with
  | nil => rfl
  | cons m marks ih =>
    rw [List.cons_append, compose, hs m (by simp)]
    exact congrArg (m :: ·) (ih fun d hd => hs d (List.mem_cons_of_mem m hd))

/-- The second part of a composite is found behind the marks that the canonical ordering has put before it. -/
theorem composeAfter_insert {l d c : Nat} (hp : db.composite? l d = some c) {marks : List Nat}
    (hm : ∀ m ∈ marks, db.IsInert m ∨ db.isReorderable d m = false) {between : List Nat}
    (hb : ∀ b ∈ between, db.isReorderable d b = true) (rest : List Nat) :
    db.composeAfter l between (db.insert d marks ++ rest) = db.composeAfter c between (marks ++ rest) := by
  have found {between : List Nat} (hb : ∀ b ∈ between, db.isReorderable d b = true) (rest : List Nat) :
      db.composeAfter l between (d :: rest) = db.composeAfter c between rest := by
    have : db.isBlocked between d = false := by
      rw [isBlocked, List.any_eq_false]
      intro b hb'
      have := db.isReorderable_iff.1 (hb b hb')
      simp only [Bool.or_eq_true, not_or, Nat.ble_eq, isStarter, Nat.beq_eq]
      omega
    rw [composeAfter, this, hp]
  induction marks generalizing between with
  | nil => exact found hb rest
  | cons m marks ih =>
    rw [insert]
    cases hr : db.isReorderable d m with
    | false => exact found hb _
    | true =>
      have hi : db.IsInert m := (hm m (by simp)).resolve_right (by rw [hr]; simp)
      have hs : db.isStarter m = false := by
        rw [Bool.eq_false_iff]; intro hs; rw [isReorderable_before hs] at hr; cases hr
      have step (l : Nat) (rest : List Nat) :=
        composeAfter_marks (marks := [m]) (by simpa using hs) (by simpa using hi) l between rest
      show db.composeAfter l between ([m] ++ (db.insert d marks ++ rest)) = db.composeAfter c between ([m] ++ (marks ++ rest))
      rw [step, step]
      exact ih (fun x hx => hm x (List.mem_cons_of_mem m hx)) (by simpa [hr] using hb)

/-- What a character with `Yes` is decomposed to begins with a starter that has `Yes` too, and is composed to that character
again, with marks after it that never compose. -/
theorem IsQuick.composeAfter_decompose (h : db.IsQuick) {form : Form} (n : Nat) {c : Nat}
    (hn : (db.decompose form.isCompatible c).length ≤ n) (hc : db.quickCheckOf form c = .Yes) (hs : db.isStarter c = true) :
    ∃ x xs, db.decompose form.isCompatible c = x :: xs ∧ db.isStarter x = true ∧ db.quickCheckOf form x = .Yes ∧
      ∀ marks rest, db.IsOrdered marks → (∀ m ∈ marks, db.IsInert m ∨ ∀ e ∈ xs, db.isReorderable e m = false) →
        db.composeAfter x [] (db.order (xs ++ marks) ++ rest) = db.composeAfter c [] (marks ++ rest) := by
  induction n generalizing c with
  | zero =>
    cases hm : db.mapping? form.isCompatible c with
    | none => rw [decompose_of_none hm] at hn; simp at hn
    | some text =>
      obtain ⟨_, l, d, rfl, hp, _, hd, _⟩ := h.ofYes hm hc
      rw [h.normal.decompose_composite form.isCompatible hp, decompose_of_none hd] at hn
      simp at hn
  | succ n ih =>
    cases hm : db.mapping? form.isCompatible c with
    | none =>
      exact ⟨c, [], decompose_of_none hm, hs, hc, fun marks rest ho _ => by rw [List.nil_append, db.order_of_isOrdered ho]⟩
    | some text =>
      obtain ⟨_, l, d, rfl, hp, hl, hd, hr⟩ := h.ofYes hm hc
      have he : db.decompose form.isCompatible c = db.decompose form.isCompatible l ++ [d] := by
        rw [h.normal.decompose_composite form.isCompatible hp, decompose_of_none hd]
      obtain ⟨x, xs, hx, hx1, hx2, hx3⟩ := ih (c := l) (by rw [he] at hn; simp at hn; omega) hl (h.ofParts hp).1
      rw [hx] at he hr
      refine ⟨x, xs ++ [d], he, hx1, hx2, fun marks rest ho hmarks => ?_⟩
      have hins := db.isOrdered_insert d ho
      have ho' : db.order (xs ++ [d] ++ marks) = db.order (xs ++ db.insert d marks) := by
        rw [List.append_assoc]
        refine db.order_append_congr xs ?_
        rw [db.order_of_isOrdered hins, List.cons_append, List.nil_append, order, db.order_of_isOrdered ho]
      rw [ho', hx3 _ rest hins fun m hm => ?_]
      · refine composeAfter_insert hp (fun m hm => (hmarks m hm).imp id fun hall => hall d (by simp)) (by simp) rest
      · rcases db.mem_insert.1 hm with rfl | hm
        · exact .inr hr
        · exact (hmarks m hm).imp id fun hall e he => hall e (by simp [he])

theorem marks_and_rest (db : Database) (text : List Nat) : ∃ marks rest, text = marks ++ rest ∧
    (∀ m ∈ marks, db.isStarter m = false) ∧ Begins (db.isStarter · = true) rest := by
  induction text with
  | nil => exact ⟨[], [], rfl, by simp, trivial⟩
  | cons c text ih =>
    cases hc : db.isStarter c with
    | true => exact ⟨[], c :: text, rfl, by simp, hc⟩
    | false =>
      obtain ⟨marks, rest, rfl, h1, h2⟩ := ih
      exact ⟨c :: marks, rest, rfl, by simpa [hc] using h1, h2⟩

theorem order_append' {before rest : List Nat} (h : Begins (db.isStarter · = true) rest) :
    db.order (before ++ rest) = db.order before ++ db.order rest := by
  cases rest with
  | nil => simp [order]
  | cons s rest => exact db.order_append h before rest

theorem order_starter {s : Nat} (h : db.isStarter s = true) (rest : List Nat) : db.order (s :: rest) = s :: db.order rest := by
  rw [order]
  cases db.order rest with
  | nil => rfl
  | cons c _ => rw [insert, isReorderable_starter h]

/-- A text of characters with `Yes`, in order, is what its decomposition is composed to. -/
theorem IsQuick.compose_decomposition (h : db.IsQuick) {form : Form} (hf : form.isComposed = true) (n : Nat) {text : List Nat}
    (hn : text.length ≤ n) (hy : ∀ c ∈ text, db.quickCheckOf form c = .Yes) (ho : db.IsOrdered text) :
    db.compose (db.decomposition form.isCompatible text) = text := by
  induction n generalizing text with
  | zero => rw [List.length_eq_zero_iff.1 (by omega : text.length = 0)]; rfl
  | succ n ih =>
    have alone {marks : List Nat} (hm : ∀ m ∈ marks, db.quickCheckOf form m = .Yes) (hs : ∀ m ∈ marks, db.isStarter m = false) :
        marks.flatMap (db.decompose form.isCompatible) = marks :=
      flatMap_decompose fun m hm' => h.mapping?_mark (hm m hm') (hs m hm')
    -- The decomposition of what begins with a starter does so too, with one that never composes.
    have first {rest : List Nat} (hr : ∀ c ∈ rest, db.quickCheckOf form c = .Yes) (hs : Begins (db.isStarter · = true) rest) :
        rest = [] ∨ ∃ y ys, rest.flatMap (db.decompose form.isCompatible) = y :: ys ∧ db.isStarter y = true ∧ db.IsInert y := by
      cases rest with
      | nil => exact .inl rfl
      | cons s rest =>
        obtain ⟨x, xs, hx, hx1, hx2, _⟩ := h.composeAfter_decompose _ (Nat.le_refl _) (hr s (by simp)) hs
        exact .inr ⟨x, _, by rw [List.flatMap_cons, hx, List.cons_append], hx1, h.isInert hf hx2⟩
    have begins {rest : List Nat} (hr : ∀ c ∈ rest, db.quickCheckOf form c = .Yes) (hs : Begins (db.isStarter · = true) rest) :
        Begins (db.isStarter · = true) (rest.flatMap (db.decompose form.isCompatible)) := by
      rcases first hr hs with rfl | ⟨y, ys, hy, hs, _⟩
      · trivial
      · rw [hy]; exact hs
    cases text with
    | nil => rfl
    | cons c text =>
      obtain ⟨marks, rest, rfl, hs, hb⟩ := db.marks_and_rest text
      have hmarks : ∀ m ∈ marks, db.quickCheckOf form m = .Yes := fun m hm => hy m (by simp [hm])
      have hrest : ∀ m ∈ rest, db.quickCheckOf form m = .Yes := fun m hm => hy m (by simp [hm])
      have ho' := (isOrdered_cons.1 ho).2
      have hrec : db.compose (db.decomposition form.isCompatible rest) = rest :=
        ih (by simp at hn; omega) hrest (isOrdered_right ho')
      cases hc : db.isStarter c with
      | false =>
        have hall : ∀ m ∈ c :: marks, db.isStarter m = false := by simpa [hc] using hs
        rw [decomposition, ← List.cons_append, List.flatMap_append, alone (by simpa [hy c (by simp)] using hmarks) hall,
          order_append' (begins hrest hb), db.order_of_isOrdered (isOrdered_left ho), compose_marks hall]
        exact congrArg _ hrec
      | true =>
        obtain ⟨x, xs, hx, hx1, _, hx3⟩ := h.composeAfter_decompose _ (Nat.le_refl _) (hy c (by simp)) hc
        have hi : ∀ m ∈ marks, db.IsInert m := fun m hm => h.isInert hf (hmarks m hm)
        rw [decomposition, List.flatMap_cons, List.flatMap_append, alone hmarks hs, hx, List.cons_append, order_starter hx1,
          compose, hx1, ← List.append_assoc, order_append' (begins hrest hb)]
        dsimp only
        rw [hx3 marks _ (isOrdered_left ho') fun m hm => .inl (hi m hm), composeAfter_marks hs hi, List.append_nil]
        rcases first hrest hb with rfl | ⟨y, ys, hys, hsy, hiy⟩
        · simp [order, composeAfter]
        · rw [decomposition, hys, order_starter hsy, compose, hsy] at hrec
          rw [hys, order_starter hsy, composeAfter_starter hsy hiy, List.reverse_reverse]
          exact congrArg (fun rest => c :: (marks ++ rest)) hrec

/-- "For … YES, the answer is definite": the text is in the form. -/
theorem IsQuick.normalize_of_quickCheck_yes (h : db.IsQuick) {form : Form} {text : List Nat}
    (hy : db.quickCheck form text = .Yes) : db.normalize form text = text := by
  obtain ⟨_, hy, _, ho⟩ := quickCheckAfter_yes hy
  unfold normalize
  split
  · next hf =>
    refine decomposition_of_isFull (fun c hc => ?_) (db.order_of_isOrdered ho)
    cases hm : db.mapping? form.isCompatible c with
    | none => rfl
    | some text' => rw [(h.ofYes hm (hy c hc)).1] at hf; cases hf
  · next hf => exact h.compose_decomposition hf _ (Nat.le_refl _) hy ho

end Unicode.Database
