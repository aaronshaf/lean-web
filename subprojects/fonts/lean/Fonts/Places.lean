/-!
# Places in a file, and what is between them

Where the tables of a font are, in their order, and which bytes between them no table has. The records of a directory do not have to be in
the order of the places, two of them can have one place, and in a collection a table of one font can lie inside of one of another.
-/

namespace Fonts

/-- A range of bytes: where it begins, and how many there are. -/
abbrev Range := Nat × Nat

/-- A byte is in a range. -/
def Range.Has (r : Range) (byte : Nat) : Prop := r.1 ≤ byte ∧ byte < r.1 + r.2

instance (r : Range) (byte : Nat) : Decidable (r.Has byte) := inferInstanceAs (Decidable (_ ∧ _))

/-- The order of places: by where they begin, and the shorter one first. -/
def Range.Before (r s : Range) : Prop := r.1 < s.1 ∨ (r.1 = s.1 ∧ r.2 < s.2)

/-- Whether two ranges have no byte in common. -/
def Range.isApart (r s : Range) : Bool := r.2 = 0 ∨ s.2 = 0 ∨ r.1 + r.2 ≤ s.1 ∨ s.1 + s.2 ≤ r.1

/-- What is asked of a function that says whether two ranges are apart: no byte is in both. -/
def SaysApart (isApart : Range → Range → Bool) : Prop := ∀ r s, isApart r s = true ↔ ∀ byte, ¬ (r.Has byte ∧ s.Has byte)

/-- spec 064 FR1: `isApart` holds when no byte is in both, whichever of the two comes first, and for a range without bytes. -/
theorem isApart_saysApart : SaysApart Range.isApart := by
  intro r s
  simp only [Range.isApart, decide_eq_true_eq, Range.Has]
  constructor
  · omega
  · intro h
    have := h r.1
    have := h s.1
    omega

/-- spec 064 FR1: `isApart_saysApart` refuses to look only at where the ranges begin and end: 4 to 4 has no byte, and lies in 0 to 8 (spec 005
FR13). -/
theorem ranges_without_bytes_are_apart : ¬ SaysApart fun r s => r.1 + r.2 ≤ s.1 ∨ s.1 + s.2 ≤ r.1 := by
  intro h
  have := (h (0, 8) (4, 0)).mpr fun byte => by simp only [Range.Has]; omega
  exact absurd this (by decide)

namespace Places

/-- Ranges in the order of their places, with one more. Those without bytes are nowhere, and one that is there already is no other one. -/
def insert (r : Range) : List Range → List Range
  | [] => if r.2 = 0 then [] else [r]
  | next :: rest =>
    if r.2 = 0 ∨ r = next then next :: rest
    else if r.1 < next.1 ∨ (r.1 = next.1 ∧ r.2 < next.2) then r :: next :: rest
    else next :: insert r rest

/-- Ranges in the order of their places. -/
def inOrder (ranges : List Range) : List Range := ranges.foldr insert []

/-- For each range, how far the ones before it go, and where it begins. As one can lie in a longer one, that is the largest end so far, and
not the end of the one before. `reached` is how far they went already. -/
def reaches (reached : Nat) : List Range → List (Nat × Nat)
  | [] => []
  | (start, size) :: rest => (reached, start) :: reaches (max reached (start + size)) rest

/-- What is between ranges: from where one of them ends to where the next one begins. The second number is the smaller one where they have
bytes in common. Nothing is in front of the first one, and that is left out. -/
def between (ranges : List Range) : List (Nat × Nat) := (reaches 0 (inOrder ranges)).drop 1

theorem mem_insert (r x : Range) : ∀ places, x ∈ insert r places ↔ (x = r ∧ r.2 ≠ 0) ∨ x ∈ places := by
  intro places
  induction places with
  | nil => simp only [insert]; split <;> simp_all
  | cons next rest ih =>
    simp only [insert]
    split
    · next h => rcases h with h | h <;> simp_all
    · next h =>
      split
      · simp_all
      · simp only [List.mem_cons, ih]
        constructor
        · rintro (h | h | h) <;> simp_all
        · rintro (h | h | h) <;> simp_all

theorem pairwise_insert (r : Range) : ∀ places, places.Pairwise Range.Before → (insert r places).Pairwise Range.Before := by
  intro places
  induction places with
  | nil => intro _; simp only [insert]; split <;> simp
  | cons next rest ih =>
    intro h
    have ⟨first, others⟩ := List.pairwise_cons.mp h
    simp only [insert]
    split
    · exact h
    · next no =>
      split
      · next before =>
        refine List.pairwise_cons.mpr ⟨?_, h⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact before
        · have := first x hx
          simp only [Range.Before] at *; omega
      · next after =>
        refine List.pairwise_cons.mpr ⟨?_, ih others⟩
        intro x hx
        rcases (mem_insert r x rest).mp hx with ⟨rfl, _⟩ | hx
        · have : ¬ (x.1 = next.1 ∧ x.2 = next.2) := fun e => no (.inr (Prod.ext e.1 e.2))
          simp only [Range.Before] at *; omega
        · exact first x hx

/-- `inOrder` has the ranges that have bytes, and no other ones. -/
theorem mem_inOrder (x : Range) (ranges : List Range) : x ∈ inOrder ranges ↔ x ∈ ranges ∧ x.2 ≠ 0 := by
  induction ranges with
  | nil => simp [inOrder]
  | cons r rest ih =>
    simp only [inOrder, List.foldr_cons] at ih ⊢
    rw [mem_insert, ih, List.mem_cons]
    constructor
    · rintro (⟨rfl, h⟩ | ⟨h, h'⟩)
      · exact ⟨.inl rfl, h⟩
      · exact ⟨.inr h, h'⟩
    · rintro ⟨rfl | h, h'⟩
      · exact .inl ⟨rfl, h'⟩
      · exact .inr ⟨h, h'⟩

/-- `inOrder` is in the order of the places, and has each once. -/
theorem pairwise_inOrder (ranges : List Range) : (inOrder ranges).Pairwise Range.Before := by
  induction ranges with
  | nil => exact .nil
  | cons r rest ih => exact pairwise_insert r _ ih

theorem mem_reaches (byte : Nat) : ∀ (places : List Range) (reached : Nat), places.Pairwise Range.Before →
    ((∃ s ∈ reaches reached places, s.1 ≤ byte ∧ byte < s.2) ↔
      reached ≤ byte ∧ (∃ r ∈ places, byte < r.1) ∧ ∀ r ∈ places, ¬ r.Has byte) := by
  intro places
  induction places with
  | nil => simp [reaches]
  | cons r rest ih =>
    intro reached h
    have ⟨first, others⟩ := List.pairwise_cons.mp h
    have next := ih (max reached (r.1 + r.2)) others
    simp only [reaches, List.mem_cons, exists_eq_or_imp, forall_eq_or_imp, next]
    simp only [Range.Has, Range.Before] at *
    constructor
    · rintro (⟨a, b⟩ | ⟨a, ⟨s, hs, b⟩, c⟩)
      · exact ⟨a, .inl b, by omega, fun s hs => by have := first s hs; omega⟩
      · exact ⟨by omega, .inr ⟨s, hs, b⟩, by omega, c⟩
    · rintro ⟨a, b, c, d⟩
      by_cases at_ : byte < r.1
      · exact .inl ⟨a, at_⟩
      · refine .inr ⟨by omega, ?_, d⟩
        rcases b with b | b
        · omega
        · exact b

/-- What is asked of the places between ranges: a byte is in one of them if a range begins at it or before, another one begins after it, and
none has it, in whatever order the ranges are. -/
def AreBetween (places : List Range → List (Nat × Nat)) : Prop :=
  ∀ ranges byte, (∃ s ∈ places ranges, s.1 ≤ byte ∧ byte < s.2) ↔
    (∃ r ∈ ranges, r.2 ≠ 0 ∧ r.1 ≤ byte) ∧ (∃ r ∈ ranges, r.2 ≠ 0 ∧ byte < r.1) ∧ ∀ r ∈ ranges, ¬ r.Has byte

/-- spec 064 FR1: `between` has the bytes that no range has, between those that some have. -/
theorem between_areBetween : AreBetween between := by
  intro ranges byte
  have ordered := pairwise_inOrder ranges
  have has := fun x => mem_inOrder x ranges
  unfold between
  generalize inOrder ranges = places at ordered has
  have all : (∀ r ∈ ranges, ¬ r.Has byte) ↔ ∀ r ∈ places, ¬ r.Has byte := by
    constructor
    · exact fun h r hr => h r ((has r).mp hr).1
    · intro h r hr no
      exact h r ((has r).mpr ⟨hr, by simp only [Range.Has] at no; omega⟩) no
  have some_ (p : Range → Prop) : (∃ r ∈ ranges, r.2 ≠ 0 ∧ p r) ↔ ∃ r ∈ places, p r :=
    ⟨fun ⟨r, hr, n, h⟩ => ⟨r, (has r).mpr ⟨hr, n⟩, h⟩, fun ⟨r, hr, h⟩ => ⟨r, ((has r).mp hr).1, ((has r).mp hr).2, h⟩⟩
  rw [all, some_ (·.1 ≤ byte), some_ (byte < ·.1)]
  cases places with
  | nil => simp [reaches]
  | cons r rest =>
    have ⟨first, others⟩ := List.pairwise_cons.mp ordered
    show (∃ s ∈ reaches (max 0 (r.1 + r.2)) rest, _) ↔ _
    rw [mem_reaches byte rest _ others]
    simp only [List.mem_cons, exists_eq_or_imp, forall_eq_or_imp]
    simp only [Range.Has, Range.Before] at *
    constructor
    · rintro ⟨a, ⟨s, hs, b⟩, c⟩
      exact ⟨.inl (by omega), .inr ⟨s, hs, b⟩, by omega, c⟩
    · rintro ⟨a, b, c, d⟩
      have begins : r.1 ≤ byte := by
        rcases a with a | ⟨s, hs, a⟩
        · exact a
        · have := first s hs; omega
      refine ⟨by omega, ?_, d⟩
      rcases b with b | b
      · omega
      · exact b

/-- spec 064 FR1: `between_areBetween` refuses the places from the end of each range to the next one: 8 to 20 is not free when a range
goes from 0 to 16 around the one from 4 to 8 (spec 005 FR13). -/
theorem end_of_the_one_before_is_wrong : ¬ AreBetween fun ranges =>
    ((inOrder ranges).map fun (start, size) => start + size).zip (((inOrder ranges).drop 1).map (·.1)) := by
  intro h
  have := (h [(0, 16), (4, 4), (20, 4)] 8).mp ⟨(8, 20), by decide, by decide⟩
  exact this.2.2 (0, 16) (by simp) (by simp [Range.Has])

end Places

end Fonts
