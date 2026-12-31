/-!
# Ranges of strings

A short form for a list of texts (UTS #35 Part 1, `#String_Range`): `ab~d` is `ab`, `ac` and `ad`. The files of `validity/` have it with `~`, and sets of
characters with `-`. A text is a list of code points here, as everywhere in `Intl.Syntax`.
-/

namespace Intl.Syntax

/-- The numbers from one to another, none when the second is smaller. -/
def upTo (first last : Nat) : List Nat := (List.range (last + 1 - first)).map (first + ·)

/-- One code point of each of these ranges, in all ways, the last one the fastest. -/
def combinations : List (List Nat) → List (List Nat)
  | [] => [[]]
  | own :: rest => own.flatMap fun c => (combinations rest).map (c :: ·)

/-- The texts from `x` to `y`: what `x` has more than `y` stands in front of each. `none` where that is no range: the second text is empty, or longer
than the first. -/
def stringRange (x y : List Nat) : Option (List (List Nat)) :=
  if y.isEmpty || Nat.blt x.length y.length then none
  else
    let more := x.length - y.length
    some ((combinations ((x.drop more).zipWith upTo y)).map (x.take more ++ ·))

/-- A list of texts and ranges with white space between them, as the files of `validity/` write them. `none` where something is no range. -/
def readRanges (s : String) : Option (List String) :=
  let points (s : String) : List Nat := s.toList.map Char.toNat
  let words := (s.splitToList fun c => c.isWhitespace).filter (· != "")
  let read (word : String) : Option (List String) := match word.splitOn "~" with
    | [one] => some [one]
    | [x, y] => (stringRange (points x) (points y)).map fun all => all.map fun text => String.ofList (text.map Char.ofNat)
    | _ => none
  (words.mapM read).map fun (all : List (List String)) => all.flatten

/-! ## What a range has -/

theorem mem_upTo {first last n : Nat} : n ∈ upTo first last ↔ first ≤ n ∧ n ≤ last := by
  simp only [upTo, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨n - first, by omega, by omega⟩

/-- A text is a combination when each of its code points is of the range at its place. -/
theorem mem_combinations {text : List Nat} : ∀ {all : List (List Nat)}, text ∈ combinations all ↔
    text.length = all.length ∧ ∀ i (h : i < text.length) (h' : i < all.length), text[i] ∈ all[i]
  | [] => by simp [combinations]
  | own :: rest => by
    simp only [combinations, List.mem_flatMap, List.mem_map, mem_combinations]
    constructor
    · rintro ⟨c, hc, text, ⟨hl, h⟩, rfl⟩
      refine ⟨by simp [hl], fun i hi hi' => ?_⟩
      cases i with
      | zero => simpa using hc
      | succ i => simpa using h i (by simpa using hi) (by simpa using hi')
    · rintro ⟨hl, h⟩
      cases text with
      | nil => simp at hl
      | cons c text =>
        refine ⟨c, ?_, text, ⟨by simpa using hl, fun i hi hi' => ?_⟩, rfl⟩
        · have := h 0 (by simp) (by simp)
          rwa [List.getElem_cons_zero, List.getElem_cons_zero] at this
        · have := h (i + 1) (by simpa using hi) (by simpa using hi')
          rwa [List.getElem_cons_succ, List.getElem_cons_succ] at this

/-- spec 017 FR3: a range of texts is there exactly where the second text is not empty and no longer than the first. -/
theorem stringRange_isSome {x y : List Nat} : (stringRange x y).isSome = true ↔ 0 < y.length ∧ y.length ≤ x.length := by
  unfold stringRange
  cases y with
  | nil => simp
  | cons c y =>
    by_cases h : Nat.blt x.length (c :: y).length = true
    · have h' := Nat.blt_eq.mp h
      simp only [List.isEmpty_cons, h, Bool.or_true, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff]
      omega
    · have h' : ¬ x.length < (c :: y).length := fun hl => h (Nat.blt_eq.mpr hl)
      simp only [List.isEmpty_cons, h, Bool.or_false, Bool.false_eq_true, ↓reduceIte, Option.isSome_some, true_iff]
      simp only [List.length_cons] at h' ⊢
      omega

/-- spec 017 FR3: the texts of a range are as long as the first one, begin with what it has more than the second, and have at each other place a code point
from that of the first to that of the second. -/
theorem mem_stringRange {x y text : List Nat} {all : List (List Nat)} (h : stringRange x y = some all) : text ∈ all ↔
    text.length = x.length ∧ text.take (x.length - y.length) = x.take (x.length - y.length) ∧
      ∀ i (hi : i < y.length) (hx : x.length - y.length + i < x.length) (ht : x.length - y.length + i < text.length),
        x[x.length - y.length + i] ≤ text[x.length - y.length + i] ∧ text[x.length - y.length + i] ≤ y[i] := by
  have hs := stringRange_isSome.mp (by rw [h]; rfl)
  unfold stringRange at h
  split at h
  · cases h
  · cases h
    simp only [List.mem_map, mem_combinations, List.length_zipWith, List.length_drop]
    constructor
    · rintro ⟨own, ⟨hl, hown⟩, rfl⟩
      have hm : min (x.length - y.length) x.length = x.length - y.length := by omega
      refine ⟨by simp only [List.length_append, List.length_take]; omega, ?_, fun i hi hx ht => ?_⟩
      · rw [List.take_append_of_le_length (by simp only [List.length_take]; omega), List.take_take, Nat.min_self]
      · have hi' : i < own.length := by omega
        have := hown i hi' (by omega)
        rw [List.getElem_zipWith, List.getElem_drop, mem_upTo] at this
        rw [List.getElem_append_right (by simp only [List.length_take]; omega)]
        have e : x.length - y.length + i - (x.take (x.length - y.length)).length = i := by rw [List.length_take]; omega
        simp only [e]
        exact this
    · rintro ⟨hl, hp, hb⟩
      refine ⟨text.drop (x.length - y.length), ⟨by simp only [List.length_drop]; omega, fun i hi hi' => ?_⟩, by rw [← hp, List.take_append_drop]⟩
      have hi : i < y.length := by omega
      rw [List.getElem_zipWith, List.getElem_drop, List.getElem_drop, mem_upTo]
      exact hb i hi (by omega) (by omega)

end Intl.Syntax
