import Pdf.Gen.Grammars

/-!
# Numbers (ISO 32000-2, 7.3.3 and 7.3.10)

The syntax of a number is a grammar of the text, and each reader here takes exactly what its grammar gives (`integer?_iff` and the others).
-/

namespace Pdf

def isDigit (c : UInt8) : Bool := '0'.toUInt8 ≤ c && c ≤ '9'.toUInt8

/-- What decimal digits stand for. -/
def natural (digits : List UInt8) : Nat := digits.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0

/-- Whether a number begins with a minus, and what is behind its sign. -/
def signed : List UInt8 → Bool × List UInt8
  | c :: rest => if c == '-'.toUInt8 then (true, rest) else if c == '+'.toUInt8 then (false, rest) else (false, c :: rest)
  | [] => (false, [])

/-- An integer: digits, and a sign before them if there is one (0x328345e7), as a decimal number (0xa669e0db). -/
def integer? (text : List UInt8) : Option Int :=
  let (isNegative, digits) := signed text
  if !digits.isEmpty && digits.all isDigit then some (if isNegative then -(natural digits : Int) else natural digits) else none

/-- A real: the same with a point before, behind or between the digits (0x1d75b157). It is the number that they say (0xb964c4b6), exactly.
No other way to write a number is one (0x557a8e35). -/
def real? (text : List UInt8) : Option Rat :=
  let (isNegative, digits) := signed text
  let whole := digits.takeWhile isDigit
  match digits.dropWhile isDigit with
  | point :: fraction =>
    if point == '.'.toUInt8 && fraction.all isDigit && !(whole.isEmpty && fraction.isEmpty) then
      let value := mkRat (natural (whole ++ fraction)) (10 ^ fraction.length)
      some (if isNegative then -value else value)
    else none
  | [] => none

/-- The number of an object: digits that begin with none of 0, and without a sign (7.3.10: 0x54bf84b4, 0xe9d52a64). -/
def objectNumber? : List UInt8 → Option Nat
  | first :: rest => if first != '0'.toUInt8 && isDigit first && rest.all isDigit then some (natural (first :: rest)) else none
  | [] => none

/-- The number of a generation: the same, or 0 (7.3.10: 0x0cb9289b). -/
def generationNumber? (text : List UInt8) : Option Nat := if text == ['0'.toUInt8] then some 0 else objectNumber? text

/-! ## They are what the grammars give -/

namespace Grammar

theorem is_digit {text : List UInt8} : digit.Is text ↔ ∃ c, text = [c] ∧ isDigit c := by
  have (c : UInt8) : isDigit c ↔ '0'.toNat ≤ c.toNat ∧ c.toNat ≤ '9'.toNat := by
    simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le]
    exact Iff.rfl
  simp only [digit, Is, this]

/-- Parts of one character each are the characters of a text. -/
theorem flatten_of_ones {P : UInt8 → Prop} {text : List UInt8} :
    (∃ parts : List (List UInt8), text = parts.flatten ∧ ∀ part ∈ parts, ∃ c, part = [c] ∧ P c) ↔ ∀ c ∈ text, P c := by
  constructor
  · rintro ⟨parts, rfl, each⟩ c h
    obtain ⟨part, isPart, isIn⟩ := List.mem_flatten.mp h
    obtain ⟨d, rfl, holds⟩ := each part isPart
    simp_all
  · intro each
    refine ⟨text.map fun c => [c], ?_, by simpa using each⟩
    clear each
    induction text with
    | nil => rfl
    | cons c text ih => exact congrArg (c :: ·) ih

theorem is_many_digits {text : List UInt8} : (many digit).Is text ↔ ∀ c ∈ text, isDigit c := by
  show (∃ parts : List (List UInt8), text = parts.flatten ∧ ∀ part ∈ parts, digit.Is part) ↔ _
  simp only [is_digit, flatten_of_ones]

theorem is_several_digits {text : List UInt8} : (several digit).Is text ↔ text ≠ [] ∧ ∀ c ∈ text, isDigit c := by
  rw [← is_many_digits]
  constructor
  · rintro ⟨parts, isThere, rfl, each⟩
    refine ⟨?_, parts, rfl, each⟩
    obtain ⟨part, rest, rfl⟩ := List.exists_cons_of_ne_nil isThere
    obtain ⟨c, rfl, _⟩ := is_digit.mp (each part (by simp))
    simp
  · rintro ⟨isThere, parts, rfl, each⟩
    exact ⟨parts, by rintro rfl; simp at isThere, rfl, each⟩

/-- A range of one character is that character. -/
theorem is_one {text : List UInt8} {c : UInt8} {character : Char} (h : character.toNat = c.toNat) :
    (one character character).Is text ↔ text = [c] := by
  have (d : UInt8) : (character.toNat ≤ d.toNat ∧ d.toNat ≤ character.toNat) ↔ d = c := by
    rw [← UInt8.toNat_inj]
    omega
  simp [Is, this]

end Grammar

/-- A sign that can be missing. -/
abbrev sign : Grammar := .optional (.either (.one '+' '+') (.one '-' '-'))

/-- What is behind the sign of a text, for something that has none itself. -/
theorem signed_iff {P : List UInt8 → Prop} (noSign : ∀ c rest, P (c :: rest) → c ≠ '-'.toUInt8 ∧ c ≠ '+'.toUInt8) {text : List UInt8} :
    P (signed text).2 ↔ ∃ first rest, text = first ++ rest ∧ sign.Is first ∧ P rest := by
  have sign_iff {first : List UInt8} : sign.Is first ↔ first = [] ∨ first = ['+'.toUInt8] ∨ first = ['-'.toUInt8] := by
    show first = [] ∨ (Grammar.one '+' '+').Is first ∨ (Grammar.one '-' '-').Is first ↔ _
    rw [Grammar.is_one (c := '+'.toUInt8) rfl, Grammar.is_one (c := '-'.toUInt8) rfl]
  simp only [sign_iff]
  constructor
  · intro h
    match text with
    | [] => exact ⟨[], [], rfl, .inl rfl, h⟩
    | c :: rest =>
      by_cases minus : c = '-'.toUInt8
      · subst minus
        exact ⟨['-'.toUInt8], rest, rfl, .inr (.inr rfl), h⟩
      by_cases plus : c = '+'.toUInt8
      · subst plus
        exact ⟨['+'.toUInt8], rest, rfl, .inr (.inl rfl), h⟩
      exact ⟨[], c :: rest, rfl, .inl rfl, by simpa [signed, minus, plus] using h⟩
  · rintro ⟨first, rest, rfl, rfl | rfl | rfl, h⟩
    · match rest with
      | [] => exact h
      | c :: rest => simpa [signed, noSign c rest h] using h
    · exact h
    · exact h

theorem sign_is_no_digit : isDigit '-'.toUInt8 = false ∧ isDigit '+'.toUInt8 = false := by decide

/-- A digit is no sign. -/
theorem no_sign {c : UInt8} (h : isDigit c) : c ≠ '-'.toUInt8 ∧ c ≠ '+'.toUInt8 :=
  ⟨by rintro rfl; simp [sign_is_no_digit] at h, by rintro rfl; simp [sign_is_no_digit] at h⟩

/-- The grammars of the text for both kinds of numbers. -/
def IsInteger (text : List UInt8) : Prop := Gen.integerObject.Is text
def IsReal (text : List UInt8) : Prop := Gen.realObject.Is text

/-- spec 070 FR1: an integer is what the grammar of integers gives. -/
theorem integer?_iff {text : List UInt8} : (integer? text).isSome ↔ IsInteger text := by
  have : (integer? text).isSome ↔ (signed text).2 ≠ [] ∧ ∀ c ∈ (signed text).2, isDigit c := by
    simp [integer?]
  rw [this, signed_iff (P := fun rest => rest ≠ [] ∧ ∀ c ∈ rest, isDigit c) fun c rest h => no_sign (h.2 c (by simp))]
  show _ ↔ ∃ first rest, text = first ++ rest ∧ sign.Is first ∧ (Grammar.several .digit).Is rest
  simp only [Grammar.is_several_digits]

theorem point_is_no_digit : isDigit '.'.toUInt8 = false := by decide

/-- Digits with a point before, between or behind them. -/
theorem real?_iff_digits {text : List UInt8} : (real? text).isSome ↔
    ∃ whole fraction, (signed text).2 = whole ++ '.'.toUInt8 :: fraction ∧ (∀ c ∈ whole, isDigit c) ∧ (∀ c ∈ fraction, isDigit c)
      ∧ (whole ≠ [] ∨ fraction ≠ []) := by
  generalize h : (signed text).2 = digits
  have cut : digits = digits.takeWhile isDigit ++ digits.dropWhile isDigit := (List.takeWhile_append_dropWhile ..).symm
  constructor
  · intro isSome
    simp only [real?, h] at isSome
    split at isSome
    · next point fraction rest =>
      split at isSome
      · next is =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
          List.isEmpty_eq_false_iff] at is
        obtain ⟨⟨rfl, areDigits⟩, isThere⟩ := is
        exact ⟨digits.takeWhile isDigit, fraction, by rw [← rest]; exact cut, List.all_eq_true.mp List.all_takeWhile, areDigits, isThere⟩
      · simp at isSome
    · simp at isSome
  · rintro ⟨whole, fraction, rfl, isWhole, isFraction, isThere⟩
    have take : (whole ++ '.'.toUInt8 :: fraction).takeWhile isDigit = whole := by
      simp [List.takeWhile_append_of_pos isWhole, point_is_no_digit]
    have drop : (whole ++ '.'.toUInt8 :: fraction).dropWhile isDigit = '.'.toUInt8 :: fraction := by
      simp [List.dropWhile_append_of_pos isWhole, point_is_no_digit]
    simp only [real?, h, take, drop]
    have : (fraction.all isDigit) = true := List.all_eq_true.mpr isFraction
    rcases isThere with isThere | isThere <;> simp [this, isThere]

/-- spec 070 FR1: a real is what the grammar of reals gives. -/
theorem real?_iff {text : List UInt8} : (real? text).isSome ↔ IsReal text := by
  rw [real?_iff_digits, signed_iff (P := fun rest => ∃ whole fraction, rest = whole ++ '.'.toUInt8 :: fraction ∧ (∀ c ∈ whole, isDigit c)
    ∧ (∀ c ∈ fraction, isDigit c) ∧ (whole ≠ [] ∨ fraction ≠ []))]
  · have point {text : List UInt8} : (Grammar.one '.' '.').Is text ↔ text = ['.'.toUInt8] := Grammar.is_one rfl
    show _ ↔ ∃ first rest, text = first ++ rest ∧ sign.Is first ∧
      ((∃ a b, rest = a ++ b ∧ (Grammar.one '.' '.').Is a ∧ (Grammar.several .digit).Is b) ∨
        ∃ a b, rest = a ++ b ∧ (Grammar.several .digit).Is a ∧ ∃ c d, b = c ++ d ∧ (Grammar.one '.' '.').Is c ∧ (Grammar.many .digit).Is d)
    simp only [point, Grammar.is_several_digits, Grammar.is_many_digits]
    refine exists_congr fun first => exists_congr fun rest => and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · rintro ⟨whole, fraction, rfl, isWhole, isFraction, isThere⟩
      by_cases h : whole = []
      · subst h
        exact .inl ⟨_, fraction, rfl, rfl, by simpa using isThere, isFraction⟩
      · exact .inr ⟨whole, _, rfl, ⟨h, isWhole⟩, _, fraction, rfl, rfl, isFraction⟩
    · rintro (⟨_, fraction, rfl, rfl, isThere, isFraction⟩ | ⟨whole, _, rfl, ⟨isThere, isWhole⟩, _, fraction, rfl, rfl, isFraction⟩)
      · exact ⟨[], fraction, rfl, by simp, isFraction, .inr isThere⟩
      · exact ⟨whole, fraction, rfl, isWhole, isFraction, .inl isThere⟩
  · rintro c rest ⟨whole, fraction, is, isWhole, -, -⟩
    match whole with
    | [] =>
      obtain ⟨rfl, -⟩ := List.cons.inj is
      decide
    | d :: whole =>
      obtain ⟨rfl, -⟩ := List.cons.inj is
      exact no_sign (isWhole c (by simp))

/-- What begins with one of the digits from 1 on. -/
theorem objectNumber?_iff_digits {text : List UInt8} : (objectNumber? text).isSome ↔
    ∃ first rest, text = first :: rest ∧ isDigit first ∧ first ≠ '0'.toUInt8 ∧ ∀ c ∈ rest, isDigit c := by
  match text with
  | [] => simp [objectNumber?]
  | first :: rest =>
    simp only [objectNumber?]
    split
    · next h =>
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at h
      exact ⟨fun _ => ⟨first, rest, rfl, h.1.2, h.1.1, h.2⟩, fun _ => rfl⟩
    · next h =>
      refine ⟨by simp, ?_⟩
      rintro ⟨_, _, same, isFirst, notZero, isRest⟩
      obtain ⟨rfl, rfl⟩ := List.cons.inj same
      exact absurd (by simp [isFirst, notZero, List.all_eq_true.mpr isRest]) h

/-- spec 070 FR1: the number of an object is what its grammar gives. -/
theorem objectNumber?_iff {text : List UInt8} : (objectNumber? text).isSome ↔ Gen.objectNumber.Is text := by
  rw [objectNumber?_iff_digits]
  have several {rest : List UInt8} : (Grammar.optional (.several (.one '0' '9'))).Is rest ↔ ∀ c ∈ rest, isDigit c := by
    show rest = [] ∨ (Grammar.several .digit).Is rest ↔ _
    rw [Grammar.is_several_digits]
    constructor
    · rintro (rfl | h)
      · simp
      · exact h.2
    · intro h
      by_cases isThere : rest = []
      · exact .inl isThere
      · exact .inr ⟨isThere, h⟩
  have first {c : UInt8} : isDigit c ∧ c ≠ '0'.toUInt8 ↔ '1'.toNat ≤ c.toNat ∧ c.toNat ≤ '9'.toNat := by
    have zero : '0'.toUInt8.toNat = 48 := rfl
    have nine : '9'.toUInt8.toNat = 57 := rfl
    have : ('1'.toNat ≤ c.toNat ∧ c.toNat ≤ '9'.toNat) ↔ (49 ≤ c.toNat ∧ c.toNat ≤ 57) := Iff.rfl
    simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, ne_eq, ← UInt8.toNat_inj, zero, nine, this]
    omega
  show _ ↔ ∃ a b, text = a ++ b ∧ (∃ c, a = [c] ∧ '1'.toNat ≤ c.toNat ∧ c.toNat ≤ '9'.toNat)
    ∧ (Grammar.optional (.several (.one '0' '9'))).Is b
  simp only [several, ← first]
  constructor
  · rintro ⟨c, rest, rfl, isDigit, notZero, h⟩
    exact ⟨[c], rest, rfl, ⟨c, rfl, isDigit, notZero⟩, h⟩
  · rintro ⟨_, rest, rfl, ⟨c, rfl, isDigit, notZero⟩, h⟩
    exact ⟨c, rest, rfl, isDigit, notZero, h⟩

/-- spec 070 FR1: the number of a generation is what its grammar gives. -/
theorem generationNumber?_iff {text : List UInt8} : (generationNumber? text).isSome ↔ Gen.generationNumber.Is text := by
  show _ ↔ (Grammar.one '0' '0').Is text ∨ Gen.objectNumber.Is text
  rw [Grammar.is_one (c := '0'.toUInt8) rfl, ← objectNumber?_iff, generationNumber?]
  by_cases h : text = ['0'.toUInt8] <;> simp [h]

end Pdf
