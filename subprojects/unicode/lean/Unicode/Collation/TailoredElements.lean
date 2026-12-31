import Unicode.Collation.Elements

/-!
# Collation elements of a text by a tailoring

UTS #35 Part 5 has more in a table than UTS #10: mappings that count only behind certain characters (`#Context_Sensitive_Mappings`), a
fourth weight and a case for each element, and numbers that sort by their value (`#Setting_Options`, `kn`). A text is divided as in
`Unicode.Collation.Elements`, whose definitions this repeats with these additions; a law at the end says that both are the same without
them.
-/

namespace Unicode.Collation

open Database

/-- An element of a tailoring. Its weights are only compared with each other, so they can be any numbers. -/
structure TailoredElement where
  isVariable : Bool := false
  primary : Nat
  secondary : Nat
  tertiary : Nat
  quaternary : Nat := 0
  /-- `#Case_Parameters`: 0 for small letters and what has no case, 1 for both, 2 for capitals. -/
  letterCase : Nat := 0
deriving DecidableEq, Repr, Inhabited

/-- A collation element table with what tailorings add to it. -/
structure TailoredTable where
  db : Database
  /-- The elements of a string behind some characters that were read already, which are none for most (`#Context_Sensitive_Mappings`). -/
  find? : (before string : List Nat) → Option (List TailoredElement)
  /-- How many characters the longest contraction has, and the longest prefix. -/
  longest : Nat
  longestPrefix : Nat := 0
  /-- The elements of a character that it does not list. -/
  implicit : Nat → List TailoredElement
  /-- The primary weight of U+FFFE, which parts a text into segments. -/
  separator : Option Nat := none
  /-- What every number begins with where runs of decimal digits count as numbers: an element in front of all characters that are digits. -/
  numbers : Option TailoredElement := none

namespace TailoredTable

variable (t : TailoredTable)

/-- The longest string of `length` characters or fewer at the beginning of a text that the table lists behind a prefix. -/
def longestMatch (before text : List Nat) : (length : Nat) → Option (List Nat × List TailoredElement)
  | 0 => none
  | length + 1 =>
    let own := text.take (length + 1)
    match if own.length = length + 1 then t.find? before own else none with
    | some elements => some (own, elements)
    | none => longestMatch before text length

/-- What a match becomes by the non-starters after it that are not blocked, as in `ElementTable.extended`. -/
def extended (before own : List Nat) (elements : List TailoredElement) : (passed rest : List Nat) → List TailoredElement × List Nat
  | passed, [] => (elements, passed.reverse)
  | passed, c :: rest => match t.db.isStarter c with
    | true => (elements, passed.reverse ++ c :: rest)
    | false => match if !t.db.isBlocked passed c then t.find? before (own ++ [c]) else none with
      | some elements => extended before (own ++ [c]) elements passed rest
      | none => extended before own elements (c :: passed) rest

/-- The elements of the string at the beginning of a text, and what is left. `before` has the characters in front, the last one of them first. The longest prefix for which the
table has a string is taken, and only its strings count then. -/
def next (before : List Nat) (c : Nat) (rest : List Nat) : (length : Nat) → List TailoredElement × List Nat
  | 0 => match t.longestMatch [] (c :: rest) t.longest with
    | some (own, elements) => t.extended [] own elements [] ((c :: rest).drop own.length)
    | none => (t.implicit c, rest)
  | length + 1 =>
    let behind := (before.take (length + 1)).reverse
    match if behind.length = length + 1 then t.longestMatch behind (c :: rest) t.longest else none with
    | some (own, elements) => t.extended behind own elements [] ((c :: rest).drop own.length)
    | none => next before c rest length

/-! ## Numbers by their value -/

/-- The value of a decimal digit. -/
def digit? (c : Nat) : Option Nat := match t.db.generalCategory c, t.db.numericValue c with
  | .Nd, some value => some value.num.toNat
  | _, _ => none

/-- The digits at the beginning of a text by their values, and what is left. -/
def takeNumber : List Nat → List Nat × List Nat
  | [] => ([], [])
  | c :: rest => match t.digit? c with
    | some value => let (digits, left) := takeNumber rest; (value :: digits, left)
    | none => ([], c :: rest)

/-- A number: what all begin with, how many digits it has without the zeros in front, and these digits. So a number with more
digits is behind one with fewer, and these weights are only ever compared with those of another number. -/
def numberElements (first : TailoredElement) (digits : List Nat) : List TailoredElement :=
  let digits := digits.dropWhile (Nat.beq 0)
  first :: (digits.length :: digits).map fun n => { first with primary := first.primary + 1 + n }

/-! ## A whole text -/

/-- The elements of a text that is normalized, behind what was read of it. Every step takes a character or more, so `fuel` is
as many as there are. What a step takes is what is not left, so a mark that a contraction passed over is still to come. -/
def elementsFrom : (fuel : Nat) → (before text : List Nat) → List TailoredElement
  | 0, _, _ => []
  | _, _, [] => []
  | fuel + 1, before, c :: rest =>
    let (elements, left) := match t.numbers.map fun first => (first, t.takeNumber (c :: rest)) with
      | some (first, digits@(_ :: _), left) => (numberElements first digits, left)
      | _ => t.next before c rest t.longestPrefix
    let taken := match t.longestPrefix with
      | 0 => []
      | _ => ((c :: rest).take (rest.length + 1 - left.length)).reverse ++ before
    elements ++ elementsFrom fuel taken left

/-- The collation element array of a text. -/
def elements (text : List Nat) : List TailoredElement :=
  let normalized := t.db.normalize .nfd text
  t.elementsFrom normalized.length [] normalized

end TailoredTable

/-! ## Laws -/

/-- An element of UTS #10 in a tailoring. -/
def TailoredElement.of (e : CollationElement) : TailoredElement :=
  { isVariable := e.isVariable, primary := e.primary, secondary := e.secondary, tertiary := e.tertiary }

/-- A table of UTS #10 without anything that a tailoring adds. -/
def TailoredTable.of (t : ElementTable) : TailoredTable :=
  { db := t.db, find? := fun before string => if before.isEmpty then (t.find? string).map (·.map .of) else none, longest := t.longest,
    implicit := fun c => (t.implicit c).map .of, separator := t.separator }

theorem longestMatch_of (t : ElementTable) (text : List Nat) (length : Nat) :
    (TailoredTable.of t).longestMatch [] text length = (t.longestMatch text length).map fun (own, elements) => (own, elements.map .of) := by
  induction length with
  | zero => rfl
  | succ length ih =>
    have hf (own : List Nat) : (TailoredTable.of t).find? [] own = (t.find? own).map (·.map .of) := rfl
    rw [TailoredTable.longestMatch, ElementTable.longestMatch]
    simp only [hf, ih]
    by_cases h : (text.take (length + 1)).length = length + 1
    · rw [ite_eq_left h, ite_eq_left h]
      cases t.find? (text.take (length + 1)) <;> rfl
    · rw [ite_eq_right h, ite_eq_right h]

theorem extended_of (t : ElementTable) (rest : List Nat) : ∀ (own : List Nat) (elements : List CollationElement) (passed : List Nat),
    (TailoredTable.of t).extended [] own (elements.map .of) passed rest =
      ((t.extended own elements passed rest).1.map .of, (t.extended own elements passed rest).2) := by
  induction rest with
  | nil => intros; rfl
  | cons c rest ih =>
    intro own elements passed
    have hd : (TailoredTable.of t).db = t.db := rfl
    have hf : (TailoredTable.of t).find? [] (own ++ [c]) = (t.find? (own ++ [c])).map (·.map .of) := rfl
    rw [TailoredTable.extended, ElementTable.extended, hd, hf]
    unfold ElementTable.isUnblocked
    generalize t.db.isStarter c = s, t.db.isBlocked passed c = b, t.find? (own ++ [c]) = found
    cases s with
    | true => rfl
    | false =>
      cases b with
      | true => exact ih own elements (c :: passed)
      | false =>
        cases found with
        | none => exact ih own elements (c :: passed)
        | some found => exact ih (own ++ [c]) found passed

/-- spec 061 FR5: without prefixes and numbers a text has the elements that UTS #10 gives it. -/
theorem elements_of (t : ElementTable) (text : List Nat) : (TailoredTable.of t).elements text = (t.elements text).map .of := by
  suffices h : ∀ (fuel : Nat) (text : List Nat), (TailoredTable.of t).elementsFrom fuel [] text = (t.elementsFrom fuel text).map .of from h _ _
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro text
    cases text with
    | nil => rfl
    | cons c rest =>
      have hn : (TailoredTable.of t).next [] c rest 0 = ((t.next c rest).1.map .of, (t.next c rest).2) := by
        simp only [TailoredTable.next, ElementTable.next, longestMatch_of]
        have hl : (TailoredTable.of t).longest = t.longest := rfl
        rw [hl]
        cases t.longestMatch (c :: rest) t.longest with
        | none => rfl
        | some found => exact extended_of t _ _ _ _
      have hp : (TailoredTable.of t).longestPrefix = 0 := rfl
      have hz : (TailoredTable.of t).numbers = none := rfl
      simp only [TailoredTable.elementsFrom, ElementTable.elementsFrom, hp, hz, Option.map_none, hn, ih, List.map_append]

end Unicode.Collation
