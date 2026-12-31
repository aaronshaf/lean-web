import Ecma.Notation.Name

/-!
# Reading and changing short texts

`String.replace`, `String.contains`, `String.toNat?`, `String.toInt?` and `String.foldl` of Lean's library rest on a definition that is `partial`, and none may stand under a theorem (spec 005 FR6). Theorems of `Intl` are
about data that were read, and what they are about reads and changes texts by these, which are total. Here is what each of them does, for every text.
-/

namespace Intl

/-! ## A part of a text -/

/-- Whether some characters stand somewhere in others. -/
def isWithin (part : List Char) : List Char → Bool
  | [] => part.isEmpty
  | c :: rest => part.isPrefixOf (c :: rest) || isWithin part rest

theorem isWithin_iff {part : List Char} : ∀ {s : List Char}, isWithin part s = true ↔ ∃ before after, s = before ++ part ++ after
  | [] => by simp [isWithin, eq_comm (a := ([] : List Char))]
  | c :: rest => by
    rw [isWithin, Bool.or_eq_true, List.isPrefixOf_iff_prefix, isWithin_iff]
    constructor
    · rintro (⟨after, h⟩ | ⟨before, after, h⟩)
      · exact ⟨[], after, by simpa using h.symm⟩
      · exact ⟨c :: before, after, by simp [h]⟩
    · rintro ⟨before, after, h⟩
      cases before with
      | nil => exact .inl ⟨after, by simpa using h.symm⟩
      | cons d before =>
        rw [List.cons_append, List.cons_append, List.cons.injEq] at h
        exact .inr ⟨before, after, h.2⟩

/-- Whether a text has another one in it. -/
def contains (s part : String) : Bool := isWithin part.toList s.toList

/-- The characters before the first place of some others, and those behind it. -/
def cut (part : List Char) : List Char → Option (List Char × List Char)
  | [] => none
  | c :: rest => if part.isPrefixOf (c :: rest) then some ([], (c :: rest).drop part.length)
    else (cut part rest).map fun (before, after) => (c :: before, after)

/-- spec 017 FR3: what is cut is the whole text, with the part between the two pieces. -/
theorem cut_eq_some {part : List Char} : ∀ {s before after : List Char}, cut part s = some (before, after) → s = before ++ part ++ after
  | [], _, _, h => by simp [cut] at h
  | c :: rest, before, after, h => by
    rw [cut] at h
    split at h
    · next hp =>
      obtain ⟨tail, ht⟩ := List.isPrefixOf_iff_prefix.mp hp
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [← ht]
      simp
    · obtain ⟨⟨before', after'⟩, hc, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      simp [cut_eq_some hc]

/-- spec 017 FR3: only a text that doesn't have the part is not cut. -/
theorem cut_eq_none {part : List Char} (hp : part ≠ []) : ∀ {s : List Char}, cut part s = none ↔ isWithin part s = false
  | [] => by cases part <;> simp_all [cut, isWithin]
  | c :: rest => by
    rw [cut, isWithin]
    split
    · next h => simp [h]
    · next h => simp [h, cut_eq_none hp]

/-- What is behind a part is shorter than the whole. -/
theorem length_of_cut {part s before after : List Char} (hp : part ≠ []) (h : cut part s = some (before, after)) : after.length < s.length := by
  have := congrArg List.length (cut_eq_some h)
  have := List.length_pos_iff.mpr hp
  simp only [List.length_append] at *
  omega

/-- Characters with others in each place where a part stands, from the left; what was put there is not looked at again. -/
def replaceIn (part other s : List Char) : List Char :=
  if hp : part = [] then s
  else match h : cut part s with
    | none => s
    | some (before, after) =>
      have := length_of_cut hp h
      before ++ other ++ replaceIn part other after
termination_by s.length

/-- A text with another one in each place where a part of it stands. -/
def replaceAll (s part other : String) : String := String.ofList (replaceIn part.toList other.toList s.toList)

/-- spec 017 FR3: a text without the part is as it was. -/
theorem replaceIn_of_not_within {part other s : List Char} (h : isWithin part s = false) : replaceIn part other s = s := by
  rw [replaceIn]
  split
  · rfl
  · next hp => split
               · rfl
               · next hc => rw [(cut_eq_none hp).mpr h] at hc; cases hc

/-- spec 017 FR3: the first place is taken by the other text, and what is behind it is changed in the same way. -/
theorem replaceIn_of_cut {part other s before after : List Char} (hp : part ≠ []) (h : cut part s = some (before, after)) :
    replaceIn part other s = before ++ other ++ replaceIn part other after := by
  rw [replaceIn, dite_eq_right hp]
  split
  · next hc => rw [h] at hc; cases hc
  · next hc => rw [h] at hc; cases hc; rfl

/-- Characters with texts in the places `{0}`, `{1}` and so on, all at once: what was put into one is not looked at again. A place that no text is for stays as it is. -/
def fillIn (texts : List String) : List Char → List Char
  | '{' :: digit :: '}' :: rest => match if digit.isDigit then texts[digit.toNat - '0'.toNat]? else none with
    | some text => text.toList ++ fillIn texts rest
    | none => '{' :: fillIn texts (digit :: '}' :: rest)
  | c :: rest => c :: fillIn texts rest
  | [] => []

/-- A pattern of the locale data with texts in its places. -/
def filled (pattern : String) (texts : List String) : String := String.ofList (fillIn texts pattern.toList)

/-- spec 017 FR3: a text that looks like a place stays what it is in the place of another. -/
theorem filled_at_once : filled "{0}, {1} {2}" ["{1}", "{2}{0}", "a"] = "{1}, {2}{0} a" ∧ filled "{1} ({0}) {3} {x}" ["a", "{0}"] = "{0} (a) {3} {x}" := by decide

/-! ## Numbers -/

/-- One more digit of a number that is read from the left. -/
def withDigit (n : Option Nat) (c : Char) : Option Nat := n.bind fun n => if c.isDigit then some (10 * n + (c.toNat - '0'.toNat)) else none

/-- A number in decimal digits, and nothing else: `String.toNat?` takes `1_000`, too. -/
def readNumber (s : String) : Option Nat := if s.toList.isEmpty then none else s.toList.foldl withDigit (some 0)

/-- The same with a minus sign in front, or without one. -/
def readInteger (s : String) : Option Int := match s.toList with
  | '-' :: digits => (readNumber (String.ofList digits)).map fun n => -(Int.ofNat n)
  | _ => (readNumber s).map Int.ofNat

theorem foldl_withDigit : ∀ (cs : List Char) (n : Nat), (∀ c ∈ cs, c.isDigit = true) → cs.foldl withDigit (some n) = some (Nat.ofDigitChars 10 cs n)
  | [], n, _ => by simp [Nat.ofDigitChars_eq_foldl]
  | c :: cs, n, h => by
    have hc := h c (.head _)
    rw [List.foldl_cons, show withDigit (some n) c = some (10 * n + (c.toNat - '0'.toNat)) by simp [withDigit, hc], foldl_withDigit cs _ fun d hd => h d (.tail _ hd)]
    simp [Nat.ofDigitChars_eq_foldl]

/-- spec 017 FR3: every number is read back from its digits. -/
theorem readNumber_toString (n : Nat) : readNumber (toString n) = some n := by
  have hs : (toString n).toList = Nat.toDigits 10 n := Nat.toList_repr
  have hne : (Nat.toDigits 10 n).isEmpty = false := by simp
  rw [readNumber, hs, hne, ite_eq_right (by decide), foldl_withDigit _ _ fun c hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc, Nat.ofDigitChars_ten_toDigits]

/-! ## Names -/

/-- The number of a name of the specification, by its characters. `Ecma.Name.ofString` says it for the elaborator, and rests on the same definition of the library. -/
def nameOf (s : String) : Ecma.Name := s.toList.foldl (fun n c => n * 256 + c.toNat % 256) 0

/-- spec 010 FR4: the name that a text has while the machine runs is the one that is written in Lean. -/
theorem nameOf_written : nameOf "Value" = n%"Value" ∧ nameOf "" = n%"" ∧ nameOf "relativeTime-short" = n%"relativeTime-short" := by decide

/-! ## Beside the library's -/

/-- spec 017 FR3: they say what the library says, but for a number with `_` in it. -/
def sayWhatTheLibrarySays : Bool :=
  [("a-b-c", "-", "_"), ("{0} {1}", "{0}", "{1}"), ("aaa", "aa", "b"), ("", "a", "b"), ("abc", "d", "e"), ("''", "'", "''"), ("a", "a", ""), ("xaxa", "xa", "x"), ("é¤¤é", "¤¤", "EUR")].all
      (fun (s, part, other) => replaceAll s part other == s.replace part other) &&
    ["0", "7", "007", "1234567890123456789012", "", "a", "1a", "-1", " 1", "1.5", "٣"].all (fun s => readNumber s == s.toNat?) &&
    ["0", "-0", "-12", "12", "", "-", "+1", "1-", "--1"].all (fun s => readInteger s == s.toInt?) && readNumber "1_000" == none && "1_000".toNat? == some 1000

#guard sayWhatTheLibrarySays

end Intl
