import Unicode.Collation.Keys

/-!
# Searching and matching

UTS #10, §11: where a text has a part that is equal to a pattern for a collator. As it ignores some characters, a pattern can
be found in several places that overlap, and the definitions here say which of them is meant. They look at every part of a
text and say what a search finds, and not how to find it quickly.

The definitions say in this project's words what the ones with these numbers ask for.
-/

namespace Unicode.Collation

/-- DS1: the part of a text between two offsets. -/
def between (text : List Nat) (start stop : Nat) : List Nat := (text.take stop).drop start

/-- DS1a, a condition for the offsets at which a match may begin and end: that a cluster or a word begins there, for
example. It is about an offset in a text, so it holds for the pattern as for what is searched. -/
abbrev Boundary := (text : List Nat) → (offset : Nat) → Bool

/-- A place in a text: from an offset to another one. -/
structure Place where
  start : Nat
  stop : Nat
deriving Repr, DecidableEq, Inhabited

variable (c : Collator) (isBoundary : Boundary) (pattern text : List Nat)

/-- DS2, a match: the pattern and the part of the text at a place have the same sort key, and both offsets meet the condition.
It is complete for clusters (DS3a) when the condition is one that only holds where a cluster begins. -/
def isMatch (p : Place) : Bool :=
  Nat.ble p.start p.stop && Nat.ble p.stop text.length && isBoundary text p.start && isBoundary text p.stop &&
    c.compare pattern (between text p.start p.stop) == .eq

/-- DS3, a canonical match: the pattern has a match in some text that is canonically equivalent to the part at a place. The condition holds for the offsets in that
text. -/
def IsCanonicalMatch (p : Place) : Prop :=
  ∃ other q, c.table.db.areEquivalent false other (between text p.start p.stop) = true ∧
    isMatch c isBoundary pattern other q = true

/-- Every place in a text, by its beginning and then by its end. -/
def places : List Place :=
  (List.range (text.length + 1)).flatMap fun start =>
    (List.range (text.length + 1 - start)).map fun length => ⟨start, start + length⟩

def allMatches : List Place := (places text).filter (isMatch c isBoundary pattern text)

/-- Whether a place is inside of another one, and not all of it. -/
def Place.isInside (p q : Place) : Bool := Nat.ble q.start p.start && Nat.ble p.stop q.stop && p != q

/-- DS4, a minimal match: no other one is inside of it. -/
def isMinimalMatch (p : Place) : Bool :=
  isMatch c isBoundary pattern text p && !(allMatches c isBoundary pattern text).any (·.isInside p)

/-- DS4b, a maximal match: it is inside of no other one. -/
def isMaximalMatch (p : Place) : Bool :=
  isMatch c isBoundary pattern text p && !(allMatches c isBoundary pattern text).any p.isInside

/-- DS4a, its second step: the part of a pattern that counts, a match in the pattern itself, so its offsets meet the condition, too. As much as can be is left out in
front of it, and then behind it. In front nothing is left out where the condition does not hold at the end of the pattern. -/
def minimalPattern : Place :=
  let isSame (start stop : Nat) : Bool := isMatch c isBoundary pattern pattern ⟨start, stop⟩
  let start := ((List.range (pattern.length + 1)).reverse.find? (isSame · pattern.length)).getD 0
  let length := ((List.range (pattern.length + 1 - start)).find? fun length => isSame start (start + length)).getD (pattern.length - start)
  ⟨start, start + length⟩

/-- DS4a, the medial match around a minimal one: what stands in front of that one and behind it belongs to the match as far as the pattern has the same there,
up to canonical equivalence. What comes is a match itself, so its offsets meet the condition, too.

The end is the one that figure 5 shows. The fourth step as it is printed compares an empty text with an empty one, and every medial match would go to the end of
the text (`docs/open-points.md`). -/
def medialMatch (minimal : Place) : Place :=
  let own := minimalPattern c isBoundary pattern
  let isEquivalent (p q : Place) : Bool :=
    c.table.db.areEquivalent false (between text p.start p.stop) (between pattern q.start q.stop)
  let start := ((List.range (minimal.start + 1)).find? fun start =>
    isMatch c isBoundary pattern text ⟨start, minimal.stop⟩ &&
      (List.range (own.start + 1)).any fun from' => isEquivalent ⟨start, minimal.start⟩ ⟨from', own.start⟩).getD minimal.start
  let more := ((List.range (text.length + 1 - minimal.stop)).reverse.find? fun more =>
    isMatch c isBoundary pattern text ⟨start, minimal.stop + more⟩ &&
      (List.range (pattern.length + 1 - own.stop)).any fun length =>
        isEquivalent ⟨minimal.stop, minimal.stop + more⟩ ⟨own.stop, own.stop + length⟩).getD 0
  ⟨start, minimal.stop + more⟩

/-- The kinds of matches, one of which a search has to choose. -/
inductive MatchKind where
  | minimal
  | medial
  | maximal
deriving Repr, DecidableEq, Inhabited

/-- The matches of a kind. -/
def matchesOf : MatchKind → List Place
  | .minimal => (places text).filter (isMinimalMatch c isBoundary pattern text)
  | .medial => ((places text).filter (isMinimalMatch c isBoundary pattern text)).map (medialMatch c isBoundary pattern text)
  | .maximal => (places text).filter (isMaximalMatch c isBoundary pattern text)

/-- DS6, the first match from an offset on. -/
def nextMatch (kind : MatchKind) (from' : Nat) : Option Place :=
  ((matchesOf c isBoundary pattern text kind).filter (from' ≤ ·.start)).foldl (init := none) fun best p =>
    if best.all (p.start < ·.start) then some p else best

/-- DS7, the last match that begins at an offset or before it. -/
def previousMatch (kind : MatchKind) (from' : Nat) : Option Place :=
  ((matchesOf c isBoundary pattern text kind).filter (·.start ≤ from')).foldl (init := none) fun best p =>
    if best.all (·.start ≤ p.start) then some p else best

/-! ## Each kind is one of matches -/

variable {c isBoundary pattern text}

/-- What is so of the default and of all that a search can find is so of what comes. -/
theorem of_find? {α : Type} {all : List α} {p : α → Bool} {default : α} {P : α → Prop} (hd : P default) (h : ∀ x ∈ all, p x = true → P x) :
    P ((all.find? p).getD default) := by
  cases hf : all.find? p with
  | none => exact hd
  | some x => exact h x (List.mem_of_find?_eq_some hf) (List.find?_some hf)

/-- spec 061 FR5: the medial match around a match is a match, so the pattern has the same sort key and both offsets meet the condition, and the other one is
inside of it. -/
theorem medialMatch_spec {p : Place} (h : isMatch c isBoundary pattern text p = true) :
    let q := medialMatch c isBoundary pattern text p
    isMatch c isBoundary pattern text q = true ∧ q.start ≤ p.start ∧ p.stop ≤ q.stop := by
  have first := of_find? (P := fun start => isMatch c isBoundary pattern text ⟨start, p.stop⟩ = true ∧ start ≤ p.start)
    (all := List.range (p.start + 1))
    (p := fun start => isMatch c isBoundary pattern text ⟨start, p.stop⟩ &&
      (List.range ((minimalPattern c isBoundary pattern).start + 1)).any fun from' =>
        c.table.db.areEquivalent false (between text start p.start) (between pattern from' (minimalPattern c isBoundary pattern).start))
    ⟨h, Nat.le_refl _⟩ fun start hs hp => ⟨(Bool.and_eq_true_iff.1 hp).1, Nat.le_of_lt_succ (List.mem_range.1 hs)⟩
  refine ⟨?_, first.2, Nat.le_add_right _ _⟩
  exact of_find? (P := fun more => isMatch c isBoundary pattern text ⟨_, p.stop + more⟩ = true) first.1 fun more _ hp =>
    (Bool.and_eq_true_iff.1 hp).1

/-- spec 061 FR5: whatever kind of matches a search looks for, what it finds are matches (DS2). -/
theorem isMatch_of_mem_matchesOf {kind : MatchKind} {p : Place} (h : p ∈ matchesOf c isBoundary pattern text kind) :
    isMatch c isBoundary pattern text p = true := by
  have of_minimal {q : Place} (hq : q ∈ (places text).filter (isMinimalMatch c isBoundary pattern text)) :
      isMatch c isBoundary pattern text q = true := (Bool.and_eq_true_iff.1 (List.mem_filter.1 hq).2).1
  cases kind with
  | minimal => exact of_minimal h
  | medial =>
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
    exact (medialMatch_spec (of_minimal hq)).1
  | maximal => exact (Bool.and_eq_true_iff.1 (List.mem_filter.1 h).2).1

end Unicode.Collation
