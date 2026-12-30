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
example. -/
abbrev Boundary := Nat → Bool

/-- A place in a text: from an offset to another one. -/
structure Place where
  start : Nat
  stop : Nat
deriving Repr, DecidableEq, Inhabited

variable (c : Collator) (isBoundary : Boundary) (pattern text : List Nat)

/-- DS2, a match: the pattern and the part of the text at a place have the same sort key, and both offsets meet the condition.
It is complete for clusters (DS3a) when the condition is one that only holds where a cluster begins. -/
def isMatch (p : Place) : Bool :=
  Nat.ble p.start p.stop && Nat.ble p.stop text.length && isBoundary p.start && isBoundary p.stop &&
    c.compare pattern (between text p.start p.stop) == .eq

/-- DS3, a canonical match: the pattern has a match in some text that is canonically equivalent to the part at a place. -/
def IsCanonicalMatch (p : Place) : Prop :=
  ∃ other q, c.table.db.areEquivalent false other (between text p.start p.stop) = true ∧
    isMatch c (fun _ => true) pattern other q = true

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

/-- The kinds of matches, one of which a search has to choose. The medial ones (DS4a) are still to come. -/
inductive MatchKind where
  | minimal
  | maximal
deriving Repr, DecidableEq, Inhabited

/-- The matches of a kind. -/
def matchesOf : MatchKind → List Place
  | .minimal => (places text).filter (isMinimalMatch c isBoundary pattern text)
  | .maximal => (places text).filter (isMaximalMatch c isBoundary pattern text)

/-- DS6, the first match from an offset on. -/
def nextMatch (kind : MatchKind) (from' : Nat) : Option Place :=
  ((matchesOf c isBoundary pattern text kind).filter (from' ≤ ·.start)).foldl (init := none) fun best p =>
    if best.all (p.start < ·.start) then some p else best

/-- DS7, the last match that begins at an offset or before it. -/
def previousMatch (kind : MatchKind) (from' : Nat) : Option Place :=
  ((matchesOf c isBoundary pattern text kind).filter (·.start ≤ from')).foldl (init := none) fun best p =>
    if best.all (·.start ≤ p.start) then some p else best

end Unicode.Collation
