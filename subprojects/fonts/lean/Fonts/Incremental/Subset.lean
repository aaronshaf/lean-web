import Fonts.Sfnt

/-!
# What a font covers, and what a text needs

A font subset definition says what a font or a part of it is good for: characters, layout features and a part of the design space (Incremental Font Transfer
§3.1). An entry of a patch map has one, and a text that is to be shown has one too. An entry is used when the two intersect (§4.3).
-/

namespace Fonts.Incremental

/-- Every whole number from one to another, both of them included. -/
structure Interval where
  first : Nat
  last : Nat
deriving Repr, DecidableEq, Inhabited

/-- A set of numbers as intervals in their order, no two of which touch. -/
abbrev Numbers := List Interval

namespace Numbers

/-- Intervals in the order of their beginnings, those that touch or overlap as one. -/
def joined : List Interval → Numbers
  | a :: b :: rest => if b.first ≤ a.last + 1 then joined (⟨a.first, max a.last b.last⟩ :: rest) else a :: joined (b :: rest)
  | l => l
termination_by l => l.length

/-- The set of some intervals, in any order. -/
def ofIntervals (all : List Interval) : Numbers := joined (all.mergeSort fun a b => a.first ≤ b.first)

/-- The set of some numbers. -/
def of (numbers : List Nat) : Numbers := ofIntervals (numbers.map fun n => ⟨n, n⟩)

def union (a b : Numbers) : Numbers := ofIntervals (a ++ b)

def contains (s : Numbers) (n : Nat) : Bool := s.any fun i => i.first ≤ n && n ≤ i.last

/-- What is in both sets. Of the two intervals in front the one that ends first is done with. -/
def intersection : Numbers → Numbers → Numbers
  | [], _ | _, [] => []
  | a :: as, b :: bs =>
    let rest := if a.last < b.last then intersection as (b :: bs) else intersection (a :: as) bs
    if max a.first b.first ≤ min a.last b.last then ⟨max a.first b.first, min a.last b.last⟩ :: rest else rest
termination_by a b => a.length + b.length

/-- Whether everything of one set is in the other. -/
def isWithin (a b : Numbers) : Bool := a.intersection b = a

/-- How many numbers there are. -/
def count (s : Numbers) : Nat := (s.map fun i => i.last + 1 - i.first).sum

def toList (s : Numbers) : List Nat := s.flatMap fun i => List.range' i.first (i.last + 1 - i.first)

end Numbers

/-- A part of an axis, both ends included, in the user's scale and in 1/65536 (§5.3, "Design Space Segment"). -/
structure Segment where
  tag : Tag
  first : Int
  last : Int
deriving Repr, DecidableEq, Inhabited

def Segment.intersects (a b : Segment) : Bool := a.tag = b.tag && max a.first b.first ≤ min a.last b.last

/-- A font subset definition (§3.1): "the minimum data (code points, layout features, variation axis space) that a font subset supports". -/
structure Definition where
  codePoints : Numbers := []
  features : List Tag := []
  space : List Segment := []
deriving Repr, DecidableEq, Inhabited

namespace Definition

/-- Two definitions together (§4.4, step 2). -/
def union (a b : Definition) : Definition where
  codePoints := a.codePoints.union b.codePoints
  features := a.features ++ b.features.filter (!a.features.contains ·)
  space := a.space ++ b.space.filter (!a.space.contains ·)

/-- What two definitions have in common (§4.4, step 3). -/
def intersection (a b : Definition) : Definition where
  codePoints := a.codePoints.intersection b.codePoints
  features := a.features.filter b.features.contains
  space := (a.space.flatMap fun x => (b.space.filter x.intersects).map fun y => { x with first := max x.first y.first, last := min x.last y.last }).eraseDups

/-- Whether everything of one definition is in the other. The parts of an axis can overlap, so each is looked for among the others joined. -/
def isWithin (a b : Definition) : Bool :=
  a.codePoints.isWithin b.codePoints && a.features.all b.features.contains && a.space.all fun s =>
    -- what the other one has of this axis, from the start of the part on
    let own := (b.space.filter (·.tag = s.tag)).mergeSort fun x y => x.first ≤ y.first
    let reach := own.foldl (fun (r : Option Int) x => match r with
      | none => if x.first ≤ s.first && s.first ≤ x.last then some x.last else none
      | some to => if x.first ≤ to then some (max to x.last) else r) none
    reach.any (s.last ≤ ·)

/-- "a strict subset" (§4.4, step 4). -/
def isStrictlyWithin (a b : Definition) : Bool := a.isWithin b && !b.isWithin a

/-- One line of the table in step 1 of "Check entry intersection" (§4.3): a set of an entry that is empty asks for nothing. -/
def isMet {α : Type} (entry wanted : List α) (intersects : Bool) : Bool := entry.isEmpty || (!wanted.isEmpty && intersects)

/-- Steps 1 and 2 of "Check entry intersection" (§4.3): each of the three sets by itself. -/
def intersects (entry wanted : Definition) : Bool :=
  isMet entry.codePoints wanted.codePoints (!(entry.codePoints.intersection wanted.codePoints).isEmpty) &&
    isMet entry.features wanted.features (entry.features.any wanted.features.contains) &&
    isMet entry.space wanted.space (entry.space.any fun s => wanted.space.any s.intersects)

end Definition

/-- What a font is to be extended to: a definition, or everything there is, "a special one which is considered to intersect all entries" (§4.7). -/
inductive Target where
  | some (definition : Definition)
  | everything
deriving Repr, DecidableEq, Inhabited

end Fonts.Incremental
