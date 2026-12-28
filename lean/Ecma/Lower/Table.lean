import Ecma.Notation.NameMap

/-!
# Making tables

What lowering needs of `NameMap` beside looking names up: a function on every value, and the balanced map of
entries in any order. By structural recursion, so the kernel can lower a program (spec 011 FR14).
-/

namespace Ecma.Notation.NameMap

variable {α β : Type}

/-- The map with each value replaced by a function of its name and itself. -/
def mapWith (f : Name → α → β) : NameMap α → NameMap β
  | leaf => leaf
  | node k v l r => node k (f k v) (l.mapWith f) (r.mapWith f)

/-- Two lists in increasing order of names, as one; a name both have is kept once, with the first one's
value. `fuel` bounds the sum of their lengths. -/
def merge : (fuel : Nat) → List (Name × α) → List (Name × α) → List (Name × α)
  | 0, _, _ => []
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, (j, v) :: xs, (k, w) :: ys => match Nat.blt j k with
    | true => (j, v) :: merge fuel xs ((k, w) :: ys)
    | false => match Nat.beq j k with
      | true => merge fuel ((j, v) :: xs) ys
      | false => (k, w) :: merge fuel ((j, v) :: xs) ys

/-- Neighbours merged two by two. `fuel` bounds the length of all lists together. -/
def mergePairs (fuel : Nat) : List (List (Name × α)) → List (List (Name × α))
  | xs :: ys :: rest => merge fuel xs ys :: mergePairs fuel rest
  | rest => rest

/-- All the lists merged. `rounds` bounds how often their number is halved. -/
def mergeAll (fuel : Nat) : (rounds : Nat) → List (List (Name × α)) → List (Name × α)
  | 0, _ => []
  | _ + 1, [] => []
  | _ + 1, [xs] => xs
  | rounds + 1, lists => mergeAll fuel rounds (mergePairs fuel lists)

/-- A list cut where it stops increasing. The first part starts with the entries of `run`, the last one first, and
`last` is the name of its last one. -/
def runsAfter : List (Name × α) → (last : Name) → (run : List (Name × α)) → List (List (Name × α))
  | [], _, run => [run.reverse]
  | (k, v) :: rest, last, run => match Nat.blt last k with
    | true => runsAfter rest k ((k, v) :: run)
    | false => run.reverse :: runsAfter rest k [(k, v)]

/-- The entries in increasing order of names, each name once. The kernel does this for the whole of a standard (spec 011
FR14), so entries that are in order already stay together, and the last of these runs is merged only once: that is where a
long one belongs. -/
def sorted (entries : List (Name × α)) : List (Name × α) :=
  match entries with
  | [] => []
  | (k, v) :: rest =>
    let n := entries.length + 1
    match (runsAfter rest k [(k, v)]).reverse with
    | [] => []
    | last :: runs => merge n (mergeAll n n runs.reverse) last

/-- The balanced map with these entries. Of several with the same name, the first counts. -/
def ofEntries (entries : List (Name × α)) : NameMap α := ofSorted (sorted entries)

example : (sorted [(3, 'c'), (1, 'a'), (2, 'b'), (1, 'z')]) = [(1, 'a'), (2, 'b'), (3, 'c')] := by decide

example : sorted ([5, 6, 1, 2, 3, 3, 9, 4, 0].map fun k => (k, k)) = [0, 1, 2, 3, 4, 5, 6, 9].map fun k => (k, k) := by
  decide

end Ecma.Notation.NameMap
