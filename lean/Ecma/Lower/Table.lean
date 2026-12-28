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
  | fuel + 1, (j, v) :: xs, (k, w) :: ys => match Nat.beq j k with
    | true => merge fuel ((j, v) :: xs) ys
    | false => match Nat.ble j k with
      | true => (j, v) :: merge fuel xs ((k, w) :: ys)
      | false => (k, w) :: merge fuel ((j, v) :: xs) ys

/-- Neighbours merged two by two. -/
def mergePairs : List (List (Name × α)) → List (List (Name × α))
  | xs :: ys :: rest => merge (xs.length + ys.length + 1) xs ys :: mergePairs rest
  | rest => rest

/-- All the lists merged. `rounds` bounds how often their number is halved. -/
def mergeAll : (rounds : Nat) → List (List (Name × α)) → List (Name × α)
  | 0, _ => []
  | _ + 1, [] => []
  | _ + 1, [xs] => xs
  | rounds + 1, lists => mergeAll rounds (mergePairs lists)

/-- The entries in increasing order of names, each name once. -/
def sorted (entries : List (Name × α)) : List (Name × α) :=
  mergeAll (entries.length + 1) (entries.map fun e => [e])

/-- The balanced map with these entries. Of several with the same name, the first counts. -/
def ofEntries (entries : List (Name × α)) : NameMap α := ofSorted (sorted entries)

example : (sorted [(3, 'c'), (1, 'a'), (2, 'b'), (1, 'z')]) = [(1, 'a'), (2, 'b'), (3, 'c')] := by decide

end Ecma.Notation.NameMap
