/-!
# Sets of code points

A property of the Unicode Character Database as a search tree of intervals (spec 012 FR6). The generated
tables are balanced, so a lookup among 800 intervals is ten comparisons, in compiled code and in the kernel
(spec 011 FR14).
-/

namespace EcmaEngine.Unicode

/-- A set of code points. The intervals on the left of a node come before its own, those on the right
after. -/
inductive Ranges where
  | leaf
  /-- The code points from `lo` to `hi`, both included. -/
  | node (lo hi : Nat) (left right : Ranges)

namespace Ranges

/-- Whether a code point is in the set. -/
def contains : Ranges → Nat → Bool
  | leaf, _ => false
  | node lo hi l r, cp => match Nat.blt cp lo with
    | true => l.contains cp
    | false => match Nat.ble cp hi with
      | true => true
      | false => r.contains cp

/-- Whether every interval lies between the bounds and on its side of those above it, without touching the
next: `contains` then finds every code point of every interval. -/
def ordered : Ranges → (lo hi : Nat) → Bool
  | leaf, _, _ => true
  | node a b l r, lo, hi => Nat.ble lo a && Nat.ble a b && Nat.ble b hi &&
      l.ordered lo (a - 1) && r.ordered (b + 1) hi

end Ranges

end EcmaEngine.Unicode
