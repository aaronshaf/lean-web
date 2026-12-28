/-!
# Many items in few numbers

Some standards print tables of thousands of bytes. As a list they would be thousands of terms, and to get to the last one the
kernel would have to go through all the others. Here a number holds sixteen items, and a tree leads to each number.
-/

namespace Compression

/-- Items of the same size that a program has from the beginning. -/
inductive Packed where
  /-- Up to sixteen items in a number, the first one lowest. -/
  | leaf (items : Nat)
  /-- `size` items on the left, and the others on the right. -/
  | node (size : Nat) (left right : Packed)

namespace Packed

/-- The number that has the item `i`, and its place in there. -/
def find : Packed → (i : Nat) → Nat × Nat
  | leaf items, i => (items, i)
  | node size left right, i => if i < size then left.find i else right.find (i - size)

/-- The `count` lowest bytes of a number, the lowest one first. -/
def bytes : (count : Nat) → (n : Nat) → List UInt8
  | 0, _ => []
  | count + 1, n => n.toUInt8 :: bytes count (n >>> 8)

/-- The item `i`, when each has `length` bytes. -/
def get (t : Packed) (length i : Nat) : List UInt8 :=
  let (items, i) := t.find i
  bytes length ((items >>> (8 * length * i)) &&& (1 <<< (8 * length) - 1))

end Packed

end Compression
