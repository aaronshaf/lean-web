import Fonts.Gen.Incremental
import Fonts.Incremental.Subset

/-!
# Sparse bit sets

A set of characters as a tree: each node says which of its children have members, and one that says of none stands for all of them (Incremental Font Transfer
§5.3.3).
-/

namespace Fonts.Incremental.BitSet

/-- The largest character (§5.3.3, step 7 of the decoding). -/
def last : Nat := 0x10FFFF

/-- The numbers of an interval that are characters. -/
def charactersOf (first count : Nat) : List Interval := if last < first ∨ count = 0 then [] else [⟨first, min last (first + count - 1)⟩]

/-- The next `count` bits, the least significant one of each byte first (step 6), as a number whose lowest bit is the first of them. -/
def bits (b : Bytes) (at_ count : Nat) : Read Nat :=
  (List.range count).foldlM (init := 0) fun n k => do
    if b.size * 8 ≤ at_ + k then throw "a set of characters that ends inside of its tree"
    return if (← b.u8 ((at_ + k) / 8)).testBit ((at_ + k) % 8) then n + 2 ^ k else n

/-- One level of the tree after the other: the nodes in the queue are always those of one level, each by the first number of its interval (steps 8 to 13).
`left` is how many levels are to come, this one included.

"If all bits v1 through vB are 0, then insert all integers in the interval […] Go to step 5" (step 11): step 5 empties the set, and what is meant is step 8, which goes on with
the next node (`docs/spec-issues/incremental-fonts-full-intervals.md`). -/
def levels (b : Bytes) (branch bias : Nat) : (left : Nat) → (nodes : List Nat) → (at_ : Nat) → List Interval → Read (List Interval × Nat)
  | 0, _, at_, found => return (found, at_)
  | left + 1, nodes, at_, found => do
    let width := branch ^ left
    let (next, at_, found) ← nodes.foldlM (init := (([] : List Nat), at_, found)) fun (next, at_, found) start => do
      let node ← bits b at_ branch
      let at_ := at_ + branch
      -- all of the interval (step 11)
      if node = 0 then return (next, at_, charactersOf (start + bias) (width * branch) ++ found)
      let children := (List.range branch).filter node.testBit
      if left = 0 then return (next, at_, children.flatMap (fun i => charactersOf (start + bias + i) 1) ++ found)
      else return ((children.map fun i => start + i * width).reverse ++ next, at_, found)
    levels b branch bias left next.reverse at_ found

/-- "Decoding sparse bit set treeData" (§5.3.3): the set, and how many bytes it takes. The bits of the last byte that no node has say nothing. -/
def decode (b : Bytes) (bias : Nat) : Read (Numbers × Nat) := do
  let header ← b.u8 0
  let height := header / 4 % 32
  let some (branch, most) := branches[header % 4]? | throw "a tree of characters without a branch factor"
  if most < height then throw "a tree of characters that is too high"
  if height = 0 then return ([], 1)
  let (found, at_) ← levels b branch bias height [0] 8 []
  return (.ofIntervals found, (at_ + 7) / 8)

/-! ## Writing one -/

/-- The nodes of a tree for a set, level by level, each as a number of `branch` bits: 0 for one whose interval is all in the set. -/
def nodesOf (s : Numbers) (branch : Nat) : (left : Nat) → (nodes : List Nat) → List Nat
  | 0, _ => []
  | left + 1, nodes =>
    let width := branch ^ left
    let has (first count : Nat) : Bool := s.any fun i => i.first < first + count && first ≤ i.last
    let isFull (first count : Nat) : Bool := s.any fun i => i.first ≤ first && first + count ≤ i.last + 1
    let own := nodes.map fun start => if isFull start (width * branch) then (0, []) else
      let children := (List.range branch).filter fun i => has (start + i * width) width
      ((children.map (2 ^ ·)).sum, children.map fun i => start + i * width)
    own.map (·.1) ++ nodesOf s branch left (own.flatMap (·.2))

/-- The bytes of some bits, the first one lowest. -/
def pack (bits : List Bool) : ByteArray :=
  ((List.range ((bits.length + 7) / 8)).map fun k => UInt8.ofNat (((List.range 8).map fun i => if bits.getD (8 * k + i) false then 2 ^ i else 0).sum)).toByteArray

/-- A set as a tree with four children for each node, which "has been shown to give the smallest encodings for most unicode code point sets", or with another
number of them (0 to 3, by the table of branch factors). -/
def encode (s : Numbers) (kind : Nat := 1) : ByteArray :=
  let (branch, most) := branches.getD kind (4, 16)
  let top := (s.map (·.last)).foldl max 0
  let height := if s.isEmpty then 0 else ((List.range (most + 1)).find? fun h => 0 < h && top < branch ^ h).getD most
  let header := (List.range 8).map fun i => (kind + 4 * height).testBit i
  pack (header ++ (nodesOf s branch height [0]).flatMap fun n => (List.range branch).map n.testBit)

end Fonts.Incremental.BitSet
