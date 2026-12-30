import Raster.Layout

/-!
# Data in sub-blocks (GIF89a §15, §16)

Data of any length stand in pieces of at most 255 bytes, each behind a byte with its size. A size of 0 ends them.
-/

namespace Images.Gif

open Raster

/-- A sub-block: its size, and so many bytes (§15). -/
def subBlock : Layout .own ByteArray := .counted (.number 1) .bytes (·.size) fun _ _ h => of_decide_eq_true h

/-- Sub-blocks up to the one without data (§16). None of them is empty, for that would be the end. -/
def subBlocks : Layout .own (Array ByteArray) := .upTo 0 subBlock

/-- What the sub-blocks have together. -/
def joined (blocks : Array ByteArray) : ByteArray := blocks.foldl (· ++ ·) .empty

/-- Data as sub-blocks: all as large as they can be but the last one. -/
def packed (data : ByteArray) : Array ByteArray := .ofFn fun i : Fin ((data.size + 254) / 255) => data.extract (255 * i.val) (255 * (i.val + 1))

/-- The sub-blocks that are there from byte `i` on when their end is not: the last one with the bytes that it still has. -/
def partialBlocks (data : ByteArray) (i : Nat) : Array ByteArray := go (data.size - i) i #[]
where
  go : Nat → Nat → Array ByteArray → Array ByteArray
    | 0, _, out => out
    | more + 1, i, out =>
      let size := (data[i]?.getD 0).toNat
      if data.size ≤ i || size = 0 then out else go (more - size) (i + 1 + size) (out.push (data.extract (i + 1) (i + 1 + size)))

end Images.Gif
