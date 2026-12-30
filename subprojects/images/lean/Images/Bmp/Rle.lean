/-!
# Compressed pixels of a bitmap (Microsoft's page on bitmap compression)

`BI_RLE8` and `BI_RLE4` have the same form for indices with 8 and with 4 bits: pairs of bytes, of which the first one says how many pixels follow with what the second one has, or is 0 for something else. `steps` says what the bytes
mean, one step after the other, and `Step.bytes` writes one.
-/

namespace Images.Bmp

/-- What compressed bytes say. -/
inductive Step where
  /-- These indices for the next pixels of the row. -/
  | pixels (indices : List Nat)
  /-- The next pixel is so many columns further to the right, and so many rows further on in the order in which the rows come. -/
  | move (right up : Nat)
  | endOfLine
  | endOfBitmap
deriving Repr, DecidableEq, Inhabited

/-- How many bits an index has. -/
inductive Depth where
  | four
  | eight
deriving Repr, DecidableEq, Inhabited

/-- The two indices of a byte with 4 bits each: the higher bits are for the first pixel. -/
def nibbles (b : UInt8) : Nat × Nat := ((b >>> 4).toNat, (b &&& 15).toNat)

/-- So many indices of a run: always the one of the byte with 8 bits, and its two in turn with 4 bits. -/
def Depth.run (depth : Depth) (count : Nat) (b : UInt8) : List Nat := match depth with
  | .eight => List.replicate count b.toNat
  | .four => (List.range count).map fun i => if i % 2 = 0 then (nibbles b).1 else (nibbles b).2

/-- So many indices one after the other, from byte `i` on. -/
def Depth.literal (depth : Depth) (data : ByteArray) (i count : Nat) : List Nat := (List.range count).map fun k => match depth with
  | .eight => (data[i + k]?.getD 0).toNat
  | .four => let pair := nibbles (data[i + k / 2]?.getD 0); if k % 2 = 0 then pair.1 else pair.2

/-- How many bytes so many indices have as they are, without what fills them up to a word. -/
def Depth.size (depth : Depth) (count : Nat) : Nat := match depth with
  | .eight => count
  | .four => (count + 1) / 2

/-- The step at byte `i`, and where the next one begins; none where the bytes end before it does. A 0 and what is behind it: 0 ends the line, 1 the bitmap, 2 has two more bytes, which move on, and every other number says how many
indices follow as they are, up to a whole word of two bytes. -/
def step? (depth : Depth) (data : ByteArray) (i : Nat) : Option (Step × Nat) := do
  let count ← data[i]?
  let value ← data[i + 1]?
  if count ≠ 0 then return (.pixels (depth.run count.toNat value), i + 2)
  match value with
  | 0 => return (.endOfLine, i + 2)
  | 1 => return (.endOfBitmap, i + 2)
  | 2 => return (.move (← data[i + 2]?).toNat (← data[i + 3]?).toNat, i + 4)
  | _ =>
    let size := depth.size value.toNat
    guard (i + 2 + size ≤ data.size)
    return (.pixels (depth.literal data (i + 2) value.toNat), i + 2 + (size + 1) / 2 * 2)

/-- All steps up to the end of the bitmap, and whether it has one: the bytes can end before it. -/
def steps (depth : Depth) (data : ByteArray) : (fuel i : Nat) → (out : Array Step) → Array Step × Bool
  | 0, _, out => (out, false)
  | fuel + 1, i, out => match step? depth data i with
    | none => (out, false)
    | some (.endOfBitmap, _) => (out.push .endOfBitmap, true)
    | some (own, i) => steps depth data fuel i (out.push own)

/-- Where the steps from byte `i` on end: behind the one that ends the bitmap, or with the bytes. -/
def stepsEnd (depth : Depth) (data : ByteArray) : (fuel i : Nat) → Nat
  | 0, i => i
  | fuel + 1, i => match step? depth data i with
    | none => data.size
    | some (.endOfBitmap, i) => i
    | some (_, i) => stepsEnd depth data fuel i

/-! ## Writing -/

/-- Two indices in a byte. -/
def nibble (first second : Nat) : UInt8 := (first % 16 * 16 + second % 16).toUInt8

/-- Indices as they are, filled up to a word with zeros. -/
def Depth.whole (depth : Depth) (indices : List Nat) : ByteArray :=
  let bytes : List UInt8 := match depth with
    | .eight => indices.map (·.toUInt8)
    | .four => (List.range ((indices.length + 1) / 2)).map fun i => nibble (indices.getD (2 * i) 0) (indices.getD (2 * i + 1) 0)
  ⟨(bytes ++ if bytes.length % 2 = 1 then [0] else []).toArray⟩

/-- The bytes of a step. Up to 255 indices that a run can say are one, and others stand as they are, which takes three at least; fewer than these are runs of one or two. -/
def Step.bytes (depth : Depth) : Step → ByteArray
  | .endOfLine => ⟨#[0, 0]⟩
  | .endOfBitmap => ⟨#[0, 1]⟩
  | .move right up => ⟨#[0, 2, right.toUInt8, up.toUInt8]⟩
  | .pixels indices =>
    let count := indices.length
    let first := indices.headD 0
    let pair : UInt8 := match depth with
      | .eight => first.toUInt8
      | .four => nibble first (indices.getD 1 0)
    if indices = depth.run count pair then ⟨#[count.toUInt8, pair]⟩
    else if 3 ≤ count then ⟨#[0, count.toUInt8]⟩ ++ depth.whole indices
    else indices.foldl (fun out index => (out.push 1).push (match depth with | .eight => index.toUInt8 | .four => nibble index 0)) .empty

/-- How many of the first indices are one run. -/
def runLength (depth : Depth) (indices : List Nat) : Nat := match depth with
  | .eight => (indices.takeWhile (· = indices.headD 0)).length
  | .four => ((indices.zipIdx).takeWhile fun (index, i) => index = if i % 2 = 0 then indices.headD 0 else indices.getD 1 0).length

/-- The steps for a row of indices: a run where four pixels or more are one, and between these the indices as they are, 255 at most in each. -/
def stepsOf (depth : Depth) : (fuel : Nat) → (indices waiting : List Nat) → (out : Array Step) → Array Step
  | 0, _, _, out => out
  | fuel + 1, indices, waiting, out =>
    let done (out : Array Step) : Array Step := if waiting.isEmpty then out else out.push (.pixels waiting.reverse)
    match indices with
    | [] => done out
    | index :: rest =>
      let count := min 255 (runLength depth indices)
      if 4 ≤ count then stepsOf depth fuel (indices.drop count) [] ((done out).push (.pixels (indices.take count)))
      else if waiting.length = 255 then stepsOf depth fuel indices [] (done out)
      else stepsOf depth fuel rest (index :: waiting) out

/-- Rows of indices, in the order in which they stand in a file, compressed. -/
def compressed (depth : Depth) (rows : List (List Nat)) : ByteArray :=
  let steps := rows.foldl (fun out row => (stepsOf depth (2 * row.length + 2) row [] out).push .endOfLine) #[]
  -- The end of the bitmap ends its last line, too.
  ((if rows.isEmpty then steps else steps.pop).push .endOfBitmap).foldl (fun out step => out ++ step.bytes depth) .empty

end Images.Bmp
