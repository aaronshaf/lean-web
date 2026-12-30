import Codecs.Av1.Metadata
import Codecs.Notation.Real

/-!
# Levels

What a stream may ask of a decoder at most: the sizes, rates and tiles of each level (Annex A). The numbers are those of the text's own tables.
-/

namespace Codecs.Av1.Levels

open Notation

/-- What a level allows (§A.3). Rates are for a second; `mainRate` and `highRate` are bits a second. -/
structure Limits where
  picture : Nat
  width : Nat
  height : Nat
  displayRate : Nat
  decodeRate : Nat
  headerRate : Nat
  mainRate : Nat
  /-- None for the levels that have no high tier. -/
  highRate : Option Nat
  mainRatio : Nat
  highRatio : Option Nat
  tiles : Nat
  tileColumns : Nat
deriving Repr, DecidableEq, Inhabited

/-- A number as the tables print it: `4,423,680`. -/
def printedNumber? (cell : String) : Option Nat := (String.ofList (cell.toList.filter (· != ','))).toNat?

/-- `1.5` million. -/
def millions? (cell : String) : Option Nat := match cell.splitOn "." with
  | [a, b] => do return ((← a.toNat?) * 10 + (← b.toNat?)) * 100000
  | _ => none

/-- What a level is called, by `seq_level_idx`: `5.1`. None for a number that is reserved, and for 31, which has no limits. -/
def name (index : Nat) : Option String := do
  let row ← (rows "A.3/table-1").find? (·.head? == some (toString index))
  row[1]?

/-- The limits of a level by its number; none for 31, for those that are reserved and those that the tables do not have yet. -/
def limits (index : Nat) : Option Limits := do
  let name ← if index = 31 then none else name index
  let [_, picture, width, height, displayRate, decodeRate] ← (rows "A.3/table-2").find? (·.head? == some name) | none
  let _ :: headerRate :: mainRate :: highRate :: mainRatio :: highRatio :: tiles :: tileColumns :: _ ← (rows "A.3/table-3").find? (·.head? == some name) | none
  return {
    picture := ← printedNumber? picture, width := ← printedNumber? width, height := ← printedNumber? height
    displayRate := ← printedNumber? displayRate, decodeRate := ← printedNumber? decodeRate, headerRate := ← printedNumber? headerRate
    mainRate := ← millions? mainRate, highRate := millions? highRate, mainRatio := ← mainRatio.toNat?, highRatio := highRatio.toNat?
    tiles := ← tiles.toNat?, tileColumns := ← tileColumns.toNat? }

/-- The bits that come in a second at most: those of the tier, and more for the profiles with more samples or bits. They are also how many the buffer before the decoder
holds, for it holds a second of them (§A.3, §E.2). None when the level has no such tier. -/
def bitRate (own : Limits) (tier profile : Nat) : Option Nat := (if tier = 0 then some own.mainRate else own.highRate).map (· * (profile + 1))

/-- A tile (§A.3), in luma samples. -/
structure Tile where
  width : Nat
  height : Nat
  isRightmost : Bool
  /-- What of it is inside of the frame, for it can end behind its edge. -/
  widthInside : Nat
  heightInside : Nat
deriving Repr, DecidableEq, Inhabited

/-- A frame that is decoded, or one that is shown again. -/
structure Decoded where
  /-- The size after superresolution, and the width before it. -/
  width : Nat
  height : Nat
  codedWidth : Nat
  /-- The denominator of superresolution, whose numerator is 8. -/
  denominator : Nat
  usesSuperresolution : Bool
  isShown : Bool
  isShownAgain : Bool
  /-- The bytes of the OBUs that it has: its headers, its tiles and its metadata. -/
  bytes : Nat
  tiles : List Tile
  columns : Nat
deriving Repr, Inhabited

/-- The frames of a temporal unit that an operating point has, and when it is decoded and shown, in seconds. -/
structure Unit where
  frames : List Decoded
  decodeTime : Option Rat := none
  displayTime : Option Rat := none
deriving Inhabited

/-- All that the limits are asked of: a coded video sequence, for one operating point. -/
structure Stream where
  level : Nat
  tier : Nat
  profile : Nat
  isStill : Bool
  scalability : Option (Nat × Option Scalability) := none
  units : List Unit
deriving Inhabited

/-- The bytes of a frame, less 128 for what else its OBUs have. -/
def compressedSize (f : Decoded) : Int := (f.bytes : Int) - 128

/-- The bytes that the samples of a frame would have by themselves. -/
def uncompressedSize (f : Decoded) (profile : Nat) : Nat :=
  let factor := if profile = 0 then 15 else if profile = 1 then 30 else 36
  (f.width * f.height * factor) >>> 3

def ratio (f : Decoded) (profile : Nat) : Option Rat := if compressedSize f ≤ 0 then none else some ((uncompressedSize f profile : Rat) / (compressedSize f : Rat))

/-- How much smaller a frame has to be coded at least, by how fast the stream is against its level. -/
def leastRatio (own : Limits) (tier : Nat) (isStill : Bool) (decodeRate : Rat) : Rat :=
  let speed := decodeRate / own.displayRate
  let basis : Rat := if tier = 0 then own.mainRatio else (own.highRatio.getD own.mainRatio)
  if isStill then 4 / 5 else max (4 / 5) (basis * speed)

/-- The size of the largest tile in the sequence. -/
def largestTile (s : Stream) : Nat := s.units.foldl (init := 0) fun most u => u.frames.foldl (init := most) fun most f =>
  f.tiles.foldl (init := most) fun most t => max most (t.width * t.height)

/-- How many layers in time can be decoded beside each other, as a fraction. For a structure that the stream describes, those pictures of a group stand alone that are made from
none of their own layer. -/
def parallel (s : Stream) : Nat × Nat := match s.scalability with
  | some (14, some own) =>
    let size := own.group.length
    let times := own.group.map (·.temporal)
    let alone := own.group.zipIdx.filter fun (one, i) => one.temporal != 0 && one.references.all fun back => times[(i + size - back % size) % size]? != some one.temporal
    (size, size - alone.length)
  | some (14, none) | some (_, none) | none => (1, 1)
  | some (_, some own) => (2 ^ (own.temporalLayers - 1), 1)

/-- The time from each unit to the next one, and for the last one that from the one before. -/
def spans (times : List (Option Rat)) : List (Option Rat) :=
  let all := (times.zip (times.drop 1)).map fun (a, b) => do return (← b) - (← a)
  all ++ [all.getLast?.join]

/-- What is asked for a second, by samples and by time: nothing when no time is known. -/
def rate (samples : Nat) (span : Option Rat) : Option Rat := span.bind fun t => if t ≤ 0 then none else some (samples / t)

/-- Everything in which a sequence goes beyond its level, by the numbers of the constraints in §A.3; nothing for level 31, which has none. A constraint about a rate is not asked where
the stream says no time. -/
def problems (s : Stream) : List String := match limits s.level with
  | none => []
  | some own => Id.run do
    let mut all : List String := []
    let ask (isRight : Bool) (number : Nat) (all : List String) : List String := if isRight || all.contains s!"A.3/{number}" then all else all ++ [s!"A.3/{number}"]
    let shownSpans := spans (s.units.map (·.displayTime))
    let decodedSpans := spans (s.units.map (·.decodeTime))
    for ((u, shown), decoded) in (s.units.zip shownSpans).zip decodedSpans do
      let of (f : Decoded → Nat) := u.frames.foldl (init := 0) fun sum one => sum + f one
      let displayed := rate (of fun f => if f.isShown || f.isShownAgain then f.width * f.height else 0) shown
      let made := rate (of fun f => if f.isShownAgain then 0 else f.width * f.height) decoded
      let headers := rate (of fun f => if f.isShownAgain then 0 else 1) decoded
      all := ask (displayed.all (· ≤ (own.displayRate : Rat))) 29 all
      all := ask (made.all (· ≤ (own.decodeRate : Rat))) 30 all
      all := ask (headers.all (· ≤ (own.headerRate : Rat))) 31 all
      all := ask ((rate (of fun f => if f.isShownAgain then 0 else f.tiles.length) decoded).all (· ≤ ((own.tiles * 120 : Nat) : Rat))) 32 all
      let (count, by_) := parallel s
      all := ask (headers.all fun headers : Rat => (largestTile s : Rat) * headers * by_ / count ≤ 588251136) 44 all
      for f in u.frames do
        if f.isShownAgain then continue
        all := ask (f.width * f.height ≤ own.picture) 26 all
        all := ask (f.width ≤ own.width) 27 all
        all := ask (f.height ≤ own.height) 28 all
        all := ask (f.tiles.length ≤ own.tiles) 33 all
        all := ask (f.columns ≤ own.tileColumns) 34 all
        if s.isStill || made.isSome then all := ask ((ratio f s.profile).all (· ≥ leastRatio own s.tier s.isStill (made.getD 0))) 35 all
        all := ask (f.codedWidth ≥ 16) 40 all
        all := ask (f.height ≥ 16) 41 all
        for t in f.tiles do
          all := ask (t.width * f.denominator ≤ 4096 * 8) 36 all
          all := ask (f.usesSuperresolution || t.isRightmost || t.width ≥ 64) 37 all
          all := ask (!f.usesSuperresolution || t.isRightmost || t.width ≥ 128) 38 all
          all := ask (t.width * t.height ≤ 4096 * 2304) 39 all
          all := ask (t.widthInside ≥ 8) 42 all
          all := ask (t.heightInside ≥ 8) 43 all
    return all

end Codecs.Av1.Levels
