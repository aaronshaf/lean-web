/-!
# How much an image may ask for (spec 066 FR9)

A few bytes can say that an image has billions of pixels. Whoever decodes says how much is allowed, and every format asks the same type. Without any limit everything is
allowed, so what a text says of an image holds for all of them.
-/

namespace Images

/-- The most that an image may have, `none` for as much as it likes. -/
structure Limits where
  /-- Pixels in a row, and rows. -/
  side : Option Nat := none
  /-- Pixels in all. -/
  pixels : Option Nat := none
  /-- Frames of an animation. -/
  frames : Option Nat := none
deriving Repr, DecidableEq

/-- A limit that an image is beyond. -/
inductive Limit where
  | side
  | pixels
  | frames
deriving Repr, DecidableEq

/-- The first limit that an image of this size is beyond. -/
def Limits.beyond? (limits : Limits) (width height : Nat) (frames : Nat := 0) : Option Limit :=
  if limits.side.any fun most => most < width || most < height then some .side
  else if limits.pixels.any (· < width * height) then some .pixels
  else if limits.frames.any (· < frames) then some .frames
  else none

end Images
