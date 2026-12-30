import Images.Webp.Decode

/-!
# What RFC 9649 asks of a file beyond what a reader needs

`File.problems` says which rules a file breaks. A reader takes such a file all the same, so nothing here changes what `File.picture` and `File.play` give. What makes a file unreadable is `Unreadable`.
-/

namespace Images.Webp

open Raster
open Images.Gen.Webp

/-- A rule that a file breaks. -/
inductive Problem where
  /-- The file is shorter than its header says, or ends inside of a chunk (§2.3, §2.4). -/
  | cut
  /-- Its bytes are not those that its chunks have: a padding byte is not 0 (§2.3), also one within a frame (§2.7.1.1), something follows the last chunk, or the size of a file is odd (§2.4). -/
  | layout
  /-- A chunk that a reader does not look at, by its four characters (`File.ignored`). -/
  | ignored (fourCC : ByteArray)
  /-- A reserved field is not 0: "MUST be 0. Readers MUST ignore this field." (§2.7, §2.7.1.1, §2.7.1.2) -/
  | reserved
  /-- The flags of the 'VP8X' chunk say something else than the file has (§2.7): it has a chunk of this type and no flag, or the flag and no such chunk. 'ALPH' stands for transparency of any kind. -/
  | flag (type : ChunkType)
  /-- "A frame containing a 'VP8L' Chunk SHOULD NOT contain this chunk." (§2.7.1.2) -/
  | alphaOfLossless
  /-- An alpha chunk with preprocessing or a compression method that there is none of (§2.7.1.2). -/
  | alphaMethod
  /-- "The alpha_is_used bit" "SHOULD be set to 0 when all alpha values are 255 in the picture and 1 otherwise." (§3.4) -/
  | alphaHint
  /-- A picture has another size than the canvas or its frame. -/
  | size
  /-- A frame goes beyond the canvas: "VP8X.canvasWidth >= frame_right MUST be TRUE", and the same for the height (§2.7.2). -/
  | outside
  /-- There is no picture: why. -/
  | picture (why : Stop)
  /-- The data of a picture end early or are wrong further on. -/
  | stopped (why : Wrong)
deriving Repr, DecidableEq

/-- What is wrong with image data that have to be so large, and whether their picture has any transparency. -/
def ImageData.problems (d : ImageData) (size : Option (Nat × Nat)) (limits : Limits) : List Problem × Bool :=
  let ask (isRight : Bool) (p : Problem) : List Problem := if isRight then [] else [p]
  let own := ask (d.alpha.all (·.reserved = 0)) .reserved ++ ask (!d.isLossless || d.alpha.isNone) .alphaOfLossless ++ ask (d.alpha.all fun x => x.preprocessing < 2 && x.compressionMethod < 2) .alphaMethod
  match d.picture limits with
  | .error why => (own ++ [.picture why], false)
  | .ok p =>
    let isTransparent := (p.pixels.take (p.rows * p.width)).any (ALPHA · ≠ 255)
    let hint := !d.isLossless || p.stopped.isSome || (losslessHeader d.bitstream).toOption.all (·.alpha_is_used = isTransparent)
    (own ++ (p.stopped.map Problem.stopped).toList ++ ask hint .alphaHint ++ ask (size.all (· = (p.width, p.height))) .size, isTransparent)

/-- Everything in which a file breaks a rule of the text, but for how its bytes stand (`problems`). -/
def File.problems (f : File) (limits : Limits := {}) : List Problem :=
  let ask (isRight : Bool) (p : Problem) : List Problem := if isRight then [] else [p]
  let still := (f.still.map (·.problems f.canvas? limits)).toList
  let frames := f.frames.toList.map fun (own, data) =>
    let (left, top, width, height) := frameRectangle own
    let (problems, isTransparent) := data.problems (some (width, height)) limits
    (ask (own.reserved = 0) .reserved ++ ask (f.canvas?.all fun (across, down) => left + width ≤ across && top + height ≤ down) .outside ++ problems, isTransparent)
  let images := still ++ frames
  let flags := match f.features with
    | none => []
    | some x =>
      let isAnimated := f.animation.isSome
      ask (x.reserved = 0 && !x.reserved2 && x.reserved3 = 0) .reserved ++ ask (x.iccProfile = f.profile.isSome) (.flag .ICCP) ++ ask (x.exifMetadata = f.exif.isSome) (.flag .EXIF) ++ ask (x.xmpMetadata = f.xmp.isSome) (.flag .XMP) ++
        -- Whether an alpha chunk without any transparency is "transparency information" is open.
        ask (x.animation = isAnimated) (.flag .ANIM) ++ ask (x.alpha = images.any (·.2) || x.alpha && (f.still.toList ++ f.frames.toList.map (·.2)).any (·.alpha.isSome)) (.flag .ALPH)
  ask (!f.isCut) .cut ++ f.ignored.toList.map (.ignored ·.fourCC) ++ flags ++ images.flatMap (·.1)

/-- The same of the bytes of a file, which have to be those of its chunks. A file keeps every rule of the text that a program can see when there is no problem. -/
def problems (data : ByteArray) (limits : Limits := {}) : Except Unreadable (List Problem) := do
  let f ← read data
  -- The chunks within a frame are padded like all others (the last note of §2.7.1.1).
  let isExact := (chunkFile.of data).isSome && f.frames.all fun (own, _) => ((Layout.many Chunk.layout).of own.frameData).isSome
  return (if f.isCut || isExact then [] else [.layout]) ++ f.problems limits

end Images.Webp
