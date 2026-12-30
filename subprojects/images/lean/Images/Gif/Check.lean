import Images.Gif.Encode

/-!
# What GIF89a asks of a file beyond its form

`Reading.problems` says where a file breaks one of the rules. A decoder shows such a file as far as it can (§17), so nothing here changes what `Stream.play` gives.
-/

namespace Images.Gif

open Images.Gen.Gif (extensionIntroducer)

/-- A rule that a file breaks. -/
inductive Problem where
  /-- The file ends before its trailer, or has something in the place of a block that is none (§2, §17, §27). -/
  | stopped (why : Stop)
  /-- An extension has not the size that its label asks for (§13, §23 to §26). -/
  | size (label : Nat)
  /-- An extension with a label that the text doesn't have (§2). -/
  | unknown (label : Nat)
  /-- The version is an earlier one than a block needs, or one that nobody knows (§6, §17). -/
  | version
  /-- Two controls in front of one graphic, or one in front of none (§23, appendix B). -/
  | order
  /-- A bit is not 0 that is reserved, or a method of disposal is not defined (§2, §23, appendix D). -/
  | reserved
  /-- The index of the background is not 0 where there is no Global Color Table, or is outside of it (§18). -/
  | background
  /-- An image goes beyond the logical screen (§20). -/
  | outside
  /-- An image or a file has a number for the size of a table that it doesn't have. Only that of an image has to be 0 (§20). -/
  | tableSize
  /-- The codes of an image are not what LZW gives: `why`, or there are fewer or more values than pixels (§22, appendix F). -/
  | codes (why : Option Compression.Lzw.Error)
  /-- Something stands behind End of Information, which has to be the last code of an image (§2, appendix F). -/
  | behind
  /-- The first code of an image is no Clear code. An encoder should begin with one (appendix F). -/
  | clear
  /-- A value of an image is beyond the active color table, or a color of a text beyond that of the file (§22, §25, appendix D). -/
  | index
  /-- A comment or a text has a byte that is no letter of ASCII, or an application has one that cannot be printed (§24 to §26). -/
  | letters
  /-- The cells of a text do not fill its grid, or there are none (§25). -/
  | grid
  /-- A text in a file without a Global Color Table, which has no colors unless a file before it had some (§25). -/
  | colors
  /-- A control waits for the user without a delay, which an encoder should not do (§23). -/
  | waits
deriving Repr, DecidableEq

/-- What is wrong with the codes of an image: one of them is none, there are fewer or more values than pixels, or something stands behind End of Information. One value more than there are pixels is enough to know that there are
too many, so a few bytes can't ask for millions of them. -/
def Image.codesProblem? (image : Image) : Option Problem :=
  let data := joined image.codes
  let area := image.descriptor.imageWidth * image.descriptor.imageHeight
  let all := Compression.Lzw.decode image.codeSize data {} .standard #[] (some (area + 1))
  match all.ended with
  | .error why => some (.codes (some why))
  | .done => if all.output.size ≠ area then some (.codes none) else if all.used < data.size then some .behind else none
  | _ => some (.codes none)

/-- Whether the first code is the Clear code. -/
def Image.beginsWithClear (image : Image) : Bool :=
  let data := joined image.codes
  let first := (data[0]?.getD 0).toNat + 256 * (data[1]?.getD 0).toNat
  first % 2 ^ (image.codeSize + 1) = Compression.Lzw.clearCode image.codeSize

/-- What is wrong with an image, whose active color table has so many entries, if one is known. -/
def Image.problems (image : Image) (s : Stream) : List Problem :=
  let d := image.descriptor
  let known := (image.colors.or s.colors).map (·.size)
  let ask (isRight : Bool) (p : Problem) : List Problem := if isRight then [] else [p]
  ask (d.reserved = 0) .reserved ++ ask (d.localColorTableFlag || d.sizeOfLocalColorTable = 0) .tableSize ++
    ask (d.imageLeftPosition + d.imageWidth ≤ s.screen.logicalScreenWidth && d.imageTopPosition + d.imageHeight ≤ s.screen.logicalScreenHeight) .outside ++
    image.codesProblem?.toList ++ ask image.beginsWithClear .clear ++ ask (known.all fun size => image.values.output.data.all fun v => v.toNat < size) .index

/-- What is wrong with a block. -/
def Block.problems (b : Block) (s : Stream) : List Problem :=
  let ask (isRight : Bool) (p : Problem) : List Problem := if isRight then [] else [p]
  match b with
  | .image x => x.problems s
  | .control c => ask (c.reserved = 0 && (Disposal.of? c.disposalMethod).isSome) .reserved ++ ask (!c.userInputFlag || c.delayTime ≠ 0) .waits
  | .text t =>
    ask (0 < t.characterCellWidth && 0 < t.characterCellHeight && t.textGridWidth % t.characterCellWidth = 0 && t.textGridHeight % t.characterCellHeight = 0) .grid ++
      ask ((joined t.plainTextData).data.all fun v => 0x20 ≤ v && v < 0x7F) .letters ++ ask s.colors.isSome .colors ++
      ask (s.colors.all fun colors => t.textForegroundColorIndex < colors.size && t.textBackgroundColorIndex < colors.size) .index
  | .comment c => ask ((joined c.commentData).data.all (· < 0x80)) .letters
  | .application a => ask (a.applicationIdentifier.data.all fun v => 0x20 ≤ v && v < 0x7F) .letters
  | .other label _ => [.unknown label]

/-- Everything in which a file breaks a rule of the text, each as often as it does. -/
def Reading.problems (r : Reading) : List Problem :=
  let s := r.stream
  let ask (isRight : Bool) (p : Problem) : List Problem := if isRight then [] else [p]
  let isKnown := s.header.version = v87 || s.header.version = v89
  r.stopped.toList.map .stopped ++ r.misshapen.toList.map .size ++ ask (isKnown && !isLater s.version s.header.version) .version ++ ask (r.stopped.isSome || s.isInOrder) .order ++
    ask (match s.colors with | some colors => s.screen.backgroundColorIndex < colors.size | none => s.screen.backgroundColorIndex = 0) .background ++
    s.blocks.toList.flatMap (·.problems s)

/-- Whether a file is one that the text allows, with all of its recommendations that a program can see. -/
def Reading.isRight (r : Reading) : Bool := r.problems.isEmpty

end Images.Gif
