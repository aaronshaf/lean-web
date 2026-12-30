import Images.Gif.Decode
import Std.Data.HashMap

/-!
# GIF files from images (GIF89a §7, §17, §18, §23 to §26, appendix F)

`encoded` makes the codes of an image, and `Stream.write` the bytes of a file. An encoder labels a file with the earliest version that has all of its blocks, and sets reserved bits to 0.
-/

namespace Images.Gif

open Images.Gen.Gif (Header ImageDescriptor)

/-! ## Codes (appendix F) -/

/-- Codes of any length as bytes: each code behind the one before it, its lowest bit first, beginning with the lowest bit of the first byte. -/
structure Packer where
  out : ByteArray := .empty
  /-- The bits that have no byte yet, and how many. -/
  bits : Nat := 0
  count : Nat := 0
deriving Inhabited

/-- Take the bytes that are whole. -/
def Packer.settle : (fuel : Nat) → Packer → Packer
  | 0, p => p
  | fuel + 1, p => if p.count < 8 then p else settle fuel { out := p.out.push p.bits.toUInt8, bits := p.bits / 256, count := p.count - 8 }

def Packer.add (p : Packer) (code width : Nat) : Packer := Packer.settle 3 { p with bits := p.bits + code * 2 ^ p.count, count := p.count + width }

/-- The last byte has zeros behind the last code. -/
def Packer.finish (p : Packer) : ByteArray := if p.count = 0 then p.out else p.out.push p.bits.toUInt8

/-- Where a compressor is. -/
structure Compressor where
  /-- The code of each pattern that is not a value alone, by the code of all of it but its last value, and that value. -/
  table : Std.HashMap (Nat × UInt8) Nat := {}
  /-- The first code without a pattern. -/
  next : Nat
  /-- How many bits a code has. -/
  width : Nat
  /-- The code of the longest pattern that the values since the last code are. -/
  prefix_ : Option Nat := none
  packer : Packer := {}

/-- The one with the Clear code written, which every image begins with: the table is empty, and codes have one bit more than the code size. -/
def Compressor.clear (size : Nat) (c : Compressor) : Compressor :=
  { next := 2 ^ size + 2, width := size + 1, packer := c.packer.add (2 ^ size) c.width, prefix_ := c.prefix_ }

/-- The next value. A pattern with it that is in the table goes on; else the code of the pattern before it is written, and the new pattern gets the next code. Codes get one bit more when the decoder has to read a longer one, up to 12, and
when 4096 codes have a pattern the table is cleared: a decoder that is not ready for a full table never sees one (cover sheet). -/
def Compressor.value (size : Nat) (c : Compressor) (v : UInt8) : Compressor := match c.prefix_ with
  | none => { c with prefix_ := some v.toNat }
  | some code => match c.table[(code, v)]? with
    | some longer => { c with prefix_ := some longer }
    | none =>
      let c := { c with packer := c.packer.add code c.width, prefix_ := some v.toNat }
      if c.next < 4096 then { c with table := c.table.insert (code, v) c.next, next := c.next + 1, width := if c.next = 2 ^ c.width then c.width + 1 else c.width }
      else c.clear size

/-- The codes of some values, each below `2^size`: the Clear code, those of the patterns, and End of Information, which is the last one. -/
def codesOf (size : Nat) (values : ByteArray) : ByteArray :=
  let start : Compressor := Compressor.clear size { next := 0, width := size + 1 }
  let c := values.foldl (Compressor.value size) start
  let packer := match c.prefix_ with | some code => c.packer.add code c.width | none => c.packer
  -- The decoder has one pattern more behind the last code, so that the code behind that can be longer.
  let width := if c.prefix_.isSome && c.next = 2 ^ c.width && c.width < 12 then c.width + 1 else c.width
  (packer.add (2 ^ size + 1) width).finish

/-- The code size for a table of so many colors: as many bits as its largest index needs, and 2 at least, also for black and white. -/
def codeSizeFor (colors : Nat) : Nat := max 2 ((List.range 9).find? (fun bits => colors ≤ 2 ^ bits) |>.getD 8)

/-- The number by which a descriptor says how large a table is: the smallest one that has room for so many colors. -/
def sizeFor (colors : Nat) : Nat := ((List.range 7).find? fun size => colors ≤ entries size).getD 7

/-- A table as a file has it, with 2, 4, 8 and so on up to 256 colors. What is behind its last color is black, and no index leads beyond 256. -/
def ColorTable.whole (colors : ColorTable) : ColorTable := .ofFn fun i : Fin (entries (sizeFor colors.size)) => colors[i.val]?.getD ⟨0, 0, 0⟩

/-- An image whose descriptor says which table it has, with its reserved bits 0 (§7). -/
def Image.settled (x : Image) : Image :=
  { x with
    descriptor := { x.descriptor with reserved := 0, localColorTableFlag := x.colors.isSome, sizeOfLocalColorTable := (x.colors.map fun own => sizeFor own.size).getD 0 }
    colors := x.colors.map ColorTable.whole }

/-- An image from its values row by row, one for each pixel, in the order in which its rows come. The code size is `codeSize`, or as large as the values need it. -/
def encoded (descriptor : ImageDescriptor) (colors : Option ColorTable) (codeSize : Nat) (values : ByteArray) : Image :=
  let width := descriptor.imageWidth
  let codeSize := max codeSize (codeSizeFor (values.foldl (fun most v => max most v.toNat) 0 + 1))
  let ordered := if descriptor.interlaceFlag then (rows descriptor.imageHeight true).foldl (fun out y => out ++ values.extract (y * width) ((y + 1) * width)) .empty else values
  Image.settled { descriptor, colors, codeSize, codes := packed (codesOf codeSize ordered) }

/-! ## Versions -/

/-- Which of two versions is the later one. The first two digits begin with 87 and go on behind 99 with 00, and the letter behind them goes from a to z (§17). -/
def isLater (a b : ByteArray) : Bool :=
  let year (v : ByteArray) : Nat := ((v[0]?.getD 0).toNat - 0x30) * 10 + ((v[1]?.getD 0).toNat - 0x30)
  let order (v : ByteArray) : Nat × Nat := ((year v + 100 - 87) % 100, (v[2]?.getD 0).toNat)
  let (x, y) := (order a, order b)
  y.1 < x.1 || y.1 = x.1 && y.2 < x.2

/-- The version that a block needs, 87 or 89, by the table of all blocks (appendix A). Extensions that this one doesn't know came with 89 at the earliest. -/
def Block.version (b : Block) : Nat := (b.known?.map (·.version)).getD 89

/-- The earliest version that has all blocks of a file, and the fields that it uses: those of the logical screen and of an image that 87a had as reserved (§6, §7, appendix A). -/
def Stream.version (s : Stream) : ByteArray :=
  let usesNew := s.screen.sortFlag || s.screen.pixelAspectRatio ≠ 0 || s.blocks.any fun b => b.version = 89 || match b with | .image x => x.descriptor.sortFlag | _ => false
  if usesNew then v89 else v87

/-! ## Files -/

/-- A file as an encoder leaves it: the descriptors say which tables there are, reserved bits are 0, and so is the index of a background that has no table (§7, §18, §20, §23). The version is that of the header, or a later one that a
block needs: with 87a in the header it is the earliest one that has them all, and a file that is put together from others keeps the latest one of theirs (§17). -/
def Stream.settled (s : Stream) : Stream :=
  let screen := { s.screen with
    globalColorTableFlag := s.colors.isSome, sizeOfGlobalColorTable := (s.colors.map fun own => sizeFor own.size).getD s.screen.sizeOfGlobalColorTable
    backgroundColorIndex := if s.colors.isSome then s.screen.backgroundColorIndex else 0 }
  let block (b : Block) : Block := match b with
    | .image x => .image x.settled
    | .control c => .control { c with reserved := 0 }
    | other => other
  { header := if isLater s.version s.header.version then { version := s.version } else s.header, screen, colors := s.colors.map ColorTable.whole, blocks := s.blocks.map block }

/-- The bytes of a file, or nothing when a number is too large for its field, or a sub-block is empty or has more than 255 bytes. -/
def Stream.write (s : Stream) : Option ByteArray := if Stream.layout.fits s.settled then some (Stream.layout.write s.settled) else none

/-- Two files as one: the blocks of both one after the other, and the later one of their versions (§17). The screen is that of the first file, large enough for both. Images of the second file without a table of their own take
the one of their file with them. A text can't have one, for its two colors are always in the table of the file (§25): where the first file has not the same ones at their places, there is no such file. -/
def Stream.append (a b : Stream) : Option Stream :=
  let withTable (x : Image) : Image := match x.colors, b.colors with
    | none, some colors => { x with
      colors := some colors, descriptor := { x.descriptor with localColorTableFlag := true, sizeOfLocalColorTable := b.screen.sizeOfGlobalColorTable, sortFlag := b.screen.sortFlag } }
    | _, _ => x
  let isSame (i : Nat) : Bool := match b.colors with
    | some colors => a.colors.bind (·[i]?) = colors[i]?
    | none => true
  if b.blocks.all fun | .text t => isSame t.textForegroundColorIndex && isSame t.textBackgroundColorIndex | _ => true then some {
    header := if isLater a.header.version b.header.version then a.header else b.header
    screen := { a.screen with
      logicalScreenWidth := max a.screen.logicalScreenWidth b.screen.logicalScreenWidth, logicalScreenHeight := max a.screen.logicalScreenHeight b.screen.logicalScreenHeight }
    colors := a.colors
    blocks := a.blocks ++ b.blocks.map fun | .image x => .image (withTable x) | other => other }
  else none

end Images.Gif
