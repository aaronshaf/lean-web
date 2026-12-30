import Fonts.Woff.Wire
import Compression.Zlib

/-!
# WOFF 1.0

A font whose tables are compressed one by one (WOFF File Format 1.0, W3C Recommendation of 2012-12-13). `unpack` gives the font of a file, as a user agent
does it, and refuses what the text tells it to refuse. `pack` makes a file of a font, as a tool does it.
-/

namespace Fonts.Woff.One

/-- `wOFF`. -/
def signature : Nat := 0x774F4646

/-- "WOFFHeader" (§4). -/
structure Header where
  /-- The version of the font inside, whatever it is. -/
  flavor : Nat
  length : Nat
  numTables : Nat
  totalSfntSize : Nat
  /-- They say which version of the file it is, and change nothing. -/
  majorVersion : Nat := 0
  minorVersion : Nat := 0
  extras : Extras := {}
deriving Inhabited

/-- How many bytes the header has, and an entry of the directory. -/
def headerSize : Nat := 44
def entrySize : Nat := 20

/-- The header of a file (§4). Another signature, a reserved field that is not 0 and a length that is not that of the file make it no WOFF file. -/
def Header.read (b : Bytes) : Read Header := do
  if (← b.u32 0) ≠ signature then throw "no WOFF file"
  if (← b.u16 14) ≠ 0 then throw "a reserved field that is not 0"
  if (← b.u32 8) ≠ b.size then throw "a WOFF file whose length is another one"
  return { flavor := ← b.u32 4, length := ← b.u32 8, numTables := ← b.u16 12, totalSfntSize := ← b.u32 16, majorVersion := ← b.u16 20, minorVersion := ← b.u16 22
           extras := ← Extras.of (← b.u32 24) (← b.u32 28) (← b.u32 32) (← b.u32 36) (← b.u32 40) }

/-- "WOFF TableDirectoryEntry" (§5). -/
structure Entry where
  tag : Tag
  offset : Nat
  compLength : Nat
  origLength : Nat
  origChecksum : Nat
deriving Repr, DecidableEq, Inhabited

def Entry.read (b : Bytes) (k : Nat) : Read Entry := do
  let at_ := headerSize + entrySize * k
  return { tag := ⟨← b.u32 at_⟩, offset := ← b.u32 (at_ + 4), compLength := ← b.u32 (at_ + 8), origLength := ← b.u32 (at_ + 12), origChecksum := ← b.u32 (at_ + 16) }

/-- What the font needs without compression: its header, its directory and its tables, each filled up to a multiple of four (§4). -/
def sfntSize (entries : List Entry) : Nat := entries.foldl (fun n e => n + round4 e.origLength) (12 + 16 * entries.length)

/-- Some bytes that zlib has compressed (§6): the whole stream is there, and gives as many bytes as it should. No more are ever made. What stands behind the stream says nothing, as it is for
`uncompress()`, which the text names (`docs/open-points.md`). -/
def inflate (data : ByteArray) (size : Nat) : Read ByteArray := do
  let r := Compression.Zlib.decode data { output := some size }
  match r.ended with
  | .done => if r.output.size = size then return r.output else throw "a table that has another length than its entry says"
  | _ => throw "a table that cannot be decompressed"

/-- The data of a table (§5, §6): stored as it is if both lengths are the same, and compressed if it is shorter in the file. It cannot be longer there. -/
def Entry.data (b : Bytes) (e : Entry) : Read ByteArray := do
  if e.compLength > e.origLength then throw "a table that is longer compressed than it is"
  let own := (← b.sub e.offset e.compLength).toByteArray
  if e.compLength = e.origLength then return own else inflate own e.origLength

/-- A file that was taken apart: the font, and the two other blocks with their data. -/
structure Unpacked where
  header : Header
  font : ByteArray
  /-- The bytes of the metadata, decompressed, if they are there and have the length that the header says (§7). -/
  metadata? : Option ByteArray := none
  private? : Option ByteArray := none
deriving Inhabited

/-- The font in a WOFF file (§3 to §8). The tables stand in the order of their places in the file, and the new directory is in the order of their tags. The
checksums are those of the entries. What the metadata and the private data say changes nothing. -/
def unpack (file : ByteArray) : Read Unpacked := do
  let b := Bytes.ofFile file
  let header ← Header.read b
  let entries ← (List.range header.numTables).mapM (Entry.read b)
  if header.totalSfntSize ≠ sfntSize entries then throw "a WOFF file that says another size for its font"
  let place (e : Entry) : Block := ⟨e.offset, e.compLength⟩
  let inOrder := entries.mergeSort fun a c => (place a).isBefore (place c)
  mustFollow b (headerSize + entrySize * header.numTables) (inOrder.map place ++ header.extras.blocks) header.extras.private?.isSome
  -- each table is filled up to a multiple of four, the last one of the file too (§5)
  if inOrder.getLast?.any fun e => b.size < round4 (e.offset + e.compLength) then throw "a last table that is not filled up"
  let tables ← inOrder.mapM fun e => return { tag := e.tag, data := ← e.data b, checksum := e.origChecksum : Table }
  let metadata? ← match header.extras.metadata? with
    | some (at_, size) =>
      -- metadata that cannot be decompressed is not there
      pure (inflate (← b.sub at_.offset at_.length).toByteArray size).toOption
    | none => pure none
  let private? ← header.extras.private?.mapM fun at_ => return (← b.sub at_.offset at_.length).toByteArray
  return { header, font := fontOf header.flavor tables, metadata?, private? }

/-- A WOFF file of a font (§3 to §8), with metadata and private data. `compress` is a compressor of zlib; what it gives counts only where it is shorter. The entries
are in the order of the tags and the tables in that of the font. A font that would not come back bit by bit is refused, and so is one with a checksum that is wrong
(§5). -/
def pack (compress : ByteArray → ByteArray) (file : ByteArray) (metadata? private? : Option ByteArray := none) : Read ByteArray := do
  let f ← Font.ofFile file
  let directory ← TableDirectory.read f.file 0
  unless ← isWellFormed f directory do throw "a font that would not come back as it is"
  let inOrder := f.tables.toList.mergeSort fun a b => (⟨a.offset, a.length⟩ : Block).isBefore ⟨b.offset, b.length⟩
  let mut entries : List Entry := []
  let mut tables := ByteArray.empty
  let start := headerSize + entrySize * inOrder.length
  for r in inOrder do
    let own := (← f.file.sub r.offset r.length).toByteArray
    let shorter := compress own
    let stored := if shorter.size < own.size then shorter else own
    entries := { tag := r.tableTag, offset := start + tables.size, compLength := stored.size, origLength := own.size, origChecksum := r.checksum } :: entries
    tables := pad4 (tables ++ stored)
  -- the metadata is always compressed (§7)
  let packed? := metadata?.map compress
  let metaOffset := start + tables.size
  let behind := metaOffset + (packed?.map (·.size)).getD 0
  let privOffset := round4 behind
  let length := match private? with
    | some p => privOffset + p.size
    | none => behind
  let mut out := put32 (put32 (put32 .empty signature) directory.sfntVersion) length
  out := put32 (put16 (put16 out inOrder.length) 0) (sfntSize entries)
  out := put16 (put16 out 1) 0
  out := match packed?, metadata? with
    | some p, some m => put32 (put32 (put32 out metaOffset) p.size) m.size
    | _, _ => put32 (put32 (put32 out 0) 0) 0
  out := match private? with
    | some p => put32 (put32 out privOffset) p.size
    | none => put32 (put32 out 0) 0
  for e in entries.mergeSort fun a b => a.tag.code ≤ b.tag.code do
    out := put32 (put32 (put32 (put32 (put32 out e.tag.code) e.offset) e.compLength) e.origLength) e.origChecksum
  out := out ++ tables ++ packed?.getD .empty
  return match private? with
    | some p => pad4 out ++ p
    | none => out

end Fonts.Woff.One
