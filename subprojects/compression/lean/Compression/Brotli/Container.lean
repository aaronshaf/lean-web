import Compression.Brotli.Chunk
import Compression.Decode

/-!
# The framing format (RFC 9841 §8)

"A compliant shared brotli framing format stream has the format described below" (§8). `read` gives what a file has, or says why it is
none: all of the rules of §8 are looked at, those for the order of the chunks, for repeated metadata, for the central directory and for
the final footer too. A compressor may write any file that `read` takes: "a compliant compressor must produce data sets that conform to
all the specifications presented here" (§1.4).

HighwayHash, by which dictionaries and resources are named, is no part of the text. So the function is the user's
(`Environment.hash`). Where there is none, the hash codes are given back and not compared.
-/

namespace Compression.Brotli.Container

open Gen.Brotli.Shared (ChunkType Codec)

/-! ## The order of the chunks (§8.4.12) -/

/-- Where a file is, by which the next chunk may be of some kinds and not of others (§8.4.12). -/
inductive Place where
  /-- Between two resources. -/
  | between
  /-- After the metadata of a resource. "Metadata chunks must come immediately before the data chunks of the resource they apply to"
  (§8.4.12). -/
  | announced
  /-- After a part of a resource that is not its last one. -/
  | inside
  /-- After a resource. "Footer metadata chunks must come immediately after the data chunks of the resource they apply to" (§8.4.12). -/
  | ended
  /-- After the final footer: "it must be the last chunk in the file" (§8.4.12). -/
  | closed
deriving Repr, DecidableEq

/-- The place after a chunk, if one of its kind may come there.

* "Padding chunks may be inserted anywhere, even between chunks for which the rules below say no other chunk types may come in between."
* "There may be only 0 or 1 metadata chunks per resource. There may be only 0 or 1 footer metadata chunks per resource."
* "A resource must exist out of either 1 data chunk or 1 first partial data chunk, 0 or more middle partial data chunks, and 1 last
  partial data chunk, in that order" (§8.4.12). "The type of this chunk indicates that there are no further chunk encoding this
  resource, so the full resource is now known" (§8.4.6), of the last one. -/
def Place.next : Place → ChunkType → Option Place
  | closed, _ => none
  | place, .paddingChunk => some place
  | between, .metadataChunk | ended, .metadataChunk => some announced
  | between, .dataChunk | ended, .dataChunk | announced, .dataChunk => some ended
  | between, .firstPartialDataChunk | ended, .firstPartialDataChunk | announced, .firstPartialDataChunk => some inside
  | inside, .middlePartialDataChunk => some inside
  | inside, .lastPartialDataChunk => some ended
  | ended, .footerMetadataChunk => some between
  | between, .globalMetadataChunk | ended, .globalMetadataChunk | between, .repeatMetadataChunk | ended, .repeatMetadataChunk
  | between, .centralDirectoryChunk | ended, .centralDirectoryChunk => some between
  | between, .finalFooter | ended, .finalFooter => some closed
  | _, _ => none

/-- The kinds of chunks that have data of a resource. -/
def isData : ChunkType → Bool
  | .dataChunk | .firstPartialDataChunk | .middlePartialDataChunk | .lastPartialDataChunk => true
  | _ => false

/-- Those that have metadata: "All the metadata chunk types use the following format" (§8.3). -/
def isMetadata : ChunkType → Bool
  | .metadataChunk | .footerMetadataChunk | .globalMetadataChunk | .repeatMetadataChunk => true
  | _ => false

/-! ## What a file has -/

/-- A chunk with its contents, uncompressed. -/
structure Chunk where
  header : Header
  contents : ByteArray
  /-- The fields of metadata. -/
  fields : List Attribute := []
deriving DecidableEq

/-- "A data chunk contains the actual data of a resource" (§8.4.3), "The uncompressed content bytes of this chunk are the actual data of
the resource" (§8.4.3), those of all of its parts together:
"This is the first chunk in a series containing the entire data of the resource" (§8.4.4). -/
structure Resource where
  /-- Where its first chunk with data begins. -/
  start : Nat
  contents : ByteArray
  /-- That it is "not a resource that should be output implicitly as part of extracting resources from this container" (§8.4.3). -/
  isHidden : Bool := false
  /-- Its hash code, if one is given. -/
  hash : Option ByteArray := none
  /-- "This chunk contains metadata that applies to the resource whose beginning is encoded in the subsequent data chunk or first partial
  data chunk" (§8.4.2). -/
  metadata : List Attribute := []
  /-- "This metadata applies to the resource whose encoding ended in the preceding data chunk or last partial data chunk" (§8.4.7). -/
  footer : List Attribute := []
deriving DecidableEq

/-- What a field of a resource has. -/
def Resource.field (r : Resource) (code : List UInt8) : Option ByteArray :=
  (r.metadata.find? (·.code = code)).map (·.contents)

/-- "id (N bytes): Name field." "Has the following format: name in UTF-8 encoding, length determined by the field length" (§8.4.2). -/
def Resource.name (r : Resource) : Option String := do String.fromUTF8? (← r.field Gen.Brotli.Shared.name)

/-- The name as that of a file: the parts of its path, and whether it is a directory. "Treated generically but may be used as a filename.
If used as a filename, forward slashes '/' should be used as directory separators, relative paths should be used, and filenames ending
in a slash with 0-length content in the matching data chunk should be treated as an empty directory" (§8.4.2). There is none for a path
that is not relative. -/
def Resource.path (r : Resource) : Option (List String × Bool) := do
  let name ← r.name
  if name.startsWith "/" then none
  else
    let isDirectory := name.endsWith "/" && r.contents.size = 0
    return ((name.splitOn "/").filter (· ≠ ""), isDirectory)

/-- "mt (8 bytes): Modification type." "contains microseconds since epoch, as a little-endian, signed two's complement 64-bit integer"
(§8.4.2). -/
def Resource.modified (r : Resource) : Option Int := do
  let bytes ← r.field Gen.Brotli.Shared.modified.1
  return (BitVec.ofNat 64 (bytesFrom bytes 0 bytes.size)).toInt

/-- What a file has. -/
structure File where
  resources : List Resource := []
  /-- "This metadata applies to the whole container instead of a single resource" (§8.4.8). -/
  metadata : List Attribute := []
  /-- All of its chunks but padding, in their order. -/
  chunks : List Chunk := []
deriving DecidableEq

/-- The resources that are meant to come out of a file. -/
def File.shown (f : File) : List Resource := f.resources.filter (!·.isHidden)

/-! ## Decoding chunks (§8.2) -/

/-- What the user of a container brings. -/
structure Environment where
  /-- 256-bit HighwayHash, by which hash codes are checked when it is there. -/
  hash : Option (ByteArray → ByteArray) := none
  /-- "The user of the decoder must be able to provide the dictionary contents given its hash code (even if it comes from this container
  itself) or treat it as an error when the user does not have it available" (§8.2). -/
  dictionary : ByteArray → Option ByteArray := fun _ => none
  rules : Rules := .shared
  limits : Limits := {}

/-- The decoder of a stream that can go on over several chunks: what both sides share, all of its input so far, and where it stopped. -/
structure Decoder where
  rules : Rules
  shared : Shared
  input : ByteArray := .empty
  stop : Stop State Compression.Brotli.Error := ⟨.needsInput, 0, .empty, .start⟩

/-- A decoder after some more input: "The decoder from the previous chunk must be used and its state it had at the end of the previous
chunk must be kept at the start of the decoding of this chunk" (§8.2). -/
def Decoder.goOn (env : Environment) (d : Decoder) (more : ByteArray) : Decoder :=
  let input := d.input ++ more
  { d with input, stop := d.stop.goOn (format d.rules d.shared) env.limits input }

/-- How far a file is read. -/
structure Progress where
  file : File := {}
  place : Place := .between
  /-- The metadata for the resource that comes next. -/
  announced : List Attribute := []
  /-- The parts of a resource that is not whole. -/
  parts : Option Resource := none
  /-- A stream "that was interrupted at the end of the previous chunk" (§8.2). -/
  decoder : Option Decoder := none
  /-- What the central directory and the final footer say, and where the directory begins. -/
  directory : Option (Nat × Nat × List Listed) := none
  footer : Option (Nat × Nat) := none

/-- The contents of a dictionary. "Must point to a full data chunk or a first partial data chunk", "May point to any chunk with content
(data or metadata)", and "The chunk must come in the container earlier than the current chunk." So "Circular references are not allowed
(any dictionary reference that directly or indirectly uses this chunk itself as dictionary)" (§8.2) holds for pointers: a resource that
is not whole yet is none. For repeated metadata, "Compression of these chunks is allowed; however, it is not allowed to use any internal
dictionary except an earlier repeat metadata chunk of this series, and it is not allowed for a metadata chunk to keep the decoder state
if the previous chunk is not a repeat metadata chunk. That is, the series of metadata chunks must be decompressible without using other
chunks of the framing format file" (§8.4.9). -/
def Progress.find (p : Progress) (env : Environment) (type : ChunkType) (r : Reference) : Except Error ByteArray :=
  match r.source with
  | .hash code => match env.dictionary code with
    | some bytes => .ok bytes
    | none => .error .unknownDictionary
  | .resource pointer =>
    if type = .repeatMetadataChunk then .error .pointer
    else match p.file.resources.find? (·.start = pointer) with
      | some r => .ok r.contents
      | none => .error .pointer
  | .chunk pointer =>
    let isAllowed (c : Chunk) : Bool :=
      c.header.start = pointer && (isData c.header.type || isMetadata c.header.type) &&
        (type ≠ .repeatMetadataChunk || c.header.type = .repeatMetadataChunk)
    match p.file.chunks.find? isAllowed with
      | some c => .ok c.contents
      | none => .error .pointer

/-- What the dictionaries of a chunk are together. A serialized one brings its own static dictionaries, and its bytes stand among those
of the others in the order of the references, as the text has no other; "a serialized dictionary may already contain one of those"
(§8.2), and that counts. -/
def Progress.share (p : Progress) (env : Environment) (type : ChunkType) (references : List Reference) : Except Error Shared := do
  let found ← references.mapM fun r => do
    let bytes ← p.find env type r
    if r.isSerialized then
      match SharedStream.read bytes env.rules.dictionary with
      | .ok shared => return (true, shared)
      | .error e => throw (.shared e)
    else return (false, ({ bytes } : Shared))
  if Gen.Brotli.Shared.mostPrefixes < Shared.prefixes found then throw .tooManyDictionaries
  return .join (found.map (·.2))

/-- The contents of a chunk, uncompressed, and the decoder of a stream that goes on after it. "The compressed data has following format
depending on CODEC:" (§8.2)

* "uncompressed: The raw bytes."
* "If "keep decoder", the continuation of the compressed stream that was interrupted at the end of the previous chunk." For repeated
  metadata the chunk before has to be one, too (§8.4.9).
* "brotli: The bytes are in brotli format [RFC7932]", which has no large windows.
* "shared brotli: The bytes are in the shared brotli format specified in Section 7" (§8.2).

The size of the header is that of what this chunk adds: "The uncompressed data size is only of this part of the resource, not of the full
resource" (§8.4.4 to §8.4.6). -/
def Progress.contents (p : Progress) (env : Environment) (data : ByteArray) (h : Header) :
    Except Error (ByteArray × Option Decoder) := do
  let bytes := data.extract h.contents h.stop
  let before ← match h.codec with
    | .uncompressed => if p.decoder.isSome then throw .unfinished else return (bytes, none)
    | .keepDecoder =>
      let isRepeat (c : Chunk) := c.header.type = .repeatMetadataChunk
      if h.type = .repeatMetadataChunk ∧ !(p.file.chunks.getLast?.any (isRepeat ·)) then throw .noDecoder
      match p.decoder with
      | some decoder => pure decoder
      | none => throw .noDecoder
    | .brotli => if p.decoder.isSome then throw .unfinished else pure { rules := { env.rules with largeWindow := none }, shared := .empty }
    | .sharedBrotli =>
      if p.decoder.isSome then throw .unfinished else pure { rules := env.rules, shared := ← p.share env h.type h.references }
  let decoder := before.goOn env bytes
  let output := decoder.stop.out.extract before.stop.out.size decoder.stop.out.size
  let next ← match decoder.stop.why with
    | .done => if (decoder.stop.pos + 7) / 8 = decoder.input.size then pure none else throw .unfinished
    | .needsInput => pure (some decoder)
    | .error e => throw (.stream e)
    | .limit l => throw (.limit l)
  if h.size ≠ some output.size then throw .size
  return (output, next)

/-! ## One chunk after the other -/

/-- Whether a hash code is that of some bytes, as far as the user can tell. -/
def Environment.agrees (env : Environment) (code : Option ByteArray) (contents : ByteArray) : Bool :=
  match env.hash, code with
  | some hash, some code => hash contents = code
  | _, _ => true

/-- A resource with all of its data, which has the hash code that is given for it. -/
def Progress.finish (p : Progress) (env : Environment) (r : Resource) : Except Error Progress :=
  if env.agrees r.hash r.contents then
    .ok { p with parts := none, announced := [], file.resources := p.file.resources ++ [r] }
  else .error .hash

/-- What a file has after one more chunk. -/
def Progress.add (p : Progress) (env : Environment) (data : ByteArray) (h : Header) : Except Error Progress := do
  let some place := p.place.next h.type | throw .order
  let p := { p with place }
  if h.type = .paddingChunk then
    -- "All bytes in this chunk must be zero except for the initial varint that specifies the remaining chunk length" (§8.4.1).
    if (data.extract h.contents h.stop).data.any (· ≠ 0) then throw .padding
    return p
  let (contents, decoder) ← p.contents env data h
  let fields ← if isMetadata h.type then
      metadata (match h.extra with | .repeated type => type | _ => h.type) contents
    else pure []
  let p := { p with decoder, file.chunks := p.file.chunks ++ [{ header := h, contents, fields }] }
  let (isHidden, hash) := match h.extra with
    | .data isHidden hash => (isHidden, hash)
    | _ => (false, none)
  match h.type with
  | .paddingChunk | .repeatMetadataChunk => return p
  | .metadataChunk => return { p with announced := fields }
  | .dataChunk => p.finish env { start := h.start, contents, isHidden, hash, metadata := p.announced }
  | .firstPartialDataChunk =>
    return { p with parts := some { start := h.start, contents, isHidden, metadata := p.announced } }
  | .middlePartialDataChunk => match p.parts with
    | some r => return { p with parts := some { r with contents := r.contents ++ contents } }
    | none => throw .order
  | .lastPartialDataChunk => match p.parts with
    | some r => p.finish env { r with contents := r.contents ++ contents, hash }
    | none => throw .order
  | .footerMetadataChunk => match p.file.resources.getLast? with
    | some r => return { p with file.resources := p.file.resources.dropLast ++ [{ r with footer := fields }] }
    | none => throw .order
  | .globalMetadataChunk => return { p with file.metadata := p.file.metadata ++ fields }
  | .centralDirectoryChunk =>
    -- "There may be only 0 or 1 central directory chunks" (§8.4.12).
    if p.directory.isSome then throw .order
    return { p with directory := some (h.start, ← Container.directory contents) }
  | .finalFooter => return { p with footer := some (← Container.footer contents) }

/-! ## What holds of the whole file -/

/-- The fields with a code. -/
def Chunk.withCode (c : Chunk) (code : List UInt8) : List Attribute := c.fields.filter (·.code = code)

/-- "These chunks optionally repeat metadata that is interleaved between data chunks. To use these chunks, it is necessary to also read
additional information, such as pointers to the original chunks, from the central directory" (§8.4.9). "This set of chunks must follow
the following restrictions:" (§8.4.9)

* "It is optional whether or not repeat metadata chunks are present. If they are present, then they must be present for all metadata
  chunks and footer metadata chunks. There may be only 1 repeat metadata chunk per repeated metadata chunk. They must appear in the same
  order as the chunks appear in the container, which is also the same order as listed in the central directory."
* "If a field is present, it must exactly match the corresponding field of the copied chunk. It is allowed to leave out a field that is
  present in the copied chunk. If a field is present, then it must be present in *all* other repeat metadata chunks when the copied chunk
  contains this field. In other words, if you know you can get the name field from a repeat chunk, you know that you will be able to get
  all names of all resources from all repeat chunks" (§8.4.9). -/
def isRepeated (chunks : List Chunk) : Bool :=
  let copies := chunks.filter (·.header.type = .repeatMetadataChunk)
  let own := chunks.filter fun c => c.header.type = .metadataChunk || c.header.type = .footerMetadataChunk
  let codes := copies.flatMap fun c => c.fields.map (·.code)
  copies = [] || copies.length = own.length && (copies.zip own).all fun (copy, c) =>
    copy.header.extra = .repeated c.header.type && codes.all fun code => copy.withCode code = c.withCode code

/-- "If present, the central directory must list all data and metadata chunks of all types", with "Pointer into the file where this chunk
begins" and "Copy of all the header bytes of the pointed at chunk"; and before them it has "Pointer into the file where the repeat
metadata chunks are located or 0 if they are not present" (§8.4.10). -/
def isListed (data : ByteArray) (chunks : List Chunk) (repeats : Nat) (all : List Listed) : Bool :=
  let first := (chunks.find? (·.header.type = .repeatMetadataChunk)).map (·.header.start)
  repeats = first.getD 0 &&
    all = (chunks.filter fun c => isData c.header.type || isMetadata c.header.type).map fun c =>
      ⟨c.header.start, data.extract c.header.start c.header.contents⟩

/-- What has to hold when the last chunk is read. `hasFooter` is bit 2 of the container flags. "If 0, the file contains no final footer,
may not contain any metadata chunks, may not contain a central directory, and may encode only a single resource (using one or more data
chunks). If 1, the file may contain one or more resources, metadata, and a central directory, and it must contain a final footer" (§8.1): so
there is one chunk of data at least when it is 0 (`docs/open-points.md`),
and "The final footer chunk closes the file and is only present if bit 2 of the initial container flags was set" (§8.4.11). The last two
rules of §8.4.12 have that bit the other way round: the text contradicts itself, and these two places are followed (`docs/open-points.md`). -/
def Progress.check (p : Progress) (data : ByteArray) (hasFooter : Bool) : Except Error File := do
  if p.decoder.isSome then throw .unfinished
  let types := p.file.chunks.map (·.header.type)
  if hasFooter then
    if p.place ≠ .closed then throw .order
  else if p.place = .announced ∨ p.place = .inside ∨ !types.all isData ∨ p.file.resources.length ≠ 1 then throw .order
  if !isRepeated p.file.chunks then throw .repeated
  if let some (_, repeats, all) := p.directory then
    if !isListed data p.file.chunks repeats all then throw .directory
  if let some (size, directory) := p.footer then
    -- "Size of this entire framing format file, including these bytes themselves, or 0 if this size is not given", and "Pointer to the
    -- start of the central directory, or 0 if there is none" (§8.4.11).
    if (size ≠ 0 ∧ size ≠ data.size) ∨ directory ≠ (p.directory.map (·.1)).getD 0 then throw .footer
  return p.file

/-- "multiple times: A chunk, each with the format specified in Section 8.2" (§8.1). Each has a byte at least, so `fuel` is more than
there are chunks. -/
def chunks (env : Environment) (data : ByteArray) : (fuel : Nat) → (pos : Nat) → Progress → Except Error Progress
  | 0, _, _ => .error .tooShort
  | fuel + 1, pos, p =>
    if pos = data.size then .ok p
    else do
      let (h, _) ← (header data data.size).run pos
      chunks env data fuel h.stop (← p.add env data h)

/-- spec 062 FR9: what a file in the framing format has. "4 bytes: File signature in hexadecimal format (bytes 0x91, 0x0a, 0x42, and 0x52).
The first byte contains the invalid WBITS combination for brotli [RFC7932] and large window brotli. 1 byte: Container flags that are 8
bits and have the following meanings:" (§8.1) `version` and `hasFooter`; it says nothing of the other five bits, and nor do we. -/
def read (data : ByteArray) (env : Environment := {}) : Except Error File := do
  let signature := Gen.Brotli.Shared.containerSignature
  if data.size < signature.length + 1 then throw .tooShort
  if (data.extract 0 signature.length).data.toList ≠ signature then throw .signature
  let flags := data[signature.length]!.toNat
  if Gen.Brotli.Shared.version.of flags ≠ 0 then throw .version
  let p ← chunks env data (data.size + 1) (signature.length + 1) {}
  p.check data (Gen.Brotli.Shared.hasFooter.of flags = 1)

/-! ## Writing one -/

/-- A varint in as many bytes as are wanted, which has more of them than it needs when they are too many. -/
def varintIn : (width : Nat) → (n : Nat) → List UInt8
  | 0, _ => []
  | 1, n => [n.toUInt8]
  | width + 1, n => (n % 128 + 128).toUInt8 :: varintIn width (n / 128)

/-- A padding chunk of some bytes. "Since the varint itself takes up bytes as well, when the goal is to introduce a number of padding
bytes, the dependence of the length of the varint on the value it encodes must be taken into account. A single byte varint with a value
of 0 is a padding chunk of length 1. For more padding, use higher varint values. Do not use multiple shorter padding chunks since this is
slower to decode" (§8.4.1). -/
def padding (count : Nat) : List UInt8 :=
  let width := ((List.range Gen.Brotli.Shared.varintBytes).find? fun w => count - (w + 1) < 128 ^ (w + 1)).getD 8 + 1
  varintIn width (count - width) ++ List.replicate (count - width) 0

/-- A chunk from what follows its length. -/
def chunk (body : List UInt8) : List UInt8 := SharedStream.writeVarint body.length ++ body

/-- A field of metadata. -/
def Attribute.write (a : Attribute) : List UInt8 :=
  a.code ++ SharedStream.writeVarint a.contents.size ++ a.contents.data.toList

/-- Metadata as it is. -/
def writeMetadata (type : ChunkType) (fields : List Attribute) : List UInt8 :=
  if fields = [] then [] else
    chunk (type.number.toUInt8 :: Codec.uncompressed.number.toUInt8 :: fields.flatMap Attribute.write)

/-- A resource without compression, and its metadata before and behind it. -/
def Resource.write (r : Resource) : List UInt8 :=
  let flags := (if r.isHidden then 1 else 0) + (if r.hash.isSome then 2 else 0)
  let hash := match r.hash with
    | some code => Gen.Brotli.Shared.hashType.toUInt8 :: code.data.toList
    | none => []
  writeMetadata .metadataChunk r.metadata ++
    chunk (ChunkType.dataChunk.number.toUInt8 :: Codec.uncompressed.number.toUInt8 :: flags :: hash ++ r.contents.data.toList) ++
    writeMetadata .footerMetadataChunk r.footer

/-- A file with some resources as they are, with a final footer that says neither its size nor where a directory is. -/
def write (f : File) : ByteArray :=
  (Gen.Brotli.Shared.containerSignature ++ 4 :: writeMetadata .globalMetadataChunk f.metadata ++ f.resources.flatMap Resource.write ++
    chunk [ChunkType.finalFooter.number.toUInt8, 0, 0]).toByteArray

theorem varintIn_length (width n : Nat) : (varintIn width n).length = width := by
  induction width generalizing n with
  | zero => rfl
  | succ width ih =>
    cases width with
    | zero => rfl
    | succ width => rw [varintIn, List.length_cons, ih]; exact nofun

/-- spec 062 FR9: `padding` has the number of bytes that is wanted, for all that nine bytes of a varint can say. -/
theorem padding_length {count : Nat} (h0 : 0 < count) (h : count < 128 ^ 9) : (padding count).length = count := by
  unfold padding
  dsimp only
  rw [List.length_append, varintIn_length, List.length_replicate]
  cases hf : (List.range Gen.Brotli.Shared.varintBytes).find? fun w => count - (w + 1) < 128 ^ (w + 1) with
  | none =>
    have := List.find?_eq_none.1 hf 8 (List.mem_range.2 (by decide))
    rw [decide_eq_true_eq] at this
    exact absurd (Nat.lt_of_le_of_lt (Nat.sub_le _ _) h) this
  | some w =>
    show w + 1 + (count - (w + 1)) = count
    -- A width more than there are bytes would have been needed for fewer of them, already.
    have least := (List.find?_range_eq_some.1 hf).2.2
    rcases Nat.lt_or_ge count (w + 1) with hc | hc
    · have := least (count - 1) (by omega)
      rw [Bool.not_eq_true', decide_eq_false_iff_not, show count - (count - 1 + 1) = 0 by omega] at this
      exact absurd (Nat.pow_pos (by decide)) this
    · omega

end Compression.Brotli.Container
