import Compression.Brotli.SharedStream
import Compression.Brotli.Stream

/-!
# The chunks of the framing format (RFC 9841 §8.1 to §8.4)

"The framing format is a container format that allows storage of multiple resources and references dictionaries" (RFC 9841 §1.1).
Here is how the parts of a file are read, one after the other. `Compression.Brotli.Container` has what they come to.
-/

namespace Compression.Brotli.Container

open Gen.Brotli.Shared (ChunkType Codec)
open SharedStream (Bytes take number)

/-- What makes a file no container: where "the decoder must reject the data stream as invalid", or a value is not what it must be. -/
inductive Error where
  /-- The bytes end before the file does. -/
  | tooShort
  /-- "4 bytes: File signature in hexadecimal format (bytes 0x91, 0x0a, 0x42, and 0x52)" (§8.1). -/
  | signature
  /-- "Version indicator that must be b'00. Otherwise, the decoder must reject the data stream as invalid" (§8.1). -/
  | version
  /-- A number, or a dictionary stream, that is none (§4, §5). -/
  | shared (e : SharedStream.Error)
  /-- CHUNK_TYPE is none of those that there are (§8.2). -/
  | chunkType
  /-- CODEC is none of those that there are (§8.2). -/
  | codec
  /-- A combination of the flags of a dictionary reference that is invalid, or bits of them that are not 0 (§8.2). -/
  | referenceFlags
  /-- More dictionaries than "1 serialized dictionary and 15 prefix dictionaries maximum" (§8.2). -/
  | tooManyDictionaries
  /-- A type of hash that is not the "[o]nly supported value: 3" (§8.2, §8.4.3). -/
  | hashType
  /-- A pointer that is none to an earlier chunk of the kind that it has to be (§8.2). -/
  | pointer
  /-- No dictionary has this hash code: the decoder must "treat it as an error when the user does not have it available" (§8.2). -/
  | unknownDictionary
  /-- The flags of data that must be zero (§8.4.3 to §8.4.6). -/
  | dataFlags
  /-- The hash code of a resource is not the one that is given (§8.4.3, §8.4.6). -/
  | hash
  /-- "Uncompressed size in bytes of the data contained within the compressed stream" is another one (§8.2). -/
  | size
  /-- A stream that its last chunk does not end, or that ends before its chunk does (§8.2). -/
  | unfinished
  /-- There is no decoder to keep (§8.2). -/
  | noDecoder
  /-- What is wrong with the compressed data of a chunk (§8.2). -/
  | stream (e : Compression.Brotli.Error)
  /-- The limits of the decoder stop it. -/
  | limit (l : Limit)
  /-- "All bytes in this chunk must be zero" (§8.4.1). -/
  | padding
  /-- "If the decoder encounters a lowercase field that it does not recognize for the current chunk type, non-ASCII characters, or
  non-alpha characters", or a field ends behind its chunk (§8.3). -/
  | field
  /-- The "[c]hunk type of repeated chunk" is neither metadata nor footer metadata, or the chunk does not repeat what it has to
  (§8.4.9). -/
  | repeated
  /-- The central directory does not list the chunks that there are, or does not end where its chunk does (§8.4.10). -/
  | directory
  /-- The final footer does not have the size of the file or the place of the directory (§8.4.11). -/
  | footer
  /-- "The chunk ordering must follow the rules described below. If the decoder sees otherwise, it must reject the data stream as
  invalid" (§8.4.12). -/
  | order
deriving Repr, DecidableEq

/-- What reads some parts of a file: their errors are those of `SharedStream`. -/
def lift {α : Type} (r : Bytes α) : StateT Nat (Except Error) α := fun i => match r i with
  | .ok a => .ok a
  | .error .tooShort => .error .tooShort
  | .error e => .error (.shared e)

abbrev Parser := StateT Nat (Except Error)

/-- One byte. -/
def byte (data : ByteArray) : Parser Nat := lift (number data 1)

/-- A number as §4 has it. -/
def varint (data : ByteArray) : Parser Nat := lift (SharedStream.varint data)

/-- Some bytes. -/
def bytes (data : ByteArray) (count : Nat) : Parser ByteArray := lift (take data count)

/-! ## Dictionary references (§8.2) -/

/-- What a dictionary reference points to. -/
inductive Source where
  /-- "Internal dictionary reference to a full resource by pointer, which can span one or more chunks. Must point to a full data chunk
  or a first partial data chunk" (§8.2). -/
  | resource (pointer : Nat)
  /-- "Internal dictionary reference to single chunk contents by pointer. May point to any chunk with content (data or metadata). If a
  partial data chunk, only this part is the dictionary" (§8.2). -/
  | chunk (pointer : Nat)
  /-- "Reference to a dictionary by hash code of a resource. The dictionary can come from an external source, such as a different
  container. The user of the decoder must be able to provide the dictionary contents given its hash code (even if it comes from this
  container itself) or treat it as an error when the user does not have it available" (§8.2). -/
  | hash (code : ByteArray)
deriving DecidableEq

/-- A dictionary by its source, and whether it is "Serialized dictionary in the shared brotli format as specified in
Section 5" or a "Prefix dictionary, set in front of the sliding window" (§8.2). -/
structure Reference where
  source : Source
  isSerialized : Bool
deriving DecidableEq

/-- "1 byte: Type of hash used. Only supported value: 3, indicating 256-bit HighwayHash [HWYHASH]", and "32 bytes: 256-bit
HighwayHash checksum" (§8.2, §8.4.3). -/
def hashCode (data : ByteArray) : Parser ByteArray := do
  if (← byte data) ≠ Gen.Brotli.Shared.hashType then throw .hashType
  bytes data Gen.Brotli.Shared.hashBytes

/-- One reference: its flags of a byte, and then "If hash-based:" a hash code, and "If pointer based: Varint-encoded pointer to its
chunk in this container" (§8.2). For the contents of a single chunk, "In this case, the dictionary type is not allowed to be a
serialized dictionary" (§8.2). -/
def reference (data : ByteArray) : Parser Reference := do
  let flags ← byte data
  if Gen.Brotli.Shared.noReference.of flags ≠ 0 then throw .referenceFlags
  let kind := Gen.Brotli.Shared.kind.of flags
  if kind ≠ Gen.Brotli.Shared.isPrefix ∧ kind ≠ Gen.Brotli.Shared.isSerialized then throw .referenceFlags
  let isSerialized := kind = Gen.Brotli.Shared.isSerialized
  let source := Gen.Brotli.Shared.source.of flags
  if source = Gen.Brotli.Shared.fromResource then return ⟨.resource (← varint data), isSerialized⟩
  else if source = Gen.Brotli.Shared.fromChunk then
    if isSerialized then throw .referenceFlags
    return ⟨.chunk (← varint data), false⟩
  else if source = Gen.Brotli.Shared.fromHash then return ⟨.hash (← hashCode data), isSerialized⟩
  else throw .referenceFlags

/-- "1 byte: Number of dictionary references. Multiple dictionary references are possible with the following restrictions: there can be
1 serialized dictionary and 15 prefix dictionaries maximum (a serialized dictionary may already contain one of those)" (§8.2). What
a serialized one has itself is counted when its contents are there (`share`). -/
def references (data : ByteArray) : Parser (List Reference) := do
  let count ← byte data
  let all ← (List.range count).mapM fun _ => reference data
  if Gen.Brotli.Shared.mostSerialized < all.countP (·.isSerialized) ∨ Gen.Brotli.Shared.mostPrefixes < all.countP (!·.isSerialized)
  then throw .tooManyDictionaries
  return all

/-! ## Headers (§8.2) -/

/-- "X bytes: Extra header bytes, depending on CHUNK_TYPE. If present, they are specified in the subsequent sections" (§8.2). -/
inductive Extra where
  | none
  /-- Of a data chunk: "1 byte: Flags:" and "If hash code is given:" that one (§8.4.3). -/
  | data (isHidden : Bool) (hash : Option ByteArray)
  /-- "1 byte: Chunk type of repeated chunk (metadata chunk or footer metadata chunk)" (§8.4.9). -/
  | repeated (type : ChunkType)
deriving DecidableEq

/-- What a chunk says before its contents. -/
structure Header where
  /-- Where the chunk begins in the file. -/
  start : Nat
  type : ChunkType
  codec : Codec := .uncompressed
  /-- "varint: Uncompressed size in bytes of the data contained within the compressed stream" (§8.2), for all other codecs than the one
  that compresses nothing. -/
  size : Option Nat := .none
  references : List Reference := []
  extra : Extra := .none
  /-- Where its contents begin and end: "remaining bytes: The chunk contents" (§8.2). -/
  contents : Nat
  stop : Nat
deriving DecidableEq

/-- The extra bytes of a kind of chunk: those of data and of its parts, and those of repeated metadata.

* "bit 0: If true, indicates this is not a resource that should be output implicitly as part of extracting resources from this
  container. Instead, it may be referred to only explicitly, e.g., as a dictionary reference by hash code or offset. This flag should
  be set for data used as dictionary to improve compression of actual resources. bit 1: If true, hash code is given. bits 2-7: Must
  be zero" (§8.4.3).
* For a first part, "This chunk contains partial data of a resource" (§8.4.4), "The format of this chunk is the same as the format of a data chunk (Section 8.4.3) except for the differences noted
  below. The second bit of flags must be set to 0 and no hash code given" (§8.4.4); for one in the middle, "This chunk contains partial data of a resource and is neither the first nor the last part of the full
  resource" (§8.4.5), "The first and second bits of flags must be set to 0" (§8.4.5); and for the last one, "This chunk contains the final
  piece of partial data of a resource" (§8.4.6), "The first bit of flags must be set to 0. If a hash code is given, the hash
  code of the full resource (concatenated from all previous chunks and this chunk) is given in this chunk" (§8.4.6). -/
def extraOf (data : ByteArray) (type : ChunkType) : Parser Extra :=
  let flags (mayHide mayHash : Bool) : Parser Extra := do
    let flags ← byte data
    let isHidden := Gen.Brotli.Shared.isHidden.of flags = 1
    let hasHash := Gen.Brotli.Shared.hasHash.of flags = 1
    if Gen.Brotli.Shared.noFlag.of flags ≠ 0 ∨ isHidden ∧ !mayHide ∨ hasHash ∧ !mayHash then throw .dataFlags
    return .data isHidden (← if hasHash then some <$> hashCode data else pure none)
  match type with
  | .dataChunk => flags true true
  | .firstPartialDataChunk => flags true false
  | .middlePartialDataChunk => flags false false
  | .lastPartialDataChunk => flags false true
  | .repeatMetadataChunk => do
    match ChunkType.of? (← byte data) with
    | some .metadataChunk => return .repeated .metadataChunk
    | some .footerMetadataChunk => return .repeated .footerMetadataChunk
    | _ => throw .repeated
  | _ => return .none

/-- The header of a chunk. "varint: Length of this chunk excluding this varint but including all next header bytes and data. If the
value is 0, then the chunk type byte is not present and the chunk type is assumed to be 0." "If CHUNK_TYPE is not padding chunk,
central directory, or final footer:" a codec, and "If CODEC is not "uncompressed":" a size, and "If CODEC is "shared brotli":" the
dictionaries (§8.2). "The central directory chunk is always uncompressed and does not have the codec byte" (§8.4.10). `most` is where
the chunk has to end at the latest. -/
def header (data : ByteArray) (most : Nat) : Parser Header := do
  let start ← get
  let length ← varint data
  let first ← get
  if length = 0 then return { start, type := .paddingChunk, contents := first, stop := first }
  let stop := first + length
  if most < stop then throw .tooShort
  let some type := ChunkType.of? (← byte data) | throw .chunkType
  let plain := type = .paddingChunk ∨ type = .centralDirectoryChunk ∨ type = .finalFooter
  let (codec, size, references) ← (if plain then return (.uncompressed, none, []) else do
    let some codec := Codec.of? (← byte data) | throw .codec
    let size ← if codec = .uncompressed then pure none else some <$> varint data
    return (codec, size, ← if codec = .sharedBrotli then references data else pure []) :
      Parser (Codec × Option Nat × List Reference))
  let extra ← extraOf data type
  let contents ← get
  if stop < contents then throw .tooShort
  return { start, type, codec, size, references, extra, contents, stop }

/-! ## Metadata (§8.3) -/

/-- A field: "2 bytes: Code to identify this metadata field", "varint: Length of the content of this field in bytes, excluding the
code bytes and this varint", and "N bytes: The contents of this field" (§8.3). -/
structure Attribute where
  code : List UInt8
  contents : ByteArray
deriving DecidableEq

def isLower (b : UInt8) : Bool := 0x61 ≤ b.toNat && b.toNat ≤ 0x7A

def isUpper (b : UInt8) : Bool := 0x41 ≤ b.toNat && b.toNat ≤ 0x5A

/-- What a field says of a resource, by its code. "id (N bytes): Name field. May appear 0 or 1 times. Has the following format: name in
UTF-8 encoding, length determined by the field length. Treated generically but may be used as a filename" and "mt (8 bytes):
Modification type. May appear 0 or 1 times. Has the following format: contains microseconds since epoch, as a little-endian, signed
two's complement 64-bit integer" (§8.4.2). For all other kinds of metadata, "There are no lowercase field types defined for footer
metadata" (§8.4.7) and "There are no lowercase field types defined for global metadata" (§8.4.8). -/
def isKnown (type : ChunkType) (code : List UInt8) (contents : ByteArray) : Bool :=
  type = .metadataChunk &&
    (code = Gen.Brotli.Shared.name && (String.fromUTF8? contents).isSome ||
      code = Gen.Brotli.Shared.modified.1 && contents.size = Gen.Brotli.Shared.modified.2)

/-- The fields in some contents. "All the metadata chunk types use the following format for the uncompressed content:" (§8.3), and each of them says so: "The contents of this chunk follows the format described in Section 8.3"
(§8.4.2, §8.4.7, §8.4.8, §8.4.9). As to the code, "This must be two lowercase or two uppercase alpha ASCII characters. If the decoder encounters a lowercase field that it does not
recognize for the current chunk type, non-ASCII characters, or non-alpha characters, the decoder must reject the data stream as
invalid. Uppercase codes may be used for custom user metadata and can be ignored by a compliant decoder" (§8.3): "custom user field:
Any two uppercase ASCII characters" (§8.4.2), and "Uppercase field types can be used as custom user data" (§8.4.7, §8.4.8). "The last
field is reached when the chunk content end is reached. If the length of the last field does not end at the same byte as the end of
the uncompressed content of the chunk, the decoder must reject the data stream as invalid" (§8.3). Each field has three bytes at
least, so `fuel` is more than there are of them. -/
def attributes (type : ChunkType) (data : ByteArray) : (fuel : Nat) → Parser (List Attribute)
  | 0 => throw .field
  | fuel + 1 => do
    if (← get) = data.size then return []
    let code := (← bytes data Gen.Brotli.Shared.codeBytes).data.toList
    let contents ← bytes data (← varint data)
    if code.all isLower && !isKnown type code contents || !(code.all isLower || code.all isUpper) then throw .field
    let rest ← attributes type data fuel
    -- `id` and `mt` "[m]ay appear 0 or 1 times" (§8.4.2).
    if code.all isLower && rest.any (·.code = code) then throw .field
    return ⟨code, contents⟩ :: rest

/-- The fields that a chunk of metadata has. -/
def metadata (type : ChunkType) (contents : ByteArray) : Except Error (List Attribute) :=
  match (attributes type contents (contents.size + 1)).run 0 with
  | .ok (fields, _) => .ok fields
  | .error _ => .error .field

/-! ## The central directory and the final footer (§8.4.10, §8.4.11) -/

/-- A chunk in the central directory: "varint: Pointer into the file where this chunk begins. varint: Number of header bytes N used
below. N bytes: Copy of all the header bytes of the pointed at chunk, including total size, chunk type byte, codec, uncompressed size,
dictionary references, and X extra header bytes. The content is not repeated here" (§8.4.10). -/
structure Listed where
  pointer : Nat
  header : ByteArray
deriving DecidableEq

/-- Every chunk that is listed. "The last listed chunk is reached when the end of the contents of the central directory are
reached. If the end does not match the last byte of the central directory, the decoder must reject the data stream as invalid"
(§8.4.10). -/
def listed (data : ByteArray) : (fuel : Nat) → Parser (List Listed)
  | 0 => throw .directory
  | fuel + 1 => do
    if (← get) = data.size then return []
    let pointer ← varint data
    let header ← bytes data (← varint data)
    return ⟨pointer, header⟩ :: (← listed data fuel)

/-- "It instead has the following format: varint: Pointer into the file where the repeat metadata chunks are located or 0 if they are not
present", and then the chunks (§8.4.10). -/
def directory (contents : ByteArray) : Except Error (Nat × List Listed) :=
  match (do return (← varint contents, ← listed contents (contents.size + 1)) : Parser (Nat × List Listed)).run 0 with
  | .ok (found, _) => .ok found
  | .error _ => .error .directory

/-- "A reversed varint has the same format as a varint but its bytes are in reversed order, and it is designed to be parsed from the end
of the file towards the beginning" (§8.4.11). For the final footer, "This chunk has the following content, which is always
uncompressed:" (§8.4.11) "reversed varint: Size of this entire framing format
file, including these bytes themselves, or 0 if this size is not given. reversed varint: Pointer to the start of the central
directory, or 0 if there is none" (§8.4.11). The one that is read first from the end of the file is the second. -/
def footer (contents : ByteArray) : Except Error (Nat × Nat) :=
  let backwards := contents.data.toList.reverse.toByteArray
  match (do
    let directory ← varint backwards
    let size ← varint backwards
    if (← get) ≠ backwards.size then throw .footer
    return (size, directory) : Parser (Nat × Nat)).run 0 with
  | .ok (found, _) => .ok found
  | .error _ => .error .footer

end Compression.Brotli.Container
