import Compression.Adler32
import Compression.Deflate.Laws
import Compression.Gen.Zlib.Format

/-!
# zlib (RFC 1950)

"The purpose of this specification is to define a lossless compressed data format that: Is independent of CPU type, operating
system, file system, and character set, and hence can be used for interchange; Can be produced or consumed, even for an
arbitrarily long sequentially presented input data stream, using only an a priori bounded amount of intermediate storage, and
hence can be used in data communications or similar structures such as Unix filters" (§1.1). "The specification specifies a
compressed data format that can be used for in-memory compression of a sequence of arbitrary bytes" (§1.3): a DEFLATE stream
between a header of two bytes and the Adler-32 checksum of what it decodes to. "Can use a number of different compression methods"
(§1.1), but "Other compressed data formats are not specified in this version of the zlib specification" (§2.2).

"Unless otherwise indicated below, a compliant decompressor must be able to accept and decompress any data set that conforms to
all the specifications presented here" (§1.4). "A compliant decompressor must check CMF, FLG, and ADLER32, and provide an error
indication if any of these have incorrect values" (§2.3).

What the text says to compressors is in `Compression.Deflate.Wrapped` (§1.4, §2.3).
-/

namespace Compression.Zlib

/-- What makes a stream malformed. -/
inductive Error where
  /-- "The FCHECK value must be such that CMF and FLG, when viewed as a 16-bit unsigned integer stored in MSB order (CMF*256 +
  FLG), is a multiple of 31" (§2.2). -/
  | headerCheck
  /-- "A compliant decompressor must give an error indication if CM is not one of the values defined in this specification (only
  the value 8 is permitted in this version), since another value could indicate the presence of new features that would cause
  subsequent data to be interpreted incorrectly" (§2.3). "CM = 15 is reserved. It might be used in a future version of this
  specification to indicate the presence of an extra field before the compressed data" (§2.2) -/
  | method
  /-- "Values of CINFO above 7 are not allowed in this version of the specification. CINFO is not defined in this specification
  for CM not equal to 8" (§2.2): another CM is an error before this one. -/
  | windowSize
  /-- "A compliant decompressor must give an error indication if FDICT is set and DICTID is not the identifier of a known preset
  dictionary" (§2.3). -/
  | dictionary
  /-- An error of the compressed data: "compressed data For compression method 8, the compressed data is stored in the deflate
  compressed data format as described in the document "DEFLATE Compressed Data Format Specification" by L. Peter Deutsch" (§2.2).
  -/
  | deflate (e : Deflate.Error)
  /-- ADLER32 is not the "checksum value of the uncompressed data (excluding any dictionary data)" (§2.2). -/
  | dataCheck
deriving Repr, DecidableEq

/-- Where in a stream a decoder is. -/
inductive State where
  | header
  /-- In the compressed data, with the preset dictionary. "CINFO is the base-2 logarithm of the LZ77 window size, minus eight"
  (§2.2), and `window` is that size. -/
  | body (window : Nat) (dictionary : ByteArray) (s : Deflate.State)
  /-- At ADLER32. -/
  | trailer
deriving DecidableEq

/-- The header (§2.2). "CM (Compression method) This identifies the compression method used in the file. CM = 8 denotes the
"deflate" compression method with a window size up to 32K. This is the method used by gzip and PNG (see references [1] and [2] in
Chapter 3, below, for the reference documents)." The text does not say what a distance beyond the window of CINFO means. zlib
takes it, and so does this. "A decompressor may ignore FLEVEL and still be compliant" (§2.3), and this one does.

"FDICT (Preset dictionary) If FDICT is set, a DICT dictionary identifier is present immediately after the FLG byte. The dictionary
is a sequence of bytes which are initially fed to the compressor without producing any compressed output. DICT is the Adler-32
checksum of this sequence of bytes (see the definition of ADLER32 below). The decompressor can use this identifier to determine
which dictionary has been used by the compressor" (§2.2) `dictionaries` are those that are known. -/
def header (dictionaries : List ByteArray) : Reader Error (Next State) := do
  let cmf ← .number 8
  let flg ← .number 8
  let window := 2 ^ (Gen.Zlib.CINFO.of cmf + 8)
  if (256 * cmf + flg) % Gen.Zlib.checkMultiple ≠ 0 then .fail .headerCheck
  else if Gen.Zlib.CM.of cmf ≠ Gen.Zlib.deflate then .fail .method
  else if Gen.Zlib.CINFO.of cmf > Gen.Zlib.mostCINFO then .fail .windowSize
  else if Gen.Zlib.FDICT.of flg = 0 then pure (.more .nothing (.body window .empty .header))
  else
    let id ← .bigEndian Gen.Zlib.dictidBytes 0
    let some dictionary := dictionaries.find? (Adler32.of · == id.toUInt32) | .fail .dictionary
    pure (.more .nothing (.body window dictionary .header))

/-- "ADLER32 (Adler-32 checksum) This contains a checksum value of the uncompressed data (excluding any dictionary data) computed
according to Adler-32 algorithm" (§2.2). "A decoder that fails to check the ADLER32 checksum value may be subject to undetected
data corruption" (§5), and "It is recommended that systems using this data format provide some means of validating the integrity
of the compressed data" (RFC 1951 §6): this is one. -/
def trailer (out : ByteArray) : Reader Error (Next State) := do
  .align
  let check ← .bigEndian Gen.Zlib.adler32Bytes 0
  if check.toUInt32 = Adler32.of out then pure (.last .nothing) else .fail .dataCheck

/-- The next element of a stream. -/
def next (rules : Deflate.Rules) (dictionaries : List ByteArray) : State → (out : ByteArray) → Reader Error (Next State)
  | .header, _ => header dictionaries
  | .body window dictionary s, out => do
    return (← (Deflate.next rules dictionary 0 s out).within .deflate).inside (.body window dictionary) .trailer
  | .trailer, out => trailer out

/-- zlib streams. -/
@[inline] def format (rules : Deflate.Rules) (dictionaries : List ByteArray) : Format State Error where
  start := .header
  next := next rules dictionaries
  budget left _ := left
  window
    | .body window _ _ => window
    | _ => 0

/-- What a zlib stream decodes to. "Any data which may appear after ADLER32 are not part of the zlib stream" (§2.2). "When the
other format does not use the preset dictionary feature, a compliant decompressor must reject any stream in which the FDICT flag
is set" (§2.3), so there are no dictionaries unless they are given. "When the zlib data format is being used as a part of another
standard format, a compliant decompressor must support all the preset dictionaries specified by the other format" (§2.3): whoever
reads that format gives them here.

"The decompressor can be initialized with the appropriate context by virtually decompressing a compressed version of the
dictionary without producing any output. However for certain compression algorithms such as the deflate algorithm this operation
can be achieved without actually performing any decompression" (§8.1): the dictionary is the `history` of `Deflate.next`. "The
compressor and the decompressor must use exactly the same dictionary. The dictionary may be fixed or may be chosen among a certain
number of predefined dictionaries, according to the kind of input data. The decompressor can determine which dictionary has been
chosen by the compressor by checking the dictionary identifier. This document does not specify the contents of predefined
dictionaries, since the optimal dictionaries are application specific. Standard data formats using this feature of the zlib
specification must precisely define the allowed dictionaries" (§8.1) -/
def decode (data : ByteArray) (limits : Limits := {}) (rules : Deflate.Rules := .standard)
    (dictionaries : List ByteArray := []) : Decoded Error :=
  (format rules dictionaries).decode data limits

/-! ## What a header says -/

/-- FLEVEL, of a header that is taken: "The information in FLEVEL is not needed for decompression; it is there to indicate if
recompression might be worthwhile" (§2.2). A stream with a preset dictionary says it too, whether the dictionary is known or
not. -/
def levelOf? (data : ByteArray) : Option Gen.Zlib.Level :=
  match header [] data 0 with
  | .ok .. | .error .dictionary => some (.of (Gen.Zlib.FLEVEL.of data[1]!.toNat))
  | _ => none

/-! ## The decoder uses exactly the bytes of its stream -/

open Reader

theorem steady_next (rules : Deflate.Rules) (dictionaries : List ByteArray) (s : State) (out : ByteArray) :
    (next rules dictionaries s out).Steady := by
  cases s <;> unfold next
  · unfold header
    steady
  · next window dictionary s =>
    have := steady_within (f := Error.deflate) (Deflate.steady_next rules dictionary 0 s out)
    steady
  · unfold trailer
    steady

theorem eager_next (rules : Deflate.Rules) (dictionaries : List ByteArray) (s : State) (out : ByteArray) :
    (next rules dictionaries s out).Eager := by
  cases s <;> unfold next
  · refine eager_bind (eager_number (by decide)) fun _ => ?_
    steady
  · next window dictionary s =>
    refine eager_bind (eager_within (Deflate.eager_next rules dictionary 0 s out)) fun _ => ?_
    steady
  · intro data pos a pos' h
    obtain ⟨_, mid, h1, h2⟩ := bind_ok h
    have := steady_align.forward h1
    have h2 := eager_bind (eager_bind (eager_number (by decide)) fun _ => steady_bigEndian _ _) (fun _ => by steady) h2
    omega

theorem lawful (rules : Deflate.Rules) (dictionaries : List ByteArray) : (format rules dictionaries).Lawful where
  steady s out := (steady_next rules dictionaries s out).settled
  budget {s out data pos p s' pos'} hp h := by
    have := eager_next rules dictionaries s out h
    have := (steady_next rules dictionaries s out).inside hp h
    show 8 * data.size - pos' < 8 * data.size - pos
    omega

/-- spec 062 FR4: "Any data which may appear after ADLER32 are not part of the zlib stream" (§2.2): a stream is exactly the
bytes that are used, whatever follows them; fewer ask for more; and an error stays. -/
theorem zlib_is_faithful (limits : Limits) (rules : Deflate.Rules) (dictionaries : List ByteArray) :
    Faithful limits (decode · limits rules dictionaries) :=
  Format.faithful (lawful rules dictionaries) limits

/-- A header that is taken is followed by compressed data, and adds nothing to the output. -/
theorem header_more {dictionaries : List ByteArray} {data : ByteArray} {pos pos' : Nat} {p : Piece} {s : State}
    (h : header dictionaries data pos = .ok (.more p s) pos') :
    p.size = 0 ∧ ∃ window dictionary, s = .body window dictionary .header := by
  unfold header at h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
    exact ⟨rfl, _, _, rfl⟩
  · obtain ⟨id, _, _, h⟩ := bind_ok h
    generalize dictionaries.find? _ = known at h
    cases known <;> cases h
    exact ⟨rfl, _, _, rfl⟩

/-- The header says the window, and what follows does not change it. -/
theorem saysWindow (rules : Deflate.Rules) (dictionaries : List ByteArray) : (format rules dictionaries).SaysWindow where
  nothing h := ⟨(header_more h).1, rfl⟩
  later {s out data pos p s' pos'} hs h := by
    refine ⟨?_, rfl⟩
    cases s with
    | header => exact absurd rfl hs
    | body window dictionary s =>
      obtain ⟨element, _, _, h⟩ := bind_ok h
      cases element <;> cases h
      · exact Nat.le_refl _
      · exact Nat.zero_le _
    | trailer =>
      obtain ⟨_, _, _, h⟩ := bind_ok h
      obtain ⟨_, _, _, h⟩ := bind_ok h
      split at h <;> cases h
  once {s out data pos p s' pos'} h := by
    cases s with
    | header => obtain ⟨_, _, _, rfl⟩ := header_more h; exact nofun
    | body window dictionary s =>
      obtain ⟨element, _, _, h⟩ := bind_ok h
      cases element <;> cases h <;> exact nofun
    | trailer =>
      obtain ⟨_, _, _, h⟩ := bind_ok h
      obtain ⟨_, _, _, h⟩ := bind_ok h
      split at h <;> cases h

/-- The number in the first eight bits is the first byte. -/
theorem number_first {data : ByteArray} {n pos : Nat} (h : (Reader.number 8 : Reader Error Nat) data 0 = .ok n pos) :
    n = data[0]!.toNat ∧ pos = 8 := by
  unfold Reader.number at h
  split at h <;> cases h
  refine ⟨?_, rfl⟩
  show (data[0]!.toNat + 256 * 0) >>> 0 &&& (1 <<< 8 - 1) = _
  rw [Nat.mul_zero, Nat.add_zero, Nat.shiftRight_zero, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt data[0]!.toNat_lt

/-- What the window is that streams ask for, by their first byte. -/
def AsksByCinfo (dictionaries : List ByteArray) (asked : ByteArray → Nat) : Prop := ∀ data,
  (∀ p s pos, header dictionaries data 0 = .ok (.more p s) pos →
    asked data = 2 ^ (Gen.Zlib.CINFO.of data[0]!.toNat + 8)) ∧
  ((∀ p s pos, header dictionaries data 0 ≠ .ok (.more p s) pos) → asked data = 0)

/-- spec 062 FR2: the window that a stream asks for, by its first byte, CMF, whose "bits 4 to 7" are CINFO: "CINFO is the base-2
logarithm of the LZ77 window size, minus eight" (§2.2). It asks for that when its header is taken, and for none when the header
is refused or not there yet. -/
theorem asked_window (rules : Deflate.Rules) (dictionaries : List ByteArray) :
    AsksByCinfo dictionaries (format rules dictionaries).asked := by
  intro data
  have start :
      (format rules dictionaries).next (format rules dictionaries).start .empty data 0 = header dictionaries data 0 := rfl
  refine ⟨fun p s pos hn => ?_, fun hn => ?_⟩
  · unfold Format.asked Format.askedAt
    rw [Nat.mul_zero, start, hn]
    unfold header at hn
    obtain ⟨cmf, _, h1, hn⟩ := bind_ok hn
    obtain ⟨_, _, _, hn⟩ := bind_ok hn
    obtain ⟨rfl, _⟩ := number_first h1
    split at hn
    · cases hn
    split at hn
    · cases hn
    split at hn
    · cases hn
    split at hn
    · cases hn; rfl
    · obtain ⟨id, _, _, hn⟩ := bind_ok hn
      generalize dictionaries.find? _ = known at hn
      cases known <;> cases hn
      rfl
  · unfold Format.asked Format.askedAt Format.said
    rw [Nat.mul_zero, start]
    split
    · next h => exact absurd h (hn _ _ _)
    · rfl

/-- spec 062 FR2: limits stop a stream when it says more, or asks for a larger window, and change nothing else. -/
theorem zlib_obeys (limits : Limits) (rules : Deflate.Rules) (dictionaries : List ByteArray) :
    Format.Obeys limits (fun data n => n < (format rules dictionaries).asked data)
      (decode · limits rules dictionaries) (decode · {} rules dictionaries) :=
  Format.obeys_asked (lawful rules dictionaries) (saysWindow rules dictionaries) limits

end Compression.Zlib
