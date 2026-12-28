import Compression.Adler32
import Compression.Deflate.Laws

/-!
# zlib (RFC 1950)

A DEFLATE stream between a header of two bytes and the Adler-32 checksum of what it decodes to. "A compliant decompressor must
check CMF, FLG, and ADLER32, and provide an error indication if any of these have incorrect values" (§2.3).
-/

namespace Compression.Zlib

/-- What makes a stream malformed. -/
inductive Error where
  /-- "The FCHECK value must be such that CMF and FLG, when viewed as a 16-bit unsigned integer stored in MSB order (CMF*256 +
  FLG), is a multiple of 31" (§2.2). -/
  | headerCheck
  /-- "A compliant decompressor must give an error indication if CM is not one of the values defined in this specification (only
  the value 8 is permitted in this version)" (§2.3). -/
  | method
  /-- "Values of CINFO above 7 are not allowed in this version of the specification" (§2.2). -/
  | windowSize
  /-- "A compliant decompressor must give an error indication if FDICT is set and DICTID is not the identifier of a known preset
  dictionary" (§2.3). -/
  | dictionary
  | deflate (e : Deflate.Error)
  /-- ADLER32 is not the checksum of the output. -/
  | dataCheck
deriving Repr, DecidableEq

/-- Where in a stream a decoder is. -/
inductive State where
  | header
  /-- In the compressed data, with the preset dictionary. -/
  | body (dictionary : ByteArray) (s : Deflate.State)
  /-- At ADLER32. -/
  | trailer
deriving DecidableEq

/-- The header (§2.2). `dictionaries` are the preset dictionaries that are known. FLEVEL "is not needed for decompression". The
text does not say what a distance beyond the window that CINFO gives means. zlib takes it, and so does this. -/
def header (dictionaries : List ByteArray) : Reader Error (Next State) := do
  let cmf ← .number 8
  let flg ← .number 8
  if (256 * cmf + flg) % 31 ≠ 0 then .fail .headerCheck
  else if cmf % 16 ≠ 8 then .fail .method
  else if cmf / 16 > 7 then .fail .windowSize
  else if flg / 32 % 2 = 0 then pure (.more .nothing (.body .empty .header))
  else
    let id ← .bigEndian 4 0
    let some dictionary := dictionaries.find? (Adler32.of · == id.toUInt32) | .fail .dictionary
    pure (.more .nothing (.body dictionary .header))

/-- "This contains a checksum value of the uncompressed data (excluding any dictionary data)" (§2.2). -/
def trailer (out : ByteArray) : Reader Error (Next State) := do
  .align
  let check ← .bigEndian 4 0
  if check.toUInt32 = Adler32.of out then pure (.last .nothing) else .fail .dataCheck

/-- The next element of a stream. -/
def next (rules : Deflate.Rules) (dictionaries : List ByteArray) : State → (out : ByteArray) → Reader Error (Next State)
  | .header, _ => header dictionaries
  | .body dictionary s, out => do
    match ← (Deflate.next rules dictionary s out).within .deflate with
    | .more p s => pure (.more p (.body dictionary s))
    | .last p => pure (.more p .trailer)
  | .trailer, out => trailer out

/-- zlib streams. -/
@[inline] def format (rules : Deflate.Rules) (dictionaries : List ByteArray) : Format State Error where
  start := .header
  next := next rules dictionaries
  budget left _ := left

/-- What a zlib stream decodes to. "When the other format does not use the preset dictionary feature, a compliant decompressor must
reject any stream in which the FDICT flag is set" (§2.3), so there are no dictionaries unless they are given. -/
def decode (data : ByteArray) (limits : Limits := {}) (rules : Deflate.Rules := .standard)
    (dictionaries : List ByteArray := []) : Decoded Error :=
  (format rules dictionaries).decode data limits

/-! ## The decoder uses exactly the bytes of its stream -/

open Reader

theorem steady_next (rules : Deflate.Rules) (dictionaries : List ByteArray) (s : State) (out : ByteArray) :
    (next rules dictionaries s out).Steady := by
  cases s <;> unfold next
  · unfold header
    steady
  · next dictionary s =>
    have := steady_within (f := Error.deflate) (Deflate.steady_next rules dictionary s out)
    steady
  · unfold trailer
    steady

theorem eager_next (rules : Deflate.Rules) (dictionaries : List ByteArray) (s : State) (out : ByteArray) :
    (next rules dictionaries s out).Eager := by
  cases s <;> unfold next
  · refine eager_bind (eager_number (by decide)) fun _ => ?_
    steady
  · next dictionary s =>
    refine eager_bind (eager_within (Deflate.eager_next rules dictionary s out)) fun _ => ?_
    steady
  · intro data pos a pos' h
    obtain ⟨_, mid, h1, h2⟩ := bind_ok h
    have := steady_align.forward h1
    have h2 := eager_bind (eager_bind (eager_number (by decide)) fun _ => steady_bigEndian _ _) (fun _ => by steady) h2
    omega

theorem lawful (rules : Deflate.Rules) (dictionaries : List ByteArray) : (format rules dictionaries).Lawful where
  steady := steady_next rules dictionaries
  budget {s out data pos p s' pos'} hp h := by
    have := eager_next rules dictionaries s out h
    have := (steady_next rules dictionaries s out).inside hp h
    show 8 * data.size - pos' < 8 * data.size - pos
    omega

/-- spec 062 FR4: "Any data which may appear after ADLER32 are not part of the zlib stream" (§2.2): the decoder uses exactly the
bytes of the stream it decodes. Whatever follows them, the result is the same, and with fewer it asks for more. -/
theorem zlib_consumes_its_stream {data : ByteArray} {limits : Limits} {rules : Deflate.Rules}
    {dictionaries : List ByteArray} (hd : (decode data limits rules dictionaries).ended = .done) :
    (∀ data', data'.extract 0 (decode data limits rules dictionaries).used =
        data.extract 0 (decode data limits rules dictionaries).used →
      decode data' limits rules dictionaries = decode data limits rules dictionaries) ∧
    ∀ n < (decode data limits rules dictionaries).used,
      (decode (data.extract 0 n) limits rules dictionaries).ended = .needsInput :=
  ⟨fun _ h => Format.decode_same (lawful rules dictionaries) hd h,
    fun _ hn => Format.decode_needsInput (lawful rules dictionaries) hd hn⟩

end Compression.Zlib
