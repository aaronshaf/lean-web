import Compression.Brotli.Compress
import Compression.Gen.Brotli.Coding
import Compression.Gen.Zstd.DictionaryCoding
import Compression.Zstd.Compress

/-!
# Content codings with a dictionary (RFC 9842 §4, §5)

"The "dcb" content encoding identifies a resource that is a "Dictionary-Compressed Brotli" stream" (§4), and "The "dcz" content encoding
identifies a resource that is a "Dictionary-Compressed Zstandard" stream" (§5). Both are a header, by which the dictionary is found, and a
stream of the format. Which response may have one, and where the dictionary comes from, are rules of HTTP (spec 069), and what browsers
do otherwise is `Compression.Coding`'s.
-/

namespace Compression.DictionaryCoding

open Reader Format

/-- A dictionary as HTTP has one. "The dictionary used for the "dcb" content encoding is a "raw" dictionary type as defined in Section 2.1.4
and is treated as a prefix dictionary as defined in Section 8.2 of [SHARED-BROTLI]" (§4), and "The dictionary used for the "dcz" content
encoding is a "raw" dictionary type as defined in Section 2.1.4 and is treated as a raw dictionary as per Section 5 of [ZSTD]" (§5). SHA-256
is `Cryptography`'s, and whoever has the dictionary has its hash. -/
structure Raw where
  content : ByteArray
  /-- "SHA_256_Hash: 32 bytes. SHA-256 hash digest of the dictionary [SHA-256]" (§4, §5). -/
  hash : ByteArray
deriving DecidableEq

/-- What makes a body no such stream. -/
inductive Error (ε : Type) where
  /-- The header does not begin with Magic_Number. -/
  | magic
  /-- The header names another dictionary. -/
  | dictionary
  /-- The dictionary is none for this format. -/
  | unusable
  | stream (e : ε)
deriving Repr, DecidableEq

/-- "A "Dictionary-Compressed Brotli" stream has a fixed header that is followed by a Shared Brotli [SHARED-BROTLI] stream. The header
consists of a fixed 4-byte sequence and a 32-byte hash of the external dictionary that was used" (§4). "A "Dictionary-Compressed Zstandard"
stream is a binary stream that starts with a 40-byte fixed header and is followed by a Zstandard [ZSTD] stream of the response that has been
compressed with an external dictionary" (§5). A body that ends inside of its header needs more. -/
def behindHeader {ε : Type} (magic : List UInt8) (dictionary : Raw) (body : ByteArray) (decode : ByteArray → Except (Error ε) (Decoded ε)) :
    Decoded (Error ε) :=
  let first := body.extract 0 magic.length
  let size := magic.length + Gen.Brotli.dictionaryHashBytes
  let hash := body.extract magic.length size
  if first.data.toList ≠ magic.take first.size then ⟨.empty, 0, .error .magic⟩
  else if hash ≠ dictionary.hash.extract 0 hash.size then ⟨.empty, 0, .error .dictionary⟩
  else if body.size < size then ⟨.empty, 0, .needsInput⟩
  else match decode (body.extract size body.size) with
    | .error e => ⟨.empty, 0, .error e⟩
    | .ok d => ⟨d.output, size + d.used, match d.ended with
      | .done => .done
      | .needsInput => .needsInput
      | .error e => .error (.stream e)
      | .limit l => .limit l⟩

/-! ## `dcb` (§4) -/

/-- What a body with the content coding `Gen.Brotli.dcb` decodes to. "The Shared Brotli stream is created using the referenced external
dictionary and a compression window that is at most 16 MB in size." "Clients that announce support for dcb content encoding MUST be able to
decompress resources that were compressed with a window size of up to 16 MB" (§4): a larger window is a limit that stops the decoder. -/
def dcb (body : ByteArray) (dictionary : Raw) (limits : Limits := {}) (rules : Brotli.Rules := .shared) :
    Decoded (Error Compression.Brotli.Error) :=
  behindHeader Gen.Brotli.dcbMagic dictionary body fun stream =>
    .ok (Brotli.decode stream { limits with window := some (min Gen.Brotli.dcbWindow (limits.window.getD Gen.Brotli.dcbWindow)) } rules
      dictionary.content)

/-! ## `dcz` (§5) -/

/-- The largest window of a body: "Clients that announce support for dcz content encoding MUST be able to decompress resources that were
compressed with a window size of at least 8 MB or 1.25 times the size of the dictionary, whichever is greater, up to a maximum of 128 MB"
(§5). A quarter of a byte is more than the bytes before it. -/
def dczWindow (dictionarySize : Nat) : Nat :=
  min Gen.Zstd.mostDczWindow (max Gen.Zstd.leastDczWindow (Gen.Zstd.dczWindowHundredths * dictionarySize / 100))

/-- Whether a window is lower than the limit, which may end in a quarter of a byte. -/
abbrev isBelowLimit (window dictionarySize : Nat) : Prop :=
  window < Gen.Zstd.mostDczWindow ∧
    (window < Gen.Zstd.leastDczWindow ∨ 100 * window < Gen.Zstd.dczWindowHundredths * dictionarySize)

theorem isBelowLimit.le {window dictionarySize : Nat} (h : isBelowLimit window dictionarySize) : window ≤ dczWindow dictionarySize := by
  obtain ⟨h1, h2⟩ := h
  have : Gen.Zstd.dczWindowHundredths = 125 := rfl
  unfold dczWindow
  omega

/-- What a body with the content coding `Gen.Zstd.dcz` decodes to. "An implementation MAY treat a window size that exceeds the limit as a
decoding error" (§5), which this one does by its limit. A window of the limit itself exceeds nothing, and clients have to be able to read
"a window size of at least 8 MB", so it is taken, though no server may send it (`SendsDcz`, `docs/open-points.md`). "The 40-byte header is
a Zstandard skippable frame (little-endian 0x184D2A5E) with a 32-byte length (little-endian 0x00000020) that is compatible with existing
Zstandard decoders" (§5): `dcz_header_is_skipped`. -/
def dcz (body : ByteArray) (dictionary : Raw) (limits : Limits := {}) (rules : Zstd.Rules := .standard) :
    Decoded (Error Compression.Zstd.Error) :=
  behindHeader Gen.Zstd.dczMagic dictionary body fun stream =>
    match Zstd.Dictionary.raw dictionary.content rules with
    | .error _ => .error .unusable
    | .ok known =>
      let most := dczWindow dictionary.content.size
      .ok (Zstd.decodeFrames stream { limits with window := some (min most (limits.window.getD most)) } rules known)

/-! ## What a server may send -/

/-- A body with its header: "The 36-byte fixed header is as follows:" (§4) and "The 40-byte header consists of a fixed 8-byte sequence followed
by the 32-byte SHA-256 hash of the external dictionary that was used to compress the resource:" (§5). -/
def withHeader (magic : List UInt8) (dictionary : Raw) (stream : ByteArray) : ByteArray :=
  magic.toByteArray ++ dictionary.hash ++ stream

theorem behindHeader_withHeader {ε : Type} {magic : List UInt8} {dictionary : Raw} {stream : ByteArray}
    {decode : ByteArray → Except (Error ε) (Decoded ε)} (hh : dictionary.hash.size = Gen.Brotli.dictionaryHashBytes) {d : Decoded ε}
    (hd : decode stream = .ok d) (he : d.ended = .done) :
    behindHeader magic dictionary (withHeader magic dictionary stream) decode =
      ⟨d.output, magic.length + Gen.Brotli.dictionaryHashBytes + d.used, .done⟩ := by
  have hm : magic.toByteArray.size = magic.length := List.size_toByteArray
  have size : (withHeader magic dictionary stream).size = magic.length + Gen.Brotli.dictionaryHashBytes + stream.size := by
    unfold withHeader
    rw [ByteArray.size_append, ByteArray.size_append, hm, hh]
  have first : (withHeader magic dictionary stream).extract 0 magic.length = magic.toByteArray := by
    unfold withHeader
    rw [ByteArray.append_assoc, ← hm, extract_first]
  have second : (withHeader magic dictionary stream).extract magic.length (magic.length + Gen.Brotli.dictionaryHashBytes) =
      dictionary.hash := by
    unfold withHeader
    rw [ByteArray.append_assoc, ← hm, ← hh, ByteArray.extract_append, Nat.sub_self, Nat.add_sub_cancel_left,
      ByteArray.extract_eq_empty_iff.2 (by omega), ByteArray.empty_append, extract_first]
  have third : (withHeader magic dictionary stream).extract (magic.length + Gen.Brotli.dictionaryHashBytes)
      (withHeader magic dictionary stream).size = stream := by
    unfold withHeader
    have : magic.length + Gen.Brotli.dictionaryHashBytes = (magic.toByteArray ++ dictionary.hash).size := by
      rw [ByteArray.size_append, hm, hh]
    rw [this, extract_rest]
  unfold behindHeader
  dsimp only
  rw [first, second, third, hd, size]
  rw [ite_eq_right (by rw [hm, List.take_length, List.data_toByteArray]; exact fun h => h rfl),
    ite_eq_right (by rw [ByteArray.extract_zero_size]; exact fun h => h rfl), ite_eq_right (by omega)]
  dsimp only
  rw [he]

/-- What a server may send as `dcb` for a resource: its bits are any that a compressor may write with this dictionary, and ask for no larger
window than the clients have to have. -/
structure SendsDcb (dictionary : Raw) (rules : Brotli.Rules) (input : ByteArray) (bits : List Bool) : Prop where
  compresses : Brotli.Compresses rules dictionary.content input bits
  window : (Brotli.format rules dictionary.content).asked (pack bits) ≤ Gen.Brotli.dcbWindow

/-- And as `dcz`. "The window size used will be encoded in the content (currently, this can be expressed in powers of two only) and it MUST be
lower than this limit" (§5). What is in brackets is wrong: a Window_Descriptor has eighths of a power of two too
(`docs/spec-issues/dictionary-zstandard-windows.md`), and a frame with one segment any size. -/
structure SendsDcz (dictionary : Raw) (known : Zstd.Dictionary) (rules : Zstd.Rules) (input stream : ByteArray) : Prop where
  isUsable : Zstd.Dictionary.raw dictionary.content rules = .ok known
  frames : ∃ n, isBelowLimit n dictionary.content.size ∧ Zstd.CompressesWithin rules known n input stream

theorem finds_skip {ε : Type} (n pos : Nat) (bits : List Bool) (h : bits.length = n) : Finds (skip n : Reader ε Unit) pos bits () := by
  intro data hd
  unfold skip
  rw [ite_eq_left (by have := hd.inside; omega), h]

/-- The magic number of the skippable frame that the header is. -/
theorem finds_skippable (pos : Nat) : Finds Zstd.readMagic pos (numberBits 32 0x184D2A5E) false := by
  have parts : numberBits 32 0x184D2A5E = numberBits 8 0x5E ++ (numberBits 8 0x2A ++ (numberBits 8 0x4D ++ numberBits 8 0x18)) := by
    decide +kernel
  have byte (i b : Nat) (possible : Bool × Bool) (hb : b < 2 ^ 8) (pos : Nat) {is1 is2 : Bool}
      (h1 : (possible.1 && b = Gen.Zstd.Magic_Number / 256 ^ i % 256) = is1)
      (h2 : (possible.2 && b / (if i = 0 then 16 else 1) = Gen.Zstd.skippableMagic / 256 ^ i % 256 / (if i = 0 then 16 else 1)) = is2)
      (h : is2 = true) : Finds (Zstd.magicByte i possible) pos (numberBits 8 b) (is1, is2) := by
    unfold Zstd.magicByte
    refine finds_map (finds_number hb pos) ?_
    dsimp only
    rw [h1, h2, h]
    cases is1 <;> exact finds_pure _ _
  rw [parts]
  unfold Zstd.readMagic
  refine finds_bind (byte 0 0x5E (true, true) (is1 := false) (by decide) _ (by decide +kernel) (by decide +kernel) rfl) ?_
  refine finds_bind (byte 1 0x2A (false, true) (is1 := false) (by decide) _ (by decide +kernel) (by decide +kernel) rfl) ?_
  refine finds_bind (byte 2 0x4D (false, true) (is1 := false) (by decide) _ (by decide +kernel) (by decide +kernel) rfl) ?_
  exact finds_map (byte 3 0x18 (false, true) (is1 := false) (by decide) _ (by decide +kernel) (by decide +kernel) rfl) (finds_pure _ _)

/-- spec 062 FR9: "The 40-byte header is a Zstandard skippable frame" (§5): a decoder of Zstandard that knows nothing of `dcz` gives no
output for it and goes on behind it, whatever the hash is. -/
theorem dcz_header_is_skipped (rules : Zstd.Rules) (known : Zstd.Dictionary) (hash : ByteArray)
    (h : hash.size = Gen.Brotli.dictionaryHashBytes) :
    Zstd.decode (Gen.Zstd.dczMagic.toByteArray ++ hash) {} rules known = ⟨.empty, 40, .done⟩ := by
  have bits : bytesBits Gen.Zstd.dczMagic.toByteArray = numberBits 32 0x184D2A5E ++ numberBits 32 32 := by decide +kernel
  have whole : Gen.Zstd.dczMagic.toByteArray ++ hash = pack (numberBits 32 0x184D2A5E ++ numberBits 32 32 ++ bytesBits hash) := by
    rw [← bits, ← bytesBits_append, pack_bytesBits]
  have goes : Goes (Zstd.format rules known) 0 .empty .start (numberBits 32 0x184D2A5E ++ numberBits 32 32) .empty (Zstd.State.userData 31) := by
    refine .trans (.one (p := .nothing) (s₁ := Zstd.State.skippable) ?_) (.one (p := .nothing) (s₁ := Zstd.State.userData 31) ?_)
    · show Finds (Zstd.next rules known .start .empty) _ _ _
      unfold Zstd.next
      refine finds_map (finds_skippable _) ?_
      exact finds_pure _ _
    · show Finds (Zstd.next rules known .skippable .empty) _ _ _
      unfold Zstd.next
      refine finds_map (a := 32) (finds_number (by decide) _) ?_
      exact finds_pure _ _
  have last : Finds ((Zstd.format rules known).next (.userData 31) .empty) (numberBits 32 0x184D2A5E ++ numberBits 32 32).length
      (bytesBits hash) (.last .nothing) := by
    show Finds (Zstd.next rules known (.userData 31) .empty) _ _ _
    unfold Zstd.next
    refine finds_map (a := ()) (finds_skip _ _ _ ?_) (finds_pure _ _)
    rw [bytesBits_length, h]
    rfl
  rw [whole]
  refine (decode_goes_last (Zstd.lawful rules known) goes last rfl).trans ?_
  rw [← whole]
  show (⟨.empty, _, _⟩ : Decoded _) = _
  rw [ByteArray.size_append, h]
  rfl

/-! ## What is sent is read -/

/-- spec 062 FR3, FR4, FR9: whatever a server may send as `dcb` decodes to the resource. -/
theorem sent_dcb_decodes {dictionary : Raw} {rules : Brotli.Rules} {input : ByteArray} {bits : List Bool}
    (hh : dictionary.hash.size = Gen.Brotli.dictionaryHashBytes) (h : SendsDcb dictionary rules input bits) :
    dcb (withHeader Gen.Brotli.dcbMagic dictionary (pack bits)) dictionary {} rules =
      ⟨input, Gen.Brotli.dcbMagic.length + Gen.Brotli.dictionaryHashBytes + (pack bits).size, .done⟩ := by
  have all := Brotli.compressed_streams_decode h.compresses
  have obeys := Brotli.brotli_obeys { window := some Gen.Brotli.dcbWindow } rules dictionary.content
  have same := obeys.same (data := pack bits) fun l hl => by
    cases l with
    | output => exact nomatch (obeys.output hl).1
    | ratio => obtain ⟨_, hr, _⟩ := obeys.ratio hl; cases hr
    | window =>
      obtain ⟨n, hn, ha⟩ := obeys.window.1 hl
      cases hn
      exact absurd ha (Nat.not_lt.2 h.window)
  refine (behindHeader_withHeader hh (d := ⟨input, (pack bits).size, .done⟩) ?_ rfl)
  rw [show min Gen.Brotli.dcbWindow (({} : Limits).window.getD Gen.Brotli.dcbWindow) = Gen.Brotli.dcbWindow from Nat.min_self _]
  exact congrArg Except.ok (same.symm.trans all)

/-- spec 062 FR3, FR4, FR9: whatever a server may send as `dcz` decodes to the resource. -/
theorem sent_dcz_decodes {dictionary : Raw} {known : Zstd.Dictionary} {rules : Zstd.Rules} {input stream : ByteArray}
    (hh : dictionary.hash.size = Gen.Brotli.dictionaryHashBytes) (h : SendsDcz dictionary known rules input stream) :
    dcz (withHeader Gen.Zstd.dczMagic dictionary stream) dictionary {} rules =
      ⟨input, Gen.Zstd.dczMagic.length + Gen.Brotli.dictionaryHashBytes + stream.size, .done⟩ := by
  obtain ⟨n, hn, hs⟩ := h.frames
  have within : Zstd.CompressesWithin rules known (dczWindow dictionary.content.size) input stream :=
    hs.mono fun ⟨bits, h, hw, hb⟩ => ⟨bits, h, Nat.le_trans hw hn.le, hb⟩
  refine behindHeader_withHeader hh (d := ⟨input, stream.size, .done⟩) ?_ rfl
  rw [h.isUsable]
  dsimp only
  rw [show min (dczWindow dictionary.content.size) (({} : Limits).window.getD (dczWindow dictionary.content.size)) =
    dczWindow dictionary.content.size from Nat.min_self _]
  exact congrArg Except.ok (Zstd.compressed_within_decodes within)

end Compression.DictionaryCoding
