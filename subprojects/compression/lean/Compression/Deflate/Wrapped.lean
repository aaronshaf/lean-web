import Compression.Deflate.Compress
import Compression.Gzip
import Compression.Zlib

/-!
# What a compressor may write as zlib and gzip (RFC 1950 §2.3, RFC 1952 §2.3.1.2)

Both are DEFLATE between a header and a trailer. What of these a compressor has to say and what it may say is here, and that
every stream of that kind decodes to its input.
-/

namespace Compression

open Reader Format

/-! ## DEFLATE inside of a format -/

/-- What a compressor writes from a place on, with the bits before it: blocks, and a last one. `reaches` says what it may copy. -/
def Deflate.CompressesAt (rules : Deflate.Rules) (reaches : (length distance : Nat) → Bool) (history : ByteArray) (pos : Nat)
    (input : ByteArray) (bits : List Bool) : Prop :=
  ∃ first out last, Deflate.Blocks rules reaches history pos .empty first out ∧
    Deflate.Block rules reaches history (pos + first.length) out true last input ∧ bits = first ++ last

/-- How a DEFLATE stream is gone through in another format, whose state after it is `after`. -/
theorem Deflate.CompressesAt.goes {τ ε' : Type} {G : Format τ ε'} {rules : Deflate.Rules}
    {reaches : (length distance : Nat) → Bool} {history input : ByteArray} {pos : Nat} {bits : List Bool}
    (h : Deflate.CompressesAt rules reaches history pos input bits) {outer : Deflate.State → τ} {after : τ}
    (step : ∀ {s out pos bits e}, Finds ((Deflate.written reaches rules history).next s out) pos bits e →
      Finds (G.next (outer s) out) pos bits (e.inside outer after))
    (hs : ∀ s, G.settle s = s) : Goes G pos .empty (outer .header) bits input after := by
  obtain ⟨first, out, last, hb, hl, rfl⟩ := h
  have inner := @Goes.inside _ _ (Deflate.written reaches rules history) _ _ G outer (fun h => step h)
    (fun s => by rw [hs]; rfl)
  obtain ⟨bits₁, out₁, s, bits₂, p, rfl, hg, rfl, hf⟩ := hl.goes
  have ends := Goes.one (F := G) (step hf)
  rw [hs] at ends
  rw [← List.append_assoc]
  refine ((inner hb.goes).trans (inner hg)).trans ?_
  rw [List.length_append, ← Nat.add_assoc]
  exact ends

/-- What is written from the start of a byte on is the same as from the start of a stream. -/
theorem Deflate.Compresses.at_zero {rules : Deflate.Rules} {reaches : (length distance : Nat) → Bool} {history input : ByteArray}
    {bits : List Bool} : Deflate.Compresses rules reaches history input bits ↔ Deflate.CompressesAt rules reaches history 0 input bits := by
  unfold Deflate.Compresses Deflate.CompressesAt
  simp only [Nat.zero_add]

/-! ## zlib -/

namespace Zlib

/-- What a compressor writes before the compressed data: "A compliant compressor must produce streams with correct CMF, FLG and
ADLER32, but need not support preset dictionaries. When the zlib data format is used as part of another standard data format, the
compressor may use only preset dictionaries that are specified by this other data format. If this other format does not use the
preset dictionary feature, the compressor must not set the FDICT flag" (RFC 1950 §2.3). `dictionaries` are those that the other
format specifies, `info` is CINFO, and `level` is one of the four that FLEVEL can say. -/
inductive HeaderBits (dictionaries : List ByteArray) (info : Nat) : (dictionary : ByteArray) → List Bool → Prop where
  | plain {level check} : info ≤ Gen.Zlib.mostCINFO → level < 4 → check < 32 →
    (256 * (8 + 16 * info) + (check + 64 * level)) % Gen.Zlib.checkMultiple = 0 →
    HeaderBits dictionaries info .empty (numberBits 8 (8 + 16 * info) ++ numberBits 8 (check + 64 * level))
  /-- The identifier has to be that of one dictionary: "The decompressor can use this identifier to determine which dictionary has
  been used by the compressor" (§2.2). -/
  | preset {level check dictionary} : info ≤ Gen.Zlib.mostCINFO → level < 4 → check < 32 →
    (256 * (8 + 16 * info) + (check + 32 + 64 * level)) % Gen.Zlib.checkMultiple = 0 →
    dictionaries.find? (Adler32.of · == Adler32.of dictionary) = some dictionary →
    HeaderBits dictionaries info dictionary (numberBits 8 (8 + 16 * info) ++ numberBits 8 (check + 32 + 64 * level) ++
      bigEndianBits Gen.Zlib.dictidBytes (Adler32.of dictionary).toNat)

/-- Whether a copy stays in the window that the header says: "For CM = 8, CINFO is the base-2 logarithm of the LZ77 window size, minus
eight (CINFO=7 indicates a 32K window size)" (§2.2). -/
def reaches (info : Nat) (_length distance : Nat) : Bool := distance ≤ 2 ^ (info + 8)

/-- What a compressor may write for an input: "a compliant compressor must produce data sets that conform to all the
specifications presented here" (RFC 1950 §1.4). It copies nothing from farther back than the window that it says, though a decoder
takes such a copy (`docs/open-points.md`). -/
def Compresses (rules : Deflate.Rules) (dictionaries : List ByteArray) (input : ByteArray) (bits : List Bool) : Prop :=
  ∃ info dictionary head body fill, HeaderBits dictionaries info dictionary head ∧
    Deflate.CompressesAt rules (reaches info) dictionary head.length input body ∧
    head.length + body.length + fill.length = 8 * ((head.length + body.length + 7) / 8) ∧
    bits = head ++ body ++ fill ++ bigEndianBits Gen.Zlib.adler32Bytes (Adler32.of input).toNat

theorem method_byte : ∀ info < 8, 8 + 16 * info < 2 ^ 8 ∧ Gen.Zlib.CM.of (8 + 16 * info) = Gen.Zlib.deflate ∧
    Gen.Zlib.CINFO.of (8 + 16 * info) = info := by decide +kernel

theorem flags_byte : ∀ level < 4, ∀ check < 32, ∀ preset < 2, check + 32 * preset + 64 * level < 2 ^ 8 ∧
    Gen.Zlib.FDICT.of (check + 32 * preset + 64 * level) = preset := by decide +kernel

/-- What the two bytes of a header say. -/
theorem header_bytes {info level check preset : Nat} (h1 : info ≤ Gen.Zlib.mostCINFO) (h2 : level < 4) (h3 : check < 32)
    (h4 : preset < 2) : 8 + 16 * info < 2 ^ 8 ∧ check + 32 * preset + 64 * level < 2 ^ 8 ∧
      Gen.Zlib.CM.of (8 + 16 * info) = Gen.Zlib.deflate ∧ Gen.Zlib.CINFO.of (8 + 16 * info) = info ∧
      Gen.Zlib.FDICT.of (check + 32 * preset + 64 * level) = preset :=
  have ⟨a, b, c⟩ := method_byte info (Nat.lt_succ_of_le h1)
  have ⟨d, e⟩ := flags_byte level h2 check h3 preset h4
  ⟨a, d, b, c, e⟩

theorem HeaderBits.finds {dictionaries : List ByteArray} {info : Nat} {dictionary : ByteArray} {bits : List Bool}
    (h : HeaderBits dictionaries info dictionary bits) :
    Finds (header dictionaries) 0 bits (.more .nothing (.body (2 ^ (info + 8)) dictionary .header)) := by
  cases h with
  | @plain level check h1 h2 h3 h4 =>
    have ⟨b1, b2, b3, b4, b5⟩ := header_bytes (preset := 0) h1 h2 h3 (by decide)
    rw [Nat.mul_zero, Nat.add_zero] at b2 b5
    unfold header
    refine finds_bind (finds_number b1 0) (finds_map (finds_number b2 _) ?_)
    dsimp only
    rw [b3, b4, b5, ite_eq_right (by simp [h4]), ite_eq_right (by simp), ite_eq_right (by omega), ite_eq_left rfl]
    exact finds_pure _ _
  | @preset level check _ h1 h2 h3 h4 h5 =>
    have ⟨b1, b2, b3, b4, b5⟩ := header_bytes (preset := 1) h1 h2 h3 (by decide)
    rw [Nat.mul_one] at b2 b5
    unfold header
    rw [List.append_assoc]
    refine finds_bind (finds_number b1 0) (finds_bind (finds_number b2 _) ?_)
    dsimp only
    rw [b3, b4, b5, ite_eq_right (by simp [h4]), ite_eq_right (by simp), ite_eq_right (by omega), ite_eq_right (by decide)]
    refine finds_map (finds_bigEndian Gen.Zlib.dictidBytes _ 0 _ ?_) ?_
    · exact Nat.lt_of_lt_of_le (UInt32.toNat_lt _) (by decide)
    · rw [Nat.zero_mul, Nat.zero_add]
      have : (Adler32.of dictionary).toNat.toUInt32 = Adler32.of dictionary := by simp
      rw [this, h5]
      exact finds_pure _ _

/-- A stream that a compressor writes is made of elements of a format, when that reads the header and the trailer as this one does, and
what is between them as `Deflate.written` does with the window of the header. -/
theorem Compresses.elements {rules : Deflate.Rules} {dictionaries : List ByteArray} {input : ByteArray} {bits : List Bool}
    (h : Compresses rules dictionaries input bits) {G : Format State Error} (start : G.start = .header) (settle : ∀ s, G.settle s = s)
    (first : G.next .header .empty = header dictionaries) (last : ∀ out, G.next .trailer out = trailer out)
    (step : ∀ {info dictionary s out pos bits e}, Finds ((Deflate.written (reaches info) rules dictionary).next s out) pos bits e →
      Finds (G.next (.body (2 ^ (info + 8)) dictionary s) out) pos bits (e.inside (.body (2 ^ (info + 8)) dictionary) .trailer)) :
    G.Elements input bits := by
  obtain ⟨info, dictionary, head, body, fill, h1, h2, h3, rfl⟩ := h
  have begin : Goes G 0 .empty .header head .empty (.body (2 ^ (info + 8)) dictionary .header) := by
    have := Goes.one (F := G) (s := .header) (out := .empty) (by rw [first]; exact h1.finds)
    rwa [settle] at this
  have mid := begin.trans (h2.goes step settle |> fun h => by rwa [Nat.zero_add])
  rw [← start] at mid
  refine ⟨_, _, _, fill ++ bigEndianBits Gen.Zlib.adler32Bytes (Adler32.of input).toNat, .nothing, mid, ?_, rfl,
    by simp only [List.append_assoc]⟩
  rw [last]
  unfold trailer
  rw [List.length_append]
  refine finds_bind (finds_align h3) (finds_map (finds_bigEndian Gen.Zlib.adler32Bytes _ 0 _ ?_) ?_)
  · exact Nat.lt_of_lt_of_le (UInt32.toNat_lt _) (by decide)
  · rw [Nat.zero_mul, Nat.zero_add]
    have : (Adler32.of input).toNat.toUInt32 = Adler32.of input := by simp
    rw [this, ite_eq_left rfl]
    exact finds_pure _ _

/-- spec 062 FR3, FR4: whatever a compressor writes as a zlib stream decodes to its input. -/
theorem compressed_streams_decode {rules : Deflate.Rules} {dictionaries : List ByteArray} {input : ByteArray} {bits : List Bool}
    (h : Compresses rules dictionaries input bits) :
    decode (pack bits) {} rules dictionaries = ⟨input, (pack bits).size, .done⟩ :=
  (h.elements (G := format rules dictionaries) rfl (fun _ => rfl) rfl (fun _ => rfl) fun h =>
    finds_map (finds_within _ (Deflate.finds_farther h.of_holding)) (finds_pure _ _)).allows (lawful rules dictionaries)

/-- The next element of a stream for whoever keeps only the window that the header says, and takes only what a compressor may write. -/
def nextWritten (rules : Deflate.Rules) (dictionaries : List ByteArray) : State → (out : ByteArray) → Reader Error (Next State)
  | .body window dictionary s, out => do
    return (← ((Deflate.written (fun _ distance => distance ≤ window) rules dictionary).next s out).within .deflate).inside
      (.body window dictionary) .trailer
  | s, out => next rules dictionaries s out

/-- The streams that a compressor may write, as a format of their own. -/
def written (rules : Deflate.Rules) (dictionaries : List ByteArray) : Format State Error :=
  { format rules dictionaries with next := nextWritten rules dictionaries }

theorem lawful_written (rules : Deflate.Rules) (dictionaries : List ByteArray) : (written rules dictionaries).Lawful := by
  have steady (s : State) (out : ByteArray) : (nextWritten rules dictionaries s out).Steady := by
    cases s with
    | body window dictionary s =>
      have := steady_within (f := Error.deflate) (steady_holding (Deflate.steady_nextWithin (fun _ distance => distance ≤ window)
        rules dictionary 0 s out) (Deflate.isWritable rules s out) .literalLengths)
      exact steady_bind this fun _ => steady_pure _
    | header => exact steady_next rules dictionaries .header out
    | trailer => exact steady_next rules dictionaries .trailer out
  have eager (s : State) (out : ByteArray) : (nextWritten rules dictionaries s out).Eager := by
    cases s with
    | body window dictionary s =>
      have own : ((Deflate.written (fun _ distance => distance ≤ window) rules dictionary).next s out).Eager := fun h =>
        Deflate.eager_nextWithin _ rules dictionary 0 s out (holding_ok.1 h).1
      show (((Deflate.written (fun _ distance => distance ≤ window) rules dictionary).next s out).within Error.deflate >>=
        fun e => pure (e.inside (State.body window dictionary) State.trailer)).Eager
      exact eager_bind (eager_within own) fun _ => steady_pure _
    | header => exact eager_next rules dictionaries .header out
    | trailer => exact eager_next rules dictionaries .trailer out
  refine ⟨fun s out => (steady s out).settled, fun {s out data pos p s' pos'} hp h => ?_⟩
  have := eager s out h
  have := (steady s out).inside hp h
  show 8 * data.size - pos' < 8 * data.size - pos
  omega

/-- spec 062 FR3: whoever keeps only as much of the output as CINFO says reads every stream that a compressor may write. So whether some
bytes are such a stream can be tried. -/
theorem compressed_streams_are_written {rules : Deflate.Rules} {dictionaries : List ByteArray} {input : ByteArray} {bits : List Bool}
    (h : Compresses rules dictionaries input bits) :
    (written rules dictionaries).decode (pack bits) = ⟨input, (pack bits).size, .done⟩ :=
  (h.elements (G := written rules dictionaries) rfl (fun _ => rfl) rfl (fun _ => rfl) fun h =>
    finds_map (finds_within _ h) (finds_pure _ _)).allows (lawful_written rules dictionaries)

/-! ### The compressed data alone -/

/-- What stands between the header and ADLER32 of a zlib stream without a dictionary: "Some platforms may only provide methods to output
and process compressed data with a zlib header and an Adler-32 checksum. On such platforms, developers need to write stub code to remove
and complement the zlib and Adler-32 checksum by themselves" (RFC 7692 §7.3). -/
def remove (stream : ByteArray) : ByteArray := stream.extract 2 (stream.size - Gen.Zlib.adler32Bytes)

/-- And a DEFLATE stream with both of them, for its output: a header for 32 KB, and the checksum. -/
def complement (stream output : ByteArray) : ByteArray :=
  [0x78, 0x01].toByteArray ++ stream ++ pack (bigEndianBits Gen.Zlib.adler32Bytes (Adler32.of output).toNat)

theorem adler_length (output : ByteArray) : (bigEndianBits Gen.Zlib.adler32Bytes (Adler32.of output).toNat).length = 32 := by
  have : ∀ (count n : Nat), (bigEndianBits count n).length = 8 * count := fun count n => by
    induction count with
    | zero => rfl
    | succ count ih => rw [bigEndianBits, List.length_append, numberBits_length, ih]; omega
  exact this _ _

/-- spec 062 FR3, FR12: what is left of a zlib stream decodes to its output. -/
theorem removed_streams_decode {rules : Deflate.Rules} {input : ByteArray} {bits : List Bool} (h : Compresses rules [] input bits) :
    Deflate.decode (remove (pack bits)) {} rules = ⟨input, (remove (pack bits)).size, .done⟩ := by
  obtain ⟨info, dictionary, head, body, fill, h1, ⟨first, out, last, hb, hl, rfl⟩, h3, rfl⟩ := h
  have ⟨h16, he⟩ : head.length = 16 ∧ dictionary = .empty := by
    cases h1 with
    | plain => exact ⟨by rw [List.length_append, numberBits_length, numberBits_length], rfl⟩
    | preset _ _ _ _ h5 => cases h5
  subst he
  have h8 : (first ++ last ++ fill).length % 8 = 0 := by rw [List.length_append]; omega
  have parts : pack (head ++ (first ++ last) ++ fill ++ bigEndianBits Gen.Zlib.adler32Bytes (Adler32.of input).toNat) =
      pack head ++ (pack (first ++ last ++ fill) ++ pack (bigEndianBits Gen.Zlib.adler32Bytes (Adler32.of input).toNat)) := by
    rw [List.append_assoc, List.append_assoc, pack_append (by omega), ← List.append_assoc (first ++ last), pack_append h8]
  have s1 : (pack head).size = 2 := by rw [pack_size, h16]
  have s3 : (pack (bigEndianBits Gen.Zlib.adler32Bytes (Adler32.of input).toNat)).size = Gen.Zlib.adler32Bytes := by
    rw [pack_size, adler_length]; rfl
  have left : remove (pack (head ++ (first ++ last) ++ fill ++ bigEndianBits Gen.Zlib.adler32Bytes (Adler32.of input).toNat)) =
      pack (first ++ last ++ fill) := by
    unfold remove
    rw [parts, ByteArray.size_append, ByteArray.size_append, s3, ← Nat.add_assoc, Nat.add_sub_cancel]
    rw [show (2 : Nat) = (pack head).size + 0 from s1.symm]
    exact ByteArray.extract_append_size_add.trans extract_first
  rw [left]
  rw [h16] at hb hl
  have all : Deflate.Compresses rules (reaches info) .empty input (first ++ last) :=
    ⟨first, out, last, (Deflate.Blocks.moves 2).1 hb, (Deflate.Block.moves 2).1 hl, rfl⟩
  refine (Format.allows_iff (Deflate.lawful rules .empty) (fun s out => Deflate.steady_next rules .empty 0 s out)).2
    ⟨_, all.areElements, (hasBits_append.1 (hasBits_pack _)).1, ?_⟩
  rw [pack_size, List.length_append (bs := fill)]
  omega

/-- spec 062 FR3, FR12: and a DEFLATE stream with both is one that a compressor may write as a zlib stream. -/
theorem complemented_streams_decode {rules : Deflate.Rules} {input : ByteArray} {bits : List Bool}
    (h : Deflate.Compresses rules (reaches 7) .empty input bits) :
    decode (complement (pack bits) input) {} rules = ⟨input, (complement (pack bits) input).size, .done⟩ := by
  obtain ⟨first, out, last, hb, hl, rfl⟩ := h
  let fill := List.replicate (8 * (((first ++ last).length + 7) / 8) - (first ++ last).length) false
  have length : (first ++ last).length + fill.length = 8 * (((first ++ last).length + 7) / 8) := by
    rw [List.length_replicate]; omega
  have own : Compresses rules [] input (numberBits 8 (8 + 16 * 7) ++ numberBits 8 (1 + 64 * 0) ++ (first ++ last) ++ fill ++
      bigEndianBits Gen.Zlib.adler32Bytes (Adler32.of input).toNat) := by
    refine ⟨7, .empty, _, _, fill, .plain (by decide) (by decide) (by decide) (by decide), ⟨first, out, last, ?_, ?_, rfl⟩, ?_, rfl⟩
    · exact (Deflate.Blocks.moves 2).2 hb
    · exact (Deflate.Block.moves 2).2 hl
    · rw [List.length_append, numberBits_length, numberBits_length]; omega
  have same : complement (pack (first ++ last)) input = pack (numberBits 8 (8 + 16 * 7) ++ numberBits 8 (1 + 64 * 0) ++ (first ++ last) ++
      fill ++ bigEndianBits Gen.Zlib.adler32Bytes (Adler32.of input).toNat) := by
    have padded : pack (first ++ last ++ fill) = pack (first ++ last) := pack_zeros _ _ (by omega)
    unfold complement
    rw [List.append_assoc _ (first ++ last), pack_append (a := _ ++ (_ ++ fill)) (by
        rw [List.length_append, List.length_append, List.length_append (bs := fill), numberBits_length, numberBits_length]; omega),
      pack_append (a := numberBits 8 _ ++ _) (by rw [List.length_append, numberBits_length, numberBits_length]), padded]
    rfl
  rw [same]
  exact compressed_streams_decode own

end Zlib

/-! ## gzip -/

namespace Gzip

/-- What a compressor chooses to say in a header. "A compliant compressor must produce files with correct ID1, ID2, CM, CRC32, and
ISIZE, but may set all the other fields in the fixed-length part of the header to default values (255 for OS, 0 for all others).
The compressor must set all reserved bits to zero" (RFC 1952 §2.3.1.2). -/
structure Choice where
  /-- FTEXT: "an optional indication, which the compressor may set by checking a small amount of the input data to see whether any
  non-ASCII characters are present" (§2.3.1). -/
  isText : Bool := false
  /-- MTIME, XFL and OS. -/
  time : Nat := 0
  extraFlags : Nat := 0
  system : Nat := 255
  /-- The extra field, the original file name and the file comment, for each of which there is a flag. -/
  extra : Option ByteArray := none
  name : Option ByteArray := none
  comment : Option ByteArray := none
  /-- FHCRC: whether there is a "CRC16 for the gzip header" (§2.3.1). -/
  hasCheck : Bool := false
deriving DecidableEq

/-- Whether a compressor may set XFL to this: "The "deflate" method (CM = 8) sets these flags as follows: XFL = 2 - compressor used maximum
compression, slowest algorithm XFL = 4 - compressor used fastest algorithm" (§2.3.1), and 0 is the default value (§2.3.1.2). -/
def isExtraFlags (n : Nat) : Bool := n = 0 || n = Gen.Gzip.maximumXFL || n = Gen.Gzip.fastestXFL

/-- Whether it may set OS to this: "The currently defined values are as follows:" (§2.3.1). -/
def isSystem (n : Nat) : Bool := (Gen.Gzip.systems.map (·.1)).contains n

/-- Whether some bytes may be the extra field: "It consists of a series of subfields, each of the form" that `subfieldsFrom` reads, and
"Subfield IDs with SI2 = 0 are reserved for future use" (§2.3.1.1). -/
def isExtra (bytes : ByteArray) : Bool := (subfieldsFrom bytes (bytes.size + 1) 0).any (·.all (·.id.2 ≠ 0))

/-- What the text has for the fields, and that the two texts are "zero-terminated" (§2.3.1). -/
structure Choice.Fits (c : Choice) : Prop where
  time : c.time < 2 ^ 32
  extraFlags : isExtraFlags c.extraFlags = true
  system : isSystem c.system = true
  extra : ∀ bytes, c.extra = some bytes → bytes.size < 2 ^ 16 ∧ isExtra bytes = true
  /-- "The name must consist of ISO 8859-1 (LATIN-1) characters", and so must the comment (§2.3.1). Every byte is one here (`latin1`),
  control characters among them, of which the text asks for one: the line feed. -/
  name : ∀ bytes, c.name = some bytes → ∀ b ∈ bytes.data.toList, b ≠ 0
  comment : ∀ bytes, c.comment = some bytes → ∀ b ∈ bytes.data.toList, b ≠ 0

theorem Choice.Fits.bytes {c : Choice} (h : c.Fits) : c.extraFlags < 2 ^ 8 ∧ c.system < 2 ^ 8 := by
  have flags : Gen.Gzip.maximumXFL < 2 ^ 8 ∧ Gen.Gzip.fastestXFL < 2 ^ 8 := by decide
  have systems : ∀ s ∈ Gen.Gzip.systems.map (·.1), s < 2 ^ 8 := by decide
  have h1 := h.extraFlags
  simp only [isExtraFlags, Bool.or_eq_true, decide_eq_true_eq] at h1
  exact ⟨by omega, systems _ (List.contains_iff_mem.1 h.system)⟩

/-- FLG, whose reserved bits are zero. -/
def Choice.flags (c : Choice) : Nat :=
  c.isText.toNat + 2 * c.hasCheck.toNat + 4 * c.extra.isSome.toNat + 8 * c.name.isSome.toNat + 16 * c.comment.isSome.toNat

theorem Choice.flags_say (c : Choice) : c.flags < 2 ^ 5 ∧ Gen.Gzip.FTEXT.of c.flags = c.isText.toNat ∧
    Gen.Gzip.FHCRC.of c.flags = c.hasCheck.toNat ∧ Gen.Gzip.FEXTRA.of c.flags = c.extra.isSome.toNat ∧
    Gen.Gzip.FNAME.of c.flags = c.name.isSome.toNat ∧ Gen.Gzip.FCOMMENT.of c.flags = c.comment.isSome.toNat := by
  have : ∀ a b x y z : Bool, a.toNat + 2 * b.toNat + 4 * x.toNat + 8 * y.toNat + 16 * z.toNat < 2 ^ 5 ∧
      Gen.Gzip.FTEXT.of (a.toNat + 2 * b.toNat + 4 * x.toNat + 8 * y.toNat + 16 * z.toNat) = a.toNat ∧
      Gen.Gzip.FHCRC.of (a.toNat + 2 * b.toNat + 4 * x.toNat + 8 * y.toNat + 16 * z.toNat) = b.toNat ∧
      Gen.Gzip.FEXTRA.of (a.toNat + 2 * b.toNat + 4 * x.toNat + 8 * y.toNat + 16 * z.toNat) = x.toNat ∧
      Gen.Gzip.FNAME.of (a.toNat + 2 * b.toNat + 4 * x.toNat + 8 * y.toNat + 16 * z.toNat) = y.toNat ∧
      Gen.Gzip.FCOMMENT.of (a.toNat + 2 * b.toNat + 4 * x.toNat + 8 * y.toNat + 16 * z.toNat) = z.toNat := by
    decide +kernel
  exact this _ _ _ _ _

/-- The first ten bytes as a number (§2.3). -/
def Choice.first (c : Choice) : Nat :=
  31 + 2 ^ 8 * (139 + 2 ^ 8 * (8 + 2 ^ 8 * (c.flags + 2 ^ 8 * (c.time + 2 ^ 32 * (c.extraFlags + 2 ^ 8 * c.system)))))

/-- The header that a decoder has after the first ten bytes. -/
def Choice.start (c : Choice) : Header :=
  ({ flags := c.flags, time := c.time, extraFlags := c.extraFlags, system := c.system } : Header).with Gen.Gzip.headBytes c.first

/-- What a byte does to a header, and what some bytes do that are kept. -/
def Header.after (h : Header) (bytes : List UInt8) : Header := bytes.foldl (fun h b => h.with 1 b.toNat) h

/-- The bits of a header, and the header that a decoder has after them. Each part is there when its flag is. -/
inductive HeaderBits (c : Choice) : List Bool → Header → Prop where
  | mk {extra name comment check : List Bool} {h₁ h₂ h₃ : Header} :
    (match c.extra with
      | some bytes => extra = numberBits 16 bytes.size ++ bytesBits bytes ∧
          h₁ = { (c.start.with 2 bytes.size).after bytes.data.toList with extra := bytes }
      | none => extra = [] ∧ h₁ = c.start) →
    (match c.name with
      | some bytes => name = bytesBits bytes ++ numberBits 8 0 ∧
          h₂ = ({ h₁.after bytes.data.toList with name := bytes } : Header).with 1 0
      | none => name = [] ∧ h₂ = h₁) →
    (match c.comment with
      | some bytes => comment = bytesBits bytes ++ numberBits 8 0 ∧
          h₃ = ({ h₂.after bytes.data.toList with comment := bytes } : Header).with 1 0
      | none => comment = [] ∧ h₃ = h₂) →
    (check = if c.hasCheck then numberBits 16 (h₃.crc.toNat % 65536) else []) →
    HeaderBits c (numberBits 80 c.first ++ extra ++ name ++ comment ++ check) h₃

/-- What a compressor may write for an input as one member: "a compliant compressor must produce files that conform to all the
specifications presented here" (RFC 1952 §1.4). -/
def Compresses (rules : Deflate.Rules) (c : Choice) (input : ByteArray) (bits : List Bool) : Prop :=
  c.Fits ∧ ∃ head h body fill, HeaderBits c head h ∧ Deflate.CompressesAt rules (fun _ _ => true) .empty head.length input body ∧
    head.length + body.length + fill.length = 8 * ((head.length + body.length + 7) / 8) ∧
    bits = head ++ body ++ fill ++ numberBits 32 (Crc32.of input).toNat ++ numberBits 32 (input.size % 2 ^ 32)

/-! ### They decode to the input -/

theorem with_flags (h : Header) (n v : Nat) : (h.with n v).flags = h.flags := by
  induction n generalizing h v with
  | zero => rfl
  | succ n ih => rw [Header.with, ih]

theorem after_flags (bytes : List UInt8) : ∀ h : Header, (h.after bytes).flags = h.flags := by
  induction bytes with
  | nil => intro h; rfl
  | cons b bytes ih => intro h; exact (ih _).trans (with_flags h 1 b.toNat)

/-- The first ten bytes say what was chosen. -/
theorem first_says {c : Choice} (hc : c.Fits) :
    Gen.Gzip.FLG.of c.first = c.flags ∧ Gen.Gzip.MTIME.of c.first = c.time ∧ Gen.Gzip.XFL.of c.first = c.extraFlags ∧
      Gen.Gzip.OS.of c.first = c.system := by
  have hf : c.flags < 2 ^ 8 := Nat.lt_of_lt_of_le c.flags_say.1 (by decide)
  have h1 := hc.time
  have ⟨h2, h3⟩ := hc.bytes
  have field (low count : Nat) (rest a b : Nat) (hr : rest < 2 ^ low) (ha : a < 2 ^ count) :
      (Field.mk low count).of (rest + 2 ^ low * (a + 2 ^ count * b)) = a := by
    unfold Field.of
    rw [Nat.shiftRight_eq_div_pow, Nat.one_shiftLeft, Nat.add_mul_div_left _ _ (Nat.two_pow_pos low), Nat.div_eq_of_lt hr,
      Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  unfold Choice.first
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := field 24 8 (31 + 2 ^ 8 * (139 + 2 ^ 8 * 8)) c.flags (c.time + 2 ^ 32 * (c.extraFlags + 2 ^ 8 * c.system)) (by omega) hf
    rw [← this]; congr 1; omega
  · have := field 32 32 (31 + 2 ^ 8 * (139 + 2 ^ 8 * (8 + 2 ^ 8 * c.flags))) c.time (c.extraFlags + 2 ^ 8 * c.system) (by omega) h1
    rw [← this]; congr 1; omega
  · have := field 64 8 (31 + 2 ^ 8 * (139 + 2 ^ 8 * (8 + 2 ^ 8 * (c.flags + 2 ^ 8 * c.time)))) c.extraFlags c.system (by omega) h2
    rw [← this]; congr 1; omega
  · have := field 72 8 (31 + 2 ^ 8 * (139 + 2 ^ 8 * (8 + 2 ^ 8 * (c.flags + 2 ^ 8 * (c.time + 2 ^ 32 * c.extraFlags))))) c.system 0
      (by omega) h3
    rw [← this]; congr 1; omega

variable {rules : Deflate.Rules}

/-- The first ten bytes are read as what was chosen. -/
theorem finds_header {c : Choice} (hc : c.Fits) : Finds (header {}) 0 (numberBits 80 c.first)
    (.more .nothing (if Gen.Gzip.FEXTRA.of c.flags = 1 then .extraLength c.start else afterExtra c.start)) := by
  have hf : c.flags < 2 ^ 5 := c.flags_say.1
  have h1 := hc.time
  have ⟨h2, h3⟩ := hc.bytes
  have ⟨s1, s2, s3, s4⟩ := first_says hc
  have parts : numberBits 80 c.first = numberBits 16 (31 + 2 ^ 8 * 139) ++ (numberBits 16 (8 + 2 ^ 8 * c.flags) ++
      numberBits 48 (c.time + 2 ^ 32 * (c.extraFlags + 2 ^ 8 * c.system))) := by
    rw [← numberBits_add 16 48 _ _ (by omega), ← numberBits_add 16 (16 + 48) _ _ (by decide)]
    congr 1
    unfold Choice.first
    omega
  have fields (first second : Nat) (h1 : first < 2 ^ 16) (h2 : second < 2 ^ 16) :
      Gen.Gzip.CM.of (first + 2 ^ 16 * second) = second % 2 ^ 8 ∧ Gen.Gzip.FLG.of (first + 2 ^ 16 * second) = second / 2 ^ 8 := by
    constructor
    · show (_ >>> 16) % (1 <<< 8) = _
      rw [Nat.shiftRight_eq_div_pow, Nat.one_shiftLeft]; omega
    · show (_ >>> 24) % (1 <<< 8) = _
      rw [Nat.shiftRight_eq_div_pow, Nat.one_shiftLeft]; omega
  have ⟨f1, f2⟩ := fields (31 + 2 ^ 8 * 139) (8 + 2 ^ 8 * c.flags) (by decide) (by omega)
  have none : ∀ f < 2 ^ 5, Gen.Gzip.reserved.of f = 0 := by decide +kernel
  have both : (31 + 2 ^ 8 * 139) + 2 ^ 16 * (8 + 2 ^ 8 * c.flags) + 2 ^ 32 * (c.time + 2 ^ 32 * (c.extraFlags + 2 ^ 8 * c.system)) =
      c.first := by unfold Choice.first; omega
  rw [parts]
  unfold header
  refine finds_bind (finds_number (by decide) 0) ?_
  dsimp only
  rw [ite_eq_right (by decide)]
  refine finds_bind (finds_number (by omega) _) ?_
  rw [f1, f2, ite_eq_right (by show ¬ _ ≠ (8 : Nat); omega), show (8 + 2 ^ 8 * c.flags) / 2 ^ 8 = c.flags by omega, none _ hf,
    ite_eq_right (by simp)]
  refine finds_map (finds_number (n := 48) (by omega) _) ?_
  rw [both, s1, s2, s3, s4]
  show Finds (pure (Next.more Piece.nothing (if Gen.Gzip.FEXTRA.of c.start.flags = 1 then State.extraLength c.start else
    afterExtra c.start))) _ _ _
  rw [show c.start.flags = c.flags from with_flags _ _ _]
  exact finds_pure _ _

/-- Some bytes that are gone through one by one, each of which `step` puts to a header. -/
theorem goes_bytes (state : Header → State) (keep : Header → UInt8 → Header) (ok : UInt8 → Prop) (out : ByteArray)
    (hn : ∀ h b pos, ok b → Finds ((format rules).next (state h) out) pos (numberBits 8 b.toNat)
      (.more .nothing (state (keep (h.with 1 b.toNat) b)))) :
    ∀ (bytes : List UInt8) (h : Header) (pos : Nat), (∀ b ∈ bytes, ok b) → Goes (format rules) pos out (state h)
      (bytes.flatMap fun b => numberBits 8 b.toNat) out (state (bytes.foldl (fun h b => keep (h.with 1 b.toNat) b) h))
  | [], _, _, _ => .here
  | b :: bytes, h, pos, hb => by
    rw [List.flatMap_cons, List.foldl_cons]
    exact .step (hn h b pos (hb b (List.mem_cons_self ..)))
      (goes_bytes state keep ok out hn bytes _ _ fun b h => hb b (List.mem_cons_of_mem _ h))

/-- A part of a header that keeps bytes: what it has, and the header with other bytes there. -/
structure Part where
  get : Header → ByteArray
  set : Header → ByteArray → Header
  get_with : ∀ h v, get (h.with 1 v) = get h
  get_set : ∀ h e, get (set h e) = e
  set_with : ∀ h e v, (set h e).with 1 v = set (h.with 1 v) e
  set_set : ∀ h e e', set (set h e) e' = set h e'
  set_get : ∀ h, set h (get h) = h

def Part.extra : Part := ⟨Header.extra, fun h e => { h with extra := e }, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
  fun _ _ _ => rfl, fun _ => rfl⟩
def Part.name : Part := ⟨Header.name, fun h e => { h with name := e }, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
  fun _ _ _ => rfl, fun _ => rfl⟩
def Part.comment : Part := ⟨Header.comment, fun h e => { h with comment := e }, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
  fun _ _ _ => rfl, fun _ => rfl⟩

/-- One more byte for a part. -/
def Part.push (p : Part) (h : Header) (b : UInt8) : Header := p.set h ((p.get h).push b)

/-- Bytes that a part keeps one by one are there together. -/
theorem Part.fold (p : Part) : ∀ (bytes : List UInt8) (h : Header),
    bytes.foldl (fun h b => p.push (h.with 1 b.toNat) b) h = p.set (h.after bytes) (p.get h ++ bytes.toByteArray)
  | [], h => by
    rw [show ([] : List UInt8).toByteArray = .empty from rfl, ByteArray.append_empty]
    exact (p.set_get h).symm
  | b :: bytes, h => by
    have after : ∀ (bytes : List UInt8) (h : Header) (e : ByteArray), (p.set h e).after bytes = p.set (h.after bytes) e := by
      intro bytes
      induction bytes with
      | nil => intro h e; rfl
      | cons b bytes ih => intro h e; exact (congrArg (Header.after · bytes) (p.set_with h e b.toNat)).trans (ih _ _)
    rw [List.foldl_cons, p.fold bytes, Part.push, after, p.set_set, p.get_set, p.get_with, push_append]
    rfl

theorem whole_bytes (bytes : ByteArray) : bytes.data.toList.toByteArray = bytes := by
  apply ByteArray.ext
  rw [List.data_toByteArray, Array.toArray_toList]

/-- A byte of a text that does not end it. -/
theorem finds_text {h : Header} {keep : Header → UInt8 → Header} {same after : Header → State} {b : UInt8} (hb : b ≠ 0)
    (pos : Nat) : Finds (text h keep same after) pos (numberBits 8 b.toNat) (.more .nothing (same (keep (h.with 1 b.toNat) b))) := by
  unfold text
  refine finds_map (finds_number b.toNat_lt pos) ?_
  dsimp only
  have : ¬ b.toNat = 0 := fun h => hb (UInt8.toNat_inj.1 h)
  have same' : b.toNat.toUInt8 = b := by simp
  rw [ite_eq_right this, same']
  exact finds_pure _ _

/-- The zero byte that ends it. -/
theorem finds_zero {h : Header} {keep : Header → UInt8 → Header} {same after : Header → State} (pos : Nat) :
    Finds (text h keep same after) pos (numberBits 8 0) (.more .nothing (after (h.with 1 0))) := by
  unfold text
  exact finds_map (finds_number (by decide) pos) (finds_pure _ _)

/-- A text and its zero byte. -/
theorem goes_text (state : Header → State) (keep : Header → UInt8 → Header) (after : Header → State) (out : ByteArray)
    (hn : ∀ h, (format rules).next (state h) out = text h keep state after) (bytes : List UInt8) (hb : ∀ b ∈ bytes, b ≠ 0)
    (h : Header) (pos : Nat) : Goes (format rules) pos out (state h) ((bytes.flatMap fun b => numberBits 8 b.toNat) ++
      numberBits 8 0) out (after ((bytes.foldl (fun h b => keep (h.with 1 b.toNat) b) h).with 1 0)) := by
  refine (goes_bytes state keep (· ≠ 0) out (fun h b pos hb => ?_) bytes h pos hb).trans (.one (p := .nothing) ?_)
  · rw [hn]; exact finds_text hb pos
  · rw [hn]; exact finds_zero _

/-- The bytes of the extra field, of which there is one at least. -/
theorem goes_extra (out : ByteArray) : ∀ (bytes : List UInt8) (b : UInt8) (h : Header) (pos : Nat),
    Goes (format rules) pos out (.extra h bytes.length) ((b :: bytes).flatMap fun b => numberBits 8 b.toNat) out
      (afterExtra ((b :: bytes).foldl (fun h b => Part.extra.push (h.with 1 b.toNat) b) h))
  | [], b, h, pos => by
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.foldl_cons, List.foldl_nil]
    refine .one (p := .nothing) ?_
    show Finds (next rules {} 0 (.extra h 0) out) _ _ _
    unfold next
    refine finds_map (finds_number b.toNat_lt pos) ?_
    have : b.toNat.toUInt8 = b := by simp
    rw [this]
    exact finds_pure _ _
  | c :: bytes, b, h, pos => by
    rw [List.flatMap_cons, List.foldl_cons]
    refine .step (p := .nothing) (s₁ := .extra (Part.extra.push (h.with 1 b.toNat) b) bytes.length) ?_
      (goes_extra out bytes c _ _)
    show Finds (next rules {} 0 (.extra h (bytes.length + 1)) out) _ _ _
    unfold next
    refine finds_map (finds_number b.toNat_lt pos) ?_
    have : b.toNat.toUInt8 = b := by simp
    rw [this]
    exact finds_pure _ _

/-- A header is gone through to the compressed data. -/
theorem HeaderBits.goes {c : Choice} (hc : c.Fits) {bits : List Bool} {h₃ : Header} (hb : HeaderBits c bits h₃) :
    Goes (format rules) 0 .empty .header bits .empty (.body h₃ .header) := by
  obtain @⟨extra, name, comment, check, h₁, h₂, _, he, hn, hm, hk⟩ := hb
  have ⟨_, _, f2, f3, f4, f5⟩ := c.flags_say
  have flag (b : Bool) : (b.toNat = 1) ↔ b = true := by cases b <;> decide
  -- The flags stay what they are.
  have g₁ : h₁.flags = c.flags := by
    cases hx : c.extra with
    | none => rw [hx] at he; rw [he.2]; exact with_flags _ _ _
    | some bytes => rw [hx] at he; rw [he.2]; exact (after_flags _ _).trans ((with_flags _ _ _).trans (with_flags _ _ _))
  have g₂ : h₂.flags = c.flags := by
    cases hx : c.name with
    | none => rw [hx] at hn; rw [hn.2, g₁]
    | some bytes => rw [hx] at hn; rw [hn.2]; exact (after_flags _ _).trans g₁
  have g₃ : h₃.flags = c.flags := by
    cases hx : c.comment with
    | none => rw [hx] at hm; rw [hm.2, g₂]
    | some bytes => rw [hx] at hm; rw [hm.2]; exact (after_flags _ _).trans g₂
  have start := Goes.one (F := format rules) (s := .header) (out := .empty) (finds_header hc)
  -- The extra field.
  have part₁ (pos : Nat) : Goes (format rules) pos .empty
      (if Gen.Gzip.FEXTRA.of c.flags = 1 then .extraLength c.start else afterExtra c.start) extra .empty (afterExtra h₁) := by
    rw [f3]
    cases hx : c.extra with
    | none => rw [hx] at he; rw [he.1, he.2]; exact .here
    | some bytes =>
      rw [hx] at he
      rw [he.1, he.2, ite_eq_left (by rfl)]
      have size := (hc.extra bytes hx).1
      have fold := Part.extra.fold bytes.data.toList (c.start.with 2 bytes.size)
      rw [show Part.extra.get (c.start.with 2 bytes.size) = .empty from rfl, whole_bytes, ByteArray.empty_append] at fold
      refine .step (p := .nothing) (s₁ := match bytes.size with
        | 0 => afterExtra (c.start.with 2 bytes.size)
        | more + 1 => .extra (c.start.with 2 bytes.size) more) ?_ ?_
      · show Finds (next rules {} 0 (.extraLength c.start) .empty) _ _ _
        unfold next
        exact finds_map (finds_number (n := 16) size pos) (finds_pure _ _)
      · show Goes (format rules) _ _ (match bytes.size with
          | 0 => afterExtra (c.start.with 2 bytes.size)
          | more + 1 => .extra (c.start.with 2 bytes.size) more) _ _ _
        rw [show { (c.start.with 2 bytes.size).after bytes.data.toList with extra := bytes } =
          Part.extra.set ((c.start.with 2 bytes.size).after bytes.data.toList) bytes from rfl, ← fold]
        have length : bytes.data.toList.length = bytes.size := by rw [Array.length_toList]; rfl
        unfold bytesBits
        cases hl : bytes.data.toList with
        | nil => rw [hl] at length; rw [← length]; exact .here
        | cons b bs => rw [hl] at length; rw [← length]; exact goes_extra .empty bs b _ _
  have part₂ (pos : Nat) : Goes (format rules) pos .empty (afterExtra h₁) name .empty (afterName h₂) := by
    unfold afterExtra
    rw [g₁, f4]
    cases hx : c.name with
    | none => rw [hx] at hn; rw [hn.1, hn.2]; exact .here
    | some bytes =>
      rw [hx] at hn
      have := goes_text (rules := rules) .name Part.name.push afterName .empty (fun _ => rfl)
        bytes.data.toList (hc.name bytes hx) h₁ pos
      have none : h₁.name = .empty := by
        cases hx : c.extra with
        | none => rw [hx] at he; rw [he.2]; rfl
        | some e =>
          rw [hx] at he; rw [he.2]
          have : ∀ (l : List UInt8) (h : Header), (h.after l).name = h.name := by
            intro l; induction l with
            | nil => intro h; rfl
            | cons b l ih => intro h; exact ih _
          exact this _ _
      rw [Part.name.fold, show Part.name.get h₁ = .empty from none, whole_bytes, ByteArray.empty_append] at this
      rw [hn.1, hn.2, ite_eq_left (by rfl)]
      exact this
  have part₃ (pos : Nat) : Goes (format rules) pos .empty (afterName h₂) comment .empty (afterComment h₃) := by
    unfold afterName
    rw [g₂, f5]
    cases hx : c.comment with
    | none => rw [hx] at hm; rw [hm.1, hm.2]; exact .here
    | some bytes =>
      rw [hx] at hm
      have := goes_text (rules := rules) .comment Part.comment.push afterComment .empty
        (fun _ => rfl) bytes.data.toList (hc.comment bytes hx) h₂ pos
      have none : h₂.comment = .empty := by
        have keeps : ∀ (l : List UInt8) (h : Header), (h.after l).comment = h.comment := by
          intro l; induction l with
          | nil => intro h; rfl
          | cons b l ih => intro h; exact ih _
        have h₁' : h₁.comment = .empty := by
          cases hx : c.extra with
          | none => rw [hx] at he; rw [he.2]; rfl
          | some e => rw [hx] at he; rw [he.2]; exact keeps _ _
        cases hx : c.name with
        | none => rw [hx] at hn; rw [hn.2, h₁']
        | some n => rw [hx] at hn; rw [hn.2]; exact (keeps _ _).trans h₁'
      rw [Part.comment.fold, show Part.comment.get h₂ = .empty from none, whole_bytes, ByteArray.empty_append] at this
      rw [hm.1, hm.2, ite_eq_left (by rfl)]
      exact this
  have part₄ (pos : Nat) : Goes (format rules) pos .empty (afterComment h₃) check .empty (.body h₃ .header) := by
    unfold afterComment
    rw [g₃, f2, hk]
    cases c.hasCheck with
    | false => exact .here
    | true =>
      refine .one (p := .nothing) ?_
      show Finds (next rules {} 0 (.headerCheck h₃) .empty) _ _ _
      unfold next
      refine finds_map (finds_number (n := 16) (Nat.mod_lt _ (by decide)) pos) ?_
      rw [ite_eq_right (fun h => h.2 rfl)]
      exact finds_pure _ _
  exact (((start.trans (part₁ _)).trans (part₂ _)).trans (part₃ _)).trans (part₄ _)

/-- spec 062 FR3, FR4: whatever a compressor writes as a member decodes to its input. -/
theorem compressed_members_decode {c : Choice} {input : ByteArray} {bits : List Bool} (h : Compresses rules c input bits) :
    decode (pack bits) {} rules = ⟨input, (pack bits).size, .done⟩ := by
  obtain ⟨hc, head, h, body, fill, h1, h2, h3, rfl⟩ := h
  have start := h1.goes (rules := rules) hc
  have mid := start.trans (by
    have := h2.goes (G := format rules) (outer := .body h) (after := .trailer h) (fun h =>
      finds_map (finds_within Error.deflate (Deflate.finds_farther h.of_holding)) (finds_pure _ _)) (fun _ => rfl)
    rwa [Nat.zero_add])
  refine decode_goes_last (lawful rules {}) mid (p := .nothing) (last := fill ++ (numberBits 32 (Crc32.of input).toNat ++
    numberBits 32 (input.size % 2 ^ 32))) ?_ (by simp only [List.append_assoc])
  show Finds (trailer {} (input.extract 0 input.size)) _ _ _
  rw [ByteArray.extract_zero_size]
  unfold trailer
  rw [List.length_append]
  refine finds_bind (finds_align h3) (finds_bind (finds_number (n := 32) (UInt32.toNat_lt _) _) ?_)
  have : (Crc32.of input).toNat.toUInt32 = Crc32.of input := by simp
  rw [this, ite_eq_right (by simp)]
  refine finds_map (finds_number (n := 32) (Nat.mod_lt _ (by decide)) _) ?_
  rw [ite_eq_right (by simp)]
  exact finds_pure _ _

/-- What a compressor may write as a file: "A gzip file consists of a series of "members" (compressed data sets)" (§2.2), each with a
header of its own. -/
def CompressesFile (rules : Deflate.Rules) : (input data : ByteArray) → Prop :=
  InSeries fun input member => ∃ c bits, Compresses rules c input bits ∧ member = pack bits

/-- spec 062 FR3, FR4: a file of such members decodes to all of its input. -/
theorem compressed_files_decode {input data : ByteArray} (h : CompressesFile rules input data) :
    decodeFile data {} rules = ⟨input, data.size, .done⟩ :=
  (h.decodes (lawful rules {}) (lawful_files rules) (repeats rules) fun ⟨_, _, h, hb⟩ => hb ▸ compressed_members_decode h).1

end Gzip

end Compression
