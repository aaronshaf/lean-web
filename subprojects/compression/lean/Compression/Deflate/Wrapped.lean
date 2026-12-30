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

/-- What a compressor writes from a place on, with the bits before it: blocks, and a last one. -/
def Deflate.CompressesAt (rules : Deflate.Rules) (history : ByteArray) (pos : Nat) (input : ByteArray) (bits : List Bool) : Prop :=
  ∃ first out last, Deflate.Blocks rules (fun _ _ => true) history pos .empty first out ∧
    Deflate.Block rules (fun _ _ => true) history (pos + first.length) out true last input ∧ bits = first ++ last

/-- How a DEFLATE stream is gone through in another format, whose state after it is `after`. -/
theorem Deflate.CompressesAt.goes {τ ε' : Type} {G : Format τ ε'} {rules : Deflate.Rules} {history input : ByteArray} {pos : Nat}
    {bits : List Bool} (h : Deflate.CompressesAt rules history pos input bits) {f : Deflate.Error → ε'} {outer : Deflate.State → τ}
    {after : τ} (hn : ∀ s out, G.next (outer s) out =
      ((Deflate.next rules history 0 s out).within f >>= fun e => pure (e.inside outer after)))
    (hs : ∀ s, G.settle s = s) : Goes G pos .empty (outer .header) bits input after := by
  obtain ⟨first, out, last, hb, hl, rfl⟩ := h
  have step {s : Deflate.State} {out : ByteArray} {pos : Nat} {bits : List Bool} {e : Next Deflate.State}
      (h : Finds ((Deflate.formatWithin (fun _ _ => true) rules history).next s out) pos bits e) :
      Finds (G.next (outer s) out) pos bits (e.inside outer after) := by
    rw [hn]
    exact finds_map (finds_within f h) (finds_pure _ _)
  have inner := @Goes.inside _ _ (Deflate.formatWithin (fun _ _ => true) rules history) _ _ G outer (fun h => step h)
    (fun s => by rw [hs]; rfl)
  obtain ⟨bits₁, out₁, s, bits₂, p, rfl, hg, rfl, hf⟩ := hl.goes
  have ends := Goes.one (F := G) (step hf)
  rw [hs] at ends
  rw [← List.append_assoc]
  refine ((inner hb.goes).trans (inner hg)).trans ?_
  rw [List.length_append, ← Nat.add_assoc]
  exact ends

/-- What is written from the start of a byte on is the same as from the start of a stream. -/
theorem Deflate.Compresses.at_zero {rules : Deflate.Rules} {history input : ByteArray} {bits : List Bool} :
    Deflate.Compresses rules (fun _ _ => true) history input bits ↔ Deflate.CompressesAt rules history 0 input bits := by
  unfold Deflate.Compresses Deflate.CompressesAt
  simp only [Nat.zero_add]

/-! ## zlib -/

namespace Zlib

/-- What a compressor writes before the compressed data: "A compliant compressor must produce streams with correct CMF, FLG and
ADLER32, but need not support preset dictionaries. When the zlib data format is used as part of another standard data format, the
compressor may use only preset dictionaries that are specified by this other data format. If this other format does not use the
preset dictionary feature, the compressor must not set the FDICT flag" (RFC 1950 §2.3). `dictionaries` are those that the other
format specifies, and `level` is one of the four that FLEVEL can say. -/
inductive HeaderBits (dictionaries : List ByteArray) : (dictionary : ByteArray) → List Bool → Prop where
  | plain {info level check} : info ≤ Gen.Zlib.mostCINFO → level < 4 → check < 32 →
    (256 * (8 + 16 * info) + (check + 64 * level)) % Gen.Zlib.checkMultiple = 0 →
    HeaderBits dictionaries .empty (numberBits 8 (8 + 16 * info) ++ numberBits 8 (check + 64 * level))
  /-- The identifier has to be that of one dictionary: "The decompressor can use this identifier to determine which dictionary has
  been used by the compressor" (§2.2). -/
  | preset {info level check dictionary} : info ≤ Gen.Zlib.mostCINFO → level < 4 → check < 32 →
    (256 * (8 + 16 * info) + (check + 32 + 64 * level)) % Gen.Zlib.checkMultiple = 0 →
    dictionaries.find? (Adler32.of · == Adler32.of dictionary) = some dictionary →
    HeaderBits dictionaries dictionary (numberBits 8 (8 + 16 * info) ++ numberBits 8 (check + 32 + 64 * level) ++
      bigEndianBits Gen.Zlib.dictidBytes (Adler32.of dictionary).toNat)

/-- What a compressor may write for an input: "a compliant compressor must produce data sets that conform to all the
specifications presented here" (RFC 1950 §1.4). -/
def Compresses (rules : Deflate.Rules) (dictionaries : List ByteArray) (input : ByteArray) (bits : List Bool) : Prop :=
  ∃ dictionary head body fill, HeaderBits dictionaries dictionary head ∧
    Deflate.CompressesAt rules dictionary head.length input body ∧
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

theorem HeaderBits.finds {dictionaries : List ByteArray} {dictionary : ByteArray} {bits : List Bool}
    (h : HeaderBits dictionaries dictionary bits) :
    ∃ window, Finds (header dictionaries) 0 bits (.more .nothing (.body window dictionary .header)) := by
  cases h with
  | @plain info level check h1 h2 h3 h4 =>
    have ⟨b1, b2, b3, b4, b5⟩ := header_bytes (preset := 0) h1 h2 h3 (by decide)
    rw [Nat.mul_zero, Nat.add_zero] at b2 b5
    refine ⟨2 ^ (info + 8), ?_⟩
    unfold header
    refine finds_bind (finds_number b1 0) (finds_map (finds_number b2 _) ?_)
    dsimp only
    rw [b3, b4, b5, ite_eq_right (by simp [h4]), ite_eq_right (by simp), ite_eq_right (by omega), ite_eq_left rfl]
    exact finds_pure _ _
  | @preset info level check _ h1 h2 h3 h4 h5 =>
    have ⟨b1, b2, b3, b4, b5⟩ := header_bytes (preset := 1) h1 h2 h3 (by decide)
    rw [Nat.mul_one] at b2 b5
    refine ⟨2 ^ (info + 8), ?_⟩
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

/-- spec 062 FR3, FR4: whatever a compressor writes as a zlib stream decodes to its input. -/
theorem compressed_streams_decode {rules : Deflate.Rules} {dictionaries : List ByteArray} {input : ByteArray} {bits : List Bool}
    (h : Compresses rules dictionaries input bits) :
    decode (pack bits) {} rules dictionaries = ⟨input, (pack bits).size, .done⟩ := by
  obtain ⟨dictionary, head, body, fill, h1, h2, h3, rfl⟩ := h
  obtain ⟨window, h1⟩ := h1.finds
  have start : Goes (format rules dictionaries) 0 .empty .header head .empty (.body window dictionary .header) 
    := Goes.one (F := format rules dictionaries) (s := .header) (out := .empty) h1
  have mid := start.trans (h2.goes (G := format rules dictionaries) (f := Error.deflate) (outer := .body window dictionary)
    (after := .trailer) (fun _ _ => rfl) (fun _ => rfl) |> fun h => by rwa [Nat.zero_add])
  refine decode_goes_last (lawful rules dictionaries) mid (p := .nothing) (last := fill ++
    bigEndianBits Gen.Zlib.adler32Bytes (Adler32.of input).toNat) ?_ (by simp only [List.append_assoc])
  show Finds (trailer input) _ _ _
  unfold trailer
  rw [List.length_append]
  refine finds_bind (finds_align h3) (finds_map (finds_bigEndian Gen.Zlib.adler32Bytes _ 0 _ ?_) ?_)
  · exact Nat.lt_of_lt_of_le (UInt32.toNat_lt _) (by decide)
  · rw [Nat.zero_mul, Nat.zero_add]
    have : (Adler32.of input).toNat.toUInt32 = Adler32.of input := by simp
    rw [this, ite_eq_left rfl]
    exact finds_pure _ _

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

/-- What fits into the fields, and that the two texts are "zero-terminated" (§2.3.1). -/
structure Choice.Fits (c : Choice) : Prop where
  time : c.time < 2 ^ 32
  extraFlags : c.extraFlags < 2 ^ 8
  system : c.system < 2 ^ 8
  extra : ∀ bytes, c.extra = some bytes → bytes.size < 2 ^ 16
  name : ∀ bytes, c.name = some bytes → ∀ b ∈ bytes.data.toList, b ≠ 0
  comment : ∀ bytes, c.comment = some bytes → ∀ b ∈ bytes.data.toList, b ≠ 0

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
  c.Fits ∧ ∃ head h body fill, HeaderBits c head h ∧ Deflate.CompressesAt rules .empty head.length input body ∧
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
  have h2 := hc.extraFlags
  have h3 := hc.system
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
theorem finds_header {c : Choice} (hc : c.Fits) : Finds header 0 (numberBits 80 c.first)
    (.more .nothing (if Gen.Gzip.FEXTRA.of c.flags = 1 then .extraLength c.start else afterExtra c.start)) := by
  have hf : c.flags < 2 ^ 5 := c.flags_say.1
  have h1 := hc.time
  have h2 := hc.extraFlags
  have h3 := hc.system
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
    show Finds (next rules 0 (.extra h 0) out) _ _ _
    unfold next
    refine finds_map (finds_number b.toNat_lt pos) ?_
    have : b.toNat.toUInt8 = b := by simp
    rw [this]
    exact finds_pure _ _
  | c :: bytes, b, h, pos => by
    rw [List.flatMap_cons, List.foldl_cons]
    refine .step (p := .nothing) (s₁ := .extra (Part.extra.push (h.with 1 b.toNat) b) bytes.length) ?_
      (goes_extra out bytes c _ _)
    show Finds (next rules 0 (.extra h (bytes.length + 1)) out) _ _ _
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
      have size := hc.extra bytes hx
      have fold := Part.extra.fold bytes.data.toList (c.start.with 2 bytes.size)
      rw [show Part.extra.get (c.start.with 2 bytes.size) = .empty from rfl, whole_bytes, ByteArray.empty_append] at fold
      refine .step (p := .nothing) (s₁ := match bytes.size with
        | 0 => afterExtra (c.start.with 2 bytes.size)
        | more + 1 => .extra (c.start.with 2 bytes.size) more) ?_ ?_
      · show Finds (next rules 0 (.extraLength c.start) .empty) _ _ _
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
      show Finds (next rules 0 (.headerCheck h₃) .empty) _ _ _
      unfold next
      refine finds_map (finds_number (n := 16) (Nat.mod_lt _ (by decide)) pos) ?_
      rw [ite_eq_left rfl]
      exact finds_pure _ _
  exact (((start.trans (part₁ _)).trans (part₂ _)).trans (part₃ _)).trans (part₄ _)

/-- spec 062 FR3, FR4: whatever a compressor writes as a member decodes to its input. -/
theorem compressed_members_decode {c : Choice} {input : ByteArray} {bits : List Bool} (h : Compresses rules c input bits) :
    decode (pack bits) {} rules = ⟨input, (pack bits).size, .done⟩ := by
  obtain ⟨hc, head, h, body, fill, h1, h2, h3, rfl⟩ := h
  have start := h1.goes (rules := rules) hc
  have mid := start.trans (by
    have := h2.goes (G := format rules) (f := Error.deflate) (outer := .body h) (after := .trailer h) (fun _ _ => rfl)
      (fun _ => rfl)
    rwa [Nat.zero_add])
  refine decode_goes_last (lawful rules) mid (p := .nothing) (last := fill ++ (numberBits 32 (Crc32.of input).toNat ++
    numberBits 32 (input.size % 2 ^ 32))) ?_ (by simp only [List.append_assoc])
  show Finds (trailer (input.extract 0 input.size)) _ _ _
  rw [ByteArray.extract_zero_size]
  unfold trailer
  rw [List.length_append]
  refine finds_bind (finds_align h3) (finds_bind (finds_number (n := 32) (UInt32.toNat_lt _) _) ?_)
  have : (Crc32.of input).toNat.toUInt32 = Crc32.of input := by simp
  rw [this, ite_eq_right (by simp)]
  refine finds_map (finds_number (n := 32) (Nat.mod_lt _ (by decide)) _) ?_
  rw [ite_eq_right (by simp)]
  exact finds_pure _ _

end Gzip

end Compression
