import Compression.Crc32
import Compression.Deflate.Laws

/-!
# gzip (RFC 1952)

"A gzip file consists of a series of "members" (compressed data sets)" (§2.2). A member is a DEFLATE stream between a header and
the CRC-32 and the size of what it decodes to.
-/

namespace Compression.Gzip

/-- What makes a member malformed. -/
inductive Error where
  /-- "These have the fixed values ID1 = 31 (0x1f, \037), ID2 = 139 (0x8b, \213), to identify the file as being in gzip format"
  (§2.3.1). -/
  | identification
  /-- "CM = 8 denotes the "deflate" compression method" (§2.3.1), and no other one is defined. -/
  | method
  /-- "A compliant decompressor must give an error indication if any reserved bit is non-zero" (§2.3.1.2). -/
  | reservedFlags
  /-- CRC16 is not that of the header. -/
  | headerCheck
  | deflate (e : Deflate.Error)
  /-- CRC32 is not that of the output. -/
  | dataCheck
  /-- ISIZE is not "the size of the original (uncompressed) input data modulo 2^32". -/
  | lengthCheck
deriving Repr, DecidableEq

/-- What is known of a header that is being read. -/
structure Header where
  /-- FLG. -/
  flags : Nat
  /-- The CRC-32 "for all bytes of the gzip header" so far. -/
  crc : UInt32
deriving Repr, DecidableEq

/-- Where in a member a decoder is. -/
inductive State where
  | header
  /-- In the extra field, with one byte left and `more` after it. -/
  | extra (h : Header) (more : Nat)
  /-- At XLEN. -/
  | extraLength (h : Header)
  /-- In the original file name. -/
  | name (h : Header)
  /-- In the file comment. -/
  | comment (h : Header)
  /-- At CRC16. -/
  | headerCheck (h : Header)
  /-- In the compressed blocks. -/
  | body (s : Deflate.State)
  /-- At CRC32 and ISIZE. -/
  | trailer
deriving Repr, DecidableEq

/-! ## The header (§2.3) -/

/-- The header with `count` more bytes, whose number is `value`. -/
def Header.with (h : Header) : (count value : Nat) → Header
  | 0, _ => h
  | count + 1, value => Header.with { h with crc := Crc32.update h.crc ⟨#[value.toUInt8]⟩ } count (value / 256)

/-- The state after the file comment, if there is one. -/
def afterComment (h : Header) : State := if h.flags.testBit 1 then .headerCheck h else .body .header
/-- The state after the original file name, if there is one. -/
def afterName (h : Header) : State := if h.flags.testBit 4 then .comment h else afterComment h
/-- The state after the extra field, if there is one. -/
def afterExtra (h : Header) : State := if h.flags.testBit 3 then .name h else afterName h

/-- The part of the header that every member has. MTIME, XFL and OS say nothing that decoding needs. -/
def header : Reader Error (Next State) := do
  let id ← .number 16
  if id ≠ 0x8B1F then .fail .identification
  else
    let method ← .number 16
    if method % 256 ≠ 8 then .fail .method
    else
      let flags := method / 256
      if flags / 32 ≠ 0 then .fail .reservedFlags
      else
        let rest ← .number 48
        let h := (((Header.mk flags 0).with 2 id).with 2 method).with 6 rest
        pure (.more .nothing (if flags.testBit 2 then .extraLength h else afterExtra h))

/-- A byte of a text that ends with a zero byte. -/
def text (h : Header) (same after : Header → State) : Reader Error (Next State) := do
  let b ← .number 8
  pure (.more .nothing (if b = 0 then after (h.with 1 b) else same (h.with 1 b)))

/-- CRC32 and ISIZE. A decompressor "need not examine any other part of the header or trailer" than those that it needs (§2.3.1.2);
zlib does, and "It is an error if CRC32 or ISIZE do not match the decompressed data" for `DecompressionStream` (Compression
Standard §3), so this one does too. -/
def trailer (out : ByteArray) : Reader Error (Next State) := do
  .align
  let crc ← .number 32
  if crc.toUInt32 ≠ Crc32.of out then .fail .dataCheck
  else
    let size ← .number 32
    if size ≠ out.size % 2 ^ 32 then .fail .lengthCheck else pure (.last .nothing)

/-- The next element of a member. -/
def next (rules : Deflate.Rules) : State → (out : ByteArray) → Reader Error (Next State)
  | .header, _ => header
  | .extraLength h, _ => do
    let length ← .number 16
    pure (.more .nothing (match length with
      | 0 => afterExtra (h.with 2 length)
      | more + 1 => .extra (h.with 2 length) more))
  | .extra h more, _ => do
    let b ← .number 8
    pure (.more .nothing (match more with
      | 0 => afterExtra (h.with 1 b)
      | more + 1 => .extra (h.with 1 b) more))
  | .name h, _ => text h .name afterName
  | .comment h, _ => text h .comment afterComment
  | .headerCheck h, _ => do
    let crc ← .number 16
    if crc = h.crc.toNat % 65536 then pure (.more .nothing (.body .header)) else .fail .headerCheck
  | .body s, out => do
    match ← (Deflate.next rules .empty s out).within .deflate with
    | .more p s => pure (.more p (.body s))
    | .last p => pure (.more p .trailer)
  | .trailer, out => trailer out

/-- The members of gzip files. -/
@[inline] def format (rules : Deflate.Rules) : Format State Error where
  start := .header
  next := next rules
  budget left _ := left

/-- What a member of a gzip file decodes to. -/
def decode (data : ByteArray) (limits : Limits := {}) (rules : Deflate.Rules := .standard) : Decoded Error :=
  (format rules).decode data limits

/-! ## Files -/

/-- The members from the byte `start` on, after `output`. `fuel` is more than the number of members. -/
def members (data : ByteArray) (limits : Limits) (rules : Deflate.Rules) : (fuel start : Nat) → (output : ByteArray) → Decoded Error
  | 0, start, output => ⟨output, start, .needsInput⟩
  | fuel + 1, start, output =>
    let member := decode (data.extract start data.size) limits rules
    let used := start + member.used
    match limits.exceeded used (output.size + member.output.size) with
    | some (l, n) => ⟨(output ++ member.output).extract 0 n, used, .limit l⟩
    | none => match member.ended with
      | .done => if data.size ≤ used then ⟨output ++ member.output, used, .done⟩
        else members data limits rules fuel used (output ++ member.output)
      | why => ⟨output ++ member.output, used, why⟩

/-- What a gzip file decodes to: "The members simply appear one after another in the file, with no additional information before,
between, or after them" (§2.2). -/
def decodeFile (data : ByteArray) (limits : Limits := {}) (rules : Deflate.Rules := .standard) : Decoded Error :=
  members data limits rules (data.size + 1) 0 .empty

/-! ## The decoder uses exactly the bytes of a member -/

open Reader

theorem steady_text (h : Header) (same after : Header → State) : (text h same after).Steady := by
  unfold text
  steady

theorem steady_next (rules : Deflate.Rules) (s : State) (out : ByteArray) : (next rules s out).Steady := by
  cases s <;> unfold next
  case header => unfold header; steady
  case name h => exact steady_text _ _ _
  case comment h => exact steady_text _ _ _
  case body s =>
    have := steady_within (f := Error.deflate) (Deflate.steady_next rules .empty s out)
    steady
  case trailer => unfold trailer; steady
  all_goals steady

theorem eager_next (rules : Deflate.Rules) (s : State) (out : ByteArray) : (next rules s out).Eager := by
  cases s <;> unfold next
  case header =>
    unfold header
    exact eager_bind (eager_number (by decide)) fun _ => by steady
  case name h => exact eager_bind (eager_number (by decide)) fun _ => by steady
  case comment h => exact eager_bind (eager_number (by decide)) fun _ => by steady
  case body s =>
    refine eager_bind (eager_within (Deflate.eager_next rules .empty s out)) fun _ => ?_
    steady
  case trailer =>
    intro data pos a pos' h
    obtain ⟨_, mid, h1, h2⟩ := bind_ok h
    have := steady_align.forward h1
    have h2 := eager_bind (eager_number (by decide)) (fun _ => by steady) h2
    omega
  all_goals exact eager_bind (eager_number (by decide)) fun _ => by steady

theorem lawful (rules : Deflate.Rules) : (format rules).Lawful where
  steady := steady_next rules
  budget {s out data pos p s' pos'} hp h := by
    have := eager_next rules s out h
    have := (steady_next rules s out).inside hp h
    show 8 * data.size - pos' < 8 * data.size - pos
    omega

/-- spec 062 FR4: the decoder uses exactly the bytes of the member it decodes. Whatever follows them, the result is the same, and
with fewer it asks for more. -/
theorem gzip_consumes_its_stream {data : ByteArray} {limits : Limits} {rules : Deflate.Rules}
    (hd : (decode data limits rules).ended = .done) :
    (∀ data', data'.extract 0 (decode data limits rules).used = data.extract 0 (decode data limits rules).used →
      decode data' limits rules = decode data limits rules) ∧
    ∀ n < (decode data limits rules).used, (decode (data.extract 0 n) limits rules).ended = .needsInput :=
  ⟨fun _ h => Format.decode_same (lawful rules) hd h, fun _ hn => Format.decode_needsInput (lawful rules) hd hn⟩

end Compression.Gzip
