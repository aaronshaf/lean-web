import Compression.Crc32
import Compression.Deflate.Laws
import Compression.Files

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
  /-- CRC16 is not "the two least significant bytes of the CRC32 for all bytes of the gzip header up to and not including the
  CRC16" (§2.3.1). -/
  | headerCheck
  /-- An error of the compressed data, "the "deflate" compression method" (§2.3.1). -/
  | deflate (e : Deflate.Error)
  /-- CRC32 is not the "Cyclic Redundancy Check value of the uncompressed data" (§2.3.1). -/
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

/-- The next element of a member, whose output is what `out` has from `start` on. -/
def next (rules : Deflate.Rules) (start : Nat) : State → (out : ByteArray) → Reader Error (Next State)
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
  | .body s, out => do return (← (Deflate.next rules .empty start s out).within .deflate).inside .body .trailer
  | .trailer, out => trailer (out.extract start out.size)

/-- The members of gzip files. -/
@[inline] def format (rules : Deflate.Rules) : Format State Error where
  start := .header
  next := next rules 0
  budget left _ := left

/-- What a member of a gzip file decodes to. -/
def decode (data : ByteArray) (limits : Limits := {}) (rules : Deflate.Rules := .standard) : Decoded Error :=
  (format rules).decode data limits

/-! ## Files -/

/-- Where in a file a decoder is. -/
structure FileState where
  /-- Where in a member. -/
  member : State
  /-- How much output the members before have. -/
  start : Nat
deriving Repr, DecidableEq

/-- The next element of a file: "The members simply appear one after another in the file, with no additional information before,
between, or after them" (§2.2). -/
def nextInFile (rules : Deflate.Rules) (s : FileState) (out : ByteArray) : Reader Error (Next FileState) := do
  match ← next rules s.start s.member out with
  | .more p member => pure (.more p { s with member })
  | .last p => pure (.more p ⟨.header, out.size + p.size⟩)

/-- The members of a file. -/
@[inline] def files (rules : Deflate.Rules) : Format FileState Error where
  start := ⟨.header, 0⟩
  next := nextInFile rules
  budget left _ := left

/-- What a gzip file decodes to. -/
def decodeFile (data : ByteArray) (limits : Limits := {}) (rules : Deflate.Rules := .standard) : Decoded Error :=
  (files rules).decodeAll (fun s => s.member matches .header) data limits

/-! ## The decoder uses exactly the bytes of a member -/

open Reader

theorem steady_text (h : Header) (same after : Header → State) : (text h same after).Steady := by
  unfold text
  steady

theorem steady_next (rules : Deflate.Rules) (start : Nat) (s : State) (out : ByteArray) : (next rules start s out).Steady := by
  cases s <;> unfold next
  case header => unfold header; steady
  case name h => exact steady_text _ _ _
  case comment h => exact steady_text _ _ _
  case body s =>
    have := steady_within (f := Error.deflate) (Deflate.steady_next rules .empty start s out)
    steady
  case trailer => unfold trailer; steady
  all_goals steady

theorem eager_next (rules : Deflate.Rules) (start : Nat) (s : State) (out : ByteArray) : (next rules start s out).Eager := by
  cases s <;> unfold next
  case header =>
    unfold header
    exact eager_bind (eager_number (by decide)) fun _ => by steady
  case name h => exact eager_bind (eager_number (by decide)) fun _ => by steady
  case comment h => exact eager_bind (eager_number (by decide)) fun _ => by steady
  case body s =>
    refine eager_bind (eager_within (Deflate.eager_next rules .empty start s out)) fun _ => ?_
    steady
  case trailer =>
    intro data pos a pos' h
    obtain ⟨_, mid, h1, h2⟩ := bind_ok h
    have := steady_align.forward h1
    have h2 := eager_bind (eager_number (by decide)) (fun _ => by steady) h2
    omega
  all_goals exact eager_bind (eager_number (by decide)) fun _ => by steady

theorem lawful (rules : Deflate.Rules) : (format rules).Lawful where
  steady := steady_next rules 0
  budget {s out data pos p s' pos'} hp h := by
    have := eager_next rules 0 s out h
    have := (steady_next rules 0 s out).inside hp h
    show 8 * data.size - pos' < 8 * data.size - pos
    omega

/-- spec 062 FR4: a member is exactly the bytes that are used, whatever follows them; fewer ask for more; and an error stays. -/
theorem gzip_is_faithful (limits : Limits) (rules : Deflate.Rules) : Faithful limits (decode · limits rules) :=
  Format.faithful (lawful rules) limits

/-- spec 062 FR2: limits stop a member when it says more, and change nothing else. It does not say a window. -/
theorem gzip_obeys (limits : Limits) (rules : Deflate.Rules) :
    Format.Obeys limits (fun _ _ => False) (decode · limits rules) (decode · {} rules) :=
  Format.obeys (lawful rules) (fun _ => rfl) limits

/-! ## Files -/

theorem lawful_files (rules : Deflate.Rules) : (files rules).Lawful where
  steady s out := by
    show (nextInFile rules s out).Steady
    unfold nextInFile
    have := steady_next rules s.start s.member out
    steady
  budget {s out data pos p s' pos'} hp h := by
    have h : nextInFile rules s out data pos = .ok (.more p s') pos' := h
    unfold nextInFile at h
    obtain ⟨element, mid, h1, h2⟩ := Reader.bind_ok h
    have := eager_next rules s.start s.member out h1
    have := (steady_next rules s.start s.member out).inside hp h1
    show 8 * data.size - pos' < 8 * data.size - pos
    cases element <;> cases h2 <;> omega

/-- Where a member of a file is, after so much output. -/
def inFile (start : Nat) (member : State) : FileState := ⟨member, start⟩

/-- An element of a member is the same wherever its output begins, and takes nothing from before that. -/
theorem next_moved (rules : Deflate.Rules) (before : ByteArray) (s : State) (out : ByteArray) :
    next rules before.size s (before ++ out) = next rules 0 s out := by
  cases s with
  | body s =>
    show Reader.bind (Reader.within Error.deflate (Deflate.next rules .empty before.size s (before ++ out))) _ = _
    rw [Deflate.next_moved]
    rfl
  | trailer =>
    show trailer ((before ++ out).extract before.size (before ++ out).size) = trailer (out.extract 0 out.size)
    rw [extract_rest, ByteArray.extract_zero_size]
  | _ => rfl

theorem afterComment_ne (h : Header) : afterComment h ≠ .header := by unfold afterComment; split <;> nofun

theorem afterName_ne (h : Header) : afterName h ≠ .header := by
  unfold afterName
  split
  · nofun
  · exact afterComment_ne h

theorem afterExtra_ne (h : Header) : afterExtra h ≠ .header := by
  unfold afterExtra
  split
  · nofun
  · exact afterName_ne h

/-- What an element of a member is: the last one ends where a byte does, and no other one goes back to where the member begins.
None takes anything from before the output of the member. -/
inductive IsElement (out : ByteArray) (pos : Nat) : Next State → Prop where
  | last : pos % 8 = 0 → IsElement out pos (.last .nothing)
  | more {p s} : p.Within out → s ≠ .header → IsElement out pos (.more p s)

theorem next_element {rules : Deflate.Rules} {s : State} {out data : ByteArray} {pos pos' : Nat} {element : Next State}
    (h : next rules 0 s out data pos = .ok element pos') : IsElement out pos' element := by
  cases s with
  | header =>
    unfold next header at h
    obtain ⟨id, _, _, h⟩ := bind_ok h
    by_cases h1 : id ≠ 0x8B1F
    · rw [ite_eq_left h1] at h; cases h
    rw [ite_eq_right h1] at h
    obtain ⟨method, _, _, h⟩ := bind_ok h
    by_cases h2 : method % 256 ≠ 8
    · rw [ite_eq_left h2] at h; cases h
    rw [ite_eq_right h2] at h
    dsimp only at h
    by_cases h3 : method / 256 / 32 ≠ 0
    · rw [ite_eq_left h3] at h; cases h
    rw [ite_eq_right h3] at h
    obtain ⟨_, _, _, h⟩ := bind_ok h
    cases h
    refine .more trivial ?_
    split
    · nofun
    · exact afterExtra_ne _
  | extraLength =>
    obtain ⟨length, _, _, h⟩ := bind_ok h
    cases length <;> cases h
    · exact .more trivial (afterExtra_ne _)
    · exact .more trivial nofun
  | extra _ more =>
    obtain ⟨_, _, _, h⟩ := bind_ok h
    cases more <;> cases h
    · exact .more trivial (afterExtra_ne _)
    · exact .more trivial nofun
  | name =>
    obtain ⟨_, _, _, h⟩ := bind_ok h
    cases h
    refine .more trivial ?_
    split
    · exact afterName_ne _
    · nofun
  | comment =>
    obtain ⟨_, _, _, h⟩ := bind_ok h
    cases h
    refine .more trivial ?_
    split
    · exact afterComment_ne _
    · nofun
  | headerCheck =>
    unfold next at h
    obtain ⟨_, _, _, h⟩ := bind_ok h
    split at h <;> cases h
    exact .more trivial nofun
  | body s =>
    unfold next at h
    obtain ⟨inner, _, h1, h⟩ := bind_ok h
    have := Deflate.next_within (within_ok.1 h1)
    cases inner <;> cases h <;> exact .more this nofun
  | trailer =>
    unfold next trailer at h
    obtain ⟨_, _, h1, h⟩ := bind_ok h
    obtain ⟨crc, _, h2, h⟩ := bind_ok h
    by_cases hc : crc.toUInt32 ≠ Crc32.of (out.extract 0 out.size)
    · rw [ite_eq_left hc] at h; cases h
    rw [ite_eq_right hc] at h
    obtain ⟨size, _, h3, h⟩ := bind_ok h
    by_cases hs : size ≠ (out.extract 0 out.size).size % 2 ^ 32
    · rw [ite_eq_left hs] at h; cases h
    rw [ite_eq_right hs] at h
    cases h
    cases h1
    have := number_ok h2
    have := number_ok h3
    exact .last (by omega)

theorem repeats (rules : Deflate.Rules) :
    (format rules).Repeats (files rules) (fun s => s.member matches .header) inFile where
  start := rfl
  next before out s data pos := by
    show Reader.bind (next rules before.size s (before ++ out)) _ data pos =
      Format.inFile inFile before.size (before.size + out.size) .header (next rules 0 s out data pos)
    unfold Reader.bind
    rw [next_moved, ← ByteArray.size_append]
    cases next rules 0 s out data pos with
    | needsInput | error => rfl
    | ok element _ => cases element <;> rfl
  within h := by cases next_element h <;> first | trivial | assumption
  settle _ _ := rfl
  settle_start := rfl
  between {n s} := by
    show (match s with | .header => true | _ => false) = true ↔ s = .header
    cases s <;> simp only [reduceCtorEq]
  waits data := by
    show Reader.bind (number 16) _ data (8 * data.size) = _
    unfold Reader.bind number
    rw [ite_eq_right (by omega)]
  whole data := Format.runFrom_done_whole (lawful rules) (fun h => by cases next_element h; assumption) data (Nat.zero_le _) _ _
  once h := by cases next_element h; assumption

/-- spec 062 FR4: a file comes to what its members do, each decoded by itself: it is taken when it is one whole member or more,
and its output is theirs. -/
theorem gzip_files_are_faithful (limits : Limits) (rules : Deflate.Rules) :
    FaithfulToFiles limits (decode · {} rules) (decodeFile · limits rules) :=
  Format.faithful_to_files (lawful rules) (lawful_files rules) (repeats rules) limits

/-- spec 062 FR1, FR4: "The members simply appear one after another in the file, with no additional information before, between,
or after them" (§2.2). -/
theorem members_follow_each_other (rules : Deflate.Rules) {first rest : ByteArray} (hd : (decode first {} rules).ended = .done)
    (hu : (decode first {} rules).used = first.size) (h0 : 0 < rest.size) :
    let file := decodeFile rest {} rules
    decodeFile (first ++ rest) {} rules = ⟨(decode first {} rules).output ++ file.output, first.size + file.used, file.ended⟩ :=
  Format.decodeAll_append (lawful rules) (lawful_files rules) (repeats rules) hd hu h0

/-- spec 062 FR2: limits are those of the whole file: they stop it when it says more, and change nothing else. -/
theorem gzip_files_obey (limits : Limits) (rules : Deflate.Rules) :
    Format.Obeys limits (fun _ _ => False) (decodeFile · limits rules) (decodeFile · {} rules) :=
  Format.obeys_in_files (lawful_files rules) _ limits _ fun _ => (Format.obeys (lawful_files rules) (fun _ => rfl) limits).window

end Compression.Gzip
