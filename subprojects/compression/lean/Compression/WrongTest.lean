import Compression.Deflate.Laws
import Compression.Gzip
import Compression.Steps
import Compression.Zlib

/-!
# Decoders that are wrong, and the statements that refuse them (spec 005 FR13)

A theorem about a decoder is worth what its statement refuses. Each decoder here differs from DEFLATE's, zlib's or gzip's in one
thing, and breaks one of the statements that are proved of the decoders of `Compression`.
-/

namespace Compression.WrongTest

open Deflate (Error decode)

/-- A stored block with one byte, which is a whole stream of six bytes. -/
def stream : ByteArray := ⟨#[0x01, 0x01, 0x00, 0xFE, 0xFF, 0x61]⟩

/-- It takes what follows a stream for a part of it. -/
def takesTheRest (data : ByteArray) : Decoded Error := { decode data with used := data.size }

/-- It refuses a stream when something follows it. -/
def looksBehind (data : ByteArray) : Decoded Error :=
  let d := decode data
  if d.ended = .done ∧ d.used < data.size then { d with ended := .error .reservedBlockType } else d

/-- It takes a stream that ends early for a whole one. -/
def takesWhatIsCut (data : ByteArray) : Decoded Error :=
  let d := decode data
  if d.ended = .needsInput then { d with ended := .done } else d

/-- It refuses what is not there yet. -/
def refusesWhatIsCut (data : ByteArray) : Decoded Error :=
  let d := decode data
  if d.ended = .needsInput then { d with ended := .error .reservedBlockType } else d

/-- It gives nothing when there is an error, also of what it gave before that came. -/
def takesBack (data : ByteArray) : Decoded Error :=
  let d := decode data
  match d.ended with
  | .error _ => { d with output := .empty }
  | _ => d

/-- It gives a byte more than the limit allows. -/
def goesOver (limit : Nat) (data : ByteArray) : Decoded Error := decode data { output := some (limit + 1) }

/-- It says that all of the input was used when a limit stops it. -/
def usesAll (limits : Limits) (data : ByteArray) : Decoded Error :=
  let d := decode data limits
  if d.ended = .limit .output then { d with used := data.size } else d

/-- It decodes all of a zlib stream, and then says that the window was too large. -/
def seesTheWindowLate (most : Nat) (data : ByteArray) : Decoded Zlib.Error :=
  let d := Zlib.decode data
  if most < (Zlib.format .standard []).asked data then { d with ended := .limit .window } else d

/-- It counts the bytes that it still asks for. -/
def countsWhatIsMissing (data : ByteArray) : Decoded Error :=
  let d := decode data
  if d.ended = .needsInput then { d with used := data.size + 1 } else d

/-- spec 005 FR13, spec 062 FR2, FR4: what each of them does wrong is refused by the statement for the right ones. -/
theorem wrong_decoders_are_refused :
    ¬ Faithful {} takesTheRest ∧ ¬ Faithful {} looksBehind ∧ ¬ Faithful {} takesWhatIsCut ∧ ¬ Faithful {} refusesWhatIsCut ∧
    ¬ Faithful {} takesBack ∧ ¬ Faithful { output := some 0 } (goesOver 0) ∧ ¬ Faithful {} countsWhatIsMissing ∧
    ¬ Faithful { output := some 1 } (usesAll { output := some 1 }) ∧
    ¬ Faithful { window := some 256 } (seesTheWindowLate 256) := by
  -- A stored block that is not the last one, and then a type that is none.
  let damaged : ByteArray := ⟨#[0x00, 0x01, 0x00, 0xFE, 0xFF, 0x61]⟩
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (h.same (data := stream) (data' := stream.push 0) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  · exact absurd (h.same (data := stream) (data' := stream.push 0) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  · exact absurd (h.fewer (data := stream) (n := 5) (by decide +kernel)) (by decide +kernel)
  · exact absurd (h.refused (data := stream.extract 0 5) (more := ⟨#[0x61]⟩) (e := .reservedBlockType) (by decide +kernel))
      (by decide +kernel)
  · obtain ⟨bs, hb⟩ := h.grows damaged ⟨#[0x07]⟩
    have hs := congrArg ByteArray.size hb
    rw [ByteArray.size_append, show (takesBack damaged).output.size = 1 by decide +kernel,
      show (takesBack (damaged ++ ⟨#[0x07]⟩)).output.size = 0 by decide +kernel] at hs
    omega
  · exact absurd ((h.allows stream).1 0 rfl) (by decide +kernel)
  · exact absurd (h.used stream.toList.dropLast.toByteArray) (by decide +kernel)
  · -- Two bytes and three that follow them. Seven bytes show the limit, and it says that ten are used.
    let two : ByteArray := ⟨#[0x01, 0x02, 0x00, 0xFD, 0xFF, 0x61, 0x62, 1, 2, 3]⟩
    exact absurd (h.fewer (data := two) (n := 7) (by decide +kernel)) (by decide +kernel)
  · -- "Hello" with a window of 32 KiB. The first two bytes show it, and it says that thirteen are used.
    let hello : ByteArray := ⟨#[0x78, 0x9C, 0xF3, 0x48, 0xCD, 0xC9, 0xC9, 0x07, 0x00, 0x05, 0x8C, 0x01, 0xF5]⟩
    exact absurd (h.fewer (data := hello) (n := 2) (by decide +kernel)) (by decide +kernel)

/-! ## Formats -/

/-- DEFLATE with a bound on the number of its elements that is too small. -/
def boundTooSmall : Format Deflate.State Error := { Deflate.format .standard .empty with budget := fun _ _ => 0 }

/-- A format whose elements add nothing and take nothing. A run over it would never end. -/
def standsStill : Format Unit Error := { start := (), next := fun _ _ => pure (.more .nothing ()), budget := fun _ _ => 0 }

/-- DEFLATE that takes an element only when all of the input is there. -/
def waitsForAll : Format Deflate.State Error :=
  { Deflate.format .standard .empty with
    next := fun s out data pos =>
      if data.size < stream.size then .error .storedLengths else Deflate.next .standard .empty 0 s out data pos }

/-- spec 005 FR13, spec 062 FR2, FR4, FR12: what every theorem about formats asks of them is not so of these, nor what follows
from it. Two of them stop for want of steps, and the other does not go on when more input comes. -/
theorem wrong_formats_are_refused :
    ¬ boundTooSmall.Lawful ∧ ¬ boundTooSmall.HasSteps ∧ ¬ standsStill.Lawful ∧ ¬ standsStill.HasSteps ∧
    ¬ waitsForAll.Lawful ∧ ¬ waitsForAll.Resumes := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (h.budget (s := .header) (out := .empty) (data := stream) (pos := 0) (Nat.zero_le _) rfl) (Nat.lt_irrefl _)
  · -- It stops after the header of the block, where the next byte is there.
    exact absurd (h {} stream 0 .empty .header (Nat.zero_le _) (by decide +kernel)) nofun
  · exact absurd (h.budget (s := ()) (out := .empty) (data := .empty) (pos := 0) (Nat.zero_le _) rfl) (Nat.lt_irrefl _)
  · exact absurd (h {} .empty 0 .empty () (Nat.zero_le _) rfl) nofun
  · have := (h.steady .header .empty).error (data := .empty) (data' := stream) (pos := 0) (Nat.zero_le _) rfl
      ⟨Nat.le_refl _, Nat.zero_le _, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    cases this
  · have := congrArg (fun stop : Stop Deflate.State Error => stop.why) (h .empty stream {})
    exact absurd this (by decide +kernel)

/-! ## Limits -/

/-- What `Obeys` says, for the limits here. -/
def ObeysLimits {ε : Type} (asks : ByteArray → Nat → Prop) (held : ByteArray → Limits → Decoded ε) : Prop :=
  ∀ limits, Format.Obeys limits asks (held · limits) (held · {})

/-- It stops at a limit whatever the stream is. -/
def alwaysStops (_ : ByteArray) (limits : Limits) : Decoded Error :=
  ⟨.empty, 0, if limits = {} then .done else .limit .output⟩

/-- It stops at the limit when there is as much as that allows, though the stream says no more. -/
def stopsEarly (data : ByteArray) (limits : Limits) : Decoded Error :=
  let d := decode data limits
  if limits.output = some d.output.size then { d with ended := .limit .output } else d

/-- It gives less than the limit allows. -/
def givesLess (data : ByteArray) (limits : Limits) : Decoded Error :=
  let d := decode data limits
  if d.ended = .limit .output then { d with output := .empty } else d

/-- It gives other bytes when it stops. -/
def givesOthers (data : ByteArray) (limits : Limits) : Decoded Error :=
  let d := decode data limits
  if d.ended = .limit .output then { d with output := ⟨Array.replicate d.output.size 0xFF⟩ } else d

/-- It knows no limits. -/
def knowsNoLimits (data : ByteArray) (_ : Limits) : Decoded Zlib.Error := Zlib.decode data

/-- It refuses a window that is as large as the limit allows. -/
def refusesTheWindow (data : ByteArray) (limits : Limits) : Decoded Zlib.Error :=
  Zlib.decode data { limits with window := limits.window.map (· - 1) }

/-- What streams ask for that do not say their window. -/
def asksNone (_ : ByteArray) (_ : Nat) : Prop := False

/-- What zlib's streams ask for. -/
def asksZlib (data : ByteArray) (n : Nat) : Prop := n < (Zlib.format .standard []).asked data

/-- The window by CM and not by CINFO, the other half of the byte. -/
def asksByMethod (data : ByteArray) : Nat := 2 ^ (data[0]!.toNat % 16 + 8)

/-- spec 005 FR13, spec 062 FR2: a header that says 32 KiB is none that says 64. -/
theorem wrong_windows_are_refused : ¬ Zlib.AsksByCinfo [] asksByMethod := fun h =>
  absurd ((h ⟨#[0x78, 0x9C]⟩).1 .nothing (.body 32768 .empty .header) 16 rfl) (by decide +kernel)

/-- spec 005 FR13, spec 062 FR2: decoders that keep to their limits, and stop where they should not, or do not stop. -/
theorem wrong_limits_are_refused :
    ObeysLimits asksNone (fun data limits => decode data limits) ∧
    ¬ ObeysLimits asksNone alwaysStops ∧ ¬ ObeysLimits asksNone stopsEarly ∧ ¬ ObeysLimits asksNone givesLess ∧
    ¬ ObeysLimits asksNone givesOthers ∧
    ObeysLimits asksZlib (fun data limits => Zlib.decode data limits) ∧
    ¬ ObeysLimits asksZlib knowsNoLimits ∧
    ¬ ObeysLimits asksZlib refusesTheWindow := by
  -- Two bytes, and a header that asks for 256.
  let two : ByteArray := ⟨#[0x01, 0x02, 0x00, 0xFD, 0xFF, 0x61, 0x62]⟩
  let small : ByteArray := ⟨#[0x08, 0x1D]⟩
  have asked : (Zlib.format .standard []).asked small = 256 := by decide +kernel
  refine ⟨fun limits => Deflate.inflate_obeys limits .standard .empty, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
    fun limits => Zlib.zlib_obeys limits .standard [], fun h => ?_, fun h => ?_⟩
  · exact absurd ((h { output := some 1 }).output (data := .empty) rfl).1 (by decide +kernel)
  · exact absurd ((h { output := some 2 }).output (data := two) (by decide +kernel)).2 (by decide +kernel)
  · exact absurd ((h { output := some 1 }).output (data := two) (by decide +kernel)).1 (by decide +kernel)
  · obtain ⟨bs, hb⟩ := (h { output := some 1 }).cut two
    have hb := congrArg (ByteArray.extract · 0 1) hb
    rw [show (givesOthers two { output := some 1 }).output = ⟨#[0xFF]⟩ by decide +kernel,
      show ((⟨#[0xFF]⟩ : ByteArray) ++ bs).extract 0 1 = _ from ByteArray.extract_append_eq_left (a := ⟨#[0xFF]⟩) rfl] at hb
    exact absurd hb (by decide +kernel)
  · exact absurd ((h { window := some 255 }).window (data := small) |>.2 ⟨255, rfl, by unfold asksZlib; rw [asked]; decide⟩)
      (by decide +kernel)
  · obtain ⟨n, hn, hlt⟩ := (h { window := some 256 }).window (data := small) |>.1 (by decide +kernel)
    cases hn
    unfold asksZlib at hlt
    rw [asked] at hlt
    exact absurd hlt (Nat.lt_irrefl _)

/-! ## Files -/

/-- gzip files as they were decoded here first: each member is held to the limits by itself. -/
def holdsEachMember (data : ByteArray) (limits : Limits) : Decoded Gzip.Error :=
  let first := Gzip.decode data limits
  if first.ended = .done then
    let second := Gzip.decode (data.extract first.used data.size) limits
    ⟨first.output ++ second.output, first.used + second.used, second.ended⟩
  else first

/-- spec 005 FR13, spec 062 FR2: a file is stopped by the limits of all of it, and not by those of one member. -/
theorem members_with_limits_of_their_own_are_refused :
    ObeysLimits asksNone (fun data limits => Gzip.decodeFile data limits) ∧ ¬ ObeysLimits asksNone holdsEachMember := by
  refine ⟨fun limits => Gzip.gzip_files_obey limits .standard, fun h => ?_⟩
  -- A member of nothing, and the beginning of one that gives 259 bytes of the 14 that it has.
  let head : ByteArray := ⟨#[0x1F, 0x8B, 8, 0, 0, 0, 0, 0, 0, 0xFF]⟩
  let file := head ++ ⟨#[3, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ++ head ++ ⟨#[0x4B, 0x1C, 0x05, 0x00]⟩
  obtain ⟨r, hr, hs, _⟩ := (h { ratio := some 2 }).ratio (data := file) (by decide +kernel)
  cases hr
  exact absurd hs (by decide +kernel)

/-- It takes every file that is cut for a whole one. -/
def takesCutFiles (data : ByteArray) : Decoded Gzip.Error :=
  let d := Gzip.decodeFile data
  if d.ended = .needsInput then { d with ended := .done, used := data.size } else d

/-- It gives the members in another order. -/
def turnsMembersAround (data : ByteArray) : Decoded Gzip.Error :=
  let first := Gzip.decode data
  let second := Gzip.decode (data.extract first.used data.size)
  if first.ended = .done ∧ second.ended = .done ∧ first.used + second.used = data.size then
    ⟨second.output ++ first.output, data.size, .done⟩
  else Gzip.decodeFile data

/-- It counts the bytes of the last member only. -/
def countsTheLastMember (data : ByteArray) : Decoded Gzip.Error :=
  let first := Gzip.decode data
  let d := Gzip.decodeFile data
  if d.ended = .done then { d with used := data.size - first.used } else d

/-- It lets a member copy from the ones before it. -/
def reachesBack (data : ByteArray) : Decoded Gzip.Error :=
  let F := Gzip.files .standard
  let next (s : Gzip.FileState) := F.next (if s.member matches .body _ _ then { s with start := 0 } else s)
  let keep (start : Nat) : Next Gzip.FileState → Next Gzip.FileState
    | .more p s => .more p (if s.member matches .header then s else { s with start })
    | element => element
  Format.decodeAll { F with next := fun s out => return keep s.start (← next s out) } (fun s => s.member matches .header) data

/-- A member with the bytes "Hello" in a stored block, and one that copies five bytes from five before. -/
def member : ByteArray :=
  ⟨#[0x1F, 0x8B, 8, 0, 0, 0, 0, 0, 0, 0xFF, 1, 5, 0, 0xFA, 0xFF, 0x48, 0x65, 0x6C, 0x6C, 0x6F, 0x82, 0x89, 0xD1, 0xF7, 5, 0, 0,
    0]⟩
def reaches : ByteArray :=
  ⟨#[0x1F, 0x8B, 8, 0, 0, 0, 0, 0, 0, 0xFF, 0x03, 0x13, 0x00, 0x82, 0x89, 0xD1, 0xF7, 5, 0, 0, 0]⟩

/-- spec 005 FR13, spec 062 FR4: a file is all of its members, each decoded by itself, one after the other, and nothing else is
one. -/
theorem wrong_files_are_refused :
    FaithfulToFiles {} (Gzip.decode ·) (Gzip.decodeFile ·) ∧ ¬ FaithfulToFiles {} (Gzip.decode ·) (Gzip.decode ·) ∧
    ¬ FaithfulToFiles {} (Gzip.decode ·) (fun data => ({ Gzip.decodeFile data with ended := .done } : Decoded Gzip.Error)) ∧
    ¬ FaithfulToFiles {} (Gzip.decode ·) takesCutFiles ∧ ¬ FaithfulToFiles {} (Gzip.decode ·) turnsMembersAround ∧
    ¬ FaithfulToFiles {} (Gzip.decode ·) countsTheLastMember ∧ ¬ FaithfulToFiles {} (Gzip.decode ·) reachesBack := by
  have right := Gzip.gzip_files_are_faithful {} .standard
  -- What a file comes to is one thing, so another one is refused.
  have other {decode : ByteArray → Decoded Gzip.Error} (data : ByteArray) (h1 : ∀ l, (decode data).ended ≠ .limit l)
      (h2 : ∀ l, (Gzip.decodeFile data).ended ≠ .limit l) (h3 : decode data ≠ Gzip.decodeFile data) :
      ¬ FaithfulToFiles {} (Gzip.decode ·) decode := fun h =>
    h3 (InFile.unique (Gzip.gzip_is_faithful {} .standard) (h.streams h1) (right.streams h2))
  have free (l : Limit) {e : End Gzip.Error} (h : e = .done ∨ e = .needsInput ∨ e = .error (.deflate .distanceTooFar)) :
      e ≠ .limit l := by rcases h with rfl | rfl | rfl <;> nofun
  refine ⟨right, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact other (member ++ member) (free · (by decide +kernel)) (free · (by decide +kernel)) (by decide +kernel)
  · exact other (member.push 0x1F) (free · (by decide +kernel)) (free · (by decide +kernel)) (by decide +kernel)
  · exact other (member.extract 0 25) (free · (by decide +kernel)) (free · (by decide +kernel)) (by decide +kernel)
  · -- "a", in a stored block.
    let letter : ByteArray :=
      ⟨#[0x1F, 0x8B, 8, 0, 0, 0, 0, 0, 0, 0xFF, 1, 1, 0, 0xFE, 0xFF, 0x61, 0x43, 0xBE, 0xB7, 0xE8, 1, 0, 0, 0]⟩
    exact other (member ++ letter) (free · (by decide +kernel)) (free · (by decide +kernel)) (by decide +kernel)
  · exact other (member ++ member) (free · (by decide +kernel)) (free · (by decide +kernel)) (by decide +kernel)
  · exact other (member ++ reaches) (free · (by decide +kernel)) (free · (by decide +kernel)) (by decide +kernel)

/-! ## Codes that are not those of the texts -/

/-- What spec 062 FR1 and FR10 ask of the codes for the lengths of all symbols: that they are the integers that the C code of RFC 1951
§3.2.2 computes, from the most-significant bit on. -/
def AreThoseOfTheText (codes : (most : Nat) → (lengths : List Nat) → List (Nat × List Bool)) : Prop :=
  ∀ most lengths, asIntegers (codes most lengths) = withLengths 0 lengths (codesByText most lengths).toList

/-- Codes that a decoder reads from the least-significant bit on. -/
def backwards (most : Nat) (lengths : List Nat) : List (Nat × List Bool) :=
  (codesOf most lengths).map fun (s, code) => (s, code.reverse)

/-- Codes that go to the symbols of a length from the last one to the first. -/
def lastFirst (most : Nat) (lengths : List Nat) : List (Nat × List Bool) :=
  let codes := codesOf most lengths
  codes.map fun (s, code) =>
    let same := (codes.filter (·.2.length = code.length)).map (·.1)
    ((same.zip same.reverse).lookup s |>.getD s, code)

/-- spec 005 FR13, spec 062 FR1, FR10: codes in another order. -/
theorem wrong_codes_are_refused :
    AreThoseOfTheText codesOf ∧ ¬ AreThoseOfTheText backwards ∧ ¬ AreThoseOfTheText lastFirst :=
  ⟨codesOf_eq, fun h => absurd (h 3 [2, 1, 3, 3]) (by decide +kernel), fun h => absurd (h 3 [2, 1, 3, 3]) (by decide +kernel)⟩

end Compression.WrongTest
