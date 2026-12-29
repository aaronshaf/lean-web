import Compression.WrongTest
import Compression.Zstd.Laws
import Compression.Zstd.Test

/-!
# Decoders of Zstandard's files that are wrong, and the statements that refuse them (spec 005 FR13)
-/

namespace Compression.Zstd.WrongTest

open Compression.WrongTest (ObeysLimits)
open Compression.Zstd.Test (block)

/-- What the frames of a file ask for, by the text: the first one, and each that comes after a file which is taken. -/
def asks (data : ByteArray) (n : Nat) : Prop := (format .standard .none).AsksInFile (decodeFrames ·) data n

/-- It holds only the first frame to the limit of the window. -/
def looksAtTheFirst (data : ByteArray) (limits : Limits) : Decoded Error :=
  if (decode data limits).ended = .limit .window then decode data limits
  else decodeFrames data { limits with window := none }

/-- It refuses a file by a window that is asked for in what comes after a frame that is damaged. -/
def looksEverywhere (data : ByteArray) (limits : Limits) : Decoded Error :=
  if (List.range data.size).any fun i => limits.refuses ((frames .standard .none).askedAt data i) then ⟨.empty, 0, .limit .window⟩
  else decodeFrames data limits

/-- A frame of two bytes with a window of 1 KiB. -/
def small : ByteArray := ⟨([0x28, 0xB5, 0x2F, 0xFD, 0x00, 0x00] ++ block 0 2 [0x68, 0x69]).toArray⟩

/-- One with a window of 2 KiB. -/
def large : ByteArray := ⟨([0x28, 0xB5, 0x2F, 0xFD, 0x00, 0x08] ++ block 0 2 [0x68, 0x69]).toArray⟩

/-- A frame whose block has a type that does not exist, and a frame after it that no decoder gets to. -/
def damaged : ByteArray := ⟨([0x28, 0xB5, 0x2F, 0xFD, 0x00, 0x00] ++ block 3 0 []).toArray⟩ ++ large

/-- spec 005 FR13, spec 062 FR2: every frame of a file is held to the limit of the window, and nothing is that is no frame. -/
theorem wrong_windows_of_files_are_refused :
    (∀ window, Format.Obeys { window } asks (decodeFrames · { window }) (decodeFrames ·)) ∧
    ¬ ObeysLimits asks looksAtTheFirst ∧ ¬ ObeysLimits asks looksEverywhere := by
  have right (window : Option Nat) := zstd_files_obey { window } .standard .none
  refine ⟨right, fun h => ?_, fun h => ?_⟩
  -- The right one says what the frames ask for: more than 1 KiB in the first file, and no more in the second one.
  · have asked := (right (some 1024)).window (data := small ++ large) |>.1 (by decide +kernel)
    exact absurd ((h { window := some 1024 }).window (data := small ++ large) |>.2 asked) (by decide +kernel)
  · have asked := (h { window := some 1024 }).window (data := damaged) |>.1 (by decide +kernel)
    exact absurd ((right (some 1024)).window (data := damaged) |>.2 asked) (by decide +kernel)

/-! ## Files -/

/-- A decoder that stops at a skippable frame, as if a file was over there. -/
def stopsAtOthers (data : ByteArray) : Decoded Error :=
  let first := decode data
  if first.ended = .done ∧ first.output.size = 0 then first else decodeFrames data

/-- One that takes a file that is cut for a whole one. -/
def takesCutFiles (data : ByteArray) : Decoded Error :=
  let d := decodeFrames data
  if d.ended = .needsInput then { d with ended := .done, used := data.size } else d

/-- One whose frames can copy from the frames before them. -/
def reachesBack (data : ByteArray) : Decoded Error :=
  let F := frames .standard .none
  let far : Next State → Next State
    | .more p (.block f e) => .more p (.block { f with start := 0 } e)
    | element => element
  Format.decodeAll { F with next := fun s out => return far (← F.next s out) } (· matches .start) data

/-- A skippable frame without data, -/
def skipped : ByteArray := ⟨#[0x50, 0x2A, 0x4D, 0x18, 0, 0, 0, 0]⟩

/-- and a frame whose block copies three bytes from two before: its one sequence has no literals, and offset code 2 with 5 - 3. -/
def reaches : ByteArray :=
  ⟨([0x28, 0xB5, 0x2F, 0xFD, 0x00, 0x00] ++ block 2 7 [0x00, 0x01, 0x54, 0x00, 0x02, 0x00, 0x05]).toArray⟩

/-- spec 005 FR13, spec 062 FR4: a file is all of its frames, each decoded by itself, one after the other, and nothing else is
one. -/
theorem wrong_files_of_frames_are_refused :
    FaithfulToFiles {} (decode ·) (decodeFrames ·) ∧ ¬ FaithfulToFiles {} (decode ·) (decode ·) ∧
    ¬ FaithfulToFiles {} (decode ·) stopsAtOthers ∧ ¬ FaithfulToFiles {} (decode ·) takesCutFiles ∧
    ¬ FaithfulToFiles {} (decode ·) reachesBack := by
  have right := zstd_files_are_faithful {} .standard .none
  -- What a file comes to is one thing, so another one is refused.
  have other {decode' : ByteArray → Decoded Error} (data : ByteArray) (h1 : ∀ l, (decode' data).ended ≠ .limit l)
      (h2 : ∀ l, (decodeFrames data).ended ≠ .limit l) (h3 : decode' data ≠ decodeFrames data) :
      ¬ FaithfulToFiles {} (decode ·) decode' := fun h =>
    h3 (InFile.unique (zstd_is_faithful {} .standard .none) (h.streams h1) (right.streams h2))
  have free (l : Limit) {e : End Error} (h : e = .done ∨ e = .needsInput ∨ e = .error .offset) : e ≠ .limit l := by
    rcases h with rfl | rfl | rfl <;> nofun
  refine ⟨right, ?_, ?_, ?_, ?_⟩
  · exact other (small ++ large) (free · (by decide +kernel)) (free · (by decide +kernel)) (by decide +kernel)
  · exact other (skipped ++ small) (free · (by decide +kernel)) (free · (by decide +kernel)) (by decide +kernel)
  · exact other (small ++ small.extract 0 5) (free · (by decide +kernel)) (free · (by decide +kernel)) (by decide +kernel)
  · exact other (small ++ reaches) (free · (by decide +kernel)) (free · (by decide +kernel)) (by decide +kernel)

/-! ## Tables -/

/-- A search whose steps are even, as they would be without the 3: it gets to half of the cells at most. -/
def evenSteps (size free : Nat) : (fuel position : Nat) → Nat
  | 0, position => position
  | fuel + 1, position =>
    let position := (position + size >>> 1 + size >>> 3) % size
    if position < free then position else evenSteps size free fuel position

/-- spec 005 FR13, spec 062 FR2: a search that ends before it has found a cell, though there is one: the first one of 32. -/
theorem wrong_searches_are_refused : FindsFreeCells nextFree ∧ ¬ FindsFreeCells evenSteps :=
  ⟨a_free_cell_is_found, fun h => absurd (h (log := 5) (free := 1) (Nat.le_refl _) Nat.one_pos 1) (by decide +kernel)⟩

/-- A value in as many bits as the largest one has, without the values that take one bit less. -/
def wholeField (most : Nat) : Reader Error Nat := .number (most.log2 + 1)

/-- spec 005 FR13, spec 062 FR11: of the values from 0 to 157, the text's example, it gives 255. -/
theorem wrong_values_are_refused : GivesPossible readValue ∧ ¬ GivesPossible wholeField :=
  ⟨a_value_is_possible, fun h => absurd (h (most := 157) (by decide) (data := ⟨#[0xFF]⟩) (pos := 0) (value := 255) (pos' := 8)
    (by decide +kernel)) (by decide)⟩

end Compression.Zstd.WrongTest
