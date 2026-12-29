import Compression.Reader

/-!
# Decoders

"The compressed data consists of a series of elements of two types: literal bytes […], and pointers to duplicated strings,
where a pointer is represented as a pair <length, backward distance>" (RFC 1951 §2), and every format here is such a series
with headers in between. So a decoder says how to read the next element (`Format.next`), and one loop does the rest for all of
them: it carries the elements out, holds the output to its limits, and stops at the end of the stream, at the end of the
input, or at an error.

An element is read whole or not at all. A run that needs more input can go on where it stopped when there is more (`Format.run`
from the position, the output and the state in its `Stop`), and gives what a run on all of the input gives. So the formats "[c]an
be produced or consumed, even for an arbitrarily long sequentially presented input data stream" (RFC 1950 §1.1, RFC 1951 §1.1),
and gzip "[c]an compress or decompress a data stream (as opposed to a randomly accessible file) to produce another data stream"
(RFC 1952 §1.1). A decoder is one function of bytes, "independent of CPU type, operating system, file system, and character set"
(RFC 7932 §1.1). What it needs of the output before is the window; the output here is all there. -/

namespace Compression

/-- What the elements of a stream add to the output. -/
inductive Piece where
  | nothing
  | byte (b : UInt8)
  /-- "move backwards distance bytes in the output stream, and copy length bytes from this position to the output stream"
  (RFC 1951 §3.2.3). -/
  | copy (length distance : Nat)
  | bytes (bs : ByteArray)
deriving DecidableEq

/-- The output with `length` more bytes, each the one `distance` before it. "Note also that the referenced string may overlap
the current position; for example, if the last 2 bytes decoded have values X and Y, a string reference with <length = 5,
distance = 2> adds X,Y,X,Y,X to the output stream" (RFC 1951 §3.2.3). -/
def copyBack (distance : Nat) : (length : Nat) → (out : ByteArray) → ByteArray
  | 0, out => out
  | length + 1, out => copyBack distance length (out.push out[out.size - distance]!)

/-- `length` more bytes after `bytes`, each the one `distance` before it, where a text that both sides know comes before the
output: `known`, and then the output from `start` on. -/
def copyFrom (known out : ByteArray) (start distance : Nat) : (length : Nat) → (bytes : ByteArray) → ByteArray
  | 0, bytes => bytes
  | length + 1, bytes =>
    let i := known.size + (out.size - start) + bytes.size - distance
    let b := if i < known.size then known[i]!
      else if i - known.size + start < out.size then out[i - known.size + start]!
      else bytes[i - known.size + start - out.size]!
    copyFrom known out start distance length (bytes.push b)

namespace Piece

/-- How many bytes a piece adds. -/
def size : Piece → Nat
  | nothing => 0
  | byte _ => 1
  | copy length _ => length
  | bytes bs => bs.size

/-- The output with a piece. -/
def add (out : ByteArray) : Piece → ByteArray
  | nothing => out
  | byte b => out.push b
  | copy length distance => copyBack distance length out
  | bytes bs => out ++ bs

/-- The first `n` bytes of a piece. -/
def take (n : Nat) : Piece → Piece
  | nothing => nothing
  | byte b => match n with
    | 0 => nothing
    | _ + 1 => byte b
  | copy length distance => copy (min n length) distance
  | bytes bs => bytes (bs.extract 0 n)

end Piece

/-! ## Limits -/

/-- The limits that a run is held to (spec 062 FR2), so that a small input can not exhaust the memory. Without a limit the output
is what the stream says.

The texts of Brotli and Zstandard ask for them. "Another possible attack against a system containing a decompressor implementation
is to provide it (either valid or invalid) compressed data that can make the decompressor system's resource consumption (CPU,
memory, or storage) to be disproportionately large compared to the size of the compressed data. In addition to the size of the
compressed data, the amount of CPU, memory, and storage required to decompress a single compressed meta-block within a brotli
stream is controlled by the following two parameters: the size of the uncompressed meta-block, which is encoded at the start of
the compressed meta-block, and the size of the sliding window, which is encoded at the start of the brotli stream." "Decompressor
implementations in systems where memory or storage is constrained should perform a sanity-check on these two parameters", the size
of a meta-block and that of the window. "The uncompressed meta-block size that was decoded from the compressed stream should be
compared against either a hard limit, given by the system's constraints or some expectation about the uncompressed data, or
against a certain multiple of the size of the compressed data. If the uncompressed meta-block size is determined to be too high,
the compressed data should be rejected. Likewise, when the complete uncompressed stream is kept in the system containing the
decompressor implementation, the total uncompressed size of the stream should be checked before decompressing each additional
meta-block" (RFC 7932 §12). `output` is the hard limit and `ratio` the multiple, and both hold for all of the output instead of
one meta-block. "A decoder must always control memory requirements and enforce some (system-specific) limits in order to protect
memory usage from such scenarios" (RFC 8878 §8). -/
structure Limits where
  /-- How many bytes the output may have. -/
  output : Option Nat := none
  /-- How many bytes the output may have for each byte of input that is used. -/
  ratio : Option Nat := none
  /-- How large a window a stream may ask for, in bytes. Those of DEFLATE, gzip and LZW do not say theirs. -/
  window : Option Nat := none
deriving Repr, DecidableEq

/-- The names of the limits. -/
inductive Limit where
  | output
  | ratio
  | window
deriving Repr, DecidableEq

/-- The limit that an output of `size` bytes from `used` bytes of input is over, with what it allows. -/
def Limits.exceeded (l : Limits) (used size : Nat) : Option (Limit × Nat) :=
  let byRatio : Option (Limit × Nat) := match l.ratio with
    | none => none
    | some r => if size ≤ r * used then none else some (.ratio, r * used)
  match l.output with
  | none => byRatio
  | some n => if size ≤ n then byRatio else match byRatio with
    | none => some (.output, n)
    | some (l, m) => if n ≤ m then some (.output, n) else some (l, m)

/-- Whether a window of `size` bytes is over the limit. -/
def Limits.refuses (l : Limits) (size : Nat) : Bool := l.window.any (· < size)

/-! ## Runs -/

/-- Why a decoder stops. -/
inductive End (ε : Type) where
  /-- The stream is complete. -/
  | done
  /-- The input ends before the stream does. -/
  | needsInput
  /-- The stream is malformed. -/
  | error (e : ε)
  /-- The output would go over a limit, and holds as much as the limit allows; or the stream asks for too large a window. -/
  | limit (l : Limit)
deriving Repr, DecidableEq

/-- The next element of a stream. -/
inductive Next (σ : Type) where
  /-- What it adds to the output, and the state after it. -/
  | more (p : Piece) (s : σ)
  /-- What the last element adds. -/
  | last (p : Piece)

/-- What an element adds to the output. -/
def Next.piece {σ : Type} : Next σ → Piece
  | more p _ | last p => p

/-- The element of a stream that is inside of another one, which goes on in the state `after` when the inner one ends. -/
def Next.inside {σ τ : Type} (outer : σ → τ) (after : τ) : Next σ → Next τ
  | more p s => .more p (outer s)
  | last p => .more p after

/-- A compressed format, by how the next element of a stream is read. -/
structure Format (σ ε : Type) where
  /-- The state at the start of a stream. -/
  start : σ
  /-- Reads the next element, which may depend on the output so far. -/
  next : σ → (out : ByteArray) → Reader ε (Next σ)
  /-- What becomes of a state when the run goes on with it. The state before it is gone by then, so this is where a table that
  both of them have can be changed without making a copy of it. -/
  settle : σ → σ := fun s => s
  /-- What bounds the number of elements that can follow when `left` bits of the input are left: each makes it smaller. -/
  budget : (left : Nat) → σ → Nat
  /-- The size of the window that a stream asks for, as far as that is known in a state. -/
  window : σ → Nat := fun _ => 0

/-- Where a run stops. -/
structure Stop (σ ε : Type) where
  why : End ε
  /-- The position after the last element that was read, in bits. -/
  pos : Nat
  out : ByteArray
  /-- The state to go on with when there is more input. -/
  state : σ

variable {σ ε : Type}

namespace Format

/-- Reads elements and carries them out, until the run stops. `fuel` is more than the budget, so it does not run out
(`Format.run_fuel`). -/
@[specialize] def run (F : Format σ ε) (limits : Limits) (data : ByteArray) :
    (fuel pos : Nat) → (out : ByteArray) → σ → Stop σ ε
  | 0, pos, out, s => ⟨.needsInput, pos, out, s⟩
  | fuel + 1, pos, out, s => match F.next s out data pos with
    | .needsInput => ⟨.needsInput, pos, out, s⟩
    | .error e => ⟨.error e, pos, out, s⟩
    | .ok element pos => match limits.exceeded ((pos + 7) / 8) (out.size + element.piece.size) with
      | some (l, n) => ⟨.limit l, pos, (element.piece.take (n - out.size)).add out, s⟩
      | none => match element with
        | .more p s =>
          if limits.refuses (F.window s) then ⟨.limit .window, pos, p.add out, s⟩
          else run F limits data fuel pos (p.add out) (F.settle s)
        | .last p => ⟨.done, pos, p.add out, s⟩

/-- The run from a position of the input on: at the start of a stream, or where a run stopped that needed more input. -/
@[specialize] def runFrom (F : Format σ ε) (limits : Limits) (data : ByteArray) (pos : Nat) (out : ByteArray) (s : σ) :
    Stop σ ε :=
  F.run limits data (F.budget (8 * data.size - pos) s + 1) pos out s

end Format

/-- What a decoder gives. -/
structure Decoded (ε : Type) where
  /-- The output as far as it goes, whatever ended the run. -/
  output : ByteArray
  /-- How many bytes of the input were used: when the run is done, those of the stream, when a limit stops it, those that show
  that, and otherwise those of the elements before the one that is not all there or that is wrong. -/
  used : Nat
  ended : End ε
deriving DecidableEq

/-- How bytes are shown: as a text when they are one that has a line to stand in, and as numbers otherwise. -/
def showBytes (bytes : ByteArray) : Std.Format :=
  let isShown (c : Char) := 32 ≤ c.toNat && c.toNat != 127
  match String.fromUTF8? bytes with
  | some text => if text.toList.all isShown then repr text ++ ".toUTF8" else repr bytes.toList
  | none => repr bytes.toList

instance [Repr ε] : Repr (Decoded ε) where
  reprPrec d _ :=
    let parts := ["output := " ++ showBytes d.output, "used := " ++ repr d.used, "ended := " ++ repr d.ended]
    .bracket "{ " (.joinSep parts ("," ++ .line)) " }"

/-- What the input decodes to. What follows the stream is not looked at. -/
@[specialize] def Format.decode (F : Format σ ε) (data : ByteArray) (limits : Limits := {}) : Decoded ε :=
  let stop := F.runFrom limits data 0 .empty F.start
  ⟨stop.out, (stop.pos + 7) / 8, stop.why⟩

/-- What a file decodes to that has one stream or more, one after the other, for a format that goes on after each. `isBetween`
says of a state that no stream has begun in it. The file ends where a stream ends and nothing follows. -/
@[specialize] def Format.decodeAll (F : Format σ ε) (isBetween : σ → Bool) (data : ByteArray) (limits : Limits := {}) :
    Decoded ε :=
  let stop := F.runFrom limits data 0 .empty F.start
  let isWhole := match stop.why with
    | .needsInput => isBetween stop.state && 0 < stop.pos && stop.pos = 8 * data.size
    | _ => false
  ⟨stop.out, (stop.pos + 7) / 8, if isWhole then .done else stop.why⟩

/-- The output of a stream that takes all of its input, and `none` for anything else. -/
def Decoded.whole? (data : ByteArray) (d : Decoded ε) : Option ByteArray :=
  match d.ended with
  | .done => if d.used = data.size then some d.output else none
  | _ => none

end Compression
