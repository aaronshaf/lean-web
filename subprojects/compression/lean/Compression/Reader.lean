/-!
# Reading bits

"Byte: 8 bits stored or transmitted as a unit (same as an octet). For this specification, a byte is exactly 8 bits, even on machines
which store a character on a number of bits different from eight" (RFC 1951 §1.5; RFC 1950 §1.5, RFC 1952 §1.5 and RFC 7932 §1.5 say
the same in other words), and a "String: a sequence of arbitrary bytes" is a `ByteArray`.

A compressed stream is "a sequence of data elements of various bit lengths, not a sequence of bytes. We must therefore specify how to
pack these data elements into bytes to form the final compressed byte sequence": "Data elements are packed into bytes in order of
increasing bit number within the byte, i.e., starting with the least-significant bit of the byte" (RFC 1951 §3.1.1). "Therefore, we must
specify how to pack these data elements into bytes to form the final compressed byte sequence" (RFC 7932 §1.5.1), which is the same way,
and so is that of GIF89a, appendix F. A position in a stream is a number of bits.

A reader takes an element from a position on. It says where it got to, or that the input ends before the element does, or what is wrong
with the element.
-/

namespace Compression

/-- The bit at a position, and `false` past the end. -/
def bit (data : ByteArray) (pos : Nat) : Bool :=
  if h : pos / 8 < data.size then (data[pos / 8] >>> (pos % 8).toUInt8) &&& 1 == 1 else false

/-- The number in `count` bytes from the byte `i` on, "with the least-significant byte first" (RFC 1951 §3.1). -/
def bytesFrom (data : ByteArray) (i : Nat) : (count : Nat) → Nat
  | 0 => 0
  | count + 1 => data[i]!.toNat + 256 * bytesFrom data (i + 1) count

/-- What a reader finds. -/
inductive Read (ε α : Type) where
  /-- An element, and the position after it. -/
  | ok (a : α) (pos : Nat)
  /-- The input ends before the element does. -/
  | needsInput
  /-- This is no element. -/
  | error (e : ε)
deriving Repr, DecidableEq

/-- What takes an element of a stream, from a position on. -/
def Reader (ε α : Type) := ByteArray → (pos : Nat) → Read ε α

namespace Reader

variable {ε α β : Type}

@[inline] protected def pure (a : α) : Reader ε α := fun _ pos => .ok a pos

@[inline] protected def bind (r : Reader ε α) (f : α → Reader ε β) : Reader ε β := fun data pos =>
  match r data pos with
  | .ok a pos => f a data pos
  | .needsInput => .needsInput
  | .error e => .error e

instance : Monad (Reader ε) where
  pure := Reader.pure
  bind := Reader.bind

/-- There is something wrong here. -/
@[inline] def fail (e : ε) : Reader ε α := fun _ _ => .error e

/-- The number in `n` bits: "Data elements other than Huffman codes are packed starting with the least-significant bit of the
data element" (RFC 1951 §3.1.1). -/
def number (n : Nat) : Reader ε Nat := fun data pos =>
  if pos + n ≤ 8 * data.size then
    .ok ((bytesFrom data (pos / 8) ((pos % 8 + n + 7) / 8) >>> (pos % 8)) &&& (1 <<< n - 1)) (pos + n)
  else .needsInput

/-- One bit. -/
def flag : Reader ε Bool := fun data pos => if pos < 8 * data.size then .ok (bit data pos) (pos + 1) else .needsInput

/-- One bit, and then what `zero` or `one` reads, by which one it is. -/
@[inline] def branch (zero one : Reader ε α) : Reader ε α := fun data pos =>
  if pos < 8 * data.size then match bit data pos with
    | false => zero data (pos + 1)
    | true => one data (pos + 1)
  else .needsInput

/-- Goes on to the next byte boundary, whatever the bits before it are. -/
def align : Reader ε Unit := fun _ pos => .ok () (8 * ((pos + 7) / 8))

/-- Goes on to the next byte boundary, when the bits before it are all 0. -/
def zeros (e : ε) : Reader ε Unit := fun data pos => match number (8 * ((pos + 7) / 8) - pos) data pos with
  | .ok bits pos => if bits = 0 then .ok () pos else .error e
  | .needsInput => .needsInput
  | .error e => .error e

/-- Goes over `n` bits, whatever they are. -/
def skip (n : Nat) : Reader ε Unit := fun data pos => if pos + n ≤ 8 * data.size then .ok () (pos + n) else .needsInput

/-- The next `count` bytes, from the byte on that the position is in. -/
def bytes (count : Nat) : Reader ε ByteArray := fun data pos =>
  if pos + 8 * count ≤ 8 * data.size then .ok (data.extract (pos / 8) (pos / 8 + count)) (pos + 8 * count) else .needsInput

/-- The number in `count` bytes "with the MOST-significant byte first" (RFC 1950 §2.1), after the ones that `value` has. -/
def bigEndian : (count : Nat) → (value : Nat) → Reader ε Nat
  | 0, value => pure value
  | count + 1, value => do bigEndian count (256 * value + (← number 8))

/-- A reader whose errors are part of a larger format. -/
@[inline] def within {ε' : Type} (f : ε → ε') (r : Reader ε α) : Reader ε' α := fun data pos =>
  match r data pos with
  | .ok a pos => .ok a pos
  | .needsInput => .needsInput
  | .error e => .error (f e)

end Reader

end Compression
