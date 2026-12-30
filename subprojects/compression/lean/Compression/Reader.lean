/-!
# Reading bits

"byte: 8 bits stored or transmitted as a unit (same as an octet). (For this specification, a byte is exactly 8 bits, even on
machines which store a character on a number of bits different from 8.)" (RFC 1950 §1.5, RFC 1952 §1.5). "Byte: 8 bits stored or
transmitted as a unit (same as an octet). For this specification, a byte is exactly 8 bits, even on machines which store a
character on a number of bits different from eight" (RFC 1951 §1.5). "String: a sequence of arbitrary bytes" (RFC 1951 §1.5, RFC
7932 §1.5). They are `UInt8` and `ByteArray`. "Bytes stored within a computer do not have a "bit order", since they are always
treated as a unit. However, a byte considered as an integer between 0 and 255 does have a most- and least-significant bit, and
since we write numbers with the most-significant digit on the left, we also write bytes with the most-significant bit on the left"
(RFC 1950 §2.1, RFC 1951 §3.1, RFC 1952 §2.1).

"This document does not address the issue of the order in which bits of a byte are transmitted on a bit-sequential medium" (RFC
1951 §3.1.1, RFC 1952 §2.1), "since the final data format described here is byte- rather than bit-oriented" (RFC 1951 §3.1.1), or
"since the data format described here is byte- rather than bit-oriented" (RFC 1952 §2.1). "However, we describe the compressed
block format in below, as a sequence of data elements of various bit lengths, not a sequence of bytes. We must therefore specify
how to pack these data elements into bytes to form the final compressed byte sequence:" "Data elements are packed into bytes in
order of increasing bit number within the byte, i.e., starting with the least-significant bit of the byte. Data elements other
than Huffman codes are packed starting with the least-significant bit of the data element. Huffman codes are packed starting with
the most-significant bit of the code. In other words, if one were to print out the compressed data as a sequence of bytes,
starting with the first byte at the *right* margin and proceeding to the *left*, with the most-significant bit of each byte on the
left as usual, one would be able to parse the result from right to left, with fixed-width elements in the correct MSB-to-LSB order
and Huffman codes in bit-reversed order (i.e., with the first bit of the code in the relative LSB position)" (RFC 1951 §3.1.1).
RFC 7932 §1.5.1 has the same way, and so has appendix F of GIF89a. A position in a stream is a number of bits.

A reader takes an element from a position on. It says where it got to, or that the input ends before the element does, or what is
wrong with the element.
-/

namespace Compression

/-- The bit at a position, and `false` past the end. -/
def bit (data : ByteArray) (pos : Nat) : Bool :=
  if h : pos / 8 < data.size then (data[pos / 8] >>> (pos % 8).toUInt8) &&& 1 == 1 else false

/-- The number in `count` bytes from the byte `i` on. "Within a computer, a number may occupy multiple bytes. All multi-byte
numbers in the format described here are stored with the least-significant byte first (at the lower memory address)" (RFC 1951
§3.1, RFC 1952 §2.1). -/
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

/-- The number in `n` bits: "Data elements other than Huffman codes are packed starting with the least-significant bit of the data
element" (RFC 1951 §3.1.1). "These are referred to here as "integer values" and are considered unsigned" (RFC 7932 §1.5.1). -/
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

/-- The next `count` bytes, from the next byte on that begins at the position or after it. -/
def bytes (count : Nat) : Reader ε ByteArray := fun data pos =>
  let start := (pos + 7) / 8
  if start + count ≤ data.size then .ok (data.extract start (start + count)) (8 * (start + count)) else .needsInput

/-- The number in `count` bytes after the ones that `value` has. "Within a computer, a number may occupy multiple bytes. All
multi-byte numbers in the format described here are stored with the MOST-significant byte first (at the lower memory address)"
(RFC 1950 §2.1). -/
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
