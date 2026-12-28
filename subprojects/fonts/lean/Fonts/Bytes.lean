/-!
# Bytes

What a font file, one of its tables and a part of a table are read from: a window on the bytes of the file. Every
number in a font is big-endian (OpenType, "OpenType font file", Data Types; "network" byte order).

A read outside of the window has no value: it is a fault, and never a zero. A window never reaches outside of the
file, so no read does.
-/

namespace Fonts

/-- Why something can not be read from a font. -/
inductive Fault where
  /-- The font breaks a rule of its format, and what breaks it has no meaning. -/
  | broken (why : String)
  /-- A part of the standard that is not written yet, with the section that has it. -/
  | unsupported (what : String)
  /-- A named limit of this library that the font goes beyond. -/
  | limit (which : String)
deriving DecidableEq, Repr, Inhabited

/-- What a reader gives: a value, or why there is none. -/
abbrev Read := Except Fault

/-- `throw` with words is about a font that breaks its format. Only that is caught. -/
instance : MonadExceptOf String Read where
  throw why := .error (.broken why)
  tryCatch r f := match r with
    | .error (.broken why) => f why
    | r => r

/-- What stops at a part of the standard that is not written yet. -/
def unsupported {α : Type} (what : String) : Read α := .error (.unsupported what)

/-- A window on the bytes of a file. Offsets count from its start. -/
structure Bytes where
  /-- The bytes of the whole file. -/
  file : ByteArray
  start : Nat
  size : Nat
  inFile : start + size ≤ file.size

namespace Bytes

/-- All of a file. -/
def ofFile (file : ByteArray) : Bytes := ⟨file, 0, file.size, by omega⟩

/-- No bytes. -/
def empty : Bytes := ofFile .empty

instance : Inhabited Bytes := ⟨empty⟩

/-- The byte at an offset inside of the window. -/
def get (b : Bytes) (i : Nat) (h : i < b.size) : UInt8 :=
  b.file[b.start + i]'(by have := b.inFile; omega)

/-- The window of `size` bytes at an offset. -/
def sub (b : Bytes) (offset size : Nat) : Read Bytes :=
  if h : offset + size ≤ b.size then
    .ok ⟨b.file, b.start + offset, size, by have := b.inFile; omega⟩
  else throw "a part reaches beyond the end"

/-- The window from an offset to the end. -/
def drop (b : Bytes) (offset : Nat) : Read Bytes :=
  if h : offset ≤ b.size then
    .ok ⟨b.file, b.start + offset, b.size - offset, by have := b.inFile; omega⟩
  else throw "an offset points beyond the end"

/-- The bytes of the window. -/
def toByteArray (b : Bytes) : ByteArray := b.file.extract b.start (b.start + b.size)

/-! ## Numbers -/

/-- What a read beyond the end gives. -/
def beyond {α : Type} : Read α := throw "a read beyond the end"

def u8 (b : Bytes) (i : Nat) : Read Nat :=
  if h : i < b.size then .ok (b.get i h).toNat else beyond

def u16 (b : Bytes) (i : Nat) : Read Nat :=
  if h : i + 1 < b.size then
    .ok ((b.get i (by omega)).toNat * 0x100 + (b.get (i + 1) h).toNat)
  else beyond

def u24 (b : Bytes) (i : Nat) : Read Nat :=
  if h : i + 2 < b.size then
    .ok (((b.get i (by omega)).toNat * 0x100 + (b.get (i + 1) (by omega)).toNat) * 0x100 +
      (b.get (i + 2) h).toNat)
  else beyond

def u32 (b : Bytes) (i : Nat) : Read Nat :=
  if h : i + 3 < b.size then
    .ok ((((b.get i (by omega)).toNat * 0x100 + (b.get (i + 1) (by omega)).toNat) * 0x100 +
      (b.get (i + 2) (by omega)).toNat) * 0x100 + (b.get (i + 3) h).toNat)
  else beyond

/-- The two's complement value of a number of `bits` bits. -/
def signed (bits n : Nat) : Int :=
  if n < 2 ^ (bits - 1) then n else (n : Int) - 2 ^ bits

def i8 (b : Bytes) (i : Nat) : Read Int := return signed 8 (← b.u8 i)
def i16 (b : Bytes) (i : Nat) : Read Int := return signed 16 (← b.u16 i)
def i32 (b : Bytes) (i : Nat) : Read Int := return signed 32 (← b.u32 i)

def i64 (b : Bytes) (i : Nat) : Read Int :=
  return signed 64 ((← b.u32 i) * 0x100000000 + (← b.u32 (i + 4)))

end Bytes

end Fonts
