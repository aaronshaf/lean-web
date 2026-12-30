/-!
# Byte strings

How one is written down, what is known of the bytes of those that are put together or taken apart, and what the C of the texts
needs. -/

namespace Compression

/-- The value of a hexadecimal digit. -/
def digit? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55)
  else none

/-- The bytes that pairs of hexadecimal digits stand for; white space between them does not count. -/
def hex? (text : String) : Option ByteArray :=
  go (text.toList.filter (!·.isWhitespace)) #[]
where
  go : List Char → Array UInt8 → Option ByteArray
    | [], bytes => some ⟨bytes⟩
    | [_], _ => none
    | a :: b :: rest, bytes => do go rest (bytes.push (UInt8.ofNat (16 * (← digit? a) + (← digit? b))))

/-- The bytes that pairs of hexadecimal digits stand for, written down: `hex "1f8b 0800"`. Other text is refused where it is
written, for no proof of `isHex` is found then. -/
def hex (text : String) (isHex : (hex? text).isSome := by decide +kernel) : ByteArray := (hex? text).get isHex

/-- Bytes with another one at a place, which has to be one of theirs: `ByteArray.set!` says nothing when it is not (spec 005
FR15). -/
@[inline] def setByte (bytes : ByteArray) (i : Nat) (b : UInt8) : ByteArray :=
  if h : i < bytes.size then bytes.set i b h else panic! "a byte outside of the byte string"

/-- `count` bytes from a place on, all of which have to be there: `ByteArray.extract` gives fewer when they are not (spec 005
FR15). -/
@[inline] def cut (bytes : ByteArray) (i count : Nat) : ByteArray :=
  if i + count ≤ bytes.size then bytes.extract i (i + count) else panic! "bytes outside of the byte string"

/-- `a - b` of C, for numbers that are not meant to be negative: `Nat` would say 0 and nothing else (spec 005 FR15). -/
@[inline] def minus (a b : Nat) : Nat := if b ≤ a then a - b else panic! "a negative number"

theorem minus_eq {a b : Nat} (h : b ≤ a) : minus a b = a - b := ite_eq_left h

theorem getElem!_append_left {a : ByteArray} (b : ByteArray) {i : Nat} (h : i < a.size) : (a ++ b)[i]! = a[i]! := by
  have : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  rw [getElem!_pos (a ++ b) i this, getElem!_pos a i h, ByteArray.getElem_append_left h]

theorem getElem!_append_right (a : ByteArray) {b : ByteArray} {i : Nat} (h : i < b.size) : (a ++ b)[a.size + i]! = b[i]! := by
  have : a.size + i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  rw [getElem!_pos (a ++ b) _ this, getElem!_pos b i h, ByteArray.getElem_append_right (Nat.le_add_right ..)]
  congr 1
  omega

/-- The same after the last byte too, where both have none. -/
theorem getElem!_append_add (a b : ByteArray) (i : Nat) : (a ++ b)[a.size + i]! = b[i]! := by
  by_cases h : i < b.size
  · exact getElem!_append_right a h
  · rw [getElem!_neg b i h, getElem!_neg (a ++ b) (a.size + i) (by rw [ByteArray.size_append]; omega)]

theorem getElem!_extract (a : ByteArray) {start stop i : Nat} (h : start + i < stop) (hs : stop ≤ a.size) :
    (a.extract start stop)[i]! = a[start + i]! := by
  have : i < (a.extract start stop).size := by rw [ByteArray.size_extract]; omega
  rw [getElem!_pos (a.extract start stop) i this, getElem!_pos a _ (by omega), ByteArray.getElem_extract]

end Compression
