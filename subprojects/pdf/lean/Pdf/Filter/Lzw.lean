import Pdf.Fault

/-!
# LZW as PDF has it (ISO 32000-2, 7.4.4.2)

A row of codes of 9 to 12 bits, the highest bit first (0xe464088b, 0xdbf87053, 0xc9a232bc): a byte, 256 to begin anew, 257 for the end, or
an entry of a table that the encoder and the decoder build in the same way (0x1a13bc9c, 0x77080836, 0x0deae08c).

An entry is what a code stood for and the byte behind it. So it stands in the output already, and the table has its place there and its
length.
-/

namespace Pdf.Filter.Lzw

/-- The bits from a place on, as a number with the first one the highest; nothing where the data end before. -/
def bitsAt (data : ByteArray) (pos count : Nat) : Option Nat :=
  if pos + count ≤ 8 * data.size then
    let first := pos / 8
    let all := (data[first]!.toNat <<< 16) ||| ((data[first + 1]?.getD 0).toNat <<< 8) ||| (data[first + 2]?.getD 0).toNat
    some ((all >>> (24 - pos % 8 - count)) % 2 ^ count)
  else none

/-- The bytes from a place in the output on, once more behind it. They can go on into what is being written. -/
def copy : (count start : Nat) → ByteArray → ByteArray
  | 0, _, output => output
  | count + 1, start, output => copy count (start + 1) (output.push output[start]!)

/-- The codes from a bit on, up to the end. At the beginning and after the code 256 they have nine bits, and there is no entry but those
that are always there (0x607a12d2, 0x4eee8317). An encoder begins with that code and writes it at the latest when the table is full
(0x60312278, 0xe10155e7), and a decoder needs neither.

- `early` is `EarlyChange` (table 8): with 1 a code gets longer one entry before it has to (0x36a9fd39, 0x9e91903a), and with 0 only then
  (0xea0c3385).
- `width` is how many bits a code has, and `table` has the entries from 258 on, each with its place in the output and its length.
- `last` is what the code before stood for; nothing for the first one of a table. -/
def run (data : ByteArray) (early atMost : Nat) :
    (fuel pos width : Nat) → (table : Array (Nat × Nat)) → (last : Option (Nat × Nat)) → (output : ByteArray) →
      Except Stop (ByteArray × Nat)
  | 0, pos, _, _, _, _ => .error (.wrong ⟨pos / 8, .dataEnd⟩)
  | fuel + 1, pos, width, table, last, output =>
    match bitsAt data pos width with
    | none => .error (.wrong ⟨pos / 8, .dataEnd⟩)
    | some code =>
      let next := pos + width
      if code = 257 then .ok (output, (next + 7) / 8)
      else if code = 256 then run data early atMost fuel next 9 #[] none output
      else if atMost < output.size then .error (.limit "decoded data")
      else
        -- The code before makes an entry with the first byte of what this one stands for (0xdcef08ba, 0x93719072, 0x8c254cf3), and 4095 is
        -- the last one (0xaa0fcd51). This code can be for that entry already.
        let table := match last with
          | some (start, length) => if table.size < 4096 - 258 then table.push (start, length + 1) else table
          | none => table
        -- 0x3161945e
        let width := if 2 ^ width ≤ 258 + table.size + early && width < 12 then width + 1 else width
        let start := output.size
        if code < 256 then run data early atMost fuel next width table (some (start, 1)) (output.push code.toUInt8)
        else match table[code - 258]? with
          | some (from', length) => run data early atMost fuel next width table (some (start, length)) (copy length from' output)
          | none => .error (.wrong ⟨pos / 8, .data⟩)

/-- LZWDecode: what the codes stand for, and how many bytes they are. -/
def decode (data : ByteArray) (early : Nat := 1) (atMost : Nat := 2 ^ 30) : Except Stop (ByteArray × Nat) := do
  let (output, used) ← run data early atMost (8 * data.size / 9 + 1) 0 9 #[] none .empty
  -- The last code can have been a long one.
  if atMost < output.size then throw (.limit "decoded data") else return (output, used)

end Pdf.Filter.Lzw
