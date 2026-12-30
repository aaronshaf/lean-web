import Pdf.Token

/-!
# The two filters for data as ASCII, and the one for runs (ISO 32000-2, 7.4.2, 7.4.3, 7.4.5)

A filter gives the data, and how many bytes of its input they took: the data say themselves where they end.
-/

namespace Pdf.Filter

/-- ASCIIHexDecode (7.4.2): a byte for each two digits (0x057bbe51) up to `>` (0xb7bc4e13), which is what a hexadecimal string is behind its
`<`: no white space counts (0x14665914), a digit alone has a 0 behind it (0xb33747a5), and anything else is an error (0x047c9750). -/
def asciiHex (data : ByteArray) : Read ByteArray := hexadecimal data (data.size + 1) 0 none .empty

/-- The bytes of a number, the highest first. -/
def highFirst : (count value : Nat) → ByteArray → ByteArray
  | 0, _, before => before
  | count + 1, value, before => highFirst count value (before.push (value >>> (8 * count)).toUInt8)

/-- The number that digits with the base 85 are, the last first. -/
def base85 : List Nat → Nat
  | [] => 0
  | last :: before => 85 * base85 before + last

/-- The last group, which has fewer than five characters: `n` bytes are written as `n + 1` characters, those that they and enough zeros
behind them would begin with (0xaedea7f1, 0x3eea60d9, 0x783eeadb). One character alone is none (0x681070b5), and neither are those that no
bytes give (0xee2fedf3). -/
def lastGroup (digits : List Nat) : Option (Nat × Nat) :=
  match digits.length with
  | 0 => some (0, 0)
  | 1 => none
  | count + 1 =>
    let missing := 85 ^ (4 - count)
    let zeros := 256 ^ (4 - count)
    let value := base85 digits
    -- Of all numbers that begin with these digits the largest one has the bytes that are looked for before those that don't count.
    let bytes := (value * missing + (missing - 1)) / zeros
    if bytes * zeros / missing = value && bytes < 256 ^ count then some (count, bytes) else none

/-- ASCII85Decode (7.4.3), from a place on. `group` has the digits of the group that is not whole yet, the last first. There are three
things that no encoder writes (0xc063f08b), and each is an error at its place. -/
def ascii85From (data : ByteArray) : (fuel pos : Nat) → (group : List Nat) → (before : ByteArray) → Read ByteArray
  | 0, pos, _, _ => .error ⟨pos, .dataEnd⟩
  | fuel + 1, pos, group, before =>
    match data[pos]? with
    | none => .error ⟨pos, .dataEnd⟩
    | some c =>
      -- 0x2ca574af
      if isWhite c then ascii85From data fuel (pos + 1) group before
      -- Five characters from `!` to `u` for four bytes, as numbers with the bases 85 and 256 (0xec3e3e0a, 0x842f5eb7, 0x3f50dd26,
      -- 0x65e85b37, 0x56d248de, 0x901e5c6c). No four bytes are above 2^32 - 1 (0xceb2ad5f).
      else if '!'.toUInt8 ≤ c && c ≤ 'u'.toUInt8 then
        let group := (c.toNat - '!'.toNat) :: group
        if group.length < 5 then ascii85From data fuel (pos + 1) group before
        else
          let value := base85 group
          if value < 2 ^ 32 then ascii85From data fuel (pos + 1) [] (highFirst 4 value before) else .error ⟨pos, .data⟩
      -- Four zeros (0xa5b3879a), and only as a group of its own (0x22304eb3).
      else if c == 'z'.toUInt8 && group.isEmpty then ascii85From data fuel (pos + 1) [] (highFirst 4 0 before)
      -- The end, `~>` (0xe3923ada, 0x943c4899).
      else if c == '~'.toUInt8 && data[pos + 1]? = some '>'.toUInt8 then
        match lastGroup group with
        | some (count, value) => .ok (highFirst count value before, pos + 2)
        | none => .error ⟨pos, .data⟩
      else .error ⟨pos, .data⟩

def ascii85 (data : ByteArray) : Read ByteArray := ascii85From data (data.size + 1) 0 [] .empty

/-- So many times a byte. -/
def repeated : (count : Nat) → UInt8 → ByteArray → ByteArray
  | 0, _, before => before
  | count + 1, c, before => repeated count c (before.push c)

/-- RunLengthDecode (7.4.5), from a place on: runs, each with a byte for its length before it (0x7410ae65). No more bytes come out than
`atMost`. -/
def runLengthFrom (data : ByteArray) (atMost : Nat) : (fuel pos : Nat) → (before : ByteArray) → Except Stop (ByteArray × Nat)
  | 0, pos, _ => .error (.wrong ⟨pos, .dataEnd⟩)
  | fuel + 1, pos, before =>
    match data[pos]? with
    | none => .error (.wrong ⟨pos, .dataEnd⟩)
    | some length =>
      let length := length.toNat
      if atMost < before.size then .error (.limit "decoded data")
      -- 0x2401e7a1
      else if length = 128 then .ok (before, pos + 1)
      -- The next `length + 1` bytes as they are (0xcc712e57).
      else if length < 128 then
        if pos + 1 + (length + 1) ≤ data.size then
          runLengthFrom data atMost fuel (pos + length + 2) (before ++ data.extract (pos + 1) (pos + length + 2))
        else .error (.wrong ⟨pos, .dataEnd⟩)
      -- The next byte `257 - length` times (0xdacea15f).
      else match data[pos + 1]? with
        | some c => runLengthFrom data atMost fuel (pos + 2) (repeated (257 - length) c before)
        | none => .error (.wrong ⟨pos, .dataEnd⟩)

def runLength (data : ByteArray) (atMost : Nat := 2 ^ 30) : Except Stop (ByteArray × Nat) :=
  runLengthFrom data atMost (data.size + 1) 0 .empty

end Pdf.Filter
