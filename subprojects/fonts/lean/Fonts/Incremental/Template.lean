import Fonts.Sfnt

/-!
# URL templates

How the address of a patch is made from the identifier of its entry (Incremental Font Transfer §5.3.4): a series of instructions that each add letters of the
template or something of the identifier.
-/

namespace Fonts.Incremental

/-- The identifier of an entry: a number, or some bytes. -/
inductive EntryId where
  | number (n : Nat)
  | bytes (b : ByteArray)
deriving DecidableEq, Inhabited

namespace Template

/-- The bytes of an identifier: those of a number are the 32-bit number without the zeros at its front, but for the last byte (§5.3.4, `id32` and `id64`). -/
def bytesOf : EntryId → List Nat
  | .number n =>
    let all := [n / 0x1000000 % 256, n / 0x10000 % 256, n / 0x100 % 256, n % 256]
    match all.dropWhile (· = 0) with
    | [] => [0]
    | some_ => some_
  | .bytes b => b.toList.map (·.toNat)

/-- Bytes in digits of so many bits, the highest ones first; the last digit is filled up with zeros (RFC 4648 §4 and §7). -/
def digitsOf (width : Nat) (bytes : List Nat) : List Nat :=
  let bits := bytes.flatMap fun b => (List.range 8).map fun k => b.testBit (7 - k)
  (List.range ((bits.length + width - 1) / width)).map fun k => (List.range width).foldl (fun n i => 2 * n + (bits.getD (width * k + i) false).toNat) 0

/-- base32hex, "using the digits 0-9, A-V", "with padding omitted" (§5.3.4; RFC 4648 §7). -/
def base32hex (bytes : List Nat) : String :=
  String.ofList ((digitsOf 5 bytes).map fun d => Char.ofNat (if d < 10 then 0x30 + d else 0x41 + d - 10))

/-- base64url, whose padding is written as `%3D` (§5.3.4; RFC 4648 §5). -/
def base64url (bytes : List Nat) : String :=
  let digit (d : Nat) : Char := if d < 26 then Char.ofNat (0x41 + d) else if d < 52 then Char.ofNat (0x61 + d - 26) else if d < 62 then Char.ofNat (0x30 + d - 52)
    else if d = 62 then '-' else '_'
  let padding := (3 - bytes.length % 3) % 3
  String.ofList ((digitsOf 6 bytes).map digit) ++ String.join (List.replicate padding "%3D")

/-- "Expansion Variables" (§5.3.4), by the numbers of the instructions that insert them: `id32`, `d1` to `d4`, which are its last letters, and `id64`. -/
def variable? (id : EntryId) (instruction : Nat) : Option String :=
  let id32 := base32hex (bytesOf id)
  match instruction with
  | 128 => some id32
  | 129 | 130 | 131 | 132 => some (((id32.toList.reverse[instruction - 129]?).getD '_').toString)
  | 133 => some (base64url (bytesOf id))
  | _ => none

/-- "Expand URL Template" (§5.3.4). `fuel` is more than there are instructions. -/
def expandFrom (template : Bytes) (id : EntryId) : (fuel at_ : Nat) → ByteArray → Read ByteArray
  | 0, _, _ => throw "a template without an end"
  | fuel + 1, at_, url => do
    if template.size ≤ at_ then return url
    let instruction ← template.u8 at_
    if instruction < 128 then
      if instruction = 0 then throw "a template that inserts no letters"
      let literal := (← template.sub (at_ + 1) instruction).toByteArray
      if (String.fromUTF8? literal).isNone then throw "letters of a template that are not UTF-8"
      expandFrom template id fuel (at_ + 1 + instruction) (url ++ literal)
    else
      let some inserted := variable? id instruction | throw "an instruction of a template that there is none of"
      expandFrom template id fuel (at_ + 1) (url ++ inserted.toUTF8)

/-- The address that a template gives for an identifier, "Encoded as [UTF-8]". -/
def expand (template : Bytes) (id : EntryId) : Read ByteArray := expandFrom template id (template.size + 1) 0 .empty

end Template

end Fonts.Incremental
