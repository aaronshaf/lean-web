import Pdf.Gen.Data.Fonts

/-!
# Strings that people read, and dates (ISO 32000-2, 7.9.2 to 7.9.4)

A string of a file is bytes. Where a table has the type `textString`, these are characters, and the first bytes say in which encoding
(0xf7019fb3, 0x440b965e, 0x73c580ed). A text stream has its bytes in the same way (7.9.3, 0x59f8449c).
-/

namespace Pdf

/-- A character of PDFDocEncoding by its byte (0x153182bb, table D.3); nothing for a byte that has none. -/
def docCharacter? (code : UInt8) : Option Char := (Gen.pdfDocEncoding[code.toNat]?.bind (·.unicode)).map Char.ofNat

/-- What stands for a byte or a pair of them that is no character: U+FFFD, as Unicode has it for that. -/
def noCharacter : Char := '\uFFFD'

/-- The units of 16 bits that bytes are, the high byte first. -/
def units : List UInt8 → List Nat
  | a :: b :: rest => (a.toNat * 256 + b.toNat) :: units rest
  | _ => []

/-- The characters of UTF-16. One above U+FFFF is two units (0xcf5ccdca), and one of these alone is none. (4.2, 0x1b09b86c.) -/
def utf16 : List Nat → List Char
  | first :: second :: rest =>
    if 0xD800 ≤ first && first < 0xDC00 && 0xDC00 ≤ second && second < 0xE000 then
      Char.ofNat (0x10000 + (first - 0xD800) * 0x400 + (second - 0xDC00)) :: utf16 rest
    else one first :: utf16 (second :: rest)
  | [unit] => [one unit]
  | [] => []
where
  one (unit : Nat) : Char := if 0xD800 ≤ unit && unit < 0xE000 then noCharacter else Char.ofNat unit

/-- The characters of a string that people read: UTF-16 behind the bytes 254 and 255 (0x3d93559c), UTF-8 behind 239, 187 and 191
(0xb3f2b820), and PDFDocEncoding otherwise. -/
def characters (bytes : ByteArray) : List Char :=
  match bytes.toList with
  -- Half of a unit at the end is no character.
  | 254 :: 255 :: rest => utf16 (units rest) ++ if rest.length % 2 = 1 then [noCharacter] else []
  | 239 :: 187 :: 191 :: _ => ((String.fromUTF8? (bytes.extract 3 bytes.size)).map String.toList).getD [noCharacter]
  | all => all.map fun code => (docCharacter? code).getD noCharacter

/-! ## The language of a part (7.9.2.2.2) -/

/-- A part of a text in one language: the language, a country if there is one, and the characters. -/
structure Written where
  language : Option (String × Option String)
  text : String
deriving Repr, DecidableEq

/-- What an escape begins with and ends with (0x247f561e, 0x0f3fc84d). -/
def escapeCharacter : Char := '\x1b'

/-- Cut a text where an escape says another language for what comes behind it (0x3e011e88, 0x457f8e8b): two letters for the language
(0x28d96610), and two for the country if there is one (0x7908339a). An escape of another form is part of the text. -/
def written : List Char → (language : Option (String × Option String)) → (before : List Char) → List Written
  | e :: a :: b :: c :: d :: f :: rest, language, before =>
    if e == escapeCharacter && c == escapeCharacter then
      ended language before ++ written (d :: f :: rest) (some (.ofList [a, b], none)) []
    else if e == escapeCharacter && f == escapeCharacter then
      ended language before ++ written rest (some (.ofList [a, b], some (.ofList [c, d]))) []
    else written (a :: b :: c :: d :: f :: rest) language (e :: before)
  | [e, a, b, c], language, before =>
    if e == escapeCharacter && c == escapeCharacter then ended language before else ended language ([c, b, a, e] ++ before)
  | [e, a, b, c, d], language, before =>
    if e == escapeCharacter && c == escapeCharacter then ended language before ++ ended (some (.ofList [a, b], none)) [d]
    else ended language ([d, c, b, a, e] ++ before)
  | rest, language, before => ended language (rest.reverse ++ before)
where
  ended (language : Option (String × Option String)) (before : List Char) : List Written :=
    if before.isEmpty then [] else [⟨language, .ofList before.reverse⟩]

/-- The text of a string that people read, without what says its language. -/
def textOf (bytes : ByteArray) : String := String.join ((written (characters bytes) none []).map (·.text))

/-- A name as text, where people are to read it, such as that of a font: its bytes are UTF-8 (7.3.5: 0x5d5b7da6). -/
def nameText (name : String) : String :=
  (String.fromUTF8? ⟨(name.toList.map fun c => c.toNat.toUInt8).toArray⟩).getD (.singleton noCharacter)

/-! ## Dates (7.9.4) -/

/-- A point in time as a file writes it. -/
structure Date where
  year : Nat
  month : Nat := 1
  day : Nat := 1
  hour : Nat := 0
  minute : Nat := 0
  second : Nat := 0
  /-- How far local time is from Universal Time, in minutes: above 0 where it is later (0x811ebce3). 0 where the file does not say it
  (0xddfb1fef). -/
  offset : Int := 0
deriving Repr, DecidableEq

/-- Two digits that are a number in a range, and what is behind them. -/
def twoDigits? (least greatest : Nat) : List Char → Option (Nat × List Char)
  | a :: b :: rest =>
    if a.isDigit && b.isDigit then
      let value := 10 * (a.toNat - '0'.toNat) + (b.toNat - '0'.toNat)
      if least ≤ value && value ≤ greatest then some (value, rest) else none
    else none
  | _ => none

/-- A date (0x0b0d4523, 0x37fcc167): `D:`, four digits for the year, and then as many of the other fields as there are, each only behind the
one before it (0xd93bb10f). The first month and the first day are 1, and all else is 0 without its field (0x0eeb5156).

- The month is 1 to 12, the day 1 to 31, the hour 0 to 23, minutes and seconds 0 to 59 (0xc22d1bc5, 0xec2352f0, 0x052d68ba, 0x534cb6a0,
  0xa6fd079d, 0xe2291c1c).
- `+`, `-` or `Z` says how local time is related to Universal Time (0x07a131f0). Behind it stand hours, `'`, and minutes (0x3efd7a61,
  0x5e92a634, 0xf69f1a32, 0x0c71da22). Older versions had one more `'` at the end, which is taken too (0x9a267b75). It can stand behind the
  minutes: the example has no seconds (0x73998b9c), though the other fields are to be there only behind all before them. -/
def date? (text : String) : Option Date := do
  let 'D' :: ':' :: a :: b :: c :: d :: rest := text.toList | none
  guard ([a, b, c, d].all Char.isDigit)
  let year := [a, b, c, d].foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0
  fields rest [(1, 12), (1, 31), (0, 23), (0, 59), (0, 59)] [year]
where
  /-- The fields so far, the last first. -/
  of (found : List Nat) (offset : Int) : Date :=
    let all := found.reverse
    { year := all[0]?.getD 0, month := all[1]?.getD 1, day := all[2]?.getD 1, hour := all[3]?.getD 0, minute := all[4]?.getD 0,
      second := all[5]?.getD 0, offset }
  fields : List Char → List (Nat × Nat) → List Nat → Option Date
    | [], _, found => some (of found 0)
    | sign :: rest, [], found => related sign rest found
    | sign :: rest, [(least, greatest)], found =>
      match twoDigits? least greatest (sign :: rest) with
      | some (second, rest) => fields rest [] (second :: found)
      | none => related sign rest found
    | rest, (least, greatest) :: ranges, found => do
      let (value, rest) ← twoDigits? least greatest rest
      fields rest ranges (value :: found)
  /-- What stands behind the fields: the relation to Universal Time. -/
  related (sign : Char) (rest : List Char) (found : List Nat) : Option Date := do
    let factor : Int ← match sign with
      | '+' => some 1
      | '-' => some (-1)
      | 'Z' => some 0
      | _ => none
    match rest with
    | [] => some (of found 0)
    | _ =>
      let (hours, rest) ← twoDigits? 0 23 rest
      let minutes ← match rest with
        | [] | ['\''] => some 0
        | '\'' :: rest => do
          let (minutes, rest) ← twoDigits? 0 59 rest
          guard (rest.isEmpty || rest == ['\''])
          some minutes
        | _ => none
      some (of found (factor * (60 * hours + minutes)))

end Pdf
