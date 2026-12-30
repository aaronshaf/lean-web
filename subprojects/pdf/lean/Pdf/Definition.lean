import Pdf.Reader

/-!
# Indirect objects (ISO 32000-2, 7.3.8 and 7.3.10)

An object that others can refer to stands between `obj` and `endobj`, behind its number and its generation. One that is a stream has its
data between `stream` and `endstream`, and how long they are its dictionary says. That can be another object of the file, so the data are
cut out later (`dataAt`).
-/

namespace Pdf

/-- An indirect object as it stands in a file (0x8c641ab5). -/
structure Definition where
  number : Nat
  generation : Nat
  value : Object
  /-- Where the data of a stream begin, whose dictionary is `value` (0x5dbb1769). -/
  data : Option Nat := none

/-- The object whose number stands at a place, in its two parts (0xaca773e3). The numbers of a file can be in any order (0xb4dc3464). -/
def definitionAt (bytes : ByteArray) (pos : Nat) (limits : Limits := {}) : Except Stop (Definition × Nat) := do
  let part (pos : Nat) := regular bytes Class.inFile bytes.size pos []
  let (number, next) := part pos
  let (generation, next) := part (skip bytes bytes.size next)
  let (word, next) := part (skip bytes bytes.size next)
  match objectNumber? number, generationNumber? generation, text word with
  | some number, some generation, "obj" =>
    match ← objectsAt bytes next (atMost := limits.depth) with
    | (([value], .word "endobj"), next) => return ({ number, generation, value }, next)
    | (([.dictionary entries], .word "stream"), next) =>
      -- A line end, which is not CARRIAGE RETURN alone (0x18e545cd, 0x78763dc1).
      let start := behindLineEnd bytes next
      if bytes[start - 1]? = some 0x0a && next < start then
        return ({ number, generation, value := .dictionary entries, data := some start }, start)
      else throw (.wrong ⟨next, .word "stream"⟩)
    | (_, next) => throw (.wrong ⟨next, .object⟩)
  | _, _, _ => throw (.wrong ⟨pos, .object⟩)

/-- The data of a stream, which begin at a place and have so many bytes (0x06a380a4, 0x944964ee, 0xbcc16c31). `endstream` comes behind them,
or behind one more line end (0x5654d42b, 0x0c53ff30), and then `endobj` with nothing but white space between (0x69804d99). -/
def dataAt (bytes : ByteArray) (start length : Nat) : Read ByteArray :=
  let stop := start + length
  let part (pos : Nat) := let (word, next) := regular bytes Class.inFile bytes.size pos []; (text word, next)
  let ending := if bytes[stop]?.any isLineEnd then behindLineEnd bytes stop else stop
  let (first, next) := part ending
  let (second, next) := part (skip bytes bytes.size next)
  if first == "endstream" && second == "endobj" then .ok (bytes.extract start stop, next) else .error ⟨stop, .length⟩

end Pdf
