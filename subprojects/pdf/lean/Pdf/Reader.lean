import Pdf.Number
import Pdf.Token
import Std.Data.TreeSet

/-!
# Objects as a file has them (ISO 32000-2, 7.3)

One loop reads objects one after the other, with those arrays and dictionaries that are open beside it, so that nothing depends on how deep
they are in each other. It ends at a word that is no object: `endobj` behind the value of an object (7.3.10), `stream` behind a dictionary
(7.3.8), or an operator behind its operands in a content stream (7.8.2).
-/

namespace Pdf

/-- An array or a dictionary that is not closed yet. -/
structure Open where
  isDictionary : Bool
  /-- Where it begins. -/
  start : Nat
  /-- What was there before it on its own level, the last first. -/
  before : List Object

/-- The entries of a dictionary, from its keys and values, the last first (0xaec5836e, 0x54a2bc4c). A key is a name and no reference
(0xbfe98ac8). None is there twice (0x229c839c), so their order says nothing (0x1997937d, 0xbb5a3830), and an entry whose value is null is
none (0xb83fbf01, 7.3.9: 0x08d1ccc6). -/
def entriesOf (start : Nat) : List Object → (behind : Dictionary) → (keys : Std.TreeSet String) → Except Fault Dictionary
  | [], behind, _ => .ok behind
  | value :: .name key :: rest, behind, keys =>
    if keys.contains key then .error ⟨start, .keyTwice key⟩
    else entriesOf start rest (if value == .null then behind else (key, value) :: behind) (keys.insert key)
  | _, _, _ => .error ⟨start, .key⟩

/-- The rest of a reference to an object whose number is before a place: the generation, and `R`, each behind white space (0x566bc767). -/
def reference? (bytes : ByteArray) (number : List UInt8) (pos : Nat) : Option (Object × Nat) := do
  let number ← objectNumber? number
  let (generation, pos) := regular bytes Class.inFile bytes.size (skip bytes bytes.size pos) []
  let generation ← generationNumber? generation
  let (word, pos) := regular bytes Class.inFile bytes.size (skip bytes bytes.size pos) []
  if word == ['R'.toUInt8] then some (.reference number generation, pos) else none

/-- Regular characters as an object: a number, or one of the keywords `true`, `false` (7.3.2) and `null` (7.3.9). -/
def Object.ofRegular? (characters : List UInt8) : Option Object :=
  match integer? characters, real? characters with
  | some n, _ => some (.integer n)
  | none, some x => some (.real x)
  | none, none =>
    match text characters with
    | "true" => some (.boolean true)
    | "false" => some (.boolean false)
    | "null" => some .null
    | _ => none

/-- What a sequence of objects ends with. -/
inductive Ending where
  /-- A word that is no object. -/
  | word (word : String)
  | dataEnd
deriving Repr, DecidableEq, Inhabited

/-- Objects one after the other, from a place on (7.3.6: 0x3689a80b; 7.3.7: 0x928bb70b). `items` are those before it on the same level, the
last first, and `above` is what is open, no more than `atMost`. In a content stream there are no references (7.8.2), so `R` is a word there.
A stream can be in none of them but by a reference (0xe7c4d2e5, 0x04bed772), since the word `stream` ends the reading. -/
def objects (bytes : ByteArray) (hasReferences : Bool) (atMost : Nat) :
    (fuel pos : Nat) → (items : List Object) → (above : List Open) → Except Stop ((List Object × Ending) × Nat)
  | 0, pos, _, _ => .error (.wrong ⟨pos, .object⟩)
  | fuel + 1, pos, items, above => do
    let pos := skip bytes bytes.size pos
    match ← tokenAt bytes pos with
    | (.string string, next) => objects bytes hasReferences atMost fuel next (.string string :: items) above
    | (.name name, next) => objects bytes hasReferences atMost fuel next (.name name :: items) above
    | (.openArray, next) => objects bytes hasReferences atMost fuel next [] (← opened ⟨false, pos, items⟩ above)
    | (.openDictionary, next) => objects bytes hasReferences atMost fuel next [] (← opened ⟨true, pos, items⟩ above)
    | (.closeArray, next) =>
      match above with
      | ⟨false, _, before⟩ :: above => objects bytes hasReferences atMost fuel next (.array items.reverse :: before) above
      | _ => .error (.wrong ⟨pos, .bracket⟩)
    | (.closeDictionary, next) =>
      match above with
      | ⟨true, start, before⟩ :: above =>
        let entries ← entriesOf start items [] {}
        objects bytes hasReferences atMost fuel next (.dictionary entries :: before) above
      | _ => .error (.wrong ⟨pos, .bracket⟩)
    | (.regular characters, next) =>
      match if hasReferences then reference? bytes characters next else none with
      | some (reference, next) => objects bytes hasReferences atMost fuel next (reference :: items) above
      | none =>
        match Object.ofRegular? characters, above with
        | some object, _ => objects bytes hasReferences atMost fuel next (object :: items) above
        | none, [] => .ok ((items.reverse, .word (text characters)), next)
        | none, _ => .error (.wrong ⟨pos, .word (text characters)⟩)
    | (.dataEnd, next) =>
      match above with
      | [] => .ok ((items.reverse, .dataEnd), next)
      | ⟨isDictionary, start, _⟩ :: _ => .error (.wrong ⟨start, if isDictionary then .openDictionary else .openArray⟩)
where
  /-- One more is open. -/
  opened (one : Open) (above : List Open) : Except Stop (List Open) :=
    if above.length < atMost then .ok (one :: above) else .error (.limit "arrays and dictionaries in each other")

/-- The objects from a place on, and what ends them. -/
def objectsAt (bytes : ByteArray) (pos : Nat) (hasReferences : Bool := true) (atMost : Nat := ({} : Limits).depth) :
    Except Stop ((List Object × Ending) × Nat) :=
  objects bytes hasReferences atMost (bytes.size + 1) pos [] []

end Pdf
