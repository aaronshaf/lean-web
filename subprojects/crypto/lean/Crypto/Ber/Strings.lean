import Crypto.Ber.Contents

/-!
# Contents octets: strings and times

The octets of the types of strings (X.690, 8.23) with their escape sequences (X.690, 8.23.5 and 11.4), and of the types of times (X.690, 8.26, 11.7,
11.8 and 11.9).

A comment names a sentence of X.690 by its place and says in other words what it asks for (spec 003 FR14).
-/

namespace Crypto.Ber

open Crypto.Asn1

/-! ## Characters -/

/-- The octets of a string by its type, each string by itself (X.690, 8.23.2): UTF-8 (X.690, 8.23.10), four octets for each character (X.690, 8.23.7) or
two (X.690, 8.23.8), without a signature before them, and else one, which is what ISO/IEC 646 has for it (X.690, 8.23.4 and 8.23.5) or an octet of the string
as it is, with its escape sequences. -/
def writeCharacters (name : String) (own : List Nat) : Octets :=
  match name with
  | "UTF8String" => own.flatMap writeUtf8
  | "UniversalString" => own.flatMap (octetsOf 4)
  | "BMPString" => own.flatMap (octetsOf 2)
  | _ => own.map Nat.toUInt8

/-- So many octets at a time, if none is left over. -/
def inGroups (count : Nat) : (fuel : Nat) → Octets → Option (List Octets)
  | _, [] => some []
  | 0, _ => none
  | fuel + 1, own => do
    let (first, rest) ← takeOctets count own
    return first :: (← inGroups count fuel rest)

/-- What the control functions of the three strings of ISO/IEC 10646 may not do: say what is in the string, name another set or go to one, by ESC or by the
shifts (X.690, 8.23.9 a to c, e and f). A string that is a set of characters stays in it (X.690, 8.23.9 d). -/
def switches (own : List Nat) : Bool :=
  let isShift (code : Nat) : Bool := [0x0E, 0x0F, 0x8E, 0x8F].contains code
  -- `ESC` with something between 2/0 and 2/15 behind it announces or names a set; `ESC n`, `ESC o`, `ESC |`, `ESC }` and `ESC ~` are shifts, and `ESC N` and
  -- `ESC O` the ones for one character. A control sequence begins with `ESC [` or 9/11, and one with a space and `S` or `M` before its end names a subset.
  let rec go : List Nat → Bool
    | [] => false
    | 0x1B :: next :: rest =>
      0x20 ≤ next && next < 0x30 || [0x4E, 0x4F, 0x6E, 0x6F, 0x7C, 0x7D, 0x7E].contains next || next = 0x5B && isSubset rest || go (next :: rest)
    | 0x9B :: rest => isSubset rest || go rest
    | code :: rest => isShift code || go rest
  go own
where
  isSubset (own : List Nat) : Bool :=
    match own.dropWhile fun code => 0x30 ≤ code && code < 0x40 with
    | 0x20 :: last :: _ => last = 0x53 || last = 0x4D
    | _ => false

/-- The characters of a string by its type, all of which that type has (X.690, 8.23.1). -/
def readCharacters (name : String) (own : Octets) : Except Fault (List Nat) := do
  let rule := if name == "UTF8String" then "X.690, 8.23.10" else if name == "BMPString" then "X.690, 8.23.8" else "X.690, 8.23.7"
  let some all := (match name with
    | "UTF8String" => readUtf8 own.length own
    | "UniversalString" => (inGroups 4 own.length own).map (List.map numberOf)
    | "BMPString" => (inGroups 2 own.length own).map (List.map numberOf)
    | _ => some (own.map UInt8.toNat)) | throw ⟨rule, s!"these octets are no {name}"⟩
  if ["UTF8String", "UniversalString", "BMPString"].contains name && switches all then throw ⟨"X.690, 8.23.9", "a control function changes the set"⟩
  match all.find? (!hasCharacter name ·) with
  | some code => throw ⟨"X.690, 8.23.1", s!"{name} has no character {code}"⟩
  | none => return all

/-! ## Registered sets -/

/-- An entry of the register of sets of characters that X.690, 8.23.5 names: its number, and for each place where it can be put the octets behind ESC that put it
there. The places are 0 to 3 for G0 to G3, 4 for C0 and 5 for C1. The register is another standard's data, so whoever has it gives it. -/
structure Registered where
  number : Nat
  escapes : List (Nat × Octets)
deriving Repr, Inhabited

/-- The numbers of the sets that a type is defined by (X.680, 41, Table 8), none where all of them are allowed. -/
def setsOf (name : String) : Option (List Nat) :=
  match Gen.stringTypes.find? (·.1 == name) with
  | some (_, _, _, from_) =>
    if from_.startsWith "All" then none
    else some ((from_.splitOn " ").filterMap fun word => Crypto.Asn1.decimal? (String.ofList (word.toList.filter (·.isDigit))))
  | none => some []

/-- What is assumed at the start of a string of a type (X.690, 8.23.5.2, Table 3): places with the numbers of their sets. -/
def assumedSets (name : String) : List (Nat × Nat) :=
  match Gen.escapeUse.find? (·.1 == name) with
  | some (_, first, controls, _, _) => (0, first) :: controls.map fun (number, isSecond) => (if isSecond then 5 else 4, number)
  | none => []

/-- The entries that Table 3 says itself: each set that a string begins with, and the sequence that would put it there (X.690, 8.23.5.2, sentence 2). -/
def assumedRegister : List Registered :=
  let all := Gen.escapeUse.flatMap fun (name, _, _, escapes, _) =>
    ((assumedSets name).zip escapes).map fun ((place, number), escape) => (number, place, escape.map Nat.toUInt8)
  (all.map (·.1)).eraseDups.map fun number =>
    ⟨number, ((all.filter (·.1 == number)).map fun (_, place, escape) => (place, escape)).eraseDups⟩

/-- Whether a type may have escape sequences of its own in a string (X.690, 8.23.5.3, Table 3). -/
def allowsEscapes (name : String) : Bool :=
  (Gen.escapeUse.find? (·.1 == name)).any fun (_, _, _, _, isAllowed) => isAllowed

/-- What is wrong with the escape sequences of a string, `now` being which set is at which place. A type without them has none (X.690, 8.23.5.3); each is one of
a set that defines the type (X.690, 8.23.5.1); an announcer needs the leave of who uses the notation (X.690, 8.23.5.4). In CER and DER one is there only for a
set that is at no place, and puts it at the first place that it can have (X.690, 11.4). Shifts from one place to another name no set. Without a register only
the sets of Table 3 are known, and nothing is said of others. -/
def wrongEscapes (register : Option (List Registered)) (isCanonical : Bool) (name : String) (allowsAnnouncers : Bool) :
    (fuel : Nat) → (now : List (Nat × Nat)) → Octets → Option Fault
  | 0, _, _ => none
  | _, _, [] => none
  | fuel + 1, now, 0x1B :: rest =>
    let (between, behind) := rest.span fun b => 0x20 ≤ b && b < 0x30
    let onward (now : List (Nat × Nat)) (behind : Octets) := wrongEscapes register isCanonical name allowsAnnouncers fuel now behind
    match behind with
    | [] => if allowsEscapes name then some ⟨"X.690, 8.23.5.1", "an escape sequence has no end"⟩ else none
    | last :: behind =>
      let own := between ++ [last]
      -- Without an octet of column 2 behind it, ESC is a shift, or the control character of IA5String.
      if between.isEmpty then onward now behind
      else if !allowsEscapes name then some ⟨"X.690, 8.23.5.3", s!"{name} has no escape sequences"⟩
      else if between.head? == some 0x20 then
        if allowsAnnouncers then onward now behind else some ⟨"X.690, 8.23.5.4", "an announcer is not allowed"⟩
      else
        let isOwn (one : Registered) : Bool := (setsOf name).all (·.contains one.number) && one.escapes.any (·.2 == own)
        match (register.getD assumedRegister).find? isOwn with
        -- One that nobody here knows is refused (docs/open-points.md, X.690, 8.23.5.1).
        | none => some ⟨"X.690, 8.23.5.1", "an escape sequence is of no set of the type that is known"⟩
        | some entry =>
          let place := ((entry.escapes.find? (·.2 == own)).map (·.1)).getD 0
          let places := (entry.escapes.map (·.1)).filter fun one => decide (one < 4) == decide (place < 4)
          if isCanonical && now.any (·.2 == entry.number) then some ⟨"X.690, 11.4", "a set is put where it is already"⟩
          else if isCanonical && places.any (· < place) then some ⟨"X.690, 11.4", "a set could have a place before this one"⟩
          else onward ((place, entry.number) :: now.filter (·.1 != place)) behind
  | fuel + 1, now, _ :: rest => wrongEscapes register isCanonical name allowsAnnouncers fuel now rest

/-! ## Times -/

/-- What a time type leaves out of its notation: nothing for TIME, and else the characters that stand at the same places in every value (X.690, 8.26.2.2,
8.26.3.2, 8.26.4.2 and 8.26.5.2). -/
def leftOut : Kind → List Char
  | .date => ['-']
  | .timeOfDay => [':']
  | .dateTime => ['-', ':', 'T']
  | .duration => ['P']
  | _ => []

/-- The notation of a value in its canonical form (X.690, 11.9), without its quotation marks (X.690, 8.26.1.2) and without what the type leaves out. -/
def writeTime (kind : Kind) (own : Time) : Octets :=
  (own.canonical.write.toList.filter (!(leftOut kind).contains ·)).map fun c => c.toNat.toUInt8

/-- The same way back, with the characters put in where they belong. -/
def readTime (kind : Kind) (own : Octets) : Except Fault Time := do
  let text := own.map fun b => Char.ofNat b.toNat
  let date (own : List Char) : List Char := own.take 4 ++ '-' :: (own.drop 4).take 2 ++ '-' :: own.drop 6
  let clock (own : List Char) : List Char := own.take 2 ++ ':' :: (own.drop 2).take 2 ++ ':' :: own.drop 4
  let whole := match kind with
    | .date => date text
    | .timeOfDay => clock text
    | .dateTime => date (text.take 8) ++ 'T' :: clock (text.drop 8)
    | .duration => 'P' :: text
    | _ => text
  match Time.read (String.ofList whole) with
  | some own => if kind.hasTime own then return own else throw ⟨"X.690, 8.26.1", "the type has no such value"⟩
  | none => throw ⟨"X.690, 8.26.1.2", "this is no time"⟩

/-- A GeneralizedTime or UTCTime as CER and DER have it: in UTC with a `Z` (X.690, 11.7.1 and 11.8.1), with seconds (X.690, 11.7.2 and 11.8.2), with a fraction behind
a full stop that ends with no zero (X.690, 11.7.3 and 11.7.4), and midnight as the start of the day behind it (X.690, 11.7.5 and 11.8.3). Another type of strings
stays as it is. None for local time, whose UTC nobody knows. -/
def canonicalTime (name : String) (own : List Nat) : Option (List Nat) := do
  if name != "UTCTime" && name != "GeneralizedTime" then return own
  let isUtc := name == "UTCTime"
  let value ← GeneralTime.read isUtc (own.map Char.ofNat)
  return (← value.write isUtc).toList.map Char.toNat

/-- The type of strings of which a useful type is one with another tag (X.690, 8.25; X.680, 46.3, 47.3 and 48.3). -/
def usefulString (name : String) : String := if name == "ObjectDescriptor" then "GraphicString" else "VisibleString"

end Crypto.Ber
