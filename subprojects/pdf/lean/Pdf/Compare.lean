import Pdf.Filter.Decode

/-!
# When two objects are the same (ISO 32000-2, annex J)

Two objects can be written in different ways and still be one: this says whether they are, for what can be left out of a file because it is
there already.

Strings and names are the bytes that they stand for when they are read (J.3.3: 0x492117a3, 0x523bfe32, 0xe72b72f8, 0xfb8c3ab5, 0x428c595d,
0x90351d90; J.3.4, 0x9a16007d), and so are `true` and `false` (J.3.1, 0x651f8ec5), so here they only have to be compared.
-/

namespace Pdf

mutual

/-- Whether two objects are equal (J.2: 0x8d6a8579, 0xf1389133). References are followed as deep as `fuel` says, and what is deeper is not
equal (J.4.2: 0xd92f4421, 0xba9b3a2d). A number is one whether it was written with a point or not (J.3.2: 0x0d7461f9, 0xf3e14818,
0xf0264608). -/
def Place.areEqual (place : Place) (limits : Limits) : (fuel : Nat) → Object → Object → Bool
  | 0, _, _ => false
  | fuel + 1, a, b => match place.follow a, place.follow b with
    | .array items, .array others => place.areItemsEqual limits fuel items others
    | .dictionary entries, .dictionary others => place.areEntriesEqual limits fuel entries others
    -- J.3.7: 0x95771878, 0x21d187ab
    | .stream entries data, .stream others other =>
      let plain (entries : Dictionary) : Dictionary := entries.filter fun (key, _) =>
        !["Length", "Filter", "DecodeParms", "DL"].contains key
      match decoded place entries data limits, decoded place others other limits with
      | .ok data, .ok other => data = other && place.areEntriesEqual limits fuel (plain entries) (plain others)
      -- Where one can't be decoded, only the same bytes with the same filters are surely the same.
      | _, _ => data = other && place.areEntriesEqual limits fuel entries others
    | a, b => match a.number?, b.number? with
      | some x, some y => x = y
      | _, _ => a == b

/-- Each with the one at its place (J.3.5, 0x5e95b2e6). -/
def Place.areItemsEqual (place : Place) (limits : Limits) : (fuel : Nat) → List Object → List Object → Bool
  | 0, _, _ => false
  | _ + 1, [], [] => true
  | fuel + 1, a :: rest, b :: others => place.areEqual limits fuel a b && place.areItemsEqual limits fuel rest others
  | _ + 1, _, _ => false

/-- In any order, and without those whose value is null (J.3.6: 0xa6e7ee84, 0xa85b2fe4). -/
def Place.areEntriesEqual (place : Place) (limits : Limits) : (fuel : Nat) → Dictionary → Dictionary → Bool
  | 0, _, _ => false
  | fuel + 1, entries, others =>
    let isThere (entry : String × Object) : Bool := place.follow entry.2 != .null
    let (entries, others) := (entries.filter isThere, others.filter isThere)
    entries.length = others.length && place.areValuesEqual limits fuel entries others

def Place.areValuesEqual (place : Place) (limits : Limits) : (fuel : Nat) → Dictionary → Dictionary → Bool
  | 0, _, _ => false
  | _ + 1, [], _ => true
  | fuel + 1, (key, value) :: rest, others => match others.lookup key with
    | some other => place.areEqual limits fuel value other && place.areValuesEqual limits fuel rest others
    | none => false

end

/-- spec 070 FR26: the two pictures of annex J: arrays that are not equal, and dictionaries that are. -/
def comparisons_of_figures : Bool :=
  let place : Place := { version := ⟨2, 0⟩ }
  let same (a b : Object) : Bool := place.areEqual {} 100 a b
  !same (.array [.integer 1, .integer 2]) (.array [.integer 1, .integer 3]) && !same (.array [.integer 1]) (.array [.integer 1, .integer 2])
      && same (.integer 1) (.real 1)
    && same (.dictionary [("A", .integer 1), ("B", .name "x"), ("C", .null)]) (.dictionary [("B", .name "x"), ("A", .real 1)])
        && !same (.dictionary [("A", .integer 1)]) (.dictionary [("B", .integer 1)])

#guard comparisons_of_figures

end Pdf
