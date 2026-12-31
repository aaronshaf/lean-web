import Pdf.Graphics.Inks

/-!
# Colors with names of their own (ISO 32000-2, 8.6.6.5 and 11.7.3)
-/

namespace Pdf.InksTest

/-- A space of one ink that is a part of red, green and blue. -/
def spot (name : String) (full : List Int) : Object := .array [.name "Separation", .name name, .name "DeviceRGB",
  .dictionary [("FunctionType", .integer 2), ("Domain", .array [.integer 0, .integer 1]), ("C0", .array (List.replicate 3 (.integer 1))),
    ("C1", .array (full.map .integer)), ("N", .integer 1)]]

/-- Two inks together, whose own function says that both are black, with what is known of each alone. -/
def space (subtype : String) : Except Stop ColorSpace :=
  ColorSpace.read { version := ⟨2, 0⟩ } [] (.array [.name "DeviceN", .array [.name "Red", .name "Blue"], .name "DeviceGray",
    .stream [("FunctionType", .integer 4), ("Domain", .array [.integer 0, .integer 1, .integer 0, .integer 1]),
      ("Range", .array [.integer 0, .integer 1])] "{ pop pop 0 }".toUTF8,
    .dictionary [("Subtype", .name subtype),
      ("Colorants", .dictionary [("Red", spot "Red" [1, 0, 0]), ("Blue", spot "Blue" [0, 0, 1])])]]) {}

/-- What a color of these two is on a device, and the places of the inks that it paints itself. -/
def shown (subtype : String) (device : ColorSpace) (inks : List String) (color : List Rat) : Option (List Rat × Option (List Nat)) := do
  let context : InkContext := {
    device := { space := device, inks, ofLight := fun _ _ _ _ _ light => .ok [light.x, light.y, light.z], ofProfile? := fun _ _ _ => none }
    place := { version := ⟨2, 0⟩ }, mixing := { space := device, inks }, state := {} }
  (context.colorOf (← (space subtype).toOption) color).toOption

/-- spec 070 FR13: the inks of an `NChannel` space are taken one by one, each by its own space, also on a screen that has none of them
(8.6.6.5, 0x32648799), and those of any other `DeviceN` space all together (0xf8bc88fe). A device that has one of them paints that itself.
-/
def inks_are_taken_one_by_one : Bool :=
  shown "NChannel" .rgb [] [1, 0] == some ([1, 0, 0], none) && shown "NChannel" .rgb [] [0, 1] == some ([0, 0, 1], none)
    && shown "NChannel" .rgb [] [1 / 2, 0] == some ([1, 1 / 2, 1 / 2], none) && shown "DeviceN" .rgb [] [1, 0] == some ([0, 0, 0], none)
    -- What red lets through is `(1, 0, 0)`, so its ink is `(0, 1, 1, 0)`, and the one for blue is the device's.
    && shown "NChannel" .cmyk ["Blue"] [1, 1 / 4] == some ([0, 1, 1, 0, 1 / 4], some [4])
    && shown "NChannel" .cmyk ["Red", "Blue"] [1, 1 / 4] == some ([0, 0, 0, 0, 1, 1 / 4], some [4, 5])

#guard inks_are_taken_one_by_one

end Pdf.InksTest
