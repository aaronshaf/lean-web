import Intl.Syntax.Ranges
import Intl.Locale.Data

/-!
# Subdivisions that there are

A region can have a subdivision behind it, `gbsct` for Scotland or `gbzzzz` for the whole of the United Kingdom, as a value of the keys `rg` and `sd`. Whether there is one say the files of `validity/`
(UTS #35 Part 1, `#Validity_Data`), and only one that there is can change what a locale prefers (Part 4, `#First_Day_Overrides`). No program asks this of any other code: `Intl` takes every identifier that is
well-formed.
-/

namespace Intl.Locale

open Data (Release)

/-- What the data says of a subdivision: that it is used, that it stands for a region as a whole, or that it has been given up. -/
inductive Status where
  | regular
  | unknown
  | deprecated
deriving DecidableEq, Repr, Inhabited

def Status.read : String → Option Status
  | "regular" => some .regular
  | "unknown" => some .unknown
  | "deprecated" => some .deprecated
  | _ => none

/-- The subdivisions of a release with their status. One that is not there is not valid. -/
def subdivisionsOf (r : Release) : Std.HashMap String Status :=
  ((r.root "validity/subdivision").path ["idValidity", "id"]).foldl (init := ∅) fun all e =>
    match (e.attribute? "idStatus").bind Status.read with
    | some status => ((Syntax.readRanges e.text).getD []).foldl (init := all) fun all code => all.insert code.toLower status
    | none => all

/-- The regions of a release that are in use; no groups of them, and none that was given up. -/
def regionsOf (r : Release) : Std.HashSet String :=
  ((r.root "validity/region").path ["idValidity", "id"]).foldl (init := ∅) fun all e =>
    if e.attribute? "idStatus" == some "regular" then ((Syntax.readRanges e.text).getD []).foldl (init := all) fun all code => all.insert code.toUpper else all

/-- Whether a key can have a subdivision with this status as its value: `rg` has those that are used and whole regions (`#RG_KEY_VALUE`), and `sd` all but whole regions (`#SUBDIVISION_CODE`). -/
def Status.fits (status : Status) (key : String) : Bool :=
  match status with
  | .regular => true
  | .unknown => key == "rg"
  | .deprecated => key == "sd"

end Intl.Locale
