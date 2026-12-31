import Intl.Numbers.Format

/-!
# Units of measurement

The pattern of a number with a unit in a locale (UTS #35 Part 2, `#Unit_Elements`), and the one that is composed for a unit that the data has no
name of its own for (`#Compound_Units`). ECMA-402 has simple units and quotients of two (§6.6), so there are no products and no powers here.
-/

namespace Intl.Numbers

open Data (Path Step)

/-- The long identifiers of the units of a release by their short ones: `kilometer` is `length-kilometer` in the data
(`#Unit_Identifiers`). -/
def unitTypes (r : Data.Release) : Std.HashMap String String :=
  let units := (r.root "main/root").path ["units", "unitLength", "unit"]
  units.foldl (init := ∅) fun all e => match e.attribute? "type" with
    | some type => all.insertIfNew ("-".intercalate ((type.splitOn "-").drop 1)) type
    | none => all

/-- What a grammatical derivation says of the two parts of a structure (`#Grammatical_Derivations`): a value for each, or `compound`, which
stands for that of the whole. -/
def derivation (I : Locales) (locale feature structure_ : String) : String × String :=
  let all := (I.data.root "supplemental/grammaticalFeatures").path ["grammaticalData", "grammaticalDerivations"]
  let own (name : String) : Option Data.Element := all.find? fun (e : Data.Element) => (Locale.words ((e.attribute? "locales").getD "")).contains name
  let found := do
    let find (name : String) : Option Data.Element := do
      ((← own name).all "deriveComponent").find? fun e => e.attribute? "feature" == some feature && e.attribute? "structure" == some structure_
    let e ← firstOfChain (Data.parentsOf I.data "grammaticalFeatures") I.aliases.likely find locale
    some (← e.attribute? "value0", ← e.attribute? "value1")
  found.getD ("compound", "compound")

/-- Where a pattern has its number: what stands before `{0}` and what behind it. -/
def splitAtNumber (pattern : String) : String × String :=
  match pattern.splitOn "{0}" with
  | [before, after] => (before, after)
  | _ => ("", pattern)

def substitute (pattern : String) (arguments : List String) : String :=
  arguments.zipIdx.foldl (init := pattern) fun s (a, i) => s.replace ("{" ++ toString i ++ "}") a

/-- The element for a unit in a length, `long`, `short` or `narrow`. -/
def unitPath (length type : String) : Path := ["units", .of "unitLength" [("type", length)], .of "unit" [("type", type)]]

/-- The pattern that the data has for a unit. -/
def View.ownUnit? (v : View) (types : Std.HashMap String String) (unit length category case_ : String) : Option String := do
  v.text? (unitPath length (← types[unit]?) ++ ([.of "unitPattern" [("case", case_), ("count", category)]] : Path))

/-- The pattern for a number of a category with a unit. -/
def View.unitPattern? (v : View) (types : Std.HashMap String String) (unit length category : String) : Option String :=
  match v.ownUnit? types unit length category "nominative" with
  | some pattern => some pattern
  | none => match unit.splitOn "-per-" with
    | [numerator, denominator] => do
      let (plural0, plural1) := derivation v.I v.name "plural" "per"
      let (case0, case1) := derivation v.I v.name "case" "per"
      let own (value whole : String) : String := if value == "compound" then whole else value
      let first ← v.ownUnit? types numerator length (own plural0 category) (own case0 "nominative")
      match v.text? (unitPath length (← types[denominator]?) ++ (["perUnitPattern"] : Path)) with
      | some per => some (substitute per [first])
      | none =>
        let per ← v.text? ["units", .of "unitLength" [("type", length)], .of "compoundUnit" [("type", "per")], "compoundUnitPattern"]
        let second ← v.ownUnit? types denominator length (own plural1 (v.category "1")) (own case1 "nominative")
        -- Only white space goes with the number: a mark of direction, as behind the units of data in Hebrew, belongs to the unit.
        let isSpace (c : Char) : Bool := Unicode.reference.isWhiteSpace c.toNat
        let second := (((second.replace "{0}" "").toList.dropWhile isSpace).reverse.dropWhile isSpace).reverse
        some (substitute per [first, String.ofList second])
    | _ => none

/-- What a time of several units is written like, by the letters of these: `hms` is `h:mm:ss` (`#durationUnit`). -/
def durationPattern? (I : Locales) (name type : String) : Option String :=
  I.text? name ["units", .of "durationUnit" [("type", type)], "durationUnitPattern"]

end Intl.Numbers
