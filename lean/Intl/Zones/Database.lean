import Intl.Zones.Transitions
import Std.Data.HashSet

/-!
# The time zones of an implementation

The names of the time zone database with the offsets that they stand for, and which name is the primary one of each (ECMA-402 §6.5.1).
-/

namespace Intl.Zones

/-- What the primary name of a zone needs beside the database: the country in which a zone is, and the names that are too new to be used yet with those that they
replace. -/
structure Naming where
  countryOf : String → Option String
  renamed : List (String × String) := []

/-- A version of the database, ready to be asked. -/
structure Database where
  source : Source
  naming : Naming
  /-- Every name of a zone or a link, in the order of its code units. -/
  names : List String
  /-- What a link is another name of. -/
  target : String → Option String
  /-- The transitions of a zone or a link. -/
  find : String → Option (Array Transition)
  /-- The primary name of each name. -/
  primary : String → Option String

/-- The lines of a file of the database that §6.5.1 reads. -/
def Source.file (s : Source) (name : String) : List String :=
  if name == "zone.tab" then s.zoneTab.splitOn "\n" else if name == "backzone" then s.backzone.splitOn "\n" else []

/-- The fields of a line of `zone.tab`: country codes, coordinates, the name of a zone. -/
def tableFields (line : String) : List String := line.splitOn "\t"

/-- The primary name of an identifier (§6.5.1, the steps of AvailableNamedTimeZoneIdentifiers). -/
def primaryName (s : Source) (target : String → Option String) (naming : Naming) (identifier : String) : String :=
  let table := s.file "zone.tab"
  let zoneOf (line : String) : Option String := (tableFields line)[2]?
  let name := match target identifier with
    | none => identifier
    | some zone =>
      if table.any fun line => zoneOf line == some identifier then identifier
      else if zone.startsWith "Etc/" then zone
      else
        let country := naming.countryOf identifier
        if country == naming.countryOf zone then zone
        else
          let own := table.filter fun line => country.any fun c => (((tableFields line).headD "").splitOn ",").contains c
          match own with
          | [line] => (zoneOf line).getD zone
          | _ =>
            let links := (s.file "backzone").filterMap fun line =>
              if line.startsWith "Link " || line.startsWith "#PACKRATLIST zone.tab Link " then
                match fields ((line.splitOn "Link ")[1]?.getD "") with
                | from_ :: to :: _ => some (to, from_)
                | _ => none
              else none
            (links.lookup identifier).getD zone
  let name := if ["Etc/UTC", "Etc/GMT", "GMT"].contains name then "UTC" else name
  (naming.renamed.lookup name).getD name

def Database.of (source : Source) (naming : Naming) : Database :=
  let lines := source.lines
  let rules (name : String) : List Rule := (lines.rules[name]?).getD []
  let zones := lines.zones.foldl (init := (∅ : Std.HashMap String (Thunk (Array Transition)))) fun all z =>
    all.insert z.name (Thunk.mk fun _ => (z.transitions rules).toArray)
  let targets := lines.links.foldl (init := (∅ : Std.HashMap String String)) fun all (name, target) => all.insert name target
  -- A link can lead to another one.
  let rec follow : (fuel : Nat) → String → String
    | 0, name => name
    | fuel + 1, name => match targets[name]? with
      | some target => follow fuel target
      | none => name
  let target (name : String) : Option String := if targets.contains name then some (follow 8 name) else none
  let names := (lines.zones.map (·.name) ++ lines.links.map (·.1)).mergeSort (· ≤ ·)
  let primary := names.foldl (init := (∅ : Std.HashMap String (Thunk String))) fun all name =>
    all.insert name (Thunk.mk fun _ => primaryName source target naming name)
  { source, naming, names, target
    find := fun name => (zones[follow 8 name]?).map (·.get)
    primary := fun name => (primary[name]?).map (·.get) }

/-- The offset of a zone at an instant, in seconds. -/
def Database.at? (d : Database) (name : String) (seconds : Int) : Option Transition := (d.find name).map (transitionAt · seconds)

end Intl.Zones
