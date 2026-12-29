import Unicode.Gen.Database

/-!
# Properties as values

A property with its names, its values and the function that gives them, so that a program can find it by a name that it reads
(spec 061 FR12). `Unicode.Gen.Properties` has all of them.
-/

namespace Unicode

/-- A value of any property. -/
inductive PropertyValue where
  /-- Whether a code point has a binary property. -/
  | binary (b : Bool)
  /-- One of the property's named values, by its place in the list of them. -/
  | named (place : Nat)
  /-- Some of them: Script_Extensions. -/
  | set (places : List Nat)
  /-- A number, if there is one. -/
  | number (n : Option Rat)
  /-- Code points, if there is such a mapping. That of Case_Folding is always there, and can be the code point itself. -/
  | points (text : Option (List Nat))
deriving DecidableEq

/-- A property of the Character Database. -/
structure Property where
  /-- The short name, the long one and the others (`PropertyAliases.txt`). -/
  names : List String
  /-- The names of each of its values, by their places, for a property that has named ones (`PropertyValueAliases.txt`). Those of a
  binary one are no and yes. A place without a value has no names. -/
  values : List (List String) := []
  /-- The value of a code point in a version. -/
  value : Database → Nat → PropertyValue

/-- "[F]or binary properties, the abbreviated alias for the True value is "Y", and the long alias is "Yes", but each entry also
specifies "T" and "True" as additional aliases for that value, as shown in Table 18" (UAX #44 §5.8.2). -/
instance : Named Bool := ⟨[(false, ["N", "No", "F", "False"]), (true, ["Y", "Yes", "T", "True"])]⟩

namespace Property

def ofBinary (names : List String) (is : Database → Nat → Bool) : Property :=
  { names, values := (Named.all (α := Bool)).map (·.2), value := fun db c => .binary (is db c) }

/-- `place` is where a value is in the list of all: its number as a constructor. A value of the type that this property never has is
one of `without`, and has no names. -/
def ofNamed {α : Type} [Named α] (names : List String) (place : α → Nat) (value : Database → Nat → α) (without : List α := []) :
    Property :=
  { names
    values := (Named.all (α := α)).map fun (a, names) => if without.any (place · == place a) then [] else names
    value := fun db c => .named (place (value db c)) }

/-- A property whose values are numbers with names. The place of a value is the number. -/
def ofNumbered (names : List String) (named : List (Nat × List String)) (value : Database → Nat → Nat) : Property :=
  { names
    values := (List.range (named.foldl (fun most (n, _) => max most (n + 1)) 0)).map fun n => (named.lookup n).getD []
    value := fun db c => .named (value db c) }

def ofScripts (names : List String) (value : Database → Nat → List Script) : Property :=
  { names, values := (Named.all (α := Script)).map (·.2), value := fun db c => .set ((value db c).map Script.ctorIdx) }

def ofNumber (names : List String) (value : Database → Nat → Option Rat) : Property :=
  { names, value := fun db c => .number (value db c) }

/-- A mapping that every code point has. -/
def ofMapping (names : List String) (value : Database → Nat → List Nat) : Property :=
  { names, value := fun db c => .points (some (value db c)) }

/-- A mapping that only some code points have. -/
def ofPairs (names : List String) (value : Database → Nat → Option (List Nat)) : Property :=
  { names, value := fun db c => .points (value db c) }

end Property

end Unicode
