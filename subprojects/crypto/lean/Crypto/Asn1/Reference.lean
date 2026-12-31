import Crypto.Asn1.Rules

/-!
# References into types, exceptions, and the module of all characters

How a text names a part of a type (X.680, 15), what stands behind an exclamation mark (X.680, 53), which names the characters of ISO/IEC 10646
get in the module that every module can import from (X.680, 42), and what values the text assigns itself (X.680, Annex D).

A comment names a sentence of the texts by its place and says in other words what it asks for (spec 003 FR14).
-/

namespace Crypto.Asn1

/-! ## Absolute references -/

/-- What says which part of a type is meant (X.680, 15.3 and 15.7 to 15.10). -/
inductive PathStep where
  /-- A component or an alternative by its name. -/
  | name (own : String)
  /-- One of a list by its number, the first one is 1, and 0 is how many there are. -/
  | number (own : Nat)
  /-- All of a list. -/
  | all
deriving Repr, DecidableEq, Inhabited

/-- `@`, a module, a type of it, and the way into that type (X.680, 15.3 to 15.6). -/
structure Absolute where
  module : String
  identifier : Written
  type : String
  steps : List PathStep
deriving Inhabited

/-- An absolute reference from its text (X.680, 15.3). -/
def readAbsolute (text : String) : Option Absolute := do
  let .ok (tree, _) := read "AbsoluteReference" text | none
  let head ← tree.part? "ModuleIdentifier"
  let item ← tree.part? "ItemSpec"
  let first :: rest := item.tokens | none
  let steps ← (rest.filter (·.item != .sign ".")).mapM fun token => match token.item with
    | .name own => some (PathStep.name own)
    | .number own => (decimal? own).map .number
    | .sign "*" => some .all
    | _ => none
  return { module := head.text, identifier := head.tokens.drop 1, type := first.text, steps }

/-- The type of the part that a reference means: a name is for a sequence, a set or a choice that has it (X.680, 15.8), a number and `*` are for a
list (X.680, 15.9 and 15.10), whose 0 is a whole number that counts its values (X.680, 15.9, sentence 3). Nothing goes on behind a type
that has no parts (X.680, 15.7). -/
def partOfType (spec : Spec) : Form → List PathStep → Result Form
  | own, [] => .ok own
  | own, step :: more => do
    match step, own.kind with
    | .name name, .sequence members | .name name, .set members | .name name, .choice members => match members.all.find? (·.name == name) with
      | some one => partOfType spec (← componentForm spec spec.fuel one) more
      | none => throw ⟨"15.8", s!"`{name}` is no component"⟩
    | .number 0, .sequenceOf .. | .number 0, .setOf .. =>
      if more.isEmpty then return { kind := .integer [], tags := [universal 2], builtin := "IntegerType" }
      else throw ⟨"15.7", "a number has no parts"⟩
    | .number _, .sequenceOf _ place of | .number _, .setOf _ place of | .all, .sequenceOf _ place of | .all, .setOf _ place of =>
      partOfType spec (← form spec spec.fuel place of) more
    | .name _, _ => throw ⟨"15.8", "this has no names"⟩
    | _, _ => throw ⟨"15.9", "this is no list"⟩

/-- The type that an absolute reference means (X.680, 15.4 to 15.6). -/
def Spec.absolute? (own : Spec) (reference : Absolute) : Result Form := do
  let some module := own.source? default { symbols := [], module := reference.module, identifier := reference.identifier } |
    throw ⟨"15.5", s!"`{reference.module}` is no module that is here"⟩
  partOfType own (← form own own.fuel (.mk module []) (.defined ⟨none, reference.type⟩ none)) reference.steps

/-! ## Exceptions -/

/-- The exception identifier of a type: that of the outermost constraint that has one (X.680, 53.5). Those of types in the arithmetic of sets are not
among them (X.680, 53.6). -/
def Form.exception? (own : Form) : Option (Scope × Written) :=
  own.constraints.reverse.findSome? fun (scope, .mk _ exception) => exception.map (scope, ·)

/-! ## The module of all characters -/

/-- A name of a character as a value's name: letters are small but for those behind a space, digits and hyphens stay, and spaces are left out (X.680,
42.2). -/
def characterReference (name : String) : String :=
  String.ofList (go false name.toList)
where
  go : (isBehindSpace : Bool) → List Char → List Char
    | _, [] => []
    | isBehindSpace, c :: rest =>
      if c == ' ' then go true rest else (if c.isUpper && !isBehindSpace then c.toLower else c) :: go false rest

/-- A name of a collection of characters as a type's name: the same, but its first letter stays, too (X.680, 42.3). -/
def collectionReference (name : String) : String :=
  match name.toList with
  | [] => ""
  | c :: rest => String.ofList (c :: characterReference.go false rest)

/-- A description of a general category as a type's name: each word begins with a capital, without commas, spaces, or what is in parentheses (X.680,
42.1.5 b). -/
def categoryReference (description : String) : String :=
  let words := ((String.ofList (description.toList.takeWhile (· != '('))).splitOn " ").map fun word => word.toList.filter (· != ',')
  String.ofList (words.flatMap fun
    | c :: rest => c.toUpper :: rest
    | [] => [])

/-- The first word of a description, for all categories whose abbreviations begin with one letter (X.680, 42.1.6 b). -/
def mainCategoryReference (description : String) : String :=
  match (categoryReference description).toList with
  | c :: rest => String.ofList (c :: rest.takeWhile (!·.isUpper))
  | [] => ""

/-- What the module's statements are made from: the names of the characters (X.680, 42.1.2), the collections of ISO/IEC 10646, Annex A (X.680, 42.1.3), and
the general categories with their descriptions (X.680, 42.1.5). They are data of other standards, so whoever has these gives them. -/
structure Repertoire where
  characters : List (String × Nat)
  collections : List (String × List String)
  categories : List (String × String × List String)
deriving Inhabited

/-- The lines of the module of all characters (X.680, 42.1.1 to 42.1.7): how it begins, a value for each character by its four numbers (X.680, 42.1.2), a
type for each collection of characters (X.680, 42.1.3), the three levels (X.680, 42.1.4), a type with two names for each category (X.680, 42.1.5) and
for all categories with the same first letter (X.680, 42.1.6), and its end (X.680, 42.1.7). The second name of a category stands for a set of values, which has
braces that the form in the text lacks (docs/spec-issues/asn1-slips.md). -/
def characterModule (own : Repertoire) : List String :=
  let from_ (names : List String) : String := s!"(FROM ({" | ".intercalate (names.map characterReference)}))"
  let letters := (own.categories.map fun (abbreviation, _) => (abbreviation.take 1).toString).eraseDups
  [Gen.characterModule] ++
    (own.characters.map fun (name, code) =>
      s!"{characterReference name} BMPString ::= \{{code / 16777216}, {code / 65536 % 256}, {code / 256 % 256}, {code % 256}}") ++
    (own.collections.map fun (name, names) => s!"{collectionReference name} ::= BMPString {from_ names}") ++
    [Gen.characterLevels] ++
    (own.categories.flatMap fun (abbreviation, description, names) =>
      [s!"{abbreviation} ::= UniversalString {from_ names}", s!"{categoryReference description} UniversalString ::= \{{abbreviation}}"]) ++
    (letters.flatMap fun letter =>
      let those := own.categories.filter fun (abbreviation, _) => (abbreviation.take 1).toString == letter
      [s!"{letter} ::= UniversalString {from_ (those.flatMap (·.2.2))}",
       s!"{((those.head?).map fun (_, description, _) => mainCategoryReference description).getD ""} UniversalString ::= \{{letter}}"]) ++
    ["END"]

/-! ## Values that the texts assign -/

/-- The object identifiers and resource identifiers of X.680 itself (X.680, D.1), from its lines: pairs of the two. -/
def assignedValues : List (List Nat × List String) :=
  let lines := Gen.assignedValues.splitOn "\n"
  let arcs := lines.filterMap fun line => match scan line with
    | .ok (own, _) => if own.head?.any (·.item == .sign "{") then arcsOf (fun _ _ => none) [] (oidParts (inside own)) else none
    | .error _ => none
  let iris := lines.filterMap fun line => match scan line with
    | .ok ([token], _) => match token.item with
      | .quoted text => some ((labels text).filterMap fun token => if token.item == .sign "/" then none else some token.text)
      | _ => none
    | _ => none
  arcs.zip iris

end Crypto.Asn1
