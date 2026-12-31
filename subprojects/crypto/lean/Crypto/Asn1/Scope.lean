import Crypto.Asn1.Syntax

/-!
# What names stand for

Modules together, which names each gives and takes, and what a name stands for where it is written (X.680, 13 and 14; X.681, 8; X.683, 8.4
and 9). An object identifier names a module, so its notation is here too (X.680, 32).

A comment names a sentence of the texts by its place and says in other words what it asks for (spec 003 FR14).
-/

namespace Crypto.Asn1

/-- Modules that are read together (X.680, 3.8.5). `Spec.of` makes one. -/
structure Spec where
  modules : List Module
  /-- Whether two types with a class or objects in them can be identical, too, when all in them is. By the letter of X.680, C.3.3 they never are, and a reference
  is no value of another such type, not even as the default of a component. RFC 5911 and 5912 write that in three modules, which need this. -/
  areObjectsAlike : Bool := false
  /-- How many steps from name to name there can be: more than there are items in all modules is a circle. -/
  fuel : Nat := (modules.map fun one => (one.assignments.map (·.written.length)).sum + 16).sum + 256
deriving Inhabited

/-- Where something is written: in which module, and what the dummy references of the assignment around it are given, each with its governor if
it has one (X.683, 8.3, 8.4 and 9.7). What a parameter is given goes by the place where that is written: its references and its tags are those of
that place (X.683, 9.8). The governor goes by this one (X.683, 8.4). -/
inductive Scope where
  | mk (module : Module) (actual : List (String × Scope × Written × Option Written))

instance : Inhabited Scope := ⟨.mk default []⟩

def Scope.module : Scope → Module
  | .mk own _ => own

def Scope.actual : Scope → List (String × Scope × Written × Option Written)
  | .mk _ own => own

/-! ## Object identifiers -/

/-- The arcs that have a name which needs no number (X.680, 32.7), below which node each is: those of the root (X.660, A.2.2 and A.2.3), of `itu-t` (X.660,
A.3.2), of its recommendations by their letters (X.660, A.3.3.1), and of `iso` (X.660, A.4.2). Two of them have an older name as well (X.680, 32.8; X.660,
A.2.4), and no name that came later can stand without its number (X.660, A.3.2 and A.6.2). -/
def arcNames : List (List Nat × String × Nat) :=
  [([], "itu-t", 0), ([], "ccitt", 0), ([], "iso", 1), ([], "joint-iso-itu-t", 2), ([], "joint-iso-ccitt", 2),
   ([0], "recommendation", 0), ([0], "question", 1), ([0], "administration", 2), ([0], "network-operator", 3),
   ([0], "identified-organization", 4), ([1], "standard", 0), ([1], "registration-authority", 1), ([1], "member-body", 2),
   ([1], "identified-organization", 3)] ++
  "abcdefghijklmnopqrstuvwxyz".toList.zipIdx.map fun (c, i) => ([0, 0], c.toString, i + 1)

/-- The number of an arc by its name alone, below a node (X.680, 32.7). -/
def arcNamed? (node : List Nat) (name : String) : Option Nat :=
  (arcNames.find? fun (own, text, _) => own == node && text == name).map (·.2.2)

/-- The labels that X.660 itself gives to arcs beside their numbers, below which node each is (X.660, A.2.2, A.3.2, A.3.3.1 and A.4.2). -/
def arcLabels : List (List Nat × String × Nat) :=
  [([], "ITU-T", 0), ([], "ISO", 1), ([], "Joint-ISO-ITU-T", 2), ([0], "Recommendation", 0), ([0], "Administration", 2), ([0], "Network-Operator", 3),
   ([0], "Identified-Organization", 4), ([0], "R-Recommendation", 5), ([0], "Data", 9), ([1], "Standard", 0), ([1], "Registration-Authority", 1),
   ([1], "Member-Body", 2), ([1], "Identified-Organization", 3)] ++
  "ABCDEFGHIJKLMNOPQRSTUVWXYZ".toList.zipIdx.map fun (c, i) => ([0, 0], c.toString, i + 1)

/-- Whether an object identifier and the labels of a resource identifier can be for the same node (X.680, 13.8, sentence 1). A label that is a number is that of its
arc (X.660, 7.3 and 7.4), and one that X.660 gives is for the arc that has it there. What another authority has given nobody knows here. A label at the root
that is none of these can be one more of the root, or lead at once to a node two arcs below it (X.660, A.6 and A.7). -/
def canBeSameNode (arcs : List Nat) (own : List String) : Bool :=
  let known (node : List Nat) (label : String) : Option Nat :=
    if isIntegerLabel label then decimal? label else (arcLabels.find? fun (at_, text, _) => at_ == node && text == label).map (·.2.2)
  let rec go (node : List Nat) : List Nat → List String → Bool
    | [], [] => true
    | arc :: arcs, label :: more => (known node label).all (· == arc) && go (node ++ [arc]) arcs more
    | _, _ => false
  match arcs, own with
  | 2 :: arc :: arcs, label :: more => go [] (2 :: arc :: arcs) own || ((known [] label).isNone && go [2, arc] arcs more)
  | _, _ => go [] arcs own

/-- What stands between braces, one after the other, with the round brackets that belong to it: the components of an object identifier. -/
def oidParts : Written → List (Token × Option Written)
  | [] => []
  | name :: open_ :: number :: close :: more =>
    if open_.item == .sign "(" && close.item == .sign ")" then (name, some [number]) :: oidParts more
    else (name, none) :: oidParts (open_ :: number :: close :: more)
  | name :: more => (name, none) :: oidParts more

/-- The numbers that the components of an object identifier say one after the other (X.680, 32.3 and 32.12): a number (X.680, 32.9), a
name with its number, whose name counts for nothing (X.680, 32.10), or a name. A name is one of X.660 where it has one there, also if a value
of the module is called so (X.680, 32.8, sentence 2), and else a value: `value?` answers which arcs it stands for (X.680, 32.4 to 32.6), and
`before` is how many arcs stand before it. -/
def arcsOf (value? : (before : Nat) → String → Option (List Nat)) (node : List Nat) : List (Token × Option Written) → Option (List Nat)
  | [] => some []
  | (token, number) :: more => do
    let own ← match number with
      | some [number] => match number.item with
        | .number text => (decimal? text).map ([·])
        | .name text => do
          -- A number can be a value of the integers, too.
          let [n] ← value? 1 text | none
          some [n]
        | _ => none
      | some _ => none
      | none => match token.item with
        | .number text => (decimal? text).map ([·])
        | .name text => ((arcNamed? node text).map ([·])).or (value? node.length text)
        | _ => none
    return own ++ (← arcsOf value? (node ++ own) more)

/-- The items between the braces around them. -/
def inside (own : Written) : Written :=
  match own with
  | first :: more => if first.item == .sign "{" then more.dropLast else own
  | [] => []

/-! ## Modules -/

/-- An assignment of a module to a name. No two of them are to the same one (X.680, 13.21, sentence 12). -/
def Module.assigned? (own : Module) (name : String) : Option Assignment :=
  own.assignments.find? (·.name == name)

/-- What stands behind `::=`. -/
def Assignment.body (own : Assignment) : Written :=
  (own.written.dropWhile (·.item != .sign "::=")).drop 1

/-- What a module says that it is: its object identifier, whose components are numbers and names of X.660 only (X.680, 13.8). -/
def Module.id? (own : Module) : Option (List Nat) :=
  if own.identifier.isEmpty then none else arcsOf (fun _ _ => none) [] (oidParts (inside own.identifier))

/-- One list of arcs before another: at the first place where they differ, or by their length (X.680, 13.16 f ii). -/
def arcsBefore : List Nat → List Nat → Bool
  | a :: as, b :: bs => a < b || a == b && arcsBefore as bs
  | [], _ :: _ => true
  | _, [] => false

/-- The one with the largest object identifier. -/
def largest (all : List (List Nat × Module)) : Option Module :=
  (all.foldl (fun (best : Option (List Nat × Module)) one => match best with
    | none => some one
    | some own => if arcsBefore own.1 one.1 then some one else best) none).map (·.2)

/-- Whether an identifier can take the place of another one: `WITH SUCCESSORS` one whose last arc is as large or larger, `WITH DESCENDANTS` the
same node or one below it (X.680, 13.16 f). -/
def isSelected (asked own : List Nat) : Option Selection → Bool
  | none => own == asked
  | some .successors => own.length = asked.length && own.dropLast == asked.dropLast && asked.getLast?.getD 0 ≤ own.getLast?.getD 0
  | some .descendants => asked.isPrefixOf own

/-- The lists of names that a module takes in which a name is (X.680, 13.16). -/
def Module.importsOf (own : Module) (name : String) : List Import :=
  (own.imports.getD []).filter (·.symbols.contains name)

/-- Whether others can take a name from a module: one that it defines, or that it takes itself from exactly one other and does not define
(X.680, 13.16 a); with a list of what it gives, one that is there (X.680, 13.13 and 13.16 b), and else each of them (X.680, 13.14). -/
def Module.gives (own : Module) (name : String) : Bool :=
  ((own.assigned? name).isSome || (own.importsOf name).length = 1) &&
    match own.exports with
    | .all => true
    | .only symbols => symbols.contains name

/-- The modules that X.680 itself gives, for whoever imports from them: the one of characters as far as the text has its names (X.680, 42.1.1; those of the graphic
characters are data of ISO/IEC 10646, which `characterModule` takes), the one of time types (X.680, B.2) and the one of object identifiers (X.680, D.2). They are read
when somebody asks for the first time. -/
def textModules : Thunk (List Module) := .mk fun _ =>
  [Gen.characterModule ++ [.name "END"], Gen.definedTimeTypes, Gen.objectIdentifiers].filterMap givenModule

mutual
/-- The arcs that identify a module in a list of imports, or that a value of this module stands for, before anything is known of types: numbers,
names of X.660, and values of the integers and of object identifiers (X.680, 13.9). -/
def Spec.arcsAt (own : Spec) (fuel : Nat) (by_ : Module) (written : Written) : Option (List Nat) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    arcsOf (fun _ name => do
      let (place, found) ← own.assigned? fuel by_ name
      let (type, value) ← match found.meaning with
        | .value type value => some (type, value)
        | .object link value => some (Ty.defined link none, value)
        | _ => none
      match own.builtinAt fuel place type, value with
      | some (.integer _), [number] => match number.item with
        | .number text => (decimal? text).map ([·])
        | _ => none
      | some .objectIdentifier, value | some .relativeOid, value => own.arcsAt fuel place value
      | _, _ => none) [] (oidParts (inside written))

/-- The module that names are taken from: by its object identifier where one is written, whatever its name is there (X.680, 13.9 to 13.11),
the largest of those that `SelectionOption` allows (X.680, 13.16 f), and else by its name. -/
def Spec.sourceAt (own : Spec) (fuel : Nat) (by_ : Module) (import_ : Import) : Option Module :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    let from_ (all : List Module) : Option Module :=
      if import_.identifier.isEmpty then all.find? (·.name == import_.module)
      else do
        let asked ← own.arcsAt fuel by_ import_.identifier
        largest (all.filterMap fun one => (one.id?.filter (isSelected asked · import_.selection)).map (·, one))
    -- The text's own modules are there without being given.
    match from_ own.modules with
    | some module => some module
    | none => from_ textModules.get

/-- What a name is in a module, and in which one it is assigned: what the module itself assigns to it, which hides one that is imported, too
(X.680, 13.20); else what it is in the module that it is taken from, if there is one such module only (X.680, 13.19). -/
def Spec.assigned? (own : Spec) (fuel : Nat) (module : Module) (name : String) : Option (Module × Assignment) :=
  match fuel with
  | 0 => none
  | fuel + 1 => match module.assigned? name with
    | some found => some (module, found)
    | none => match module.importsOf name with
      | [import_] => do
        let source ← own.sourceAt fuel module import_
        guard (source.gives name)
        own.assigned? fuel source name
      | _ => none

/-- The type that a name stands for in the end, without its tags and constraints. -/
def Spec.builtinAt (own : Spec) (fuel : Nat) (by_ : Module) (type : Ty) : Option Ty :=
  match fuel with
  | 0 => none
  | fuel + 1 => match type with
    | .tagged _ _ _ _ of | .instructed _ _ of | .constrained of _ => own.builtinAt fuel by_ of
    | .defined ⟨none, name⟩ none => do
      let (place, found) ← own.assigned? fuel by_ name
      let .type type := found.meaning | none
      own.builtinAt fuel place type
    | own => some own
end

/-- The module that names are taken from (`Spec.sourceAt`). -/
def Spec.source? (own : Spec) (by_ : Module) (import_ : Import) : Option Module :=
  own.sourceAt own.fuel by_ import_

/-- The module that an external reference is about: with IMPORTS the one of exactly one of its lists that has this name, and without it any other
module that is called so (X.680, 13.17, 14.6 and 14.7). -/
def Spec.external? (own : Spec) (by_ : Module) (name : String) : Option Module :=
  match by_.imports with
  | some imports => match imports.filter (·.module == name) with
    | [import_] => own.source? by_ import_
    | _ => none
  | none => (own.modules ++ textModules.get).find? fun one => one.name == name && one.name != by_.name

/-! ## Classes and types with names alike -/

/-- Whether a name of capital letters is that of a class, for it can be a type's, too (X.681, 7.1 and 8.3; X.683, 8.5, sentence 2): it is assigned a class,
maybe by way of other names, or is one of the two that are always there (X.681, 8.4). None when no module that is here says it. -/
def Spec.isClass? (own : Spec) : (fuel : Nat) → Module → Ref → Option Bool
  | 0, _, _ => none
  | fuel + 1, by_, name =>
    if ["TYPE-IDENTIFIER", "ABSTRACT-SYNTAX"].contains name.name then some true
    else do
      let source ← match name.module with
        | none => some by_
        | some module => own.external? by_ module
      let (place, found) ← own.assigned? fuel source name.name
      match found.meaning with
      | .class (.definition _) => some true
      | .class (.defined other _) | .type (.defined other _) => own.isClass? fuel place other
      | _ => some false

/-- The same where a name can be a parameter: whether what it is given is a class (X.683, 8.3, sentence 10). -/
def Spec.isClassHere? (own : Spec) : (fuel : Nat) → Scope → Ref → Option Bool
  | 0, _, _ => none
  | fuel + 1, scope, link => match (if link.module.isNone then scope.actual.find? (·.1 == link.name) else none) with
    | none => own.isClass? own.fuel scope.module link
    | some (_, place, written, _) =>
      let items : List Item := written.map fun token => token.item
      match items with
      | [Item.name name] => if isReserved name && !(["TYPE-IDENTIFIER", "ABSTRACT-SYNTAX"].contains name) then some false
          else own.isClassHere? fuel place ⟨none, name⟩
      | [Item.name module, Item.sign ".", Item.name name] => own.isClassHere? fuel place ⟨some module, name⟩
      | _ => some false

/-- Modules together, in which each assignment is what the names in it make it: `x NAME ::= { a }` assigns an object if `NAME` is a class, and else a
value, which nobody can see from the notation alone. A name that is a parameter of the assignment stays as it is read. -/
def Spec.of (modules : List Module) (areObjectsAlike : Bool := false) : Spec :=
  let read : Spec := { modules, areObjectsAlike }
  let settle (by_ : Module) (one : Assignment) : Assignment :=
    let isClass? (link : Ref) : Option Bool :=
      if (one.parameters.getD []).any (·.name == link.name) then none else read.isClass? read.fuel by_ link
    { one with meaning := match one.meaning with
      | .value (.defined link none) written => if isClass? link == some true then .object link written else one.meaning
      | .object link written => if isClass? link == some false then .value (.defined link none) written else one.meaning
      | .valueSet (.defined link none) _ _ => if isClass? link == some true then .objectSet link one.body else one.meaning
      | .objectSet link written => if isClass? link == some false then match readValueSet written with
          | some (root, more) => .valueSet (.defined link none) root more
          | none => one.meaning
        else one.meaning
      | .type (.defined link arguments) => if isClass? link == some true then .class (.defined link arguments) else one.meaning
      | .class (.defined link arguments) => if isClass? link == some false then .type (.defined link arguments) else one.meaning
      -- A field whose class is a name of capital letters is a value field when that name is a type's (X.681, 9.4 with 9.6 and 9.11; X.683, 8.5); for a parameter
      -- its use says it (X.683, 8.3, sentence 10; `classFor`).
      | .class (.definition own) => .class (.definition { own with fields := own.fields.map fun field => match field with
          | .object name link given => if isClass? link == some false then .value name (.defined link none) false given else field
          | .objectSet name link given => if isClass? link == some false then .valueSet name (.defined link none) given else field
          | field => field })
      | other => other }
  { read with modules := modules.map fun one => { one with assignments := one.assignments.map (settle one) } }

/-! ## References -/

/-- What a name stands for: what a module assigns to it, or what a parameter is given, with its governor. -/
inductive Found where
  | assigned (module : Module) (own : Assignment)
  | parameter (scope : Scope) (own : Written) (governor : Option Written)

/-- What a reference stands for where it is written. A dummy reference hides any other of its name (X.683, 8.4). One without a module's name is
one of this module, assigned there or imported (X.680, 14.4; X.681, 8.3); one with it is assigned in that other module, or imported there
once (X.680, 14.5), and is one of those that the import names if there is a list (X.680, 13.16 c). -/
def Spec.find? (own : Spec) (scope : Scope) (name : Ref) : Option Found :=
  match name.module with
  | none => match scope.actual.find? (·.1 == name.name) with
    | some (_, place, written, governor) => some (.parameter place written governor)
    | none => (own.assigned? own.fuel scope.module name.name).map fun (module, found) => .assigned module found
  | some module => do
    let source ← own.external? scope.module module
    guard (scope.module.imports.all fun imports => imports.any fun one => one.module == module && one.symbols.contains name.name)
    guard (source.gives name.name)
    let (module, found) ← own.assigned? own.fuel source name.name
    return .assigned module found

/-- Items with each name as what it stands for: the module that assigns it before it, or what a parameter is given. -/
def namesHere (spec : Spec) : (fuel : Nat) → Scope → Written → List String
  | 0, _, own => own.map (·.text)
  | fuel + 1, scope, own => own.flatMap fun token => match token.item with
    | .name name => match spec.find? scope ⟨none, name⟩ with
      | some (.assigned module _) => [s!"{module.name}.{name}"]
      | some (.parameter place written _) => namesHere spec fuel place written
      | none => [name]
    | _ => [token.text]

/-- What a reference is given, for a key that tells it from the same one with something else. -/
def argumentsHere (spec : Spec) (scope : Scope) (arguments : Option (List Written)) : String :=
  match arguments with
  | none => ""
  | some all => "{" ++ ", ".intercalate (all.map fun one => " ".intercalate (namesHere spec spec.fuel scope one)) ++ "}"

/-- Why a name stands for nothing: it comes from a module that is not here (X.680, 13.10), or it is no name in this one (X.680, 14.4). -/
def Spec.unknown (own : Spec) (scope : Scope) (name : Ref) (rule : String := "14.4") : Fault :=
  let sources := match name.module with
    | some module => if (own.external? scope.module module).isNone then [module] else []
    | none => (scope.module.importsOf name.name).filterMap fun one => if (own.source? scope.module one).isNone then some one.module else none
  match sources with
  | module :: _ => ⟨"13.10", s!"`{name.name}` is of `{module}`, a module that is not here"⟩
  | [] => ⟨rule, s!"`{name.name}` is no name here"⟩

/-- Whether something is not wrong, but can't be known without a module that is not here. -/
def Fault.isMissing (own : Fault) : Bool :=
  own.rule == "13.10"

/-- The place of what is assigned to a name, with its parameters given: one for each, in their order (X.683, 9.6). None when their number is not
the same, also where a name has parameters and is given nothing, or the other way round (X.683, 3.4.1, 3.4.2 and 9.3). -/
def bind? (from_ : Scope) (module : Module) (own : Assignment) (actual : Option (List Written)) : Option Scope :=
  match own.parameters, actual with
  | none, none => some (.mk module [])
  | some parameters, some actual =>
    if parameters.length = actual.length then
      some (.mk module (parameters.zip actual |>.map fun (one, written) => (one.name, from_, written, one.governor))) else none
  | _, _ => none

/-! ## What is wrong with modules -/

/-- The texts of a list that stand there more than once. -/
def twice (all : List String) : List String :=
  (all.filter fun one => 1 < all.count one).eraseDups

/-- The values that are named in an identifier: a component that is a name alone and none of X.660, or a name between the brackets of a component. -/
def valuesNamed (written : Written) : List String :=
  (oidParts (inside written)).filterMap fun (token, number) => match number, token.item with
    | some [number], _ => match number.item with
      | .name text => some text
      | _ => none
    | none, .name text => if arcNames.any (·.2.1 == text) then none else some text
    | _, _ => none

/-- Whether each value that is named in the identifier of an imported module is one that this module defines with nothing but such values, or one that it
takes from a module which is named without any (X.680, 13.9, sentences 3 to 5). -/
def Module.isPlainIdentifier (own : Module) : (fuel : Nat) → Written → Bool
  | 0, _ => false
  | fuel + 1, written => (valuesNamed written).all fun name => match own.assigned? name with
    | some found => own.isPlainIdentifier fuel found.body
    | none => (own.importsOf name).any fun one => (valuesNamed one.identifier).isEmpty

/-- The external references `M.X` of a module to names that it imports from one module only and does not define: such a name is to be used by itself
(X.680, 13.20, sentence 2). -/
def Module.plainExternals (own : Module) : List String :=
  (own.assignments.flatMap fun one => go one.written).eraseDups
where
  go : Written → List String
    | module :: point :: name :: more =>
      let isOne : Bool := match module.item, name.item with
        | .name module, .name name => isUpper module && point.item == .sign "." &&
            ((own.imports.getD []).any fun one => one.module == module && one.symbols.contains name) &&
            (own.assigned? name).isNone && (own.importsOf name).length = 1
        | _, _ => false
      (if isOne then [module.text ++ "." ++ name.text] else []) ++ go (point :: name :: more)
    | _ => []

/-- What is wrong with a module's names, by the sentences of X.680, 13 and 14 that ask for something. -/
def Spec.wrongNames (own : Spec) (module : Module) : List Fault :=
  let names := module.assignments.map (·.name)
  let imports := module.imports.getD []
  let say (rule : String) (all : List String) (what : String) : List Fault := all.map fun one => ⟨rule, s!"`{one}` {what}"⟩
  let arcs? (one : Import) : Option (List Nat) := if one.identifier.isEmpty then none else own.arcsAt own.fuel module one.identifier
  say "13.7" (twice (own.modules.map (·.name)) |>.filter fun name => name == module.name && !((own.modules.filter (·.name == name)).all fun one =>
    one.id?.isSome && (own.modules.filter (·.id? == one.id?)).length = 1)) "is the name of two modules" ++
  say "13.8" (if !module.identifier.isEmpty && module.id?.isNone then [module.name] else []) "has an identifier that is none" ++
  (match module.id?, module.iri with
    | some arcs, some iri =>
      let own := (labels iri).filterMap fun token => if token.item == .sign "/" then none else some token.text
      if canBeSameNode arcs own then [] else [⟨"13.8", s!"`{module.name}` has the resource identifier of another node"⟩]
    | _, _ => []) ++
  say "13.21" (twice names) "is assigned twice" ++
  (match module.exports with
    | .all => []
    | .only symbols =>
      say "13.13" (twice symbols) "is exported twice" ++
      say "13.13" (symbols.filter fun one => (names.contains one).toNat + (module.importsOf one).length != 1)
        "is exported, but not defined here or imported once") ++
  say "13.16 e" (twice (imports.map (·.module))) "is a module of two lists" ++
  say "13.16 e" ((imports.filter (·.module == module.name)).map (·.module)) "is this module itself" ++
  say "13.16 e" (twice ((imports.filterMap arcs?).map toString)) "identifies the modules of two lists" ++
  say "13.16 e" ((imports.filter fun one => module.id?.isSome && arcs? one == module.id?).map (·.module)) "has the identifier of this module" ++
  say "13.20" module.plainExternals "is imported once and not defined here, so it is written without its module" ++
  say "13.16 f" ((imports.filter fun one => one.selection.isSome && one.identifier.isEmpty).map (·.module)) "has a selection without an identifier" ++
  say "13.9" ((imports.filter fun one => !module.isPlainIdentifier (module.assignments.length + 1) one.identifier).map (·.module))
    "has an identifier with a name that it may not have" ++
  say "13.10" ((imports.filter fun one => (own.source? module one).isNone).map (·.module)) "is no module that is here" ++
  say "13.12" ((imports.filter fun one => one.identifier.isEmpty && (own.source? module one).any fun source => !source.identifier.isEmpty).map (·.module))
    "is imported without its identifier" ++
  (imports.flatMap fun one => match own.source? module one with
    | some source => say "13.16" (one.symbols.filter fun name => !source.gives name) s!"is not given by {one.module}"
    | none => []) ++
  say "9.3" (twice (module.sections.map (·.1))) "has two sections" ++
  say "54.3" ((module.sections.filter (·.1 == "TAG")).map (·.1)) "has a section"

end Crypto.Asn1
