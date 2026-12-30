import Web.Idl.Declared

/-!
# What a set of IDL fragments has to satisfy: declarations and types

“A set of IDL fragments is considered to be a conforming set of IDL fragments if, taken together, they satisfy all of the must-, required- and
shall-level criteria in this specification that apply to IDL fragments.” (Web IDL, Conformance) Each definition is one of them, and is true of
fragments that satisfy it. `Attributes.lean` has those about extended attributes.
-/

namespace Web.Idl.Rules

open Ecma

/-! ## What there is -/

def MemberKind.types : MemberKind → List Ty
  | .constant type _ | .attribute type .. => [type]
  | .operation type arguments .. => type :: arguments.map (·.type)
  | .constructor arguments => arguments.map (·.type)
  | .stringifier => []
  | .iterable key value => key.toList ++ [value]
  | .asyncIterable key value arguments => key.toList ++ value :: arguments.map (·.type)
  | .maplike key value _ => [key, value]
  | .setlike value _ => [value]

def Definition.types : Definition → List Ty
  | .holder part => part.members.flatMap fun one => MemberKind.types one.kind
  | .dictionary part => part.members.map (·.type)
  | .callbackFunction _ returns arguments _ => returns :: arguments.map (·.type)
  | .typedef _ type _ => [type]
  | .enumeration .. | .includes .. => []

/-- Every type that is written, and those that it is made of. -/
def types (all : Fragments) : List Ty := (all.flatMap Definition.types).flatMap Ty.inside

/-- What each member is declared on. -/
def members (all : Fragments) : List (Part × Member) := membersIn (parts all)

/-- The members of each thing that has some, together: those of an interface with those of the mixins that it includes. -/
def groups (all : Fragments) : List (List (Part × Member)) :=
  (parts all).filterMap fun part => match part.isPartial, part.kind with
    | true, _ => none
    | false, .interface => some (membersOfInterface all part.identifier)
    | false, kind => some (membersIn (partsOf all kind part.identifier))

def interfaces (all : Fragments) : List Text :=
  (parts all).filterMap fun part => if !part.isPartial && part.kind == .interface then some part.identifier else none

def dictionaries (all : Fragments) : List Text :=
  (dictionaryParts all).filterMap fun part => if part.isPartial then none else some part.identifier

def isOperation (one : Member) : Bool := match one.kind with | .operation .. => true | _ => false
def isAttribute (one : Member) : Bool := match one.kind with | .attribute .. => true | _ => false
def isConstant (one : Member) : Bool := match one.kind with | .constant .. => true | _ => false
def isStatic (one : Member) : Bool := match one.kind with | .attribute _ _ _ _ static | .operation _ _ _ static => static | _ => false

/-- The operations of a kind that have an identifier: regular ones, or static ones. -/
def isNamedOperation (static : Bool) (name : Text) (one : Member) : Bool :=
  isOperation one && isStatic one == static && one.identifier.is name && !name.isEmpty

/-- Every list of arguments: of operations, constructors, asynchronously iterable declarations, callback functions and legacy factory functions. -/
def argumentLists (all : Fragments) : List (List Argument) := all.flatMap fun
  | .holder part =>
    let factories := (attributesNamed t%"LegacyFactoryFunction" part.extended).filterMap fun one => match one.form with
      | .named _ arguments => some arguments
      | _ => none
    factories ++ part.members.filterMap fun one => match one.kind with
      | .operation _ arguments .. | .constructor arguments | .asyncIterable _ _ arguments => some arguments
      | _ => none
  | .callbackFunction _ _ arguments _ => [arguments]
  | _ => []

/-- Whether some name comes back to itself. `above` has as many names as there are definitions only then. -/
def hasCycle (all : Fragments) (up : List Text) : Bool := !areDistinct up || Nat.ble all.length up.length && !up.isEmpty

/-! ## Names (§2.1) -/

def namedDefinitions (all : Fragments) : List Text := all.filterMap fun
  | .holder part => if part.isPartial || part.kind == .mixin then none else some part.identifier
  | .dictionary part => if part.isPartial then none else some part.identifier
  | .enumeration name .. | .callbackFunction name .. | .typedef name .. => some name
  | .includes .. => none

/-- “… the identifier of every interface, namespace, dictionary, enumeration, callback function, callback interface and typedef must not be the same as
the identifier of any other …” -/
def definitionsHaveTheirOwnNames (all : Fragments) : Bool := areDistinct (namedDefinitions all)

/-- “… must not be *"constructor"*, *"toString"*, or begin with a U+005F (_). These are known as reserved identifiers.” The first underscore is none of
the identifier. -/
def isReserved (name : Text) : Bool := name.among [t%"constructor", t%"toString"] || startsWith name t%"_"

def noNameIsReserved (all : Fragments) : Bool :=
  let ofMixins := (parts all).filterMap fun part => if part.kind == .mixin then some part.identifier else none
  let ofFields := (dictionaryParts all).flatMap fun part => part.members.map (·.identifier)
  !(namedDefinitions all ++ ofMixins ++ ofFields ++ (members all).map fun one => one.2.identifier).any isReserved

/-- “Although the *"toJSON"* identifier is not a reserved identifier, it must only be used for regular operations …” -/
def toJSONIsAnOperation (all : Fragments) : Bool := (members all).all fun (_, one) =>
  !one.identifier.is t%"toJSON" || isOperation one && !isStatic one

/-! ## Interfaces, mixins, callback interfaces, namespaces (§2.2, §2.3, §2.4, §2.6) -/

/-- “The identifier of a partial interface definition must be the same as the identifier of an interface definition”, and so for mixins, namespaces and
dictionaries. -/
def partialsHaveTheirWhole (all : Fragments) : Bool :=
  (parts all).all (fun part => !part.isPartial || isDefined all part.kind part.identifier) &&
    (dictionaryParts all).all fun part => !part.isPartial || part.identifier.among (dictionaries all)

/-- “An interface must not be declared such that its inheritance hierarchy has a cycle”, and what it inherits from is an interface. -/
def interfacesInheritWithoutACycle (all : Fragments) : Bool := (interfaces all).all fun one =>
  let up := inheritedBy all one
  !one.among up && !hasCycle all up && up.all fun name => name.among (interfaces all)

/-- “Interfaces must be annotated with an [`Exposed`] extended attribute.” -/
def interfacesAreExposed (all : Fragments) : Bool := (parts all).all fun part =>
  part.isPartial || part.kind != .interface || has t%"Exposed" part.extended

/-- “Namespaces must be annotated with the [`Exposed`] extended attribute.” -/
def namespacesAreExposed (all : Fragments) : Bool := (parts all).all fun part =>
  part.isPartial || part.kind != .namespace || has t%"Exposed" part.extended

/-- “The first identifier must reference a interface _I_. The second identifier must reference an interface mixin _M_.” -/
def includesNameBoth (all : Fragments) : Bool := all.all fun
  | .includes interface mixin _ => isDefined all .interface interface && isDefined all .mixin mixin
  | _ => true

/-- “Callback interfaces must define exactly one regular operation.” -/
def callbackInterfacesHaveOneOperation (all : Fragments) : Bool := (parts all).all fun part =>
  part.kind != .callbackInterface || Nat.beq (part.members.filter isOperation).length 1

/-- “Callback interfaces which declare constants must be annotated with an [`Exposed`] extended attribute.” -/
def callbackInterfacesWithConstantsAreExposed (all : Fragments) : Bool := (parts all).all fun part =>
  part.kind != .callbackInterface || !part.members.any isConstant || has t%"Exposed" part.extended

/-! ## Values (§2.5.1, §2.5.3, §2.7) -/

def digitOf (c : Nat) : Nat := if Nat.ble 0x61 c then c - 0x57 else if Nat.ble 0x41 c then c - 0x37 else c - 0x30

def digits (base : Nat) (text : Text) : Nat := text.foldl (fun n c => n * base + digitOf c) 0

/-- “The value of the |integer| token”: hexadecimal behind `0x`, octal behind `0`, else decimal. -/
def integerOf : Text → Int
  | 0x2D :: rest => -.ofNat (natural rest)
  | text => .ofNat (natural text)
where
  natural : Text → Nat
    | 0x30 :: 0x78 :: rest | 0x30 :: 0x58 :: rest => digits 16 rest
    | 0x30 :: rest => digits 8 rest
    | text => digits 10 text

/-- The size of the number that a |decimal| token writes, as a fraction. -/
def decimalOf (text : Text) : Nat × Nat :=
  let text := match text with | 0x2D :: rest => rest | text => text
  let mantissa := text.takeWhile fun c => !Nat.beq c 0x45 && !Nat.beq c 0x65
  let exponent := text.drop (mantissa.length + 1)
  let whole := mantissa.takeWhile fun c => !Nat.beq c 0x2E
  let part := mantissa.drop (whole.length + 1)
  let number := digits 10 (whole ++ part)
  match exponent with
  | 0x2D :: rest => (number, 10 ^ (part.length + digits 10 rest))
  | 0x2B :: rest | rest => (number * 10 ^ digits 10 rest, 10 ^ part.length)

/-- The first and the last value of an integer type (§2.13.4 to §2.13.11). -/
def rangeOf (words : Text) : Int × Int :=
  let signed (bits : Nat) : Int × Int := (-(2 ^ (bits - 1) : Nat), (2 ^ (bits - 1) - 1 : Nat))
  let unsigned (bits : Nat) : Int × Int := (0, (2 ^ bits - 1 : Nat))
  if words.is t%"byte" then signed 8 else if words.is t%"octet" then unsigned 8
  else if words.is t%"short" then signed 16 else if words.is t%"unsigned short" then unsigned 16
  else if words.is t%"long" then signed 32 else if words.is t%"unsigned long" then unsigned 32
  else if words.is t%"long long" then signed 64 else unsigned 64

/-- What is no finite value of a floating point type any more once it is rounded: “the value of the |decimal| token is the IEEE 754 single-precision floating
point number closest to” what it writes (§2.5.1), and halfway to the next power of two the infinite one is the even one. -/
def tooLarge (words : Text) : Nat :=
  if words.among [t%"float", t%"unrestricted float"] then (2 ^ 25 - 1) * 2 ^ 103 else (2 ^ 54 - 1) * 2 ^ 970

/-- The largest finite value of a floating point type. -/
def largest (words : Text) : Nat :=
  if words.among [t%"float", t%"unrestricted float"] then (2 ^ 24 - 1) * 2 ^ 104 else (2 ^ 53 - 1) * 2 ^ 971

/-- Whether a type has a value that is written so: “The type of an |integer| token is the same as the type of the constant, dictionary member or optional
argument it is being used as the value of. The value of the |integer| token must not lie outside the valid range of values for its type”; “`Infinity`,
`-Infinity` and `NaN` must not be used as the value of a `float` or `double`”; `null` is a value of the nullable types; “If the type of the optional
argument is an enumeration, then its default value if specified must be one of the enumeration's values”; `[]` is a value of a sequence type and `{}` of
a dictionary type, also inside of a nullable type or of a union. -/
def fits (all : Fragments) : (fuel : Nat) → Ty → Value → Bool
  | 0, _, _ => false
  | fuel + 1, type, value =>
    let words := (type.resolve all).written
    match sortOf all type, value with
    | .any, _ | .nullable _, .null => true
    | .nullable inner, _ => fits all fuel inner value
    | .union members, _ => members.any fun one => fits all fuel one value
    | .boolean, .boolean _ | .bigint, .integer _ | .string, .string _ | .undefined, .undefined | .sequence _, .emptySequence
    | .dictionary _, .emptyDictionary => true
    | .numeric true, .integer written => decide ((rangeOf words).1 ≤ integerOf written) && decide (integerOf written ≤ (rangeOf words).2)
    | .numeric false, .integer written => Nat.ble (integerOf written).natAbs (largest words)
    | .numeric false, .decimal written => Nat.blt (decimalOf written).1 (tooLarge words * (decimalOf written).2)
    | .numeric false, .special _ => startsWith words t%"unrestricted"
    | .enumeration values, .string value => value.among values
    | _, _ => false

/-- What is said of the values of constants, optional arguments and dictionary members (§2.5.1, §2.5.3, §2.7). -/
def valuesFitTheirTypes (all : Fragments) : Bool :=
  let fit (type : Ty) (value : Value) : Bool := fits all (depth all type) type value
  let isFine (type : Ty) : Option Value → Bool | some value => fit type value | none => true
  (members all).all (fun (_, one) => match one.kind with | .constant type value => fit type value | _ => true) &&
    (argumentLists all).all (fun list => list.all fun one => isFine one.type one.default) &&
      (dictionaryParts all).all fun part => part.members.all fun one => isFine one.type one.default

/-! ## Members (§2.5) -/

/-- Whether another member of the same thing has the name too. -/
def isAlone (group : List (Part × Member)) (name : Text) : Bool := Nat.beq (group.filter fun one => one.2.identifier.is name).length 1

/-- “The identifier of a constant must not be the same as the identifier of another interface member or callback interface member … The identifier also must
not be *"length"*, *"name"* or *"prototype"*.” -/
def constantsHaveTheirOwnNames (all : Fragments) : Bool := (groups all).all fun group => group.all fun (_, one) =>
  !isConstant one || isAlone group one.identifier && !one.identifier.among [t%"length", t%"name", t%"prototype"]

/-- “The type of a constant (matching |ConstType|) must not be any type other than a primitive type.” So no dictionary, sequence, record or callback
function is the type of one. -/
def constantsHavePrimitiveTypes (all : Fragments) : Bool := (members all).all fun (_, one) => match one.kind with
  | .constant type _ => match sortOf all type with
    | .boolean | .bigint | .numeric _ => true
    | _ => false
  | _ => true

/-- “The identifier of an attribute must not be the same as the identifier of another interface member defined on the same interface. The identifier of a
static attribute must not be *"prototype"*.” -/
def attributesHaveTheirOwnNames (all : Fragments) : Bool := (groups all).all fun group => group.all fun (_, one) =>
  !isAttribute one || isAlone group one.identifier && !(isStatic one && one.identifier.is t%"prototype")

/-- “The type of the attribute, after resolving typedefs, must not be a nullable or non-nullable version of any of the following types”: sequences,
asynchronous ones, dictionaries, records, and unions with one of them. A |Type| that is an identifier then names no dictionary either. -/
def attributesHaveNoValueTypes (all : Fragments) : Bool := (members all).all fun (_, one) => match one.kind with
  | .attribute type .. =>
    let isValue (one : Ty) : Bool := match sortOf all (innermost all one) with
      | .sequence _ | .dictionary _ | .record .. => true
      | _ => false
    match sortOf all (innermost all type) with
    | .asyncSequence | .unknown => false
    | .union parts => !(flattened all (depth all type) parts).any isValue
    | _ => !isValue type
  | _ => true

/-- “Attributes whose type is a promise type must be read only. Additionally, they cannot have any of the extended attributes [`LegacyLenientSetter`],
[`PutForwards`], [`Replaceable`], or [`SameObject`].” -/
def promiseAttributesAreReadOnly (all : Fragments) : Bool := (members all).all fun (_, one) => match one.kind with
  | .attribute type readOnly .. => match sortOf all type with
    | .promise => readOnly && ![t%"LegacyLenientSetter", t%"PutForwards", t%"Replaceable", t%"SameObject"].any (has · one.extended)
    | _ => true
  | _ => true

/-- “The read only attribute from which the attribute inherits its getter is the attribute with the same identifier on the closest ancestor interface … must
be of the same type as the inheriting attribute.” -/
def inheritedGettersHaveTheSameType (all : Fragments) : Bool := (interfaces all).all fun name =>
  (membersOfInterface all name).all fun (_, one) => match one.kind with
    | .attribute type _ true _ _ =>
      let above := (inheritedBy all name).findSome? fun up => (membersOfInterface all up).findSome? fun (_, other) => match other.kind with
        | .attribute type readOnly .. => if other.identifier.is one.identifier then some (type, readOnly) else none
        | _ => none
      match above with
      | some (other, readOnly) => readOnly && (other.resolve all).written.is (type.resolve all).written
      | none => false
    | _ => true

/-- “If an operation has no identifier, then it must be declared to be a special operation using one of the special keywords.” -/
def operationsWithoutANameAreSpecial (all : Fragments) : Bool := (members all).all fun (_, one) => match one.kind with
  | .operation _ _ specials _ => !one.identifier.isEmpty || !specials.isEmpty
  | _ => true

/-- “The identifier of a regular operation or static operation must not be the same as the identifier of a constant or attribute defined on the same
interface, callback interface or namespace. The identifier of a static operation must not be *"prototype"*.” -/
def operationsHaveTheirOwnNames (all : Fragments) : Bool := (groups all).all fun group => group.all fun (_, one) =>
  !isOperation one || one.identifier.isEmpty ||
    !(group.any fun (_, other) => !isOperation other && other.identifier.is one.identifier) && !(isStatic one && one.identifier.is t%"prototype")

/-- “The identifier of each argument must not be the same as the identifier of another argument in the same operation declaration.” -/
def argumentsHaveTheirOwnNames (all : Fragments) : Bool := (argumentLists all).all fun list => areDistinct (list.map (·.identifier))

/-- “An argument must not be declared with the `...` token unless it is the final argument in the operation's argument list.” -/
def onlyTheLastArgumentIsVariadic (all : Fragments) : Bool := (argumentLists all).all fun list => !isVariadic list.dropLast

/-- Whether converting to a dictionary needs a value: one of its members, or of those that it inherits, is required. -/
def needsAValue (all : Fragments) (dictionary : Text) : Bool :=
  (dictionary :: inheritedByDictionary all dictionary).any fun one => (membersOfDictionary all one).any (·.required)

/-- “If the type of an argument is a dictionary type or a union type that has a dictionary type as one of its flattened member types, and that dictionary type
and its ancestors have no required members, and the argument is either the final argument or is followed only by optional arguments, then the argument must
be specified as optional and have a default value provided.” -/
def dictionariesAtTheEndAreOptional (all : Fragments) : Bool := (argumentLists all).all go
where
  go : List Argument → Bool
    | [] => true
    | one :: more =>
      (!((dictionariesOf all one.type).any fun name => !needsAValue all name) || !(more.all fun other => other.optional || other.variadic) ||
        one.optional && one.default.isSome) && go more

end Web.Idl.Rules
