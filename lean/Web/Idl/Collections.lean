import Web.Idl.Rules

/-!
# What a set of IDL fragments has to satisfy: special operations, overloads, collections, dictionaries and types

Web IDL §2.5.3.1 to §2.5.12, §2.7 to §2.10 and §2.13. Each definition is a requirement of the text, and is true of fragments that satisfy it.
-/

namespace Web.Idl.Rules

open Ecma

/-- “The JSON types are: …” (§2.5.3.1) A record is one by its values; `any` and `undefined` are none. -/
def isJSON (all : Fragments) : (fuel : Nat) → Ty → Bool
  | 0, _ => false
  | fuel + 1, type => match sortOf all type with
    | .numeric _ | .boolean | .string | .enumeration _ | .object => true
    | .nullable inner => isJSON all fuel inner
    | .union parts => parts.all (isJSON all fuel)
    | .sequence of | .frozenArray of | .record _ of => isJSON all fuel of
    | .dictionary name => (name :: inheritedByDictionary all name).all fun one => (membersOfDictionary all one).all fun field => isJSON all fuel field.type
    | .interface name => (name :: inheritedBy all name).any fun one =>
        (membersOfInterface all one).any fun (_, member) => isNamedOperation false t%"toJSON" member
    | _ => false

/-- “It must take zero arguments and return a JSON type.” (§2.5.3.1) -/
def toJSONReturnsAJSONType (all : Fragments) : Bool := (members all).all fun (_, one) => match one.kind with
  | .operation type arguments .. => !one.identifier.is t%"toJSON" || arguments.isEmpty && isJSON all (depth all type) type
  | _ => true

/-! ## Stringifiers and special operations (§2.5.5, §2.5.6) -/

def isStringifier (one : Member) : Bool := match one.kind with | .stringifier | .attribute _ _ _ true _ => true | _ => false

/-- “On a given interface, there must exist at most one stringifier.” -/
def thereIsOneStringifier (all : Fragments) : Bool := (groups all).all fun group => Nat.ble (group.filter fun one => isStringifier one.2).length 1

/-- “The `stringifier` keyword must not be placed on an attribute unless it is declared to be of type `DOMString` or `USVString`.” -/
def stringifiersAreStrings (all : Fragments) : Bool := (members all).all fun (_, one) => match one.kind with
  | .attribute type _ _ true _ => (type.resolve all).written.among [t%"DOMString", t%"USVString"]
  | _ => true

/-- The arguments of the special operations of a kind: `getter`, `setter` or `deleter`; the indexed ones take an `unsigned long` first. -/
def specials (all : Fragments) (group : List (Part × Member)) (keyword : Text) (isIndexed : Bool) : List (List Argument) := group.filterMap fun (_, one) =>
  match one.kind with
  | .operation _ arguments own _ => match own.any (·.is keyword), arguments with
    | true, first :: _ => if (first.type.resolve all).written.is t%"unsigned long" == isIndexed then some arguments else none
    | _, _ => none
  | _ => none

/-- “On a given interface, there must exist at most one named property deleter, and at most one of each variety of getter and setter.” -/
def specialsAreThereOnce (all : Fragments) : Bool := (groups all).all fun group =>
  [t%"getter", t%"setter", t%"deleter"].all fun keyword => [true, false].all fun isIndexed => Nat.ble (specials all group keyword isIndexed).length 1

/-- “If an interface has a setter of a given variety, then it must also have a getter of that variety. If it has a named property deleter, then it must also
have a named property getter.” An interface has those that it inherits too, as HTML's `HTMLOptionsCollection` does. -/
def settersHaveTheirGetter (all : Fragments) : Bool := (interfaces all).all fun name =>
  let every := (name :: inheritedBy all name).flatMap (membersOfInterface all)
  let has (group : List (Part × Member)) (keyword : Text) (isIndexed : Bool) : Bool := !(specials all group keyword isIndexed).isEmpty
  let own := membersOfInterface all name
  [true, false].all (fun isIndexed => !has own t%"setter" isIndexed || has every t%"getter" isIndexed) && (!has own t%"deleter" false || has every t%"getter" false)

/-- “Special operations declared using operations must not be variadic nor have any optional arguments.” Getters take one argument, an `unsigned long` or a
`DOMString`, and so do deleters, a `DOMString`; “setters must be declared to take two arguments, where the first is” one of these (§2.5.6.1, §2.5.6.2). -/
def specialsTakeWhatTheyMust (all : Fragments) : Bool := (members all).all fun (_, one) => match one.kind with
  | .operation _ arguments own _ => own.isEmpty || !arguments.any (fun one => one.optional || one.variadic) && match arguments with
    | first :: more =>
      let type := (first.type.resolve all).written
      let isDeleter := own.any (·.is t%"deleter")
      (type.is t%"DOMString" || type.is t%"unsigned long" && !isDeleter) && Nat.beq more.length (if own.any (·.is t%"setter") then 1 else 0)
    | [] => false
  | _ => true

def supportsIndexedProperties (all : Fragments) (group : List (Part × Member)) : Bool := !(specials all group t%"getter" true).isEmpty

/-- “Interfaces that support indexed properties must define an integer-typed attribute named *"length"*.” -/
def indexedInterfacesHaveALength (all : Fragments) : Bool := (interfaces all).all fun name =>
  !supportsIndexedProperties all (membersOfInterface all name) || (name :: inheritedBy all name).any fun one =>
    (membersOfInterface all one).any fun (_, member) => match member.kind with
      | .attribute type .. => member.identifier.is t%"length" && match sortOf all type with | .numeric isInteger => isInteger | _ => false
      | _ => false

/-! ## Overloads (§2.5.8) -/

/-- An operation with the definition that it stands in. -/
structure Callable where
  part      : Part
  type      : Ty
  arguments : List Argument

/-- The operations of a thing with one identifier, regular or static, where there are several. -/
def overloads (group : List (Part × Member)) : List (List Callable) :=
  let of (static : Bool) (name : Text) : List Callable := group.filterMap fun (part, one) => match one.kind with
    | .operation type arguments _ own => if own == static && one.identifier.is name && !name.isEmpty then some ⟨part, type, arguments⟩ else none
    | _ => none
  [false, true].flatMap fun static => (names static [] group).filterMap fun name => match of static name with
    | one :: two :: more => some (one :: two :: more)
    | _ => none
where
  names (static : Bool) (seen : List Text) : List (Part × Member) → List Text
    | [] => seen
    | (_, one) :: more => match isOperation one && isStatic one == static && !one.identifier.among seen with
      | true => names static (one.identifier :: seen) more
      | false => names static seen more

/-- “A set of overloaded operations must either: contain no operations whose return type is a promise type; only contain operations whose return type is a
promise type.” -/
def overloadsAgreeOnPromises (all : Fragments) : Bool := (groups all).all fun group => (overloads group).all fun set =>
  let isPromise (one : Callable) : Bool := match sortOf all one.type with | .promise => true | _ => false
  set.all isPromise || !set.any isPromise

/-- “Operations must not be overloaded across interface, partial interface, interface mixin, and partial interface mixin definitions.” -/
def overloadsStandTogether (all : Fragments) : Bool := (groups all).all fun group => (overloads group).all fun set => match set with
  | first :: more => more.all fun one => Nat.beq one.part.number first.part.number
  | [] => true

/-- Everything that has an effective overload set with several callables: operations, constructors and legacy factory functions with one identifier. -/
def overloaded (all : Fragments) : List (List (List Argument)) :=
  (groups all).flatMap (fun group => (overloads group).map (·.map (·.arguments)) ++
    [group.filterMap fun (_, one) => match one.kind with | .constructor arguments => some arguments | _ => none]) ++
  (parts all).map fun part => (attributesNamed t%"LegacyFactoryFunction" part.extended).filterMap fun one => match one.form with
    | .named _ arguments => some arguments
    | _ => none

/-- The items of an effective overload set that have the same number of types, where there are several. -/
def bySize (items : List Item) : List (List Item) :=
  (List.range ((items.foldl (fun n one => Nat.max n one.types.length) 0) + 1)).filterMap fun size =>
    match items.filter fun one => Nat.beq one.types.length size with
    | one :: two :: more => some (one :: two :: more)
    | _ => none

def everyPair (holds : Item → Item → Bool) : List Item → Bool
  | [] => true
  | one :: more => more.all (holds one) && everyPair holds more

/-- “… there must be an index _i_ such that for each pair of items the types at index _i_ are distinguishable. The lowest such index is termed the
distinguishing argument index”. -/
def distinguishingIndex (all : Fragments) (items : List Item) : Option Nat :=
  (List.range (items.headD ⟨[], []⟩).types.length).find? fun i => everyPair (fun one other => match one.types[i]?, other.types[i]? with
    | some a, some b => areDistinguishable all (depth all a + depth all b) a b
    | _, _ => false) items

def overloadsCanBeToldApart (all : Fragments) : Bool := (overloaded all).all fun set =>
  (bySize (effectiveOverloadSet set)).all fun items => (distinguishingIndex all items).isSome

/-- “An effective overload set must not contain more than one item with the same type list size, where one item has a `bigint` argument at the distinguishing
argument index and another has a numeric type argument at the distinguishing argument index.” -/
def overloadsDoNotMixBigInts (all : Fragments) : Bool := (overloaded all).all fun set => (bySize (effectiveOverloadSet set)).all fun items =>
  match distinguishingIndex all items with
  | some i =>
    let sorts := items.filterMap fun one => one.types[i]?.map (sortOf all)
    !(sorts.any (fun | .bigint => true | _ => false) && sorts.any fun | .numeric _ => true | _ => false)
  | none => true

/-- “… for each index _j_, where _j_ is less than the distinguishing argument index …, the types at index _j_ in all of the items' type lists must be the same,
and the optionality values at index _j_ … must be the same.” -/
def overloadsAgreeBeforeTheIndex (all : Fragments) : Bool := (overloaded all).all fun set => (bySize (effectiveOverloadSet set)).all fun items =>
  match distinguishingIndex all items, items with
  | some i, first :: more => more.all fun one => (List.range i).all fun j => match first.types[j]?, one.types[j]?, first.optionality[j]?, one.optionality[j]? with
    | some a, some b, some x, some y => (a.resolve all).written.is (b.resolve all).written && x.is y
    | _, _, _, _ => false
  | _, _ => true

/-! ## Iterable, maplike and setlike declarations (§2.5.9 to §2.5.12) -/

inductive Collection where
  | iterable (isPair : Bool)
  | asyncIterable
  | maplike (readOnly : Bool)
  | setlike (readOnly : Bool)

def collections (group : List (Part × Member)) : List Collection := group.filterMap fun (_, one) => match one.kind with
  | .iterable key _ => some (.iterable key.isSome)
  | .asyncIterable .. => some .asyncIterable
  | .maplike _ _ readOnly => some (.maplike readOnly)
  | .setlike _ readOnly => some (.setlike readOnly)
  | _ => none

/-- “An interface must not have more than one” of these declarations, and neither may an interface that it inherits from. -/
def thereIsOneCollection (all : Fragments) : Bool := (interfaces all).all fun name =>
  Nat.ble ((name :: inheritedBy all name).flatMap fun one => collections (membersOfInterface all one)).length 1

/-- The names that a declaration takes, which no attribute, constant or regular operation of the interface or of one that it inherits from may have, and those that
only attributes and constants may not have, for a declaration that is not `readonly`. -/
def Collection.names : Collection → List Text × List Text
  | .iterable _ => ([t%"entries", t%"forEach", t%"keys", t%"values"], [])
  | .asyncIterable => ([t%"entries", t%"keys", t%"values"], [])
  | .maplike readOnly => ([t%"entries", t%"forEach", t%"get", t%"has", t%"keys", t%"size", t%"values"], if readOnly then [] else [t%"clear", t%"delete", t%"set"])
  | .setlike readOnly => ([t%"entries", t%"forEach", t%"has", t%"keys", t%"size", t%"values"], if readOnly then [] else [t%"add", t%"clear", t%"delete"])

def collectionsKeepTheirNames (all : Fragments) : Bool := (interfaces all).all fun name =>
  let every := (name :: inheritedBy all name).flatMap fun one => (membersOfInterface all one).map (·.2)
  (collections (membersOfInterface all name)).all fun one => every.all fun member =>
    !((isAttribute member || isConstant member || isOperation member && !isStatic member) && member.identifier.among one.names.1) &&
      !((isAttribute member || isConstant member) && member.identifier.among one.names.2)

/-- “A value iterator must only be declared on an interface that supports indexed properties. The value-type of the value iterator must be the same as the type
returned by the indexed property getter.” -/
def valueIteratorsAreIndexed (all : Fragments) : Bool := (groups all).all fun group => group.all fun (_, one) => match one.kind with
  | .iterable none value => group.any fun (_, other) => match other.kind with
    | .operation type arguments own _ => own.any (·.is t%"getter") && (type.resolve all).written.is (value.resolve all).written && match arguments with
      | first :: _ => (first.type.resolve all).written.is t%"unsigned long"
      | [] => false
    | _ => false
  | _ => true

/-- “A pair iterator must not be declared on an interface that supports indexed properties”, and a maplike or setlike interface and its inherited interfaces must not
have an indexed property getter. -/
def othersAreNotIndexed (all : Fragments) : Bool := (interfaces all).all fun name =>
  let own := membersOfInterface all name
  (collections own).all fun
    | .iterable true => !supportsIndexedProperties all own
    | .maplike _ | .setlike _ => (name :: inheritedBy all name).all fun one => !supportsIndexedProperties all (membersOfInterface all one)
    | _ => true

/-- “If given, an asynchronously iterable declaration's arguments (matching |ArgumentList|) must all be optional arguments.” -/
def asyncIterableArgumentsAreOptional (all : Fragments) : Bool := (members all).all fun (_, one) => match one.kind with
  | .asyncIterable _ _ arguments => arguments.all fun one => one.optional || one.variadic
  | _ => true

/-! ## Dictionaries, enumerations and typedefs (§2.7, §2.9, §2.11) -/

/-- “A dictionary must not be declared such that its inheritance hierarchy has a cycle.” “The identifier must identify a dictionary.” -/
def dictionariesInheritWithoutACycle (all : Fragments) : Bool := (dictionaries all).all fun one =>
  let up := inheritedByDictionary all one
  !one.among up && !hasCycle all up && up.all fun name => name.among (dictionaries all)

/-- The dictionaries that a type names, itself or in what it is made of, without those that their members name. -/
def dictionariesIn (all : Fragments) : (fuel : Nat) → Ty → List Text
  | 0, _ => []
  | fuel + 1, type => match sortOf all type with
    | .dictionary name => name :: inheritedByDictionary all name
    | .nullable of | .sequence of | .frozenArray of | .record _ of => dictionariesIn all fuel of
    | .union parts => parts.flatMap (dictionariesIn all fuel)
    | _ => []

/-- What some dictionaries include: them, and what the types of their members name, and so on. One that was `seen` adds nothing new, so `fuel` is the number of
all dictionaries. -/
def included (all : Fragments) : (fuel : Nat) → (seen next : List Text) → List Text
  | 0, seen, _ => seen
  | fuel + 1, seen, next => match next.filter fun one => !one.among seen with
    | [] => seen
    | new =>
      let more := new.flatMap fun one => (membersOfDictionary all one).flatMap fun field => dictionariesIn all (depth all field.type) field.type
      included all fuel (seen ++ new) more

/-- “A type includes a dictionary _D_ if at least one of the following is true: …” -/
def includesDictionary (all : Fragments) (dictionary : Text) (type : Ty) : Bool :=
  dictionary.among (included all (all.length + 1) [] (dictionariesIn all (depth all type) type))

/-- “The type of a dictionary member must not include the dictionary it appears on.” -/
def dictionariesDoNotIncludeThemselves (all : Fragments) : Bool := (dictionaries all).all fun name =>
  (membersOfDictionary all name).all fun field => !includesDictionary all name field.type

/-- “The identifier of a dictionary member must not be the same as that of another dictionary member defined on the dictionary or on that dictionary's inherited
dictionaries.” -/
def dictionaryMembersHaveTheirOwnNames (all : Fragments) : Bool := (dictionaries all).all fun name =>
  areDistinct ((name :: inheritedByDictionary all name).flatMap fun one => (membersOfDictionary all one).map (·.identifier))

/-- “The list of enumeration values must not include duplicates.” -/
def enumerationsHaveNoDuplicates (all : Fragments) : Bool := all.all fun | .enumeration _ values _ => areDistinct values | _ => true

/-- “The |Type| must not be the identifier of the same or another typedef.” -/
def typedefsNameNoTypedef (all : Fragments) : Bool := all.all fun
  | .typedef _ (.named name _) _ => match meaningOf all name with | some (.typedef _) => false | _ => true
  | _ => true

/-! ## Types (§2.13) -/

/-- An identifier that is written as a type identifies an interface, an enumeration, a callback function, a callback interface, a typedef or a dictionary. -/
def typesAreDefined (all : Fragments) : Bool := (types all).all fun type => match sortOf all type with | .unknown => false | _ => true

/-- “The inner type must not be: `any`, a promise type, an observable array type, another nullable type, or a union type that itself includes a nullable type or has a
dictionary type as one of its flattened member types.” (§2.13.24) And of arguments and dictionary members: “its inner type must not be a dictionary type”. -/
def nullableTypesHaveAnInnerType (all : Fragments) : Bool :=
  let ofValues := (argumentLists all).flatMap (·.map (·.type)) ++ (dictionaryParts all).flatMap fun part => part.members.map (·.type)
  (types all).all (fun type => match sortOf all type with
    | .nullable inner => match sortOf all inner with
      | .any | .promise | .observableArray _ | .nullable _ => false
      | .union _ => !includesNullable all (depth all inner) inner && (dictionariesOf all inner).isEmpty
      | _ => true
    | _ => true) && ofValues.all fun type => match sortOf all type with
      | .nullable inner => match sortOf all inner with | .dictionary _ => false | _ => true
      | _ => true

/-- “`undefined` must not be used as the type of an argument in any circumstance …, or as the type of a dictionary member, whether directly or in a union.” -/
def noValueIsUndefined (all : Fragments) : Bool :=
  let hasNone (type : Ty) : Bool := match sortOf all (innermost all type) with
    | .undefined => false
    | .union parts => !(flattened all (depth all type) parts).any fun one => match sortOf all one with | .undefined => true | _ => false
    | _ => true
  (argumentLists all).all (fun list => list.all fun one => hasNone one.type) &&
    (dictionaryParts all).all fun part => part.members.all fun one => hasNone one.type

/-- “The `any` type must not be used as a union member type.” “The number of nullable member types of a union type must be 0 or 1, and if it is 1 then the union type
must also not have a dictionary type in its flattened member types.” “Each pair of flattened member types in a union type, _T_ and _U_, must be distinguishable.” -/
def unionsAreRight (all : Fragments) : Bool := (types all).all fun type => match sortOf all type with
  | .union parts =>
    let deep := depth all type
    let flat := flattened all deep parts
    let nullable := nullableMembers all deep parts
    let isAny (one : Ty) : Bool := match sortOf all one with | .any => true | _ => false
    !(parts ++ flat).any isAny && Nat.ble nullable 1 && (Nat.beq nullable 0 || (dictionariesOf all type).isEmpty) && pairs flat
  | _ => true
where
  pairs : List Ty → Bool
    | [] => true
    | one :: more => more.all (fun other => areDistinguishable all (depth all one + depth all other) one other) && pairs more

/-- Where a type can be a frozen or an observable array: it is the type of an attribute, or that with `?`. “Frozen array types must only be used as the type of regular
attributes or static attributes defined on an interface.” “Observable array types must only be used as the type of regular attributes defined on an interface.” “The
parameterized type _T_ must not be a dictionary type, sequence type, record type, or observable array type.” (§2.13.35, §2.13.36) -/
def arraysAreOfAttributes (all : Fragments) : Bool :=
  let isFrozen (type : Ty) : Bool := match sortOf all type with | .frozenArray _ => true | _ => false
  let isObservable (type : Ty) : Bool := match sortOf all type with | .observableArray _ => true | _ => false
  let isArray (type : Ty) : Bool := type.inside.any fun one => isFrozen one || isObservable one
  all.all fun
    | .holder part => part.members.all fun one => match one.kind with
      | .attribute type _ _ _ static => match sortOf all type with
        | .observableArray of => !static && part.kind != .namespace && !isArray of && match sortOf all of with
          | .dictionary _ | .sequence _ | .record .. => false
          | _ => true
        | .frozenArray of => !isArray of
        | .nullable inner => match sortOf all inner with | .frozenArray of => !isArray of | _ => !isArray inner
        | _ => !isArray type
      | kind => !(MemberKind.types kind).any isArray
    | .typedef .. => true
    | one => !(Definition.types one).any isArray

end Web.Idl.Rules
