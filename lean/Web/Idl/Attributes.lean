import Web.Idl.Collections

/-!
# What a set of IDL fragments has to satisfy: extended attributes

Web IDL §2.14, §3.3 and §3.4. What the text says of nearly every extended attribute is the same: which form it takes, what it can stand on, and
which others can not stand beside it. `known` has these in a row for each, and what is said of one only has a definition of its own.
-/

namespace Web.Idl.Rules

open Ecma

/-! ## Where extended attributes stand -/

/-- What an extended attribute is on. -/
inductive Place where
  | holder (part : Part)
  | member (part : Part) (one : Member)
  | dictionary (part : DictionaryPart)
  | field (one : DictionaryMember)
  | argument (one : Argument)
  | callbackFunction
  | type (isReadOnly : Bool) (one : Ty)
  | enumeration
  | typedef
  | includes

/-- Every place with the extended attributes there. On an argument and on a dictionary member those that are applicable to types belong to the type
(§2.13.33), and they are looked at there. -/
def places (all : Fragments) : List (Place × List Extended) := all.flatMap fun
  | .holder part => (.holder part, part.extended) :: part.members.flatMap fun one =>
      let isReadOnly := match one.kind with | .attribute _ readOnly .. => readOnly | _ => false
      (.member part one, one.extended) :: arguments (ofMember one) ++ ofTypes isReadOnly (MemberKind.types one.kind)
  | .dictionary part => (.dictionary part, part.extended) :: part.members.flatMap fun one =>
      (.field one, one.extended) :: ofTypes false [one.type.annotated (typeOnes one.extended)]
  | .callbackFunction _ returns list extended => (.callbackFunction, extended) :: arguments list ++ ofTypes false [returns]
  | .enumeration _ _ extended => [(.enumeration, extended)]
  | .typedef _ type extended => (.typedef, extended) :: ofTypes false [type.annotated extended]
  | .includes _ _ extended => [(.includes, extended)]
where
  applicable : List Text := [t%"AllowResizable", t%"AllowShared", t%"Clamp", t%"EnforceRange", t%"LegacyNullToEmptyString"]
  typeOnes (extended : List Extended) : List Extended := extended.filter fun one => one.name.among applicable
  ofTypes (isReadOnly : Bool) (list : List Ty) : List (Place × List Extended) :=
    (list.flatMap Ty.inside).filterMap fun one => match one.annotations with
      | [] => none
      | extended => some (.type isReadOnly one, extended)
  ofMember (one : Member) : List Argument := match one.kind with
    | .operation _ list .. | .constructor list | .asyncIterable _ _ list => list
    | _ => []
  arguments (list : List Argument) : List (Place × List Extended) := list.flatMap fun one =>
    (.argument one, one.extended) :: ofTypes false [one.type.annotated (typeOnes one.extended)]

/-! ## Which form each takes, and what it can stand on -/

def takesNothing : Form → Bool | .noArguments => true | _ => false
def takesAnIdentifier : Form → Bool | .identifier _ => true | _ => false
def takesIdentifiers : Form → Bool | .identifier _ | .identifiers _ => true | _ => false
def takesAName : Form → Bool | .named .. => true | _ => false

def isInterface : Place → Bool | .holder part => part.kind == .interface | _ => false
def isWholeInterface : Place → Bool | .holder part => part.kind == .interface && !part.isPartial | _ => false

/-- An interface, a partial interface, an interface mixin, a partial one, a callback interface, a namespace, a partial one, or a member of these. -/
def isExposable : Place → Bool
  | .holder part => part.kind != .callbackInterface || !part.isPartial
  | .member part _ => part.kind != .callbackInterface
  | _ => false

/-- A read only attribute of anything that has members, a namespace among them. -/
def isReadOnlyAttribute : Place → Bool
  | .member _ one => match one.kind with | .attribute _ isReadOnly .. => isReadOnly | _ => false
  | _ => false

def isAttributeThere (static readOnly : Bool → Bool) : Place → Bool
  | .member part one => part.kind != .namespace && match one.kind with
    | .attribute _ isReadOnly _ _ isStatic => static isStatic && readOnly isReadOnly
    | _ => false
  | _ => false

def isRegularOperation : Place → Bool
  | .member _ one => match one.kind with | .operation _ _ _ static => !static | _ => false
  | _ => false

/-- An extended attribute of Web IDL. -/
structure Known where
  name  : Text
  form  : Form → Bool
  place : Place → Bool
  /-- those that can not stand beside it -/
  alone : List Text := []

/-- The extended attributes that Web IDL defines (§3.3, §3.4), each with what its section requires. -/
def known : List Known := [
  ⟨t%"CrossOriginIsolated", takesNothing, isExposable, []⟩,
  ⟨t%"Default", takesNothing, isRegularOperation, []⟩,
  ⟨t%"Exposed", (fun | .identifier _ | .identifiers _ | .wildcard => true | _ => false), isExposable, []⟩,
  ⟨t%"Global", takesIdentifiers, isInterface, [t%"LegacyOverrideBuiltIns", t%"LegacyFactoryFunction"]⟩,
  ⟨t%"NewObject", takesNothing, (fun | .member _ one => isOperation one | _ => false), []⟩,
  ⟨t%"PutForwards", takesAnIdentifier, isAttributeThere (!·) id, [t%"LegacyLenientSetter", t%"Replaceable"]⟩,
  ⟨t%"Replaceable", takesNothing, isAttributeThere (!·) id, [t%"LegacyLenientSetter", t%"PutForwards"]⟩,
  ⟨t%"SameObject", takesNothing, isReadOnlyAttribute, []⟩,
  ⟨t%"SecureContext", takesNothing, isExposable, [t%"CrossOriginIsolated"]⟩,
  ⟨t%"Unscopable", takesNothing, (fun one => isAttributeThere (!·) (fun _ => true) one || isRegularOperation one), []⟩,
  ⟨t%"LegacyFactoryFunction", takesAName, isWholeInterface, [t%"Global"]⟩,
  ⟨t%"LegacyLenientSetter", takesNothing, isAttributeThere (!·) id, [t%"PutForwards", t%"Replaceable"]⟩,
  ⟨t%"LegacyLenientThis", takesNothing, isAttributeThere (!·) (fun _ => true), []⟩,
  ⟨t%"LegacyNamespace", takesAnIdentifier, isWholeInterface, [t%"LegacyNoInterfaceObject"]⟩,
  ⟨t%"LegacyNoInterfaceObject", takesNothing, isWholeInterface, [t%"LegacyNamespace"]⟩,
  ⟨t%"LegacyOverrideBuiltIns", takesNothing, isInterface, [t%"Global"]⟩,
  ⟨t%"LegacyTreatNonObjectAsNull", takesNothing, (fun | .callbackFunction => true | _ => false), []⟩,
  ⟨t%"LegacyUnenumerableNamedProperties", takesNothing, isWholeInterface, []⟩,
  ⟨t%"LegacyUnforgeable", takesNothing, (fun one => isAttributeThere (!·) (fun _ => true) one || isRegularOperation one), []⟩,
  ⟨t%"LegacyWindowAlias", takesIdentifiers, isWholeInterface, [t%"LegacyNoInterfaceObject", t%"LegacyNamespace"]⟩]

/-- “The [`Replaceable`] extended attribute must take no arguments”, “must take an identifier”, and so on for each. -/
def attributesHaveTheirForm (all : Fragments) : Bool := (places all).all fun (_, extended) => extended.all fun one =>
  known.all fun row => !one.name.is row.name || row.form one.form

/-- “The [`Unscopable`] extended attribute must not appear on anything other than a regular attribute or regular operation”, and so on for each. -/
def attributesStandWhereTheyCan (all : Fragments) : Bool := (places all).all fun (place, extended) => extended.all fun one =>
  known.all fun row => !one.name.is row.name || row.place place

/-- “The [`LegacyNamespace`] and [`LegacyNoInterfaceObject`] extended attributes must not be specified on the same interface”, and so on for each. -/
def attributesStandApart (all : Fragments) : Bool := (places all).all fun (_, extended) =>
  known.all fun row => !has row.name extended || !row.alone.any fun other => has other extended

/-! ## Extended attributes of types (§2.13.33, §3.3.1, §3.3.2, §3.3.3, §3.3.6, §3.4.6) -/

/-- “… the extended attributes associated with it must only contain extended attributes that are applicable to types.” `[Clamp]` and `[EnforceRange]` are for integer
types, not both, and not in a read only attribute; `[AllowShared]` is for buffer view types, `[AllowResizable]` for buffer source types, and
`[LegacyNullToEmptyString]` for `DOMString` and `USVString`. All take no arguments. -/
def typesHaveTheirAttributes (all : Fragments) : Bool := (places all).all fun
  | (.type isReadOnly one, _) =>
    -- Those of a union are associated with each of its member types.
    let types := match sortOf all (innermost all one) with | .union parts => flattened all (depth all one) parts | _ => [innermost all one]
    let extended := (one.resolve all).annotations
    let onEach (name : Text) (holds : Ty → Bool) : Bool := !has name extended || types.all holds
    let isInteger (type : Ty) : Bool := match sortOf all type with | .numeric isInteger => isInteger | _ => false
    extended.all (fun one => one.name.among places.applicable && takesNothing one.form) &&
      !(has t%"Clamp" extended && has t%"EnforceRange" extended) &&
      !(isReadOnly && (has t%"Clamp" extended || has t%"EnforceRange" extended)) &&
      onEach t%"Clamp" isInteger && onEach t%"EnforceRange" isInteger &&
      onEach t%"AllowShared" (fun type => match sortOf all type with | .buffer isView => isView | _ => false) &&
      onEach t%"AllowResizable" (fun type => match sortOf all type with | .buffer _ => true | _ => false) &&
      onEach t%"LegacyNullToEmptyString" fun type => (type.resolve all).written.among [t%"DOMString", t%"USVString"]
  | _ => true

/-! ## Where something is exposed (§3.3.7) -/

/-- An own exposure set: some global names, or `*`. -/
inductive Exposure where
  | everywhere
  | on (names : List Text)

def ownExposure (extended : List Extended) : Option Exposure := (attributesNamed t%"Exposed" extended).head?.bind fun one => match one.form with
  | .identifier name => some (.on [name])
  | .identifiers names => some (.on names)
  | .wildcard => some .everywhere
  | _ => none

/-- Whether one set is a subset of another; nothing is said where one of them is not there. -/
def isWithin : Option Exposure → Option Exposure → Bool
  | none, _ | _, none | _, some .everywhere => true
  | some .everywhere, some (.on _) => false
  | some (.on names), some (.on others) => names.all (·.among others)

/-- The own exposure set of the definition that is not partial. -/
def exposureOf (all : Fragments) (kind : Holder) (name : Text) : Option Exposure :=
  (partsOf all kind name).findSome? fun part => if part.isPartial then none else ownExposure part.extended

/-- The global names of all interfaces: “« the given identifier »” or “the identifier list” of [`Global`]. -/
def globalNames (all : Fragments) : List Text := (parts all).flatMap fun part => (attributesNamed t%"Global" part.extended).flatMap fun one => match one.form with
  | .identifier name => [name]
  | .identifiers names => names
  | _ => []

/-- “Each of the identifiers mentioned must be a global name of some interface and be unique.” -/
def exposedNamesAreGlobal (all : Fragments) : Bool := (places all).all fun (_, extended) => match ownExposure extended with
  | some (.on names) => areDistinct names && names.all (·.among (globalNames all))
  | _ => true

/-- “If [`Exposed`] appears on an overloaded operation, then it must appear identically on all overloads”, and [`CrossOriginIsolated`], [`SecureContext`] and
[`LegacyUnforgeable`] on all of them. -/
def overloadsHaveTheSameAttributes (all : Fragments) : Bool := (groups all).all fun group => group.all fun (_, one) => !isOperation one || one.identifier.isEmpty ||
  group.all fun (_, other) => !isNamedOperation (isStatic one) one.identifier other ||
    [t%"CrossOriginIsolated", t%"SecureContext", t%"LegacyUnforgeable"].all (fun name => has name one.extended == has name other.extended) &&
      isWithin (ownExposure one.extended) (ownExposure other.extended) && has t%"Exposed" one.extended == has t%"Exposed" other.extended

/-- The extended attributes of the definition that is not partial of what a part defines. -/
def whole (all : Fragments) (part : Part) : List Extended := (partsOf all part.kind part.identifier).flatMap fun one => if one.isPartial then [] else one.extended

/-- “The [`Exposed`] extended attribute must not be specified both on an interface member, interface mixin member, or namespace member, and on the partial interface,
partial interface mixin, or partial namespace definition the member is declared on.” [`CrossOriginIsolated`] and [`SecureContext`] must not be on “an interface member
and its interface or partial interface” either, whichever of its definitions has the member. -/
def membersDoNotRepeat (all : Fragments) : Bool := (members all).all fun (part, one) =>
  !(part.isPartial && has t%"Exposed" part.extended && has t%"Exposed" one.extended) &&
    [t%"CrossOriginIsolated", t%"SecureContext"].all fun name => !(has name one.extended && has name (whole all part ++ part.extended))

/-- “[`SecureContext`] must not be specified on a construct is that is conditionally exposed on [`CrossOriginIsolated`].” A member is that too when what it is a
member of is, and a member of a mixin when an interface that includes the mixin is (§3.3.8). -/
def isolatedIsSecure (all : Fragments) : Bool := (parts all).all fun part =>
  let isIsolated (extended : List Extended) : Bool := has t%"CrossOriginIsolated" extended
  let hosts := match part.kind with
    | .mixin => (hostsOf all part.identifier).any fun host => (partsOf all .interface host).any fun one => !one.isPartial && isIsolated one.extended
    | _ => false
  let isWithin := isIsolated (whole all part) || isIsolated part.extended || hosts
  !(has t%"SecureContext" part.extended && isWithin) && part.members.all fun one => !(has t%"SecureContext" one.extended && (isWithin || isIsolated one.extended))

/-- A partial definition is exposed within its whole one, a member within what it is a member of, and an interface within the one that it inherits from: “… must be a
subset of the exposure set of …” -/
def exposureIsWithin (all : Fragments) : Bool :=
  (parts all).all (fun part =>
    let own := ownExposure part.extended
    let whole := exposureOf all part.kind part.identifier
    (!part.isPartial || isWithin own whole) && part.members.all fun one => isWithin (ownExposure one.extended) (match own with | some set => some set | none => whole)) &&
  (interfaces all).all fun name => match parentOf all name with
    | some up => isWithin (exposureOf all .interface name) (exposureOf all .interface up)
    | none => true

/-- The extended attributes of an interface in all of its definitions. -/
def extendedOfInterface (all : Fragments) (name : Text) : List Extended := (partsOf all .interface name).flatMap (·.extended)

/-- “An interface without the [`SecureContext`] extended attribute must not inherit from another interface that does specify [`SecureContext`]”, and the same for
[`CrossOriginIsolated`]; “An interface that does not have the [`LegacyNoInterfaceObject`] extended attribute specified must not inherit from an interface that has” it. -/
def inheritingKeepsAttributes (all : Fragments) : Bool := (interfaces all).all fun name => match parentOf all name with
  | some up => [t%"SecureContext", t%"CrossOriginIsolated", t%"LegacyNoInterfaceObject"].all fun one =>
      !has one (extendedOfInterface all up) || has one (extendedOfInterface all name)
  | none => true

/-! ## Global interfaces (§3.3.8) -/

def isGlobal (all : Fragments) (name : Text) : Bool := has t%"Global" (extendedOfInterface all name)

def hasNamedGetter (all : Fragments) (group : List (Part × Member)) : Bool := !(specials all group t%"getter" false).isEmpty

/-- “If the [`Global`] extended attributes is used on an interface, then: The interface must not define a named property setter. The interface must not define indexed
property getters or setters. The interface must not define a constructor operation. The interface must not also be declared with the [`LegacyOverrideBuiltIns`] extended
attribute. The interface must not inherit from another interface with the [`LegacyOverrideBuiltIns`] extended attribute. Any other interface must not inherit from it.” -/
def globalInterfacesAreRight (all : Fragments) : Bool := (interfaces all).all fun name => !isGlobal all name ||
  let group := membersOfInterface all name
  (specials all group t%"setter" false).isEmpty && (specials all group t%"getter" true).isEmpty && (specials all group t%"setter" true).isEmpty &&
    !group.any (fun (_, one) => match one.kind with | .constructor _ => true | _ => false) &&
    (name :: inheritedBy all name).all (fun one => !has t%"LegacyOverrideBuiltIns" (extendedOfInterface all one)) &&
    (interfaces all).all fun other => !name.among (inheritedBy all other)

/-- “If an interface is declared with the [`Global`] extended attribute, then there must not be more than one member across the interface with the same identifier.” Overloads
of an operation are one member. -/
def globalMembersHaveTheirOwnNames (all : Fragments) : Bool := (interfaces all).all fun name => !isGlobal all name ||
  let named := (membersOfInterface all name).filterMap fun (_, one) => if one.identifier.isEmpty then none else some one
  named.all fun one => Nat.beq (named.filter fun other => other.identifier.is one.identifier).length 1 ||
    named.all fun other => !other.identifier.is one.identifier || isOperation other && isStatic other == isStatic one

/-- “If [`Global`] is specified on a partial interface definition, then that partial interface definition must be the part of the interface definition that defines the named
property getter”, and the same for [`LegacyOverrideBuiltIns`]. [`LegacyOverrideBuiltIns`] and [`LegacyUnenumerableNamedProperties`] “must not appear on an interface that
does not define a named property getter”. -/
def namedGettersAreThere (all : Fragments) : Bool := (parts all).all fun part =>
  let isHere := hasNamedGetter all (membersIn [part])
  let isThere := (part.identifier :: inheritedBy all part.identifier).any fun name => hasNamedGetter all (membersOfInterface all name)
  (!part.isPartial || !(has t%"Global" part.extended || has t%"LegacyOverrideBuiltIns" part.extended) || isHere) &&
    (!(has t%"LegacyOverrideBuiltIns" part.extended || has t%"LegacyUnenumerableNamedProperties" part.extended) || isThere)

/-- “If the [`LegacyUnenumerableNamedProperties`] extended attribute is specified on an interface, then it applies to all its derived interfaces and must not be specified on
any of them.” -/
def unenumerableIsSaidOnce (all : Fragments) : Bool := (interfaces all).all fun name =>
  !has t%"LegacyUnenumerableNamedProperties" (extendedOfInterface all name) ||
    (inheritedBy all name).all fun up => !has t%"LegacyUnenumerableNamedProperties" (extendedOfInterface all up)

/-! ## Those of members (§3.3.5, §3.3.9 to §3.3.12, §3.4.10, §3.7.7.1.1) -/

/-- “The [`Default`] extended attribute must not be used on anything other than a regular operation that has default method steps defined.” Only `toJSON` has some, and “the
operation must have the return type given in the third column”, which is `object` (§3.7.7.1.1). -/
def defaultStepsAreThere (all : Fragments) : Bool := (members all).all fun (_, one) => !has t%"Default" one.extended || one.identifier.is t%"toJSON" && match one.kind with
  | .operation type .. => (type.resolve all).written.is t%"object"
  | _ => false

/-- “The [`NewObject`] extended attribute must not be used on anything other than a regular or static operation whose return type is an interface type or a promise type.”
“The [`SameObject`] extended attribute must not be used on anything other than a read only attribute whose type is an interface type or `object`.” -/
def objectsAreNewOrTheSame (all : Fragments) : Bool := (members all).all fun (_, one) => match one.kind with
  | .operation type .. => !has t%"NewObject" one.extended || match sortOf all type with | .interface _ | .promise => true | _ => false
  | .attribute type .. => !has t%"SameObject" one.extended || match sortOf all type with | .interface _ | .object => true | _ => false
  | _ => true

/-- What an attribute with [`PutForwards`] forwards to: the attribute _B_ on the interface _J_ that is its type, whose identifier is the argument. -/
def forwardsTo (all : Fragments) (one : Member) : Option (Text × Member) := match one.kind, ((attributesNamed t%"PutForwards" one.extended).head?.map Extended.form : Option Form) with
  | .attribute type .., some (.identifier name) => match sortOf all (innermost all type) with
    | .interface target => (target :: inheritedBy all target).findSome? fun up => (membersOfInterface all up).findSome? fun (_, other) =>
        if isAttribute other && other.identifier.is name then some (up, other) else none
    | _ => none
  | _, _ => none

/-- “… then there must be another attribute _B_ declared on _J_ whose identifier is _N_.” “There must not exist a cycle in a chain of forwarded assignments.” -/
def assignmentsAreForwarded (all : Fragments) : Bool := (members all).all fun (_, one) => !has t%"PutForwards" one.extended || goesOn (members all).length one
where
  goesOn : Nat → Member → Bool
    | 0, _ => false
    | fuel + 1, one => match forwardsTo all one with
      | some (_, next) => !has t%"PutForwards" next.extended || goesOn fuel next
      | none => false

/-- “If an attribute or operation _X_ is unforgeable on an interface _A_, and _A_ is one of the inherited interfaces of another interface _B_, then _B_ must not have a regular
attribute or non-static operation with the same identifier as _X_.” -/
def unforgeableStaysAlone (all : Fragments) : Bool := (interfaces all).all fun name => (inheritedBy all name).all fun up =>
  (membersOfInterface all up).all fun (_, one) => !has t%"LegacyUnforgeable" one.extended || (membersOfInterface all name).all fun (_, other) =>
    !(isAttribute other || isOperation other) || isStatic other || !other.identifier.is one.identifier

/-! ## Names on the global object (§3.4.1, §3.4.4, §3.4.5, §3.4.11) -/

def identifiersOf : Form → List Text
  | .identifier name | .named name _ => [name]
  | .identifiers names => names
  | _ => []

/-- Every name of an interface object, of a legacy factory function and of a legacy window alias, each with the interface that it is of. Several factory functions of an
interface can share a name. -/
def globalProperties (all : Fragments) : List Text := (interfaces all).flatMap fun name =>
  let extended := extendedOfInterface all name
  let factories := (attributesNamed t%"LegacyFactoryFunction" extended).flatMap fun one => identifiersOf one.form
  (if has t%"LegacyNoInterfaceObject" extended then [] else [name]) ++ once factories ++
    (attributesNamed t%"LegacyWindowAlias" extended).flatMap fun one => identifiersOf one.form
where
  once : List Text → List Text
    | [] => []
    | one :: more => if one.among more then once more else one :: once more

/-- The identifiers of [`LegacyFactoryFunction`] and of [`LegacyWindowAlias`] “must not be the same as that used by” another one, “must not be the same as an identifier of an
interface that has an interface object, and must not be one of the reserved identifiers.” -/
def globalPropertiesHaveTheirOwnNames (all : Fragments) : Bool := areDistinct (globalProperties all) && !(globalProperties all).any isReserved

/-- “This identifier must be the identifier of a namespace definition.” -/
def namespacesOfInterfacesAreThere (all : Fragments) : Bool := (parts all).all fun part => (attributesNamed t%"LegacyNamespace" part.extended).all fun one =>
  (identifiersOf one.form).all (isDefined all .namespace)

/-- “The [`LegacyNoInterfaceObject`] extended attribute must not be specified on an interface that has any constructors or static operations defined on it.” -/
def interfacesWithoutAnObjectHaveNoStatics (all : Fragments) : Bool := (interfaces all).all fun name =>
  !has t%"LegacyNoInterfaceObject" (extendedOfInterface all name) || (membersOfInterface all name).all fun (_, one) => match one.kind with
    | .constructor _ => false
    | _ => !(isOperation one && isStatic one)

/-- “The [`LegacyWindowAlias`] extended attribute must not be specified on an interface that does not include the `Window` interface in its exposure set.” “An interface must not
have more than one [`LegacyWindowAlias`] extended attributes specified.” -/
def windowAliasesAreOnWindows (all : Fragments) : Bool := (interfaces all).all fun name =>
  match attributesNamed t%"LegacyWindowAlias" (extendedOfInterface all name) with
  | [] => true
  | [_] => isWithin (some (.on [t%"Window"])) (exposureOf all .interface name)
  | _ => false

/-! ## All of them -/

/-- “A set of IDL fragments is considered to be a conforming set of IDL fragments if, taken together, they satisfy all of the must-, required- and shall-level criteria in this
specification that apply to IDL fragments” (Conformance): each criterion by its name. -/
def criteria : List (Name × (Fragments → Bool)) := [
  (n%"definitionsHaveTheirOwnNames", definitionsHaveTheirOwnNames), (n%"noNameIsReserved", noNameIsReserved), (n%"toJSONIsAnOperation", toJSONIsAnOperation),
  (n%"partialsHaveTheirWhole", partialsHaveTheirWhole), (n%"interfacesInheritWithoutACycle", interfacesInheritWithoutACycle),
  (n%"interfacesAreExposed", interfacesAreExposed), (n%"namespacesAreExposed", namespacesAreExposed), (n%"includesNameBoth", includesNameBoth),
  (n%"callbackInterfacesHaveOneOperation", callbackInterfacesHaveOneOperation),
  (n%"callbackInterfacesWithConstantsAreExposed", callbackInterfacesWithConstantsAreExposed), (n%"valuesFitTheirTypes", valuesFitTheirTypes),
  (n%"constantsHaveTheirOwnNames", constantsHaveTheirOwnNames), (n%"constantsHavePrimitiveTypes", constantsHavePrimitiveTypes),
  (n%"attributesHaveTheirOwnNames", attributesHaveTheirOwnNames), (n%"attributesHaveNoValueTypes", attributesHaveNoValueTypes),
  (n%"promiseAttributesAreReadOnly", promiseAttributesAreReadOnly), (n%"inheritedGettersHaveTheSameType", inheritedGettersHaveTheSameType),
  (n%"operationsWithoutANameAreSpecial", operationsWithoutANameAreSpecial), (n%"operationsHaveTheirOwnNames", operationsHaveTheirOwnNames),
  (n%"argumentsHaveTheirOwnNames", argumentsHaveTheirOwnNames), (n%"onlyTheLastArgumentIsVariadic", onlyTheLastArgumentIsVariadic),
  (n%"dictionariesAtTheEndAreOptional", dictionariesAtTheEndAreOptional), (n%"toJSONReturnsAJSONType", toJSONReturnsAJSONType),
  (n%"thereIsOneStringifier", thereIsOneStringifier), (n%"stringifiersAreStrings", stringifiersAreStrings), (n%"specialsAreThereOnce", specialsAreThereOnce),
  (n%"settersHaveTheirGetter", settersHaveTheirGetter), (n%"specialsTakeWhatTheyMust", specialsTakeWhatTheyMust),
  (n%"indexedInterfacesHaveALength", indexedInterfacesHaveALength), (n%"overloadsAgreeOnPromises", overloadsAgreeOnPromises),
  (n%"overloadsStandTogether", overloadsStandTogether), (n%"overloadsCanBeToldApart", overloadsCanBeToldApart),
  (n%"overloadsDoNotMixBigInts", overloadsDoNotMixBigInts), (n%"overloadsAgreeBeforeTheIndex", overloadsAgreeBeforeTheIndex),
  (n%"thereIsOneCollection", thereIsOneCollection), (n%"collectionsKeepTheirNames", collectionsKeepTheirNames),
  (n%"valueIteratorsAreIndexed", valueIteratorsAreIndexed), (n%"othersAreNotIndexed", othersAreNotIndexed),
  (n%"asyncIterableArgumentsAreOptional", asyncIterableArgumentsAreOptional), (n%"dictionariesInheritWithoutACycle", dictionariesInheritWithoutACycle),
  (n%"dictionariesDoNotIncludeThemselves", dictionariesDoNotIncludeThemselves), (n%"dictionaryMembersHaveTheirOwnNames", dictionaryMembersHaveTheirOwnNames),
  (n%"enumerationsHaveNoDuplicates", enumerationsHaveNoDuplicates), (n%"typedefsNameNoTypedef", typedefsNameNoTypedef), (n%"typesAreDefined", typesAreDefined),
  (n%"nullableTypesHaveAnInnerType", nullableTypesHaveAnInnerType), (n%"noValueIsUndefined", noValueIsUndefined), (n%"unionsAreRight", unionsAreRight),
  (n%"arraysAreOfAttributes", arraysAreOfAttributes), (n%"attributesHaveTheirForm", attributesHaveTheirForm),
  (n%"attributesStandWhereTheyCan", attributesStandWhereTheyCan), (n%"attributesStandApart", attributesStandApart),
  (n%"typesHaveTheirAttributes", typesHaveTheirAttributes), (n%"exposedNamesAreGlobal", exposedNamesAreGlobal),
  (n%"overloadsHaveTheSameAttributes", overloadsHaveTheSameAttributes), (n%"membersDoNotRepeat", membersDoNotRepeat), (n%"isolatedIsSecure", isolatedIsSecure), (n%"exposureIsWithin", exposureIsWithin),
  (n%"inheritingKeepsAttributes", inheritingKeepsAttributes), (n%"globalInterfacesAreRight", globalInterfacesAreRight),
  (n%"globalMembersHaveTheirOwnNames", globalMembersHaveTheirOwnNames), (n%"namedGettersAreThere", namedGettersAreThere),
  (n%"unenumerableIsSaidOnce", unenumerableIsSaidOnce), (n%"defaultStepsAreThere", defaultStepsAreThere), (n%"objectsAreNewOrTheSame", objectsAreNewOrTheSame),
  (n%"assignmentsAreForwarded", assignmentsAreForwarded), (n%"unforgeableStaysAlone", unforgeableStaysAlone),
  (n%"globalPropertiesHaveTheirOwnNames", globalPropertiesHaveTheirOwnNames), (n%"namespacesOfInterfacesAreThere", namespacesOfInterfacesAreThere),
  (n%"interfacesWithoutAnObjectHaveNoStatics", interfacesWithoutAnObjectHaveNoStatics), (n%"windowAliasesAreOnWindows", windowAliasesAreOnWindows)]

/-- The criteria that some fragments do not satisfy. -/
def broken (all : Fragments) : List Name := criteria.filterMap fun (name, holds) => if holds all then none else some name

/-- “… a conforming set of IDL fragments …” (Conformance) -/
def isConforming (all : Fragments) : Bool := (broken all).isEmpty

end Web.Idl.Rules
