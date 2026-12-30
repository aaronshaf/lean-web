import Web.Idl.Fragment

/-!
# What some fragments declare together

“The set of IDL fragments that an implementation supports is not ordered” (Web IDL §2), so everything here looks through all of them: the whole of an
interface with its partial definitions and its mixins, what an identifier stands for, and the types with their typedefs resolved.
-/

namespace Web.Idl

/-- All definitions of the fragments that an implementation supports. -/
abbrev Fragments := List Definition

def Text.among (x : Text) (all : List Text) : Bool := all.any (Text.is x)

def areDistinct : List Text → Bool
  | [] => true
  | x :: xs => !x.among xs && areDistinct xs

/-- The extended attributes with this name. -/
def attributesNamed (name : Text) (all : List Extended) : List Extended := all.filter fun one => Text.is one.name name

def has (name : Text) (all : List Extended) : Bool := all.any fun one => Text.is one.name name

/-! ## Interfaces, mixins, callback interfaces and namespaces -/

def parts (all : Fragments) : List Part := numbered 0 all
where
  numbered (n : Nat) : Fragments → List Part
    | [] => []
    | .holder part :: more => { part with number := n } :: numbered (n + 1) more
    | _ :: more => numbered n more

def dictionaryParts (all : Fragments) : List DictionaryPart := all.filterMap fun | .dictionary part => some part | _ => none

/-- The definitions of one thing that has members, the partial ones among them: “All of the members that appear on each of the partial interfaces are
considered to be members of the interface itself.” (§2.2) -/
def partsOf (all : Fragments) (kind : Holder) (name : Text) : List Part :=
  (parts all).filter fun part => part.kind == kind && part.identifier.is name

/-- Whether something has a definition that is not partial. -/
def isDefined (all : Fragments) (kind : Holder) (name : Text) : Bool := (partsOf all kind name).any fun part => !part.isPartial

/-- The mixins that an interface includes, in the order of the statements (§2.3). -/
def mixinsOf (all : Fragments) (interface : Text) : List Text :=
  all.filterMap fun | .includes i mixin _ => if i.is interface then some mixin else none | _ => none

/-- Each member with the definition that it stands in. -/
def membersIn (all : List Part) : List (Part × Member) := all.flatMap fun part => part.members.map fun member => (part, member)

/-- The members of an interface: its own, and those of the mixins that it includes, “as if a copy of each member had been made” (§2.3). -/
def membersOfInterface (all : Fragments) (name : Text) : List (Part × Member) :=
  membersIn (partsOf all .interface name) ++ (mixinsOf all name).flatMap fun mixin => membersIn (partsOf all .mixin mixin)

/-- The interfaces that include a mixin: “The host interfaces of _mI_, _mJ_, and _mK_, are _I_, _J_, and _K_ respectively.” (§2.3) -/
def hostsOf (all : Fragments) (mixin : Text) : List Text :=
  all.filterMap fun | .includes interface m _ => if m.is mixin then some interface else none | _ => none

/-- What an interface inherits from: “If the identifier of the interface is followed by a U+003A (:) and an identifier, then that identifier identifies
the inherited interface.” (§2.2) -/
def parentOf (all : Fragments) (name : Text) : Option Text := (partsOf all .interface name).findSome? (·.inherits)

/-- What a dictionary inherits from (§2.7). -/
def parentOfDictionary (all : Fragments) (name : Text) : Option Text :=
  (dictionaryParts all).findSome? fun part => if part.identifier.is name then part.inherits else none

/-- What comes above a name, the nearest first. With a cycle there is always one more, so the list has `fuel` names. -/
def above (parent : Text → Option Text) : (fuel : Nat) → Text → List Text
  | 0, _ => []
  | fuel + 1, name => match parent name with
    | some up => up :: above parent fuel up
    | none => []

/-- The inherited interfaces of an interface (§2.2). -/
def inheritedBy (all : Fragments) (name : Text) : List Text := above (parentOf all) all.length name

/-- The inherited dictionaries of a dictionary (§2.7). -/
def inheritedByDictionary (all : Fragments) (name : Text) : List Text := above (parentOfDictionary all) all.length name

/-- The members of a dictionary itself, in all of its definitions. -/
def membersOfDictionary (all : Fragments) (name : Text) : List DictionaryMember :=
  (dictionaryParts all).flatMap fun part => if part.identifier.is name then part.members else []

/-! ## Types -/

/-- What an identifier can stand for as a type. Interface mixins and namespaces “do not create types” (§2.3, §2.6). -/
inductive Meant where
  | interface
  | callbackInterface
  | dictionary
  | enumeration (values : List Text)
  | callbackFunction (extended : List Extended)
  | typedef (type : Ty)

def meaningOf (all : Fragments) (name : Text) : Option Meant := all.findSome? fun
  | .holder part => match part.isPartial, part.identifier.is name, part.kind with
    | false, true, .interface => some .interface
    | false, true, .callbackInterface => some .callbackInterface
    | _, _, _ => none
  | .dictionary part => if !part.isPartial && part.identifier.is name then some .dictionary else none
  | .enumeration identifier values _ => if identifier.is name then some (.enumeration values) else none
  | .callbackFunction identifier _ _ extended => if identifier.is name then some (.callbackFunction extended) else none
  | .typedef identifier type _ => if identifier.is name then some (.typedef type) else none
  | .includes .. => none

def Ty.annotations : Ty → List Extended
  | .plain _ a | .named _ a | .nullable _ a | .union _ a | .generic _ _ a => a

/-- The type with some more extended attributes: an annotated type (§2.13.33). -/
def Ty.annotated (more : List Extended) : Ty → Ty
  | .plain words a => .plain words (more ++ a)
  | .named name a => .named name (more ++ a)
  | .nullable inner a => .nullable inner (more ++ a)
  | .union members a => .union members (more ++ a)
  | .generic word arguments a => .generic word arguments (more ++ a)

/-- “after resolving typedefs”: the type that a typedef gives a name, with the extended attributes of both. -/
def resolved (all : Fragments) : (fuel : Nat) → Ty → Ty
  | 0, type => type
  | fuel + 1, type => match type with
    | .named name a => match meaningOf all name with
      | some (.typedef meant) => resolved all fuel (meant.annotated a)
      | _ => type
    | _ => type

def Ty.resolve (all : Fragments) (type : Ty) : Ty := resolved all all.length type

/-- The words of a type as it is written, without its extended attributes. Two types are the same if they are written alike when their typedefs are
resolved. -/
def Ty.written : Ty → Text
  | .plain words _ => words
  | .named name _ => name
  | .nullable inner _ => inner.written ++ t%"?"
  | .union members _ => t%"(" ++ listed t%" or " members ++ t%")"
  | .generic word arguments _ => word ++ t%"<" ++ listed t%", " arguments ++ t%">"
where
  listed (between : Text) : List Ty → Text
    | [] => []
    | [one] => one.written
    | one :: more => one.written ++ between ++ listed between more

/-- The types that a type is made of, and itself. -/
def Ty.inside : Ty → List Ty
  | type@(.plain ..) | type@(.named ..) => [type]
  | type@(.nullable inner _) => type :: inner.inside
  | type@(.union members _) => type :: each members
  | type@(.generic _ arguments _) => type :: each arguments
where
  each : List Ty → List Ty
    | [] => []
    | one :: more => one.inside ++ each more

def integerTypes : List Text :=
  [t%"byte", t%"octet", t%"short", t%"unsigned short", t%"long", t%"unsigned long", t%"long long", t%"unsigned long long"]

def floatingTypes : List Text := [t%"float", t%"unrestricted float", t%"double", t%"unrestricted double"]

def bufferTypes : List Text := [t%"ArrayBuffer", t%"SharedArrayBuffer"]

/-- “The typed array types are …” (§2.13.34) -/
def typedArrayTypes : List Text :=
  [t%"Int8Array", t%"Int16Array", t%"Int32Array", t%"Uint8Array", t%"Uint16Array", t%"Uint32Array", t%"Uint8ClampedArray", t%"BigInt64Array",
   t%"BigUint64Array", t%"Float16Array", t%"Float32Array", t%"Float64Array"]

def bufferViewTypes : List Text := t%"DataView" :: typedArrayTypes

/-- What kind of type one is, once its typedefs are resolved and its extended attributes are taken away. -/
inductive Sort_ where
  | undefined
  | any
  | boolean
  | numeric (isInteger : Bool)
  | bigint
  | string
  | object
  | symbol
  | buffer (isView : Bool)
  | interface (name : Text)
  | callbackInterface
  | callbackFunction (treatsNonObjectAsNull : Bool)
  | dictionary (name : Text)
  | enumeration (values : List Text)
  | sequence (of : Ty)
  | asyncSequence
  | record (key value : Ty)
  | promise
  | frozenArray (of : Ty)
  | observableArray (of : Ty)
  | nullable (inner : Ty)
  | union (members : List Ty)
  /-- an identifier that identifies no type -/
  | unknown

def sortOf (all : Fragments) (type : Ty) : Sort_ :=
  match type.resolve all with
  | .plain words _ =>
    if words.is t%"undefined" then .undefined
    else if words.is t%"any" then .any
    else if words.is t%"boolean" then .boolean
    else if words.among integerTypes then .numeric true
    else if words.among floatingTypes then .numeric false
    else if words.is t%"bigint" then .bigint
    else if words.among [t%"DOMString", t%"USVString", t%"ByteString"] then .string
    else if words.is t%"object" then .object
    else if words.is t%"symbol" then .symbol
    else if words.among bufferTypes then .buffer false
    else if words.among bufferViewTypes then .buffer true
    else .unknown
  | .named name _ => match meaningOf all name with
    | some .interface => .interface name
    | some .callbackInterface => .callbackInterface
    | some .dictionary => .dictionary name
    | some (.enumeration values) => .enumeration values
    | some (.callbackFunction extended) => .callbackFunction (has t%"LegacyTreatNonObjectAsNull" extended)
    | some (.typedef _) | none => .unknown
  | .nullable inner _ => .nullable inner
  | .union members _ => .union members
  | .generic word arguments _ => match arguments with
    | [key, value] => .record key value
    | one :: _ =>
      if word.is t%"sequence" then .sequence one
      else if word.is t%"async_sequence" then .asyncSequence
      else if word.is t%"Promise" then .promise
      else if word.is t%"FrozenArray" then .frozenArray one
      else if word.is t%"ObservableArray" then .observableArray one
      else .unknown
    | [] => .unknown

/-- “A type includes a nullable type if: …” (§2.13.32) -/
def includesNullable (all : Fragments) : (fuel : Nat) → Ty → Bool
  | 0, _ => false
  | fuel + 1, type => match sortOf all type with
    | .nullable _ => true
    | .union members => members.any (includesNullable all fuel)
    | _ => false

/-- “The number of nullable member types of a union type” (§2.13.32) -/
def nullableMembers (all : Fragments) : (fuel : Nat) → List Ty → Nat
  | 0, _ => 0
  | _, [] => 0
  | fuel + 1, one :: more =>
    let own := match sortOf all one with
      | .nullable inner => 1 + match sortOf all inner with
        | .union members => nullableMembers all fuel members
        | _ => 0
      | .union members => nullableMembers all fuel members
      | _ => 0
    own + nullableMembers all fuel more

/-- “The flattened member types of a union type” (§2.13.32) -/
def flattened (all : Fragments) : (fuel : Nat) → List Ty → List Ty
  | 0, _ => []
  | _, [] => []
  | fuel + 1, one :: more =>
    let one := match sortOf all one with
      | .nullable inner => inner
      | _ => one
    (match sortOf all one with
      | .union members => flattened all fuel members
      | _ => [one]) ++ flattened all fuel more

/-- How deep the types of some fragments can be: enough fuel for the functions above. -/
def depth (all : Fragments) (type : Ty) : Nat := type.written.length + 100 * (all.length + 1)

/-- Whether a type has a dictionary type as itself or as one of its flattened member types; the names of these dictionaries. -/
def dictionariesOf (all : Fragments) (type : Ty) : List Text :=
  let types := match sortOf all type with
    | .union members => flattened all (depth all type) members
    | _ => [type]
  types.filterMap fun one => match sortOf all one with
    | .dictionary name => some name
    | _ => none

/-! ## Which types are distinguishable (§2.5.8) -/

/-- The rows and the columns of the table, in its order. -/
def category (all : Fragments) (type : Ty) : Option Nat :=
  match sortOf all type with
  | .undefined => some 0
  | .boolean => some 1
  | .numeric _ => some 2
  | .bigint => some 3
  | .string | .enumeration _ => some 4
  | .object => some 5
  | .symbol => some 6
  | .interface _ | .buffer _ => some 7
  | .callbackFunction _ => some 8
  | .dictionary _ | .record .. | .callbackInterface => some 9
  | .asyncSequence => some 10
  | .sequence _ | .frozenArray _ => some 11
  | .any | .promise | .observableArray _ | .nullable _ | .union _ | .unknown => none

/-- What the table has for two categories: nothing, a mark, or a letter. -/
inductive Entry where
  | no
  | yes
  | a
  | b
  | c
  | d

open Entry in
def table : List (List Entry) := [
  [no, yes, yes, yes, yes, yes, yes, yes, yes, no, yes, yes],
  [no, no, yes, yes, yes, yes, yes, yes, yes, yes, yes, yes],
  [no, no, no, b, yes, yes, yes, yes, yes, yes, yes, yes],
  [no, no, no, no, yes, yes, yes, yes, yes, yes, yes, yes],
  [no, no, no, no, no, yes, yes, yes, yes, yes, d, yes],
  [no, no, no, no, no, no, yes, no, no, no, no, no],
  [no, no, no, no, no, no, no, yes, yes, yes, yes, yes],
  [no, no, no, no, no, no, no, a, yes, yes, yes, yes],
  [no, no, no, no, no, no, no, no, no, c, yes, yes],
  [no, no, no, no, no, no, no, no, no, no, yes, yes],
  [no, no, no, no, no, no, no, no, no, no, no, no],
  [no, no, no, no, no, no, no, no, no, no, no, no]]

/-- “The two identified interface-like types are not the same, and no single platform object implements both interface-like types.” An object that
implements an interface implements those that it inherits from too, and no others. -/
def implementNoCommonObject (all : Fragments) (one other : Ty) : Bool :=
  match sortOf all one, sortOf all other with
  | .interface a, .interface b => !a.is b && !a.among (inheritedBy all b) && !b.among (inheritedBy all a)
  | .buffer _, .buffer _ => !(one.resolve all).written.is (other.resolve all).written
  | _, _ => true

/-- A type without a nullable type around it. -/
def innermost (all : Fragments) (type : Ty) : Ty := match sortOf all type with
  | .nullable inner => inner
  | _ => type

def areDistinguishable (all : Fragments) : (fuel : Nat) → (one other : Ty) → Bool
  | 0, _, _ => false
  | fuel + 1, one, other =>
    let deep := depth all one + depth all other
    let isNullable := includesNullable all deep one
    let isOtherNullable := includesNullable all deep other
    if isNullable && (isOtherNullable || !(dictionariesOf all other).isEmpty) || isOtherNullable && !(dictionariesOf all one).isEmpty then false
    else match sortOf all (innermost all one), sortOf all (innermost all other) with
      | .union members, _ => members.all fun member => areDistinguishable all fuel member other
      | _, .union members => members.all fun member => areDistinguishable all fuel one member
      | first, second =>
        let entry (i j : Nat) : Entry := ((table[i]?).bind (·[j]?)).getD .no
        let isMet : Entry → Bool
          | .no => false
          | .yes | .b | .d => true
          | .a => implementNoCommonObject all (innermost all one) (innermost all other)
          | .c => match first, second with
            | .callbackFunction true, _ | _, .callbackFunction true => false
            | _, _ => true
        match category all (innermost all one), category all (innermost all other) with
        | some i, some j => isMet (entry i j) || !Nat.beq i j && isMet (entry j i)
        | _, _ => false

/-! ## The effective overload set (§2.5.8) -/

/-- “The items of an effective overload set are tuples of the form (callable, type list, optionality list)”; the callables are the operations with one
identifier, and only their arguments matter here. -/
structure Item where
  types       : List Ty
  /-- *"required"*, *"optional"* or *"variadic"* -/
  optionality : List Text

def isVariadic (arguments : List Argument) : Bool := arguments.any (·.variadic)

/-- What one operation adds to the set, where no operation takes more than `most` arguments. -/
def itemsOf (most : Nat) (arguments : List Argument) : List Item :=
  let types := arguments.map (·.type)
  let optionality := arguments.map fun one => if one.variadic then t%"variadic" else if one.optional then t%"optional" else t%"required"
  let longer := match isVariadic arguments, types.getLast? with
    | true, some last => (List.range (most - types.length)).map fun i =>
        ⟨types ++ List.replicate (i + 1) last, optionality ++ List.replicate (i + 1) t%"variadic"⟩
    | _, _ => []
  let omitted := (arguments.reverse.takeWhile fun one => one.optional || one.variadic).length
  let shorter := (List.range omitted).map fun i =>
    ⟨types.take (types.length - 1 - i), optionality.take (types.length - 1 - i)⟩
  ⟨types, optionality⟩ :: longer ++ shorter

def effectiveOverloadSet (all : List (List Argument)) : List Item :=
  let most := all.foldl (fun most one => Nat.max most one.length) 0
  all.flatMap (itemsOf most)

end Web.Idl
