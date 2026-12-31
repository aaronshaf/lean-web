import Crypto.Ber.Decode
import Crypto.Asn1.Reference

/-!
# What is asked of notation and encodings that no suite has

Cases of our own for sentences of X.680 to X.683 and X.690 that say something of two versions of a type, of names in the tree of object identifiers, of
contexts of OSI and of the room in a string that contains an encoding. Each is right and wrong on both sides of its limit.
-/

namespace Crypto.Test.Asn1

open Crypto.Asn1 Crypto.Ber

/-- Modules together, or nothing when one can't be read. -/
def specOf (texts : List String) : Option Spec := do
  return Spec.of (← texts.mapM fun text => (readModule text).toOption)

/-- The rules that a module breaks. -/
def broken (text : String) : Option (List String) := do
  return ((← specOf [text]).wrong.map (·.rule)).eraseDups

def octets (all : List UInt8) : ByteArray := ⟨all.toArray⟩

/-- What a value is, by its type and its name in a module, as octets of DER. -/
def encoded (spec : Spec) (type value : String) (rules : Rules := .distinguished) (options : Options := {}) : Option (List UInt8) := do
  let form ← (spec.type? "M" type).toOption
  let module ← spec.modules.find? (·.name == "M")
  let .value _ written := (← module.assigned? value).meaning | none
  let own ← (valueOf spec spec.fuel (.mk module []) form written).toOption
  return (← (write spec rules form own options).toOption).toList

/-- The rule by which octets are no value of a type, or nothing where they are one. -/
def refused (spec : Spec) (type : String) (own : List UInt8) (rules : Rules := .distinguished) : Option (Option String) := do
  let form ← (spec.type? "M" type).toOption
  return match read? spec rules form (octets own) with
    | .ok _ => none
    | .error why => some why.rule

/-! ## What DER refuses -/

def many : Option Spec := specOf ["M DEFINITIONS EXPLICIT TAGS ::= BEGIN
  Flag ::= BOOLEAN  Number ::= INTEGER  Kind ::= ENUMERATED { one(1) }  Bits ::= BIT STRING  Named ::= BIT STRING { a(0), b(1) }  Bytes ::= OCTET STRING
  Id ::= OBJECT IDENTIFIER  Text ::= UTF8String  Digits ::= NumericString  Old ::= UTCTime  Time ::= GeneralizedTime  Nothing ::= NULL
  Pair ::= SEQUENCE { a INTEGER, b BOOLEAN DEFAULT FALSE }  Both ::= SET { a INTEGER, b BOOLEAN }  All ::= SET OF INTEGER  List ::= SEQUENCE OF INTEGER
  Outer ::= [31] INTEGER  Inner ::= [200] IMPLICIT INTEGER
END"]

/-- spec 063 FR8: what isn't the one encoding of a value is refused, each case by its clause: lengths without an end (X.690, 10.1) and with octets they don't need
(10.1), strings in pieces (10.2), numbers with an octet too many (8.3.2, 8.4), unused bits that aren't zero (11.2.1) and zeros behind the last named bit (11.2.2), a BOOLEAN
that is neither 00 nor FF (11.1), a default that is written out (11.5), a set out of order (10.3, 11.6), times that aren't in UTC or end in a zero (11.7, 11.8), and
octets behind the value or missing from it. Beside each stands the encoding that is right, and what BER takes. -/
def der_refuses_what_is_not_canonical : Bool :=
  let isRead (type : String) (all : List UInt8) (rules : Rules := .distinguished) := (many.bind fun own => refused own type all rules) == some none
  let isWrong (type : String) (all : List UInt8) (rules : Rules := .distinguished) := (many.bind fun own => refused own type all rules).any (·.isSome)
  -- The type, what DER takes, and what only BER takes.
  let ofBer : List (String × List UInt8 × List (List UInt8)) := [
    ("Flag", [1, 1, 0xFF], [[1, 1, 1], [1, 1, 0x80], [1, 0x81, 1, 0xFF], [1, 0x82, 0, 1, 0xFF]]),
    ("Number", [2, 1, 5], [[2, 0x81, 1, 5]]),
    ("Bits", [3, 2, 3, 0xA8], [[3, 2, 3, 0xA9], [3, 2, 3, 0xAF], [0x23, 4, 3, 2, 3, 0xA8], [0x23, 0x80, 3, 2, 3, 0xA8, 0, 0]]),
    ("Named", [3, 2, 6, 0x40], [[3, 2, 5, 0x40], [3, 3, 0, 0x40, 0]]),
    ("Bytes", [4, 2, 1, 2], [[0x24, 6, 4, 1, 1, 4, 1, 2], [0x24, 0x80, 4, 1, 1, 4, 1, 2, 0, 0], [4, 0x81, 2, 1, 2]]),
    ("Text", [12, 2, 0x61, 0x62], [[0x2C, 6, 4, 1, 0x61, 4, 1, 0x62]]),
    ("Pair", [0x30, 3, 2, 1, 5], [[0x30, 6, 2, 1, 5, 1, 1, 0], [0x30, 0x80, 2, 1, 5, 0, 0], [0x30, 0x81, 3, 2, 1, 5]]),
    ("Pair", [0x30, 6, 2, 1, 5, 1, 1, 0xFF], [[0x30, 6, 2, 1, 5, 1, 1, 1]]),
    ("Both", [0x31, 6, 1, 1, 0xFF, 2, 1, 5], [[0x31, 6, 2, 1, 5, 1, 1, 0xFF]]),
    ("All", [0x31, 6, 2, 1, 1, 2, 1, 2], [[0x31, 6, 2, 1, 2, 2, 1, 1]]),
    ("Old", [23, 13] ++ "261230181500Z".toUTF8.toList, [[23, 11] ++ "2612301815Z".toUTF8.toList, [23, 17] ++ "261230191500+0100".toUTF8.toList]),
    ("Time", [24, 15] ++ "20261230181500Z".toUTF8.toList,
      [[24, 17] ++ "20261230181500.0Z".toUTF8.toList, [24, 11] ++ "2026123018Z".toUTF8.toList, [24, 19] ++ "20261230191500+0100".toUTF8.toList]),
    ("Outer", [0xBF, 31, 3, 2, 1, 5], [[0xBF, 31, 0x80, 2, 1, 5, 0, 0]]),
    ("Inner", [0x9F, 0x81, 0x48, 1, 5], [[0x9F, 0x81, 0x48, 0x81, 1, 5]])]
  -- What no rule takes.
  let never : List (String × List UInt8) := [
    ("Number", [2, 2, 0, 5]), ("Number", [2, 2, 0xFF, 0x80]), ("Number", [2, 0]), ("Number", [2, 1, 5, 0]), ("Number", [2, 2, 5]), ("Number", [0x22, 3, 2, 1, 5]),
    ("Kind", [10, 2, 0, 1]), ("Kind", [10, 1, 2]), ("Flag", [1, 2, 0xFF, 0xFF]), ("Flag", [1, 0]), ("Nothing", [5, 1, 0]), ("Bits", [3, 2, 8, 0xA8]), ("Bits", [3, 1, 1]),
    ("Bits", [3, 0]), ("Id", [6, 0]), ("Id", [6, 2, 0x2A, 0x86]), ("Id", [6, 3, 0x2A, 0x80, 1]), ("Text", [12, 1, 0xFF]), ("Digits", [18, 1, 0x61]),
    ("Pair", [0x30, 3, 1, 1, 0xFF]), ("Pair", [0x30, 6, 1, 1, 0xFF, 2, 1, 5]), ("Pair", [0x31, 3, 2, 1, 5]), ("List", [0x30, 3, 1, 1, 0]),
    ("Outer", [0xBF, 0x80, 31, 3, 2, 1, 5]), ("Inner", [0xBF, 0x81, 0x48, 3, 2, 1, 5]), ("Old", [23, 13] ++ "261330181500Z".toUTF8.toList)]
  ofBer.all (fun (type, right, others) => isRead type right && isRead type right .basic && others.all fun own => isWrong type own && isRead type own .basic) &&
    never.all fun (type, own) => isWrong type own && isWrong type own .basic

#guard der_refuses_what_is_not_canonical

/-! ## Tags with a number from 31 on -/

/-- spec 063 FR8: all octets of a large number but the last one have their first bit set, the one before the last too (X.690, 8.1.2.4, and correction 1). -/
def octets_of_tags : Bool :=
  let of (n : Nat) := writeTag true ⟨.context, n⟩
  of 30 == [0xBE] && of 31 == [0xBF, 31] && of 127 == [0xBF, 0x7F] && of 128 == [0xBF, 0x81, 0] && of 16384 == [0xBF, 0x81, 0x80, 0] &&
    of 2097152 == [0xBF, 0x81, 0x80, 0x80, 0] &&
    [30, 31, 127, 128, 16384, 2097152].all fun n => match readTag (of n ++ [7]) with
      | .ok (true, tag, [7]) => tag == ⟨.context, n⟩
      | _ => false

#guard octets_of_tags

/-! ## Names in the tree -/

/-- spec 063 FR8: which characters a label of a resource identifier has, and where a hyphen can't stand (X.680, 12.27; X.660, 7.5). -/
def labels_of_arcs : Bool :=
  ["ISO", "Joint-ISO-ITU-T", "8571_FTAM", "a.b~c", "1a", "\u00a0", "日本", "𐀀", "a--b", "ab-", "ab--c"].map isOtherLabel ==
    [true, true, true, true, true, true, true, true, true, false, false] &&
  (["", "12", "-a", "a b", "a/b", "a\"b", "xn--a"] ++ [0xE000, 0xFFFE, 0x1FFFF, 0xE0FFF].map fun n => String.singleton (Char.ofNat n)).all
    (!isOtherLabel ·)

#guard labels_of_arcs

/-- spec 063 FR8: both identifiers of a module are for one node (X.680, 13.8, sentence 1), as far as X.660 and the labels themselves say it. -/
def nodes_of_identifiers : Bool :=
  canBeSameNode [1, 0, 8571] ["ISO", "Standard", "8571"] && canBeSameNode [1, 0, 8571] ["ISO", "Standard", "8571_FTAM"] &&
    canBeSameNode [1, 0] ["1", "0"] && canBeSameNode [2, 27, 1] ["Joint-ISO-ITU-T", "Tag-Based", "1"] && canBeSameNode [2, 27, 1] ["Tag-Based", "1"] &&
    canBeSameNode [0, 0, 24, 680] ["ITU-T", "Recommendation", "X", "680"] &&
    !canBeSameNode [1, 0, 8571] ["ISO", "Standard", "8572"] && !canBeSameNode [1, 0] ["ITU-T", "0"] && !canBeSameNode [1, 0, 8571] ["ISO", "Standard"] &&
    !canBeSameNode [0, 0, 24, 680] ["ITU-T", "Recommendation", "Y", "680"] && !canBeSameNode [1, 3, 1] ["Tag-Based", "1"] &&
  broken "M { iso(1) standard(0) 9 } \"/ISO/Standard/9\" DEFINITIONS ::= BEGIN A ::= NULL END" == some [] &&
    broken "M { iso(1) standard(0) 9 } \"/ISO/Standard/8\" DEFINITIONS ::= BEGIN A ::= NULL END" == some ["13.8"]

#guard nodes_of_identifiers

/-! ## Two versions of a type -/

def versions : Option Spec := specOf ["M DEFINITIONS AUTOMATIC TAGS ::= BEGIN
  One ::= SEQUENCE { a INTEGER, ... }
  Two ::= SEQUENCE { a INTEGER, ..., b BOOLEAN }
  Three ::= SEQUENCE { a INTEGER, ..., b BOOLEAN, [[ c NULL, d INTEGER OPTIONAL ]] }
  Other ::= SEQUENCE { a INTEGER, ..., c BOOLEAN }
  Fixed ::= SEQUENCE { a INTEGER }
  E1 ::= ENUMERATED { x, ... }  E2 ::= ENUMERATED { x, ..., y }  E3 ::= ENUMERATED { x, y, ... }
  C1 ::= CHOICE { a NULL, ... }  C2 ::= CHOICE { a NULL, ..., b INTEGER }
  I1 ::= INTEGER (1..5, ...)  I2 ::= INTEGER (1..5, ..., 6..9)  I3 ::= INTEGER (1..6, ...)  I4 ::= INTEGER (1..5)
  two Two ::= { a 7, b TRUE }  three Three ::= { a 7, b TRUE, c NULL, d 9 }
  y E2 ::= y  c2 C2 ::= b : 5  seven I2 ::= 7
END"]

/-- spec 063 FR8: which types are extension-related, and in which order they are in their series (X.680, 3.8.38 to 3.8.40). -/
def series_of_types : Bool :=
  let isExtended (a b : String) : Option Bool := do
    let own ← versions
    (isExtendedBy own (← (own.type? "M" a).toOption) (← (own.type? "M" b).toOption)).toOption
  [("One", "One"), ("One", "Two"), ("Two", "Three"), ("One", "Three"), ("E1", "E2"), ("C1", "C2"), ("I1", "I2")].all
      (fun (a, b) => isExtended a b == some true) &&
    [("Two", "One"), ("Two", "Other"), ("One", "Fixed"), ("Fixed", "One"), ("E2", "E1"), ("E1", "E3"), ("C2", "C1"), ("I2", "I1"), ("I1", "I3"), ("I4", "I1"),
      ("One", "C1")].all fun (a, b) => isExtended a b == some false

#guard series_of_types

/-- spec 063 FR8: a value that a program with an older version of its type passes on comes back whole (X.680, 6, sentence 7, and 7.1), and the older one gives
what it does not know as an encoding or a number (X.680, 6, sentence 4, and 7.2). -/
def values_passed_on : Bool :=
  let relay (newer older value : String) (rules : Rules) : Option Bool := do
    let own ← versions
    let form ← (own.type? "M" newer).toOption
    let other ← (own.type? "M" older).toOption
    let module ← own.modules.head?
    let .value _ written := (← module.assigned? value).meaning | none
    let value ← (valueOf own own.fuel (.mk module []) form written).toOption
    return ((← (relayed own rules form other value).toOption).same value)
  [Rules.basic, .canonical, .distinguished].all fun rules =>
    [("Two", "One", "two"), ("Three", "One", "three"), ("Three", "Two", "three"), ("E2", "E1", "y"), ("C2", "C1", "c2"), ("I2", "I1", "seven")].all
      fun (newer, older, value) => relay newer older value rules == some true

#guard values_passed_on

/-- spec 063 FR8: two types with a class or objects in them are not identical, whatever is in them, so that a reference is no default of a component that isn't
of its own type name (X.680, C.3.3). `Spec.of` can take them for identical, as three modules of RFC 5911 and 5912 need it; types with other objects stay two. -/
def types_with_objects : Bool :=
  let text (set : String) := "M DEFINITIONS IMPLICIT TAGS ::= BEGIN
  C ::= CLASS { &id INTEGER UNIQUE, &Type }  Set C ::= { ... }  Other C ::= { ... }
  Named { C : Used } ::= SEQUENCE { id C.&id({Used}) }
  One ::= Named { {Set} }  one One ::= { id 1 }
  Holder ::= SEQUENCE { own Named { {" ++ set ++ "} } DEFAULT one }
END"
  let wrong (set : String) (areObjectsAlike : Bool) : Option (List String) := do
    return ((Spec.of [← (readModule (text set)).toOption] areObjectsAlike).wrong.map (·.rule)).eraseDups
  wrong "Set" false == some ["25.12"] && wrong "Set" true == some [] && wrong "Other" false == some ["25.12"] && wrong "Other" true == some ["25.12"]

#guard types_with_objects

/-! ## Tables -/

def tables : Option Spec := specOf ["M DEFINITIONS IMPLICIT TAGS ::= BEGIN
  CLASS-1 ::= CLASS { &id INTEGER UNIQUE, &kind INTEGER, &Type } WITH SYNTAX { ID &id KIND &kind TYPE &Type }
  Set CLASS-1 ::= { { ID 1 KIND 5 TYPE INTEGER } | { ID 2 KIND 5 TYPE BOOLEAN } | { ID 3 KIND 6 TYPE NULL } }
  Empty CLASS-1 ::= { ... }
  ById ::= SEQUENCE { id CLASS-1.&id({Set}), value CLASS-1.&Type({Set}{@id}) }
  ByKind ::= SEQUENCE { kind CLASS-1.&kind({Set}), value CLASS-1.&Type({Set}{@kind}) }
  Kinds INTEGER ::= { Set.&kind }
  None ::= INTEGER (Empty.&id)
  k ById ::= { id 2, value BOOLEAN : TRUE }
END"]

/-- spec 063 FR8: an identifier chooses the one type of an open value, and another component may leave several (X.682, 10.19 to 10.21). A set of values from
objects needs an object when it's used (X.681, 15.9). -/
def rows_of_tables : Bool :=
  let isIn (type : String) (value : Val) : Option (Option Bool) := do
    let own ← tables
    return (belongs own own.fuel [] (← (own.type? "M" type).toOption) value).toOption
  let of (type : Ty) (value : Val) : Val := .open_ default type value
  let pair (name : String) (n : Int) (value : Val) : Val := .components [(name, .integer n), ("value", value)]
  isIn "ById" (pair "id" 1 (of (.integer []) (.integer 4))) == some (some true) && isIn "ById" (pair "id" 1 (of .boolean (.boolean true))) == some (some false) &&
    isIn "ByKind" (pair "kind" 5 (of (.integer []) (.integer 4))) == some (some true) &&
    isIn "ByKind" (pair "kind" 5 (of .boolean (.boolean true))) == some (some true) &&
    isIn "ByKind" (pair "kind" 6 (of .boolean (.boolean true))) == some (some false) &&
    isIn "Kinds" (.integer 6) == some (some true) && isIn "Kinds" (.integer 7) == some (some false) && isIn "None" (.integer 1) == some none &&
    (tables.bind fun own => encoded own "ById" "k") == some [0x30, 6, 2, 1, 2, 1, 1, 0xFF] &&
    (tables.bind fun own => refused own "ById" [0x30, 6, 2, 1, 2, 1, 1, 0xFF]) == some none &&
    (tables.bind fun own => refused own "ById" [0x30, 6, 2, 1, 2, 2, 1, 5]).any (·.isSome)

#guard rows_of_tables

/-! ## Contexts, contents and data of other types -/

/-- spec 063 FR8: a context by its number is one that is defined, and while contexts are negotiated one that is proposed with that syntax (X.680, 36.6 and
36.7). -/
def contexts_of_osi : Bool :=
  let ber := [2, 1, 1]
  let der := [2, 1, 2, 1]
  let id (n : Int) : Val := .choice "presentation-context-id" (.integer n)
  let both (n : Int) (arcs : List Nat) : Val :=
    .choice "context-negotiation" (.components [("presentation-context-id", .integer n), ("transfer-syntax", .arcs arcs)])
  let defined := Environment.osi [⟨1, [ber]⟩] none
  let negotiating := Environment.osi [⟨1, [ber]⟩] (some [⟨3, [ber, der]⟩])
  allowsIdentification defined (id 1) && !allowsIdentification defined (id 3) && !allowsIdentification negotiating (id 1) &&
    !allowsIdentification .other (id 1) && !allowsIdentification defined (both 1 ber) && allowsIdentification negotiating (both 3 der) &&
    !allowsIdentification negotiating (both 3 [2, 1, 9]) && !allowsIdentification negotiating (both 1 ber) && !allowsIdentification .other (both 3 der) &&
    [defined, negotiating, .other].all fun where_ => allowsIdentification where_ (.choice "syntax" (.arcs ber)) && allowsIdentification where_ (.choice "fixed" .null)

#guard contexts_of_osi

def containers : Option Spec := specOf ["M DEFINITIONS ::= BEGIN
  Room ::= OCTET STRING (SIZE (3..4)) (CONTAINING INTEGER)
  Bits ::= BIT STRING (SIZE (24)) (CONTAINING INTEGER)
  More ::= OCTET STRING (SIZE (3, ...)) (CONTAINING INTEGER)
  small Room ::= CONTAINING 5  large Room ::= CONTAINING 300  larger Room ::= CONTAINING 70000
  bits Bits ::= CONTAINING 5  more More ::= CONTAINING 70000
  Ext ::= EXTERNAL
  ext Ext ::= { identification syntax : { 2 1 1 }, data-value '0500'H }
END"]

/-- spec 063 FR8: an encoding in bits or octets has the room that their size leaves (X.682, 11.4, sentence 4, and 11.6, sentence 4). -/
def room_for_contents : Bool :=
  let of (type value : String) := containers.bind fun own => encoded own type value
  let isRefused (type : String) (all : List UInt8) := containers.bind fun own => refused own type all
  of "Room" "small" == some [4, 3, 2, 1, 5] && of "Room" "large" == some [4, 4, 2, 2, 1, 0x2C] && of "Room" "larger" == none &&
    of "Bits" "bits" == some [3, 4, 0, 2, 1, 5] && of "More" "more" == some [4, 5, 2, 3, 1, 0x11, 0x70] &&
    isRefused "Room" [4, 3, 2, 1, 5] == some none && isRefused "Room" [4, 5, 2, 3, 1, 0x11, 0x70] == some (some "X.682, 11.4") &&
    isRefused "Bits" [3, 5, 0, 2, 2, 1, 0x2C] == some (some "X.682, 11.4") && isRefused "More" [4, 5, 2, 3, 1, 0x11, 0x70] == some none

#guard room_for_contents

/-- spec 063 FR8: EXTERNAL with each of its three encodings comes back as it was (X.690, 8.18.5 to 8.18.9). -/
def data_in_external : Bool :=
  let isRight (all : List UInt8) (rules : Rules := .distinguished) := (containers.bind fun own => refused own "Ext" all rules) == some none
  (containers.bind fun own => encoded own "Ext" "ext") == some [0x28, 8, 6, 2, 0x51, 1, 0x81, 2, 5, 0] &&
    (containers.bind fun own => encoded own "Ext" "ext" .basic { external := "arbitrary" }) == some [0x28, 9, 6, 2, 0x51, 1, 0x82, 3, 0, 5, 0] &&
    (containers.bind fun own => encoded own "Ext" "ext" .basic { external := "single-ASN1-type" }) == some [0x28, 8, 6, 2, 0x51, 1, 0xA0, 2, 5, 0] &&
    isRight [0x28, 8, 6, 2, 0x51, 1, 0x81, 2, 5, 0] && isRight [0x28, 8, 6, 2, 0x51, 1, 0xA0, 2, 5, 0] && isRight [0x28, 8, 6, 2, 0x51, 1, 0x82, 2, 3, 0xA8]

#guard data_in_external

/-- spec 063 FR8: a string of digits as CHARACTER STRING, with the names that X.680 gives to its syntaxes (41.3 and 41.5), and no other type of strings. -/
def strings_by_their_syntax : Bool :=
  (match characterString "NumericString" [49, 32], characterString "PrintableString" [65] with
    | .ok a, .ok b =>
      a.same (.components [("identification", .choice "syntaxes" (.components [("abstract", .arcs [2, 1, 0, 1, 0]), ("transfer", .arcs [2, 1, 1])])),
        ("string-value", .octets (octets [18, 2, 49, 32]))]) &&
      b.same (.components [("identification", .choice "syntaxes" (.components [("abstract", .arcs [2, 1, 0, 1, 1]), ("transfer", .arcs [2, 1, 1])])),
        ("string-value", .octets (octets [19, 1, 65]))])
    | _, _ => false) && (characterString "IA5String" [65]).toOption.isNone

#guard strings_by_their_syntax

/-- spec 063 FR8: how many characters four types of strings have (X.680, 43.5 to 43.8), in the order of their numbers. -/
def alphabets_in_order : Bool :=
  ["NumericString", "PrintableString", "VisibleString", "IA5String"].map (fun name => (alphabet name).length) == [11, 74, 95, 128] &&
    ((alphabet "PrintableString").map Char.ofNat |> String.ofList) == " '()+,-./0123456789:=?ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz"

#guard alphabets_in_order

/-! ## What the second reading of X.680 found -/

/-- A module of one name around these assignments. -/
def withIn (body : String) (tags : String := "AUTOMATIC TAGS") : String := s!"M DEFINITIONS {tags} ::= BEGIN {body} END"

/-- Whether each pair of modules is right on one side and wrong on the other, by the rule that it names. -/
def isOnBothSides (all : List (String × String × String)) : Bool :=
  all.all fun (rule, right, wrong) => broken (withIn right) == some [] && (broken (withIn wrong)).any (·.contains rule)

/-- spec 063 FR8: a constraint lets a value through or not as X.680 says on either side of each rule that its second reading named. Each pair has a module that is right
and one that breaks the rule. -/
def reading_of_x680 : Bool := isOnBothSides [
  -- 49.7 and C.6.2: a type in a set brings its own values, of which one at least is in the parent.
  ("49.7", "T ::= INTEGER (1..10) B ::= INTEGER (4..6) A ::= T (B)", "B ::= INTEGER (4..6) A ::= INTEGER (1..3 ^ B)"),
  ("49.7", "A ::= IA5String (SIZE (1..3) ^ SIZE (2..5))", "A ::= IA5String (SIZE (1) ^ SIZE (2))"),
  ("C.6.2", "V ::= INTEGER (0..30) W ::= INTEGER (25..35) Z ::= V (W | 24)", "V ::= INTEGER (0..30) Y ::= INTEGER (31..35) Z ::= V (Y | 24)"),
  -- 51.11: the ends of a range of durations are durations alike, and a value is held to them by its one form.
  ("51.11.3", "A ::= TIME (\"PT1M0.00S\"..\"PT1M30.00S\")", "A ::= TIME (\"PT1M0.00S\"..\"PT1M30.0S\")"),
  ("16.2", "A ::= TIME (\"PT1M0S\"..\"PT1M30S\") a A ::= \"PT0H1M10S\"", "A ::= TIME (\"PT1M0S\"..\"PT1M30S\") a A ::= \"PT0H2M10S\""),
  -- 22.7 and G.2.5: bits with names are as many as the digits in notation, and the same whatever zeros are behind them where names give them.
  ("51.5.4", "T ::= BIT STRING { a(0), b(1) } (SIZE (4)) x T ::= {a} z T ::= '1000'B", "T ::= BIT STRING { a(0), b(1) } (SIZE (4)) y T ::= '1'B"),
  ("16.2", "S ::= BIT STRING { a(0), b(1) } U ::= S ('1'B) u U ::= '100'B", "S ::= BIT STRING { a(0), b(1) } U ::= S ('1'B) u U ::= '010'B"),
  -- 51.8.7: without `...`, a component with a default may be left out, one that is OPTIONAL is absent.
  ("16.2", "S ::= SEQUENCE { a INTEGER, b INTEGER DEFAULT 1 } T ::= S (WITH COMPONENTS { a }) t T ::= { a 5 }",
    "S ::= SEQUENCE { a INTEGER, b INTEGER OPTIONAL } T ::= S (WITH COMPONENTS { a }) t T ::= { a 5, b 1 }"),
  -- 50.11, sentence 9: a table keeps the additions of the field's type.
  ("16.2", "C ::= CLASS { &id INTEGER (1..3, ..., 4) UNIQUE } S C ::= { {&id 4} } x C.&id ({S}) ::= 4",
    "C ::= CLASS { &id INTEGER (1..3, ..., 4) UNIQUE } S C ::= { {&id 4} } x C.&id ({S}) ::= 2"),
  -- 25.5 and 27.2: only a sequence has to have a component for COMPONENTS OF.
  ("25.5", "S ::= SET {} T ::= SET { a INTEGER, COMPONENTS OF S }", "S ::= SEQUENCE {} T ::= SEQUENCE { a INTEGER, COMPONENTS OF S }"),
  -- 51.10.2: white space around the sign of equality; a setting has a name.
  ("51.10.3", "A ::= TIME (SETTINGS \"Basic = Date  Date=YMD\")", "A ::= TIME (SETTINGS \"Basic=\")"),
  -- 21.8: in XML, a number for a type of base 2 only is one of base 2.
  ("16.2", "R ::= REAL (WITH COMPONENTS { mantissa (-16..16), base (2), exponent (-8..8) }) r ::= <R>0.5</R>",
    "R ::= REAL (WITH COMPONENTS { mantissa (-16..16), base (2), exponent (-8..8) }) s ::= <R>0.1</R>"),
  -- 25.12, C.7.7 and X.681, 11.7: a default and a setting are values of their types with their constraints.
  ("25.12", "S ::= SEQUENCE { a INTEGER (1..5) DEFAULT 3 }", "S ::= SEQUENCE { a INTEGER (1..5) DEFAULT 7 }"),
  ("X.681, 11.7", "C ::= CLASS { &v INTEGER (1..5) } o C ::= { &v 3 }", "C ::= CLASS { &v INTEGER (1..5) } o C ::= { &v 7 }"),
  -- 12.15.8: a reference is to a character that XML can have.
  ("12.15", "a ::= <UTF8String>&#65;&#x42;</UTF8String>", "a ::= <UTF8String>&#xD800;</UTF8String>"),
  ("12.15", "a ::= <UTF8String>&#65;&#x42;</UTF8String>", "a ::= <UTF8String>&#0;</UTF8String>"),
  ("12.15", "a ::= <UTF8String>&#65;&#x42;</UTF8String>", "a ::= <UTF8String>&#x110000;</UTF8String>"),
  -- 14.2: the low line before a name that begins with XML.
  ("14.3", "XMLa ::= INTEGER a ::= <_XMLa>5</_XMLa>", "XMLa ::= INTEGER b ::= <XMLa>5</XMLa>"),
  -- 21.4: mantissa, base and exponent, in this order and alone.
  ("21.5", "a REAL ::= { mantissa 1, base 10, exponent 2 }", "a REAL ::= { base 10, mantissa 1, exponent 2 }"),
  ("21.5", "a REAL ::= { mantissa 1, base 10, exponent 2 }", "a REAL ::= { mantissa 1, base 10, exponent 2, sign 1 }"),
  -- 36.5 and 37.5: what the associated types make absent.
  ("16.2", "x EMBEDDED PDV ::= { identification fixed : NULL, data-value '00'H }",
    "x EMBEDDED PDV ::= { identification fixed : NULL, data-value-descriptor \"a\", data-value '00'H }"),
  ("16.2", "x EXTERNAL ::= { identification syntax : {1 2 3}, data-value '00'H }",
    "x EXTERNAL ::= { identification syntaxes : { abstract {1 2}, transfer {1 3} }, data-value '00'H }"),
  -- 42, sentence 5: the names of characters are imported.
  ("14.4", "x IA5String ::= \"a\"", "x IA5String ::= cr"),
  -- 49.6: an exception without a marker only where a parameter or a comment is.
  ("49.6", "A ::= OCTET STRING (CONSTRAINED BY {} !5)", "A ::= OCTET STRING (CONTAINING INTEGER !5)"),
  ("49.6", "A ::= INTEGER (1..5, ... !5)", "A ::= INTEGER (1..5 !5)"),
  -- 51.1: Table 11 for fields of classes, alphabets and the types of time.
  ("51.1", "C ::= CLASS { &id INTEGER } A ::= C.&id (3)", "C ::= CLASS { &id INTEGER } A ::= C.&id (1..5)"),
  ("51.1", "A ::= IA5String (FROM (\"a\"..\"z\"))", "A ::= TeletexString (FROM (\"a\"..\"z\"))"),
  ("51.1", "A ::= DURATION (WITH COMPONENTS {..., weeks ABSENT})", "A ::= DATE (WITH COMPONENTS {..., years ABSENT})"),
  -- 51.4.4: ends of one character in an alphabet.
  ("51.4.4", "A ::= IA5String (FROM (\"a\"..\"z\"))", "A ::= IA5String (FROM (\"ab\"..\"z\"))"),
  -- 51.8.6 and 51.8.10.2, said of a type.
  ("51.8.6", "S ::= SEQUENCE { a INTEGER OPTIONAL, b INTEGER OPTIONAL } T ::= S (WITH COMPONENTS {..., a ABSENT, b ABSENT})",
    "S ::= SEQUENCE { a INTEGER OPTIONAL, b INTEGER OPTIONAL } T ::= S (WITH COMPONENTS {..., b ABSENT, a ABSENT})"),
  ("51.8.6", "S ::= SET { a INTEGER OPTIONAL, b INTEGER OPTIONAL } T ::= S (WITH COMPONENTS {..., a ABSENT})",
    "S ::= SET { a INTEGER OPTIONAL, b INTEGER OPTIONAL } T ::= S (WITH COMPONENTS {..., a ABSENT, a PRESENT})"),
  ("51.8.10.2", "S ::= CHOICE { a INTEGER, b NULL } T ::= S (WITH COMPONENTS {..., a PRESENT, b ABSENT})",
    "S ::= CHOICE { a INTEGER, b NULL } T ::= S (WITH COMPONENTS {..., a PRESENT, b PRESENT})"),
  -- 51.12.3 and 51.12.4, said of a type.
  ("51.12.3", "A ::= TIME (\"2000-01\"..\"2011-01\")", "A ::= TIME (\"1500-01\"..\"2011-01\")"),
  ("51.12.4", "A ::= TIME (\"10:00+01\"..\"11:00+01\")", "A ::= TIME (\"10:00+01\"..\"11:00+02\")"),
  -- 51.8.3: a table inside, written as a set of values, with a marker beside it.
  ("51.8.3", "C ::= CLASS { &id INTEGER UNIQUE } S C ::= { {&id 1} } A ::= SEQUENCE { a C.&id } B ::= A (WITH COMPONENTS {a ({S})})",
    "C ::= CLASS { &id INTEGER UNIQUE } S C ::= { {&id 1} } A ::= SEQUENCE { a C.&id } B ::= A (WITH COMPONENTS {a ({S})}, ...)"),
  -- 51.13.4: a range of recurrences is over their digits.
  ("16.2", "A ::= TIME (1..1) a A ::= \"R5/P1Y\"", "A ::= TIME (1..1) b A ::= \"R15/P1Y\"")]

#guard reading_of_x680

/-- spec 063 FR8: what the second reading of X.680 found of times, patterns, tags of lists and extensibility: a difference of whole hours with `:00` (38.3.3, Table 7),
the weeks that a year has (38.2.1 with ISO 8601, 4.1.4), `\` before any character but those of classes (A.2.8), no `|` at the end of a group (A.2.10), the tag of a type
of another module (26.10), and an alphabet that makes a constraint extensible (3.8.34, 51.7.4). -/
def reading_of_notation : Bool :=
  let reads (text : String) : Option Regex := Regex.read (fun _ => none) text.toList
  let ext (body : String) : Option Bool := do return (← ((← specOf [withIn body]).type? "M" "A").toOption).isExtensible
  let twoModules (value : String) : Option (List String) := do
    return ((← specOf ["O DEFINITIONS AUTOMATIC TAGS ::= BEGIN T ::= INTEGER END", withIn s!"L ::= SEQUENCE OF O.T {value}"]).wrong.map (·.rule))
  (Time.read "10:00+02:00").map (·.write) == some "10:00+02" && (Time.read "10:00+02:60").isNone && (Time.read "10:00+02:30").map (·.write) == some "10:00+02:30" &&
  (Time.read "1985-W53").isNone && (Time.read "2015-W53").isSome && (Time.read "2020-W53").isSome && (Time.read "2021-W53").isNone && (Time.read "2004-W53").isSome &&
  (reads "\\a").any (·.matches [97]) && (reads "[\\a]").any (·.matches [97]) && (reads "\\.").any (·.matches [46]) && (reads "\\d").any (·.matches [53]) &&
  (reads "(a|)").isNone && (reads "(a|b)").isSome && (reads "a|").isNone && (reads "|a").isNone &&
  twoModules "a ::= <L><T>5</T></L>" == some [] && twoModules "b ::= <L><O.T>5</O.T></L>" == some ["26.10"] &&
  ext "A ::= IA5String (FROM (\"a\"..\"z\", ...))" == some true && ext "A ::= IA5String (FROM (\"a\"..\"z\"))" == some false

#guard reading_of_notation

/-- spec 063 FR8: Tables 1, 2, 9 and 10, which nothing else asks, as the code has them: the tags of the universal class and their types, the characters of the
notation, and those of NumericString and PrintableString. -/
def tables_of_x680 : Bool :=
  let printable := String.ofList ((alphabet "PrintableString").map Char.ofNat)
  Gen.universalTags.length == 25 && (Gen.universalTags.find? (·.1 == 12)).map (·.2.2) == some ["UTF8String"] &&
  Gen.characters.length == 28 && isCharacter 'a' && isCharacter '&' && !isCharacter '$' && isCharacter (Char.ofNat 8209) &&
  String.ofList ((alphabet "NumericString").map Char.ofNat) == " 0123456789" &&
  printable == " '()+,-./0123456789:=?ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz" &&
  Gen.numericCharacters.length == 2 && Gen.printableCharacters.length == 15

#guard tables_of_x680

/-- spec 063 FR8: what the third reading of X.680 found: sizes are tried as numbers, however large (16.7 and 49.7), for lists of OF too; a type of base 2 only keeps
that in its constraints and by a name of 2 (21.8); a size of bits with names by a name (22.7 and 51.5.3); a default whose table leads out of it (25.12); C.6.2 for
enumerations, BOOLEAN and sizes; a table at any depth (51.8.3); and `-00` is no difference (38.2.1). -/
def third_reading_of_x680 : Bool := isOnBothSides [
  ("49.7", "A ::= OCTET STRING (SIZE (0..2147483647)) B ::= IA5String (SIZE (1..4294967295))", "A ::= OCTET STRING (SIZE (2147483646) ^ SIZE (2147483647))"),
  ("49.7", "A ::= SEQUENCE (SIZE (1..3 ^ 2..5)) OF INTEGER", "A ::= SEQUENCE (SIZE (1..3 ^ 4..5)) OF INTEGER"),
  ("49.7", "A ::= SET (SIZE (1..3 ^ 2..5)) OF INTEGER", "A ::= SET (SIZE (1..3 ^ 4..5)) OF INTEGER"),
  ("16.2", "two INTEGER ::= 2 R ::= REAL (WITH COMPONENTS { mantissa (-16..16), base (two), exponent (-8..8) }) r ::= <R>0.5</R> S ::= R (1..5)",
    "two INTEGER ::= 2 R ::= REAL (WITH COMPONENTS { mantissa (-16..16), base (two), exponent (-8..8) }) s ::= <R>0.1</R>"),
  ("51.5.4", "n INTEGER ::= 4 N ::= INTEGER (4) T ::= BIT STRING { a(0), b(1) } (SIZE (n)) x T ::= {a} U ::= BIT STRING { a(0) } (SIZE (N)) u U ::= {a}",
    "n INTEGER ::= 4 T ::= BIT STRING { a(0), b(1) } (SIZE (n)) x T ::= '1'B"),
  ("X.682, 10.9", "C ::= CLASS { &id INTEGER UNIQUE, &T } S C ::= { { &id 1, &T INTEGER } } A ::= SEQUENCE { id C.&id ({S}), v C.&T ({S}{@id}) DEFAULT INTEGER : 5 }",
    "C ::= CLASS { &id INTEGER UNIQUE, &T } S C ::= { { &id 1, &T INTEGER } } A ::= SEQUENCE { v C.&T ({S}{@id}) }"),
  ("C.6.2", "E ::= ENUMERATED { a, b, c } P ::= E (a | b) Q ::= E (b) Z ::= P (Q | a)", "E ::= ENUMERATED { a, b, c } P ::= E (a | b) Q ::= E (c) Z ::= P (Q | a)"),
  ("C.6.2", "P ::= BOOLEAN (TRUE) Q ::= BOOLEAN (TRUE) Z ::= P (Q | TRUE)", "P ::= BOOLEAN (TRUE) Q ::= BOOLEAN (FALSE) Z ::= P (Q | TRUE)"),
  ("C.6.2", "P ::= IA5String (SIZE (1..3)) Q ::= IA5String (SIZE (2)) Z ::= P (Q | \"a\")", "P ::= IA5String (SIZE (1..3)) Q ::= IA5String (SIZE (5)) Z ::= P (Q | \"a\")"),
  ("51.8.3", "C ::= CLASS { &id INTEGER UNIQUE } S C ::= { {&id 1} } I ::= SEQUENCE { a C.&id } A ::= SEQUENCE { s I } B ::= A (WITH COMPONENTS {s (WITH COMPONENTS {a ({S})})})",
    "C ::= CLASS { &id INTEGER UNIQUE } S C ::= { {&id 1} } I ::= SEQUENCE { a C.&id } A ::= SEQUENCE { s I } B ::= A (WITH COMPONENTS {s (WITH COMPONENTS {a ({S})})}, ...)")] &&
  (Time.read "10:00-00").isNone && (Time.read "10:00+00").isSome && (Time.read "10:00-00:30").isSome

#guard third_reading_of_x680

/-- spec 063 FR8: what the fourth reading of X.680 found: a table at any depth is a set of values on a field of a class there, and a value in braces is none
(51.8.3); base 2 alone is what lets 2 through and not 10, by names, arithmetic or ALL EXCEPT (21.8); a default's digits are held to its sizes, and a table that leads
out of it is asked when its sequence is there (25.12; X.682, 10.17 and 10.18); a size is extensible by its constraint (50.4 with 51.5.3); and a hyphen ends no
range of a class (A.2.2). -/
def fourth_reading_of_x680 : Bool := isOnBothSides [
  ("51.8.3", "I ::= SEQUENCE { x INTEGER } N ::= SEQUENCE { a I } B ::= N (WITH COMPONENTS {a ({x 1})}, ...) L ::= SEQUENCE { a SEQUENCE OF INTEGER } C ::= L (WITH COMPONENTS {a ({1, 2})}, ...)",
    "C ::= CLASS { &id INTEGER UNIQUE } S C ::= { {&id 1} } I ::= SEQUENCE { a C.&id } A ::= SEQUENCE { s I } B ::= A (WITH COMPONENTS {s (WITH COMPONENTS {a ({S})})}, ...)"),
  -- 0.5 is the same number in base 2, and 0.1 is not: its mantissa has 53 bits, which the constraint leaves out.
  ("16.2", "R ::= REAL (WITH COMPONENTS {..., mantissa (-16..16), base (ALL EXCEPT 10)}) r ::= <R>0.5</R> T ::= REAL (WITH COMPONENTS {..., base (2 | 2)}) t T ::= 0.5",
    "R ::= REAL (WITH COMPONENTS {..., mantissa (-16..16), base (ALL EXCEPT 10)}) s ::= <R>0.1</R>"),
  ("51.5.4", "T ::= BIT STRING { a(0), b(1) } (SIZE (4)) S ::= SEQUENCE { t T DEFAULT {a} }", "T ::= BIT STRING { a(0), b(1) } (SIZE (4)) S ::= SEQUENCE { t T DEFAULT '1'B }"),
  ("X.682, 10.9", "C ::= CLASS { &id INTEGER UNIQUE, &T } S C ::= { { &id 1, &T INTEGER } } A ::= SEQUENCE { id C.&id ({S}), v SEQUENCE { w C.&T ({S}{@id}) } DEFAULT { w INTEGER : 5 } }",
    "C ::= CLASS { &id INTEGER UNIQUE, &T } S C ::= { { &id 1, &T INTEGER } } A ::= SEQUENCE { v SEQUENCE { w C.&T ({S}{@id}) } }")] &&
  ((specOf [withIn "A ::= IA5String (SIZE (1..5, ...))"]).bind fun spec => (spec.type? "M" "A").toOption.map (·.isExtensible)) == some true &&
  ((specOf [withIn "A ::= SEQUENCE (SIZE (1..5, ...)) OF INTEGER"]).bind fun spec => (spec.type? "M" "A").toOption.map (·.isExtensible)) == some true &&
  (Regex.read (fun _ => none) "[a-\\d]".toList).isNone && (Regex.read (fun _ => none) "[a-]".toList).any (·.matches [45]) &&
  (Regex.read (fun _ => none) "[^-]".toList).any (!·.matches [45]) &&
  -- Base 2 by a type in the constraint, which brings its own (X.680, 21.8 with 51.3).
  isOnBothSides [("16.2", "Two ::= INTEGER (2) R ::= REAL (WITH COMPONENTS {..., mantissa (-16..16), base (Two)}) r R ::= 0.5",
    "Two ::= INTEGER (2) R ::= REAL (WITH COMPONENTS {..., mantissa (-16..16), base (Two)}) r ::= <R>0.1</R>")]

#guard fourth_reading_of_x680

/-- spec 063 FR8: a value is of its type's kind before a constraint is asked about it: a set of truth values has no number (X.680, 49.7), a type of strings no other characters (X.680, C.5.4)
and a type of times no string that is none (X.680, 46.3 and 47.3), one inside of a value too (X.680, 51.2.2 and 51.6.2), however far away a number is defined (X.680, 49.7); and a type for a set of
values has none that its governor has not (X.680, C.6.4). -/
def values_of_their_kind : Bool :=
  let ask (says : Spec → Form → Val → Result Bool) (type : String) (value : Val) : Option (Option Bool) := do
    let own ← specOf [withIn "Never ::= BOOLEAN (ALL EXCEPT (TRUE | FALSE)) Digits ::= NumericString (SIZE (1..5)) Pair ::= SEQUENCE { a INTEGER, b NULL OPTIONAL }
      Colors ::= ENUMERATED { red, ..., blue } Bare ::= OBJECT IDENTIFIER Grown ::= SEQUENCE { a NULL, ..., [[ b NULL, c INTEGER DEFAULT 5 ]] }"]
    return (says own (← (own.type? "M" type).toOption) value).toOption
  let isIn := ask fun spec own value => belongs spec spec.fuel [] own value
  let isRoot := ask isInRoot
  let far := " ".intercalate ((List.range 12).map fun i => s!"A{i + 1} ::= INTEGER (A{i})")
  isIn "Never" (.integer 5) == some (some false) && isIn "Never" (.boolean true) == some (some false) &&
    isIn "Digits" (.string [0x61, 0x62, 0x63]) == some (some false) && isIn "Digits" (.string [0x31, 0x32, 0x33]) == some (some true) &&
    isIn "Pair" (.components [("b", .null)]) == some (some false) && isIn "Pair" (.components [("a", .integer 1)]) == some (some true) &&
    isIn "Pair" (.components [("a", .integer 1), ("c", .null)]) == some (some false) &&
    -- A default stands there without the others of its group; another value brings them along (X.680, 25.12 and 25.13).
    isIn "Grown" (.components [("a", .null), ("c", .integer 5)]) == some (some true) && isIn "Grown" (.components [("a", .null), ("c", .integer 6)]) == some (some false) &&
    isIn "Grown" (.components [("a", .null), ("b", .null), ("c", .integer 6)]) == some (some true) &&
    isIn "Colors" (.enumerated "blue") == some (some true) && isIn "Colors" (.enumerated "green") == some (some false) &&
    isIn "Colors" (.unknown (.integer 7)) == some (some true) && isIn "Never" (.unknown (.integer 7)) == some (some false) &&
    -- What was added to a type is a value of it, and not in its root (X.680, 3.8.39 and 50.8); a default says nothing.
    isRoot "Colors" (.enumerated "red") == some (some true) && isRoot "Colors" (.enumerated "blue") == some (some false) && isRoot "Colors" (.unknown (.integer 7)) == some (some false) &&
    isRoot "Grown" (.components [("a", .null)]) == some (some true) && isRoot "Grown" (.components [("a", .null), ("c", .integer 5)]) == some (some true) &&
    isRoot "Grown" (.components [("a", .null), ("b", .null), ("c", .integer 6)]) == some (some false) &&
    isIn "Bare" (.arcs [2, 100]) == some (some true) && isIn "Bare" (.arcs [1, 40]) == some (some false) && isIn "Bare" (.arcs [1]) == some (some false) &&
    isOnBothSides [
      ("25.15", "S ::= SEQUENCE { a NULL, ..., b NULL, c INTEGER DEFAULT 5 } x S ::= { a NULL }", "S ::= SEQUENCE { a NULL, ..., b NULL, c INTEGER DEFAULT 5 } x S ::= { a NULL, c 6 }"),
      ("16.2", "C ::= CLASS { &id INTEGER UNIQUE, &T, &V &T } O C ::= { { &id 1, &T INTEGER, &V { ALL EXCEPT 1 } } } S ::= SEQUENCE { a C.&id ({O}), b C.&V ({O}{@a}) } x S ::= { a 1, b INTEGER : 2 }",
        "C ::= CLASS { &id INTEGER UNIQUE, &T, &V &T } O C ::= { { &id 1, &T INTEGER, &V { ALL EXCEPT 1 } } } S ::= SEQUENCE { a C.&id ({O}), b C.&V ({O}{@a}) } x S ::= { a 1, b BOOLEAN : TRUE }"),
      ("16.2", "T ::= VisibleString (UTCTime) x T ::= \"9912312359Z\"", "T ::= VisibleString (UTCTime) x T ::= \"abc\""),
      ("16.2", "C ::= CLASS { &T } S ::= SEQUENCE { a C.&T (NumericString) } x S ::= { a IA5String : \"12\" }",
        "C ::= CLASS { &T } S ::= SEQUENCE { a C.&T (NumericString) } x S ::= { a IA5String : \"abc\" }"),
      ("16.2", "C ::= CLASS { &T } S ::= SEQUENCE { a C.&T (DATE) } x S ::= { a TIME : \"2020-02-03\" }",
        "C ::= CLASS { &T } S ::= SEQUENCE { a C.&T (DATE) } x S ::= { a TIME : \"12:30:00\" }"),
      ("50.10", "S ::= SEQUENCE { a INTEGER (1..5) } T ::= S ({ a 3 })", "S ::= SEQUENCE { a INTEGER (1..5) } T ::= S ({ a 9 })"),
      ("X.683, 8.12", "S ::= SEQUENCE { a INTEGER (1..5) } A { S : v } ::= SEQUENCE { b S DEFAULT v } B ::= A { { a 3 } }",
        "S ::= SEQUENCE { a INTEGER (1..5) } A { S : v } ::= SEQUENCE { b S DEFAULT v } B ::= A { { a 9 } }"),
      ("C.6.4", "A { INTEGER (1..5) : Set } ::= INTEGER (Set) W ::= INTEGER (2..3) C ::= A { W }", "A { INTEGER (1..5) : Set } ::= INTEGER (Set) W ::= INTEGER (1..9) C ::= A { W }"),
      ("C.6.4", "A { INTEGER (1..5) : Set } ::= INTEGER (Set) W ::= INTEGER (2..3, ..., 5) C ::= A { W }",
        "A { INTEGER (1..5) : Set } ::= INTEGER (Set) W ::= INTEGER (2..3, ..., 9) C ::= A { W }"),
      ("49.7", s!"A0 ::= INTEGER (5) {far} T ::= INTEGER (A12)", s!"A0 ::= INTEGER (5) {far} T ::= INTEGER (A12 EXCEPT 5)")]

#guard values_of_their_kind

/-- spec 063 FR8: a module is looked at to its end, however long a set is, however deep a type stands and however far a name leads; and a type wherever it is written: in a
constraint, as what a parameter is given, as a setting of a class or of an object, and before a value (X.680, 49.7 and 50.10; X.681, 9.8, 10.6, 11.2 and 11.6; X.683, 8.12). -/
def modules_to_their_end : Bool :=
  let row (n : Nat) (of : Nat → String) (by_ : String := " ") : String := by_.intercalate ((List.range n).map of)
  let numbers := row 40 (fun i => toString (i + 10)) " | "
  let sizes := row 80 (fun i => s!"SIZE ({i + 5})") " | "
  let deep (first : String) := (List.range 70).foldl (fun own _ => s!"SEQUENCE OF {own}") s!"SEQUENCE \{ a NULL, ..., [[{first}: b NULL ]] }"
  let given (n : String) := row 12 (fun i => s!"P{i} \{ INTEGER : n } ::= SEQUENCE \{ a P{i + 1} \{ n } }") ++ " P12 { INTEGER : n } ::= SEQUENCE { a INTEGER (1..5) (n) } T ::= P0 { " ++ n ++ " }"
  let chain (last : String) := "C ::= CLASS { &next C OPTIONAL, &id INTEGER } " ++ row 40 (fun i => s!"o{i} C ::= \{ &next o{i + 1}, &id 1 }") ++ s!" o40 C ::= \{ {last} &id 1 }"
  let words := row 70 (fun i => s!"&f{i} INTEGER OPTIONAL") ", "
  let word (i : Nat) := String.ofList ['W', Char.ofNat (65 + i / 26), Char.ofNat (65 + i % 26)]
  let groups := row 70 (fun i => s!"[{word i} &f{i}]")
  let links (last : String) := row 20 (fun i => s!"C{i} ::= CLASS \{ &next C{i + 1} }") ++ " C20 ::= CLASS { &T, &n INTEGER } D ::= CLASS { &first C0, &v &first." ++ row 20 (fun _ => "&next") "." ++ last ++ " }"
  let q := "Q { INTEGER (1..5) : n } ::= INTEGER (0..n) P { T } ::= SEQUENCE { a T } "
  let canGetMore (body : String) : Option Bool := (specOf [withIn body]).bind fun own => ((own.type? "M" "T").toOption).map (·.isExtensible)
  canGetMore s!"T ::= OCTET STRING (SIZE (1..2, ...) | {sizes})" == some true && canGetMore s!"T ::= OCTET STRING (SIZE (1..2) | {sizes})" == some false &&
  isOnBothSides [
    ("50.10", s!"T ::= INTEGER (5..200) (5 | {numbers})", s!"T ::= INTEGER (5..200) (1 | {numbers})"),
    ("25.16", s!"T ::= {deep "2"}", s!"T ::= {deep "1"}"),
    ("50.10", given "3", given "9"),
    ("X.681, 11.2", chain "", chain "&next o0,"),
    ("X.681, 10.6", s!"C ::= CLASS \{ {words} } WITH SYNTAX \{ {groups} }", s!"C ::= CLASS \{ {words} } WITH SYNTAX \{ {groups} [TRUE] }"),
    ("X.681, 11.6", s!"C ::= CLASS \{ {words} } WITH SYNTAX \{ {groups} } o C ::= \{ {word 69} 5 }", s!"C ::= CLASS \{ {words} } WITH SYNTAX \{ {groups} } o C ::= \{ WW 5 }"),
    ("X.681, 9.8", links ".&T", links ".&n.&T"),
    ("50.10", "T ::= OCTET STRING (CONTAINING INTEGER (1..5) (3))", "T ::= OCTET STRING (CONTAINING INTEGER (1..5) (9))"),
    ("49.7", "P { T } ::= SEQUENCE { a T } A ::= P { INTEGER (1 | 2) }", "P { T } ::= SEQUENCE { a T } A ::= P { INTEGER (1 EXCEPT 1) }"),
    ("X.683, 8.12", q ++ "A ::= P { Q { 3 } }", q ++ "A ::= P { Q { 9 } }"),
    ("X.683, 8.12", q ++ "a Q { 3 } ::= 3", q ++ "a Q { 9 } ::= 3"),
    ("49.7", "C ::= CLASS { &t INTEGER (1 | 2) }", "C ::= CLASS { &t INTEGER (1 EXCEPT 1) }"),
    ("49.7", "C ::= CLASS { &T } o C ::= { &T INTEGER (1 | 2) }", "C ::= CLASS { &T } o C ::= { &T INTEGER (1 EXCEPT 1) }"),
    ("X.683, 8.6", "C ::= CLASS { &next C OPTIONAL } o { C : x } C ::= { &next x } p C ::= { } q C ::= o { p }",
      "C ::= CLASS { &next C OPTIONAL } o { C : x } C ::= { &next o { { &next x } } } p C ::= { } q C ::= o { p }")]

#guard modules_to_their_end

/-- spec 063 FR8: a type in a set has a value of the parent's root, and a set has a value, whichever side a number, a size or a name is written on, and also where the sides are
tables (X.680, 49.7 and C.6.2). What a type has got itself is in no set of its values (50.8), and stays under a constraint on its components (52.6). -/
def values_of_both_sides : Bool :=
  let c := "C ::= CLASS { &id INTEGER } "
  let table (n : Nat) (more : String := "") := s!"{c}Set C ::= \{ \{&id {n}}{more} } "
  let e := "E ::= ENUMERATED { a, b, ..., c } "
  let bits (by_ : String) := s!"T ::= BIT STRING \{ x(0) } {by_} t T ::= \{x}"
  let s := "S ::= SEQUENCE { a NULL, b BOOLEAN OPTIONAL, ..., c NULL } "
  isOnBothSides [
    ("C.6.2", "P ::= INTEGER (10) Q ::= INTEGER (ALL EXCEPT 0) X ::= P (INCLUDES Q)", "P ::= INTEGER (0) Q ::= INTEGER (ALL EXCEPT 0) X ::= P (INCLUDES Q)"),
    ("C.6.2", "P ::= INTEGER { ten(10) } (ten) Q ::= INTEGER (ALL EXCEPT 0) X ::= P (INCLUDES Q)", "P ::= INTEGER { ten(10) } (ten) Q ::= INTEGER { ten(20) } (ten) X ::= P (INCLUDES Q)"),
    ("C.6.2", "P ::= INTEGER (100..200) X ::= P (INCLUDES INTEGER (1..1000))", "P ::= INTEGER (100..200) X ::= P (INCLUDES INTEGER (1..99))"),
    ("C.6.2", table 50 ++ "X ::= C.&id ({Set}) (INCLUDES INTEGER (1..100))", table 500 ++ "X ::= C.&id ({Set}) (INCLUDES INTEGER (1..100))"),
    ("C.6.2", table 5 ++ "X ::= INTEGER (1..10) (INCLUDES C.&id ({Set}))", table 50 ++ "X ::= INTEGER (1..10) (INCLUDES C.&id ({Set}))"),
    ("C.6.2", table 50 ", ..." ++ "X ::= INTEGER (1..10) (INCLUDES C.&id ({Set}))", table 50 ++ "X ::= INTEGER (1..10) (INCLUDES C.&id ({Set}))"),
    ("C.6.2", "P ::= OCTET STRING (SIZE (10)) X ::= P (INCLUDES OCTET STRING (SIZE (1..100)))", "P ::= OCTET STRING (SIZE (10, ...)) X ::= P (INCLUDES OCTET STRING (SIZE (11..100)))"),
    -- A size comes from objects, too, as what they have in a field or as a type with a table.
    ("49.7", table 5 ++ "T ::= OCTET STRING (SIZE (Set.&id)) (SIZE (1..6))", table 5 ++ "T ::= OCTET STRING (SIZE (Set.&id)) (SIZE (6))"),
    ("49.7", table 5 ++ "N ::= C.&id ({Set}) T ::= IA5String (SIZE (N))", table 5 ++ "N ::= C.&id ({Set}) T ::= IA5String (SIZE (1..4)) (SIZE (N))"),
    ("49.7", table 50 ", ..." ++ "N ::= C.&id ({Set}) T ::= IA5String (SIZE (1..10)) (SIZE (N))", table 50 ++ "N ::= C.&id ({Set}) T ::= IA5String (SIZE (1..10)) (SIZE (N))"),
    ("49.7", "C ::= CLASS { &S INTEGER } o C ::= { &S {5} } T ::= OCTET STRING (SIZE (o.&S))", "C ::= CLASS { &S INTEGER } o C ::= { &S {5} } T ::= OCTET STRING (SIZE (o.&S)) (SIZE (4))"),
    ("16.2", table 9 ++ "N ::= C.&id ({Set}) " ++ bits "(SIZE (N))", table 0 ++ "N ::= C.&id ({Set}) " ++ bits "(SIZE (N))"),
    -- What an object has in a field is a value where the field has one (X.681, 15.5).
    ("16.2", c ++ "o C ::= { &id 5 } T ::= INTEGER (1 | o.&id) x T ::= 5", c ++ "o C ::= { &id 5 } T ::= INTEGER (1 | o.&id) x T ::= 6"),
    ("50.10", c ++ "o C ::= { &id 5 } T ::= INTEGER (1..5) (o.&id)", c ++ "o C ::= { &id 5 } T ::= INTEGER (1..4) (o.&id)"),
    ("49.7", "P ::= OCTET STRING (SIZE (4..5)) X ::= P (INCLUDES P)", "P ::= OCTET STRING (SIZE (4..5)) X ::= P (ALL EXCEPT INCLUDES P)"),
    ("49.7", bits "(SIZE (5)) (SIZE (5..6))", bits "(SIZE (5)) (SIZE (6))"),
    ("49.7", bits "(SIZE (5) | SIZE (6))", bits "(SIZE (5) ^ SIZE (6))"),
    ("16.2", bits "(SIZE (1..10) EXCEPT SIZE (5))", "T ::= BIT STRING { x(0) } (SIZE (0)) t T ::= {x}"),
    ("50.8", e ++ "T ::= E (b)", e ++ "T ::= E (c)"),
    ("50.8", e ++ "S E ::= { a | b }", e ++ "S E ::= { a | c }"),
    ("50.8", "C ::= CHOICE { a NULL, ..., b NULL } T ::= C (a : NULL)", "C ::= CHOICE { a NULL, ..., b NULL } T ::= C (b : NULL)"),
    ("50.8", "S ::= SEQUENCE { a NULL, ..., b NULL } T ::= S ({ a NULL })", "S ::= SEQUENCE { a NULL, ..., b NULL } T ::= S ({ a NULL, b NULL })"),
    ("49.7", e ++ "T ::= E (ALL EXCEPT a)", e ++ "T ::= E (ALL EXCEPT (a | b))"),
    ("16.2", e ++ "x E ::= c T ::= E (ALL EXCEPT a) y T ::= b", e ++ "T ::= E (ALL EXCEPT a) x T ::= c"),
    ("16.2", s ++ "T ::= S (WITH COMPONENTS { ..., b ABSENT }) x T ::= { a NULL, c NULL }", s ++ "T ::= S (WITH COMPONENTS { ..., b ABSENT }) x T ::= { a NULL, b TRUE, c NULL }")]

#guard values_of_both_sides

/-- What draws numbers, for modules that nobody has written (Knuth's multiplier with 64 bits). -/
abbrev Draw := StateM Nat

def draw (n : Nat) : Draw Nat := modifyGet fun s =>
  let s := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
  (s / 2 ^ 33 % n, s)

/-- A set of values of whole numbers (`kind` 0), octets (1), an enumeration that can get more (2) or bits with names (3), over the numbers from 0 to 6, in which `B` is a type. -/
def drawSet (kind : Nat) : (depth : Nat) → Draw String
  | 0 => do
    let (n, m, i) := (← draw 7, ← draw 7, ← draw 7)
    if kind = 0 then return [s!"{n}", s!"{n}..MAX", s!"MIN..{n}", s!"{n}<..{m + 3}", "INCLUDES B", s!"{n}..{n + m % 3}", s!"{n} | {m}"][i]!
    else if kind = 2 then return ["a", "b", "c", "INCLUDES B"][i % 4]!
    else return [s!"SIZE ({n})", s!"SIZE ({n}..MAX)", s!"SIZE ({n} | {m})", "INCLUDES B", s!"SIZE ({n}..{n + m % 3})", s!"SIZE ({n}..{n + 2}, ..., {m})", s!"SIZE ({m})"][i]!
  | depth + 1 => do
    let (a, b) := (← drawSet kind depth, ← drawSet kind depth)
    return [s!"({a}) | ({b})", s!"({a}) ^ ({b})", s!"({a}) EXCEPT ({b})", s!"ALL EXCEPT ({a})", a, a][← draw 6]!

def drawConstraint (kind : Nat) : Draw String := do
  let (root, more) := (← drawSet kind (← draw 3), ← drawSet kind (← draw 2))
  return [s!"({root}, ...)", s!"({root}, ..., {more})", s!"({root})", s!"({root})"][← draw 4]!

/-- Types with one or two constraints, `X` and `Y`, and what both have in common, `Z`. -/
def drawModule (kind : Nat) : Draw String := do
  let of := ["INTEGER", "OCTET STRING", "E", "BIT STRING { x(0), y(2) }"][kind]!
  let some_ : Draw String := do if (← draw 2) = 0 then drawConstraint kind else return s!"{← drawConstraint kind} {← drawConstraint kind}"
  let b := (← drawConstraint kind).replace "INCLUDES B" (["1..3", "SIZE (1..3)", "a", "SIZE (1..3)"][kind]!)
  return s!"E ::= ENUMERATED \{ a, b, ..., c } B ::= {of} {b} X ::= {of} {← some_} Y ::= {of} {← some_} Z ::= X (INCLUDES Y)"

/-- spec 063 FR8: whether a type has a value is what trying all values says, in modules that a program writes: for `X`, whose last constraint can let more in than its root, and for
what `X` and `Y` have in common (X.680, 49.7 and C.6.2). -/
def empty_types_have_no_value : Bool :=
  let values (kind : Nat) : List Val := match kind with
    | 0 => (List.range 18).map fun (n : Nat) => .integer (Int.ofNat n - 3)
    | 1 => (List.range 14).map fun n => .octets ⟨Array.replicate n 0⟩
    | 2 => .unknown (.integer 9) :: ["a", "b", "c"].map .enumerated
    | _ => [[], [true], [false, false, true], [true, false, true]].map .bits
  (List.range 200).all fun i =>
    let kind := i % 4
    (specOf [withIn ((drawModule kind).run' (7 + 1000003 * i))]).any fun spec => ["X", "Z"].all fun name => match spec.type? "M" name with
      | .ok own =>
        let hasOne := (values kind).any fun value => belongs spec spec.fuel [] own value matches .ok true
        isEmptyType spec own != hasOne && (values kind).all fun value => (belongs spec spec.fuel [] own value).isOk
      | .error _ => false

#guard empty_types_have_no_value

/-- spec 063 FR8: a type is looked at wherever it is written, also in what is read only when its governor is known: for a tag of the universal class (X.680, 31.2.5) and a value that its
parent has not (50.10). An exception identifier is a value of its type (53.2). -/
def types_wherever_they_stand : Bool :=
  let c := "C ::= CLASS { &id INTEGER UNIQUE, &T OPTIONAL } WITH SYNTAX { [UNIVERSAL &id] [TYPE &T] } "
  let bare := "C ::= CLASS { &id INTEGER UNIQUE, &T OPTIONAL } "
  -- Each has a type at one place; the same must be right there with a type that is right.
  let places : List (String → String) := [
    fun w => s!"T ::= SEQUENCE \{ COMPONENTS OF SEQUENCE \{ a {w} } }", fun w => s!"T ::= SEQUENCE \{ a NULL, ... ! {w} : 5 }", fun w => s!"T ::= CHOICE \{ a NULL, ... ! {w} : 5 }",
    fun w => s!"T ::= ENUMERATED \{ a, ... ! {w} : 5 }", fun w => s!"T ::= INTEGER (CONSTRAINED BY \{ {w} : 5 })", fun w => s!"T ::= INTEGER (CONSTRAINED BY \{ {w} })",
    fun w => s!"{bare}S ::= SEQUENCE \{ a C.&id (\{ \{ &id 1, &T {w} } }) }", fun w => s!"{bare}o \{ T } C ::= \{ &id 1, &T T } p C ::= o \{ {w} }",
    fun w => s!"{bare}P \{ C : O } ::= SEQUENCE \{ a C.&id (\{O}) } A ::= P \{ \{ \{ &id 1, &T {w} } } }", fun w => s!"P \{ {w} : n } ::= INTEGER (n)",
    fun w => s!"P \{ T } ::= SEQUENCE \{ a T, b {w} }", fun w => s!"P \{ T } ::= SEQUENCE \{ a T } B ::= P \{ SEQUENCE \{ a {w} } }"]
  places.all (fun at_ => broken (withIn (at_ "[5] INTEGER (1..9) (4 | 5)")) == some [] && (broken (withIn (at_ "[UNIVERSAL 5] INTEGER (1..9) (4 | 5)"))).any (·.contains "31.2.5") &&
    (broken (withIn (at_ "INTEGER (1..9) (5 | 10)"))).any (·.contains "50.10")) &&
  -- The same word can be one of a class's syntax.
  broken (withIn (c ++ "o C ::= { UNIVERSAL 5 TYPE INTEGER }")) == some [] &&
  isOnBothSides [
    ("31.2.5", "T ::= [TAG: APPLICATION 5] INTEGER", "T ::= [TAG: UNIVERSAL 5] INTEGER"), ("31.2.5", "n INTEGER ::= 5 T ::= [n] INTEGER", "n INTEGER ::= 5 T ::= [UNIVERSAL n] INTEGER"),
    ("53.2", "T ::= SEQUENCE { a NULL, ... ! INTEGER (1..5) : 5 }", "T ::= SEQUENCE { a NULL, ... ! INTEGER (1..5) : 6 }")]

#guard types_wherever_they_stand

/-! ## What the second reading of X.681, X.682 and X.683 found -/

/-- Whether each pair is right on one side and wrong on the other by the rule that it names, in modules with these tags, read with others. -/
def isOnBothSidesWith (tags : String) (others : List String) (all : List (String × String × String)) : Bool :=
  let faults (body : String) : Option (List String) := (specOf (others ++ [withIn body tags])).map fun spec => (spec.wrong.map (·.rule)).eraseDups
  all.all fun (rule, right, wrong) => faults right == some [] && (faults wrong).any (·.contains rule)

/-- spec 063 FR8: classes (X.681, 9 and 10): a default is what its field asks for; the links in the path of a type are objects; a name of capital letters is a type's
or a class's by what it is assigned or given; no value field has an open type in it; and what the syntax of a class may be. -/
def reading_of_classes : Bool := isOnBothSides [
  ("X.681, 9.6", "C ::= CLASS { &v INTEGER (1..3) DEFAULT 3 }", "C ::= CLASS { &v INTEGER (1..3) DEFAULT 4 }"),
  ("X.681, 9.8 b", "C ::= CLASS { &T DEFAULT INTEGER, &v &T DEFAULT 5 }", "C ::= CLASS { &T DEFAULT INTEGER, &v &T DEFAULT TRUE }"),
  ("X.681, 9.9", "C ::= CLASS { &V INTEGER DEFAULT { 1 | 2 } }", "C ::= CLASS { &V INTEGER DEFAULT { TRUE } }"),
  ("X.681, 9.10 b", "C ::= CLASS { &T DEFAULT INTEGER, &V &T DEFAULT { 1 } }", "C ::= CLASS { &T DEFAULT INTEGER, &V &T DEFAULT { TRUE } }"),
  ("X.681, 9.11", "D ::= CLASS { &id INTEGER } d D ::= { &id 1 } C ::= CLASS { &o D DEFAULT d }",
    "D ::= CLASS { &id INTEGER } E ::= CLASS { &x BOOLEAN } e E ::= { &x TRUE } C ::= CLASS { &o D DEFAULT e }"),
  ("X.681, 9.12", "D ::= CLASS { &id INTEGER } S D ::= { { &id 1 } } C ::= CLASS { &S D DEFAULT { S } }",
    "D ::= CLASS { &id INTEGER } E ::= CLASS { &x BOOLEAN } S E ::= { { &x TRUE } } C ::= CLASS { &S D DEFAULT { S } }"),
  ("X.681, 9.8", "O ::= CLASS { &Type } C ::= CLASS { &o O, &v &o.&Type }", "O ::= CLASS { &Type } C ::= CLASS { &O O, &v &O.&Type }"),
  ("X.681, 11.7", "INT ::= INTEGER C ::= CLASS { &code INT } c C ::= { &code 5 }", "INT ::= INTEGER C ::= CLASS { &code INT } c C ::= { &code TRUE }"),
  ("X.681, 11.7", "C { K } ::= CLASS { &o K } D ::= CLASS { &id INTEGER } d D ::= { &id 1 } E ::= C { D } e E ::= { &o d }",
    "C { K } ::= CLASS { &o K } E ::= C { INTEGER } e E ::= { &o TRUE }"),
  ("X.681, 14.2 a", "O ::= CLASS { &id INTEGER } C ::= CLASS { &v SEQUENCE { a O.&id } }", "O ::= CLASS { &Type } C ::= CLASS { &v SEQUENCE { a O.&Type } }"),
  ("X.681, 14.2 a", "O ::= CLASS { &id INTEGER } C ::= CLASS { &V O.&id }", "O ::= CLASS { &Type } C ::= CLASS { &V O.&Type }"),
  -- 10.6: a word of the syntax is never a setting.
  ("X.681, 11.6", "C ::= CLASS { &Type OPTIONAL, &code INTEGER } WITH SYNTAX { [&Type] RESULT &code } c C ::= { RESULT 5 }",
    "C ::= CLASS { &Type OPTIONAL, &code INTEGER } WITH SYNTAX { [&Type] RESULT &code } c C ::= { INTEGER 5 }"),
  ("X.681, 10.12 b", "D ::= CLASS { &id INTEGER } C ::= CLASS { &o D OPTIONAL, &v INTEGER } WITH SYNTAX { [OBJ &o] VALUE &v }",
    "D ::= CLASS { &id INTEGER } C ::= CLASS { &o D OPTIONAL, &v INTEGER } WITH SYNTAX { [&o] &v }"),
  ("X.681, 10.12 b", "D ::= CLASS { &id INTEGER } C ::= CLASS { &V INTEGER OPTIONAL, &O D } WITH SYNTAX { [VALUES &V] OF &O }",
    "D ::= CLASS { &id INTEGER } C ::= CLASS { &V INTEGER OPTIONAL, &O D } WITH SYNTAX { [&V] &O }"),
  ("X.681, 10.12 c", "C ::= CLASS { &a INTEGER OPTIONAL, &b INTEGER OPTIONAL, &c INTEGER } WITH SYNTAX { [A &a [B &b]] C &c }",
    "C ::= CLASS { &a INTEGER OPTIONAL, &b INTEGER OPTIONAL, &c INTEGER } WITH SYNTAX { [A &a [B &b]] B &c }")]

#guard reading_of_classes

/-- spec 063 FR8: objects and sets of them (X.681, 8.2, 9.7, 11 and 12), also where they are written inside of others, and what is taken from them (X.681, 15): through
links that are sets, from one object or from a set of them as Table 1 says, and nothing where all cells are empty. -/
def reading_of_objects : Bool := isOnBothSides [
  ("X.681, 11.5", "C ::= CLASS { &a INTEGER } c C ::= { &a 5 }", "C ::= CLASS { &a INTEGER } c C ::= { A 5 }"),
  ("X.681, 11.7", "C ::= CLASS { &id INTEGER, &v INTEGER } S C ::= { { &id 1, &v 2 } }", "C ::= CLASS { &id INTEGER, &v INTEGER } S C ::= { { &id 1, &v TRUE } }"),
  ("X.681, 9.7", "C ::= CLASS { &id INTEGER UNIQUE } D ::= CLASS { &S C } d D ::= { &S { { &id 1 } | { &id 2 } } }",
    "C ::= CLASS { &id INTEGER UNIQUE } D ::= CLASS { &S C } d D ::= { &S { { &id 1 } | { &id 1 } } }"),
  ("X.681, 12.2", "C ::= CLASS { &id INTEGER, &Next C OPTIONAL } T C ::= { { &id 2 } } S C ::= { { &id 1, &Next { T } } }",
    "C ::= CLASS { &id INTEGER, &Next C OPTIONAL } S C ::= { { &id 1, &Next { S } } }"),
  ("X.681, 12.3", "C ::= CLASS { &id INTEGER } S C ::= { ... }", "C ::= CLASS { &id INTEGER } a C ::= { &id 1 } S C ::= { a EXCEPT a, ... }"),
  ("X.681, 8.2", "D ::= CLASS { &id INTEGER } C ::= CLASS { &E D } e D ::= { &id 1 } o C ::= { &E { e } } S D ::= { o.&E }",
    "D ::= CLASS { &id INTEGER } E ::= CLASS { &x BOOLEAN } C ::= CLASS { &E E } e E ::= { &x TRUE } o C ::= { &E { e } } S D ::= { o.&E }"),
  -- 14.3: braces around an object are a table, and around no object a value.
  ("16.2", "C ::= CLASS { &v INTEGER } a C ::= { &v 1 } A ::= C.&v ({ a }) x A ::= 1", "C ::= CLASS { &v INTEGER } a C ::= { &v 1 } A ::= C.&v ({ a }) x A ::= 2"),
  ("16.2", "C ::= CLASS { &v SEQUENCE { a INTEGER } } A ::= C.&v ({ a 1 }) x A ::= { a 1 }", "C ::= CLASS { &v SEQUENCE { a INTEGER } } A ::= C.&v ({ a 1 }) x A ::= { a 2 }"),
  -- 15.2 and 15.10: through a set in the path; 15.12: all cells empty.
  ("16.2", "E ::= CLASS { &code INTEGER UNIQUE } O ::= CLASS { &Linked O OPTIONAL, &Errors E OPTIONAL } o O ::= { &Errors { { &code 1 } } } p O ::= { &Linked { o } } S O ::= { p } Y INTEGER ::= { S.&Linked.&Errors.&code } y Y ::= 1",
    "E ::= CLASS { &code INTEGER UNIQUE } O ::= CLASS { &Linked O OPTIONAL, &Errors E OPTIONAL } o O ::= { &Errors { { &code 1 } } } p O ::= { &Linked { o } } S O ::= { p } Y INTEGER ::= { S.&Linked.&Errors.&code } y Y ::= 2"),
  ("X.681, 15.12", "E ::= CLASS { &code INTEGER UNIQUE } O ::= CLASS { &Errors E OPTIONAL } o O ::= { &Errors { { &code 1 } } } S O ::= { o, ... } T ::= E.&code ({ S.&Errors })",
    "E ::= CLASS { &code INTEGER UNIQUE } O ::= CLASS { &Errors E OPTIONAL } o O ::= { } S O ::= { o, ... } T ::= E.&code ({ S.&Errors })"),
  -- 15.7: the set of one object; 15.5 and 15.11: what Table 1 does not permit.
  ("16.2", "C ::= CLASS { &V INTEGER } o C ::= { &V { 1 | 2 } } T INTEGER ::= { o.&V } t T ::= 2", "C ::= CLASS { &V INTEGER } o C ::= { &V { 1 | 2 } } T INTEGER ::= { o.&V } t T ::= 3"),
  ("X.681, 15.11", "C ::= CLASS { &Type } o C ::= { &Type INTEGER } T ::= o.&Type t T ::= 1", "C ::= CLASS { &Type } S C ::= { { &Type INTEGER } | { &Type BOOLEAN } } T ::= S.&Type"),
  ("X.681, 15.11", "C ::= CLASS { &Type, &v &Type } o C ::= { &Type INTEGER, &v 1 } x INTEGER ::= o.&v", "C ::= CLASS { &Type, &v &Type } S C ::= { { &Type INTEGER, &v 1 } } T ::= S.&v"),
  -- C.6.2 with values from objects.
  ("C.6.2", "C ::= CLASS { &v INTEGER } S C ::= { { &v 7 } | { &v 9 } } Z ::= INTEGER (0..8) (S.&v)", "C ::= CLASS { &v INTEGER } S C ::= { { &v 7 } | { &v 9 } } Z ::= INTEGER (0..5) (S.&v)")]

#guard reading_of_objects

/-- spec 063 FR8: tables (X.682, 10 and annex A): a set of the class of the field, components that are values, and the levels behind `@`; an open type beside a component
that nothing tells from it (X.681, 14.2 b, and X.680, 52.7.3). -/
def reading_of_tables : Bool := isOnBothSides [
  ("X.682, 10.4", "C ::= CLASS { &id INTEGER } S C ::= { { &id 1 } } A ::= C.&id ({S})", "C ::= CLASS { &id INTEGER } D ::= CLASS { &id INTEGER } S D ::= { { &id 1 } } A ::= C.&id ({S})"),
  ("X.682, 10.15", "C ::= CLASS { &id INTEGER UNIQUE, &Type } S C ::= { { &id 1, &Type NULL } } A ::= SEQUENCE { id C.&id ({S}), v C.&Type ({S}{@id}) }",
    "C ::= CLASS { &id INTEGER UNIQUE, &Type } D ::= CLASS { &id INTEGER UNIQUE, &Type } S D ::= { { &id 1, &Type NULL } } A ::= SEQUENCE { id C.&id ({S}), v C.&Type ({S}{@id}) }"),
  ("X.682, 10.15", "C ::= CLASS { &id INTEGER UNIQUE, &Type } S C ::= { { &id 1, &Type NULL } } A ::= SEQUENCE { id C.&id ({S}), v C.&Type ({S}{@id}) }",
    "C ::= CLASS { &id INTEGER UNIQUE, &Type } S C ::= { { &id 1, &Type NULL } } A ::= SEQUENCE { t C.&Type ({S}), v C.&Type ({S}{@t}) }"),
  -- 10.7 and 10.10: one point is the sequence around it, each point more one level up.
  ("X.682, 10.9", "C ::= CLASS { &id INTEGER UNIQUE, &Type } S C ::= { { &id 1, &Type NULL } } A ::= SEQUENCE { id C.&id ({S}), b SEQUENCE OF SEQUENCE { v C.&Type ({S}{@...id}) } }",
    "C ::= CLASS { &id INTEGER UNIQUE, &Type } S C ::= { { &id 1, &Type NULL } } A ::= SEQUENCE { id C.&id ({S}), b SEQUENCE OF SEQUENCE { v C.&Type ({S}{@.id}) } }"),
  ("16.2", "B ::= TYPE-IDENTIFIER S B ::= { { INTEGER IDENTIFIED BY {1 2 1} } | { BOOLEAN IDENTIFIED BY {1 2 2} } } T ::= INSTANCE OF B ({S}) x T ::= { type-id {1 2 2}, value BOOLEAN : TRUE }",
    "B ::= TYPE-IDENTIFIER S B ::= { { INTEGER IDENTIFIED BY {1 2 1} } | { BOOLEAN IDENTIFIED BY {1 2 2} } } T ::= INSTANCE OF B ({S}) x T ::= { type-id {1 2 1}, value BOOLEAN : TRUE }")] &&
  isOnBothSidesWith "EXPLICIT TAGS" [] [
    ("29.3", "O ::= CLASS { &Type } A ::= CHOICE { a [0] O.&Type, b INTEGER }", "O ::= CLASS { &Type } A ::= CHOICE { a O.&Type, b INTEGER }"),
    ("27.3", "O ::= CLASS { &Type } A ::= SET { a [0] O.&Type, b INTEGER }", "O ::= CLASS { &Type } A ::= SET { a O.&Type, b INTEGER }"),
    ("25.6.1", "O ::= CLASS { &Type } A ::= SEQUENCE { a O.&Type, b INTEGER }", "O ::= CLASS { &Type } A ::= SEQUENCE { a O.&Type OPTIONAL, b INTEGER }"),
    ("25.6.1", "A ::= SEQUENCE { a INTEGER OPTIONAL, ... }", "O ::= CLASS { &Type } A ::= SEQUENCE { a O.&Type OPTIONAL, ... }")]

#guard reading_of_tables

/-- spec 063 FR8: the tag of a value of a field in XML is the name of the type that is written for the field, in its class or in an object (X.681, 14.10, 14.12 and 15.6),
and ENCODED BY takes an object identifier by its name (X.682, 11.3). -/
def reading_of_names : Bool := isOnBothSides [
  ("26.10", "Foo ::= INTEGER C ::= CLASS { &v Foo } L ::= SEQUENCE OF C.&v a ::= <L><Foo>5</Foo></L>", "Foo ::= INTEGER C ::= CLASS { &v Foo } L ::= SEQUENCE OF C.&v a ::= <L><INTEGER>5</INTEGER></L>"),
  ("26.10", "Foo ::= INTEGER C ::= CLASS { &T } o C ::= { &T Foo } L ::= SEQUENCE OF o.&T a ::= <L><Foo>5</Foo></L>", "Foo ::= INTEGER C ::= CLASS { &T } o C ::= { &T Foo } L ::= SEQUENCE OF o.&T a ::= <L><INTEGER>5</INTEGER></L>"),
  ("14.9", "rules OBJECT IDENTIFIER ::= {2 1 2 1} A ::= OCTET STRING (CONTAINING INTEGER ENCODED BY rules)", "rules INTEGER ::= 5 A ::= OCTET STRING (CONTAINING INTEGER ENCODED BY rules)")]

#guard reading_of_names

/-- spec 063 FR8: what the second reading of X.690 found: a time goes over the end of a year in UTC, both ways, and out of the years with four digits it has no such
form (11.7.1 and 11.8.1); minutes of a difference that are zero go (11.9.1 b); and an escape sequence that nobody knows is refused (8.23.5.1; docs/open-points.md). -/
def reading_of_x690 : Bool :=
  let utc (isShort : Bool) (text : String) : Option String := (GeneralTime.read isShort text.toList).bind (·.write isShort)
  let escapes (register : Option (List Registered)) (own : Octets) := (wrongEscapes register false "TeletexString" false own.length [] own).map (·.rule)
  utc true "000101000000+0100" == some "991231230000Z" && utc true "991231230000-0100" == some "000101000000Z" &&
  utc false "20000101000000+0100" == some "19991231230000Z" && utc false "20001231230000-0100" == some "20010101000000Z" &&
  utc false "20000301000000+0100" == some "20000229230000Z" && utc false "19000301000000+0100" == some "19000228230000Z" &&
  utc false "00000101000000+0100" == none && utc false "99991231230000-0100" == none &&
  (Time.read "10:00+02:00").map (·.write) == some "10:00+02" && (Time.read "10:00+02:01").map (·.write) == some "10:00+02:01" &&
  escapes none [0x1B, 0x28, 0x7E] == some "X.690, 8.23.5.1" && escapes (some [⟨102, [(0, [0x28, 0x7E])]⟩]) [0x1B, 0x28, 0x7E] == none

#guard reading_of_x690

/-- spec 063 FR8: parameters that come back (X.683, 8.7, 8.8 and 8.11): given alone and without a comment, or without any parameter; through what is OPTIONAL, and a
default is not; and no governor that needs what is defined. Objects that are written alike in two modules are two (X.683, 9.8). -/
def reading_of_parameters : Bool := isOnBothSides [
  ("X.683, 8.7", "L { T } ::= SEQUENCE { e T, n L { T } OPTIONAL } I ::= L { INTEGER }", "L { T } ::= SEQUENCE { e T, n L { [0] T } OPTIONAL } I ::= L { INTEGER }"),
  ("X.683, 8.7", "L { T } ::= SEQUENCE { e T, n L { T } OPTIONAL } I ::= L { INTEGER }", "L { T } ::= SEQUENCE { e T, n L { T -- c -- } OPTIONAL } I ::= L { INTEGER }"),
  ("X.683, 8.8", "L { T } ::= CHOICE { e T, n L { T } } I ::= L { INTEGER }", "L { T } ::= SEQUENCE { e T, n L { T } DEFAULT { e 1 } }"),
  ("X.683, 8.8", "C { T } ::= CLASS { &v T, &o D OPTIONAL } D ::= C { INTEGER }", "C { T } ::= CLASS { &v T, &o D } D ::= C { INTEGER }"),
  ("X.683, 8.11", "B { G : g } ::= INTEGER (g) G ::= INTEGER (1..9) A ::= B { 5 }", "B { G : g } ::= INTEGER (g) G ::= INTEGER (A) A ::= B { 5 }")] &&
  isOnBothSidesWith "AUTOMATIC TAGS" ["O DEFINITIONS AUTOMATIC TAGS ::= BEGIN C ::= CLASS { &id INTEGER UNIQUE } n INTEGER ::= 1 S C ::= { { &id n } } END"] [
    ("16.2", "IMPORTS C, S FROM O; n INTEGER ::= 2 T C ::= { { &id n } | S } t C.&id ({T}) ::= 1", "IMPORTS C, S FROM O; n INTEGER ::= 2 T C ::= { { &id n } | S } t C.&id ({T}) ::= 3"),
    ("16.2", "IMPORTS C, S FROM O; n INTEGER ::= 2 T C ::= { { &id n } | S } t C.&id ({T}) ::= 2", "IMPORTS C, S FROM O; n INTEGER ::= 2 T C ::= { { &id n } | S } t C.&id ({T}) ::= 4")]

#guard reading_of_parameters

/-- spec 063 FR8: a value by its name is one of the type that takes it (X.680, C.6.1, sentence 2), and the modules that the text itself gives can be imported from by their
identifiers (X.680, 13.12, 42.1.1, B.2 and D.2). -/
def values_by_name : Bool := isOnBothSides [
  ("C.6.1", "a VisibleString ::= \"20201230101500Z\" b GeneralizedTime ::= a", "a VisibleString ::= \"noon\" b GeneralizedTime ::= a"),
  ("C.6.1", "a GeneralizedTime ::= \"20201230101500Z\" b VisibleString ::= a", "a GeneralizedTime ::= \"20201230101500Z\" b UTCTime ::= a"),
  ("C.6.1", "a VisibleString ::= \"123\" b NumericString ::= a", "a VisibleString ::= \"abc\" b NumericString ::= a"),
  ("C.6.1", "a TIME ::= \"1985-04-12\" b DATE ::= a", "a TIME ::= \"12:00\" b DATE ::= a"),
  ("13.12", "IMPORTS cr, lf FROM ASN1-CHARACTER-MODULE { 2 1 0 0 0 }; x IA5String ::= {cr, lf}",
    "IMPORTS cr, lf FROM ASN1-CHARACTER-MODULE; x IA5String ::= {cr, lf}"),
  ("16.2", "IMPORTS YEAR FROM DefinedTimeTypes { 2 1 0 0 3 }; x YEAR ::= \"1985\"",
    "IMPORTS YEAR FROM DefinedTimeTypes { 2 1 0 0 3 }; x YEAR ::= \"1985-04\""),
  ("16.2", "IMPORTS ber FROM ASN1-Object-Identifier-Module { 2 1 0 0 1 }; A ::= OBJECT IDENTIFIER (ber) x A ::= {2 1 1}",
    "IMPORTS ber FROM ASN1-Object-Identifier-Module { 2 1 0 0 1 }; A ::= OBJECT IDENTIFIER (ber) x A ::= {2 1 2}")]

#guard values_by_name

/-- spec 063 FR8: numbers that would need more memory or time than there is are answered without them: exponents of REAL (X.680, 21.3 and 51.4.2), repetitions in a
pattern (X.680, A.2.10), bits by their names (X.680, 22.15), and sizes (X.680, 49.7). -/
def large_numbers : Bool :=
  let pattern (text value : String) : Option Bool := (Regex.read (fun _ => none) text.toList).map (·.matches (value.toList.map Char.toNat))
  isOnBothSides [
    ("16.2", "A ::= REAL (0..1E99999999999) a A ::= 1E99999999998", "A ::= REAL (0..1E99999999999) a A ::= -1E99999999998"),
    ("16.2", "A ::= REAL (0..1) a A ::= 1E-99999999998", "A ::= REAL (1E-99999999999..1E-99999999998) a A ::= 1E-99999999997"),
    ("16.2", "A ::= REAL (0..1E9) a A ::= {mantissa 1, base 2, exponent 29}", "A ::= REAL (0..1E9) a A ::= {mantissa 1, base 2, exponent 30}"),
    ("21.8", "R ::= REAL (WITH COMPONENTS {..., base (2)}) r R ::= 1E-300", "R ::= REAL (WITH COMPONENTS {..., base (2)}) r R ::= 1E-99999999998"),
    ("22.13", "T ::= BIT STRING { a(0), b(1048575) } x T ::= {b}", "T ::= BIT STRING { a(0), b(2147483647) } x T ::= {b}")] &&
  pattern "(a*)#(4294967295,)" "aaa" == some true && pattern "(a*)#2147483647" "ab" == none.or (some false) && pattern "a#(4294967295,)" "aaa" == some false

#guard large_numbers

end Crypto.Test.Asn1
