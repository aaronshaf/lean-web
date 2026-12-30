import Ecma.Meta.Decide
import Web.Idl.Attributes

/-!
# Cases for IDL fragments

A fragment is read by the text's own grammar, and `Rules.broken` names what it does not satisfy of the text's requirements (Web IDL, Conformance).
Each case breaks what it names, and nothing else. The last ones are fragments of the text itself, and of others, that satisfy everything.
-/

namespace Web.Idl.RulesTest

open Ecma

/-- `[Exposed=*] interface I {}; dictionary D { long a; };`, which the cases are read with. -/
def around : Fragments :=
  [.holder ⟨.interface, false, t%"I", none, [], [.mk t%"Exposed" .wildcard], 0⟩,
   .dictionary ⟨false, t%"D", none, [⟨t%"a", .plain t%"long" [], false, none, []⟩], []⟩]

/-- What a fragment breaks beside `around`; none when it is no fragment. -/
def breaks (text : Text) : Option (List Name) := match definitions text with
  | .ok all => some (Rules.broken (around ++ all))
  | .error _ => none

/-- spec 020 FR2: what the cases are read with is what the reader gives for these words. -/
theorem around_is_read :
    (match definitions t%"[Exposed=*] interface I {}; dictionary D { long a; };" with
      | .ok [.holder ⟨.interface, false, i, none, [], [.mk e .wildcard], 0⟩, .dictionary ⟨false, d, none, [⟨a, .plain long [], false, none, []⟩], []⟩] =>
        [i, e, d, a, long] == [t%"I", t%"Exposed", t%"D", t%"a", t%"long"]
      | _ => false) = true := by kernel_decides

/-- spec 020 FR2: names, inheritance and what each kind of definition needs (Web IDL §2.1 to §2.7). -/
theorem definitions_cases :
    breaks t%"" = some [] ∧
    breaks t%"enum I { \"a\" };" = some [n%"definitionsHaveTheirOwnNames"] ∧
    breaks t%"dictionary E { long _constructor; };" = some [n%"noNameIsReserved"] ∧
    breaks t%"dictionary E { long toString; };" = some [n%"noNameIsReserved"] ∧
    -- An identifier has one underscore at most in front, and `constructor` is no identifier.
    breaks t%"dictionary E { long __a; };" = none ∧ breaks t%"dictionary E { long constructor; };" = none ∧
    breaks t%"dictionary E { long _interface; };" = some [] ∧
    breaks t%"partial interface J {};" = some [n%"partialsHaveTheirWhole"] ∧
    breaks t%"[Exposed=*] interface A : B {}; [Exposed=*] interface B : A {};" = some [n%"interfacesInheritWithoutACycle"] ∧
    breaks t%"interface A {};" = some [n%"interfacesAreExposed"] ∧
    breaks t%"namespace A {};" = some [n%"namespacesAreExposed"] ∧
    breaks t%"I includes D;" = some [n%"includesNameBoth"] ∧
    breaks t%"callback interface A { undefined a(); undefined b(); };" = some [n%"callbackInterfacesHaveOneOperation"] ∧
    breaks t%"dictionary A : B {}; dictionary B : A {};" = some [n%"dictionariesInheritWithoutACycle"] ∧
    breaks t%"dictionary A { sequence<A> all; };" = some [n%"dictionariesDoNotIncludeThemselves"] ∧
    breaks t%"dictionary A { B b; }; dictionary B { long c; };" = some [] ∧
    breaks t%"dictionary A : D { long a; };" = some [n%"dictionaryMembersHaveTheirOwnNames"] ∧
    breaks t%"enum A { \"a\", \"b\", \"a\" };" = some [n%"enumerationsHaveNoDuplicates"] ∧
    breaks t%"typedef long A; typedef A B;" = some [n%"typedefsNameNoTypedef"] := by kernel_decides

/-- Whether each member of a dictionary fits its type, by itself. -/
def fit (members : Text) : Option (List Bool) := match definitions (t%"dictionary E { " ++ members ++ t%" };") with
  | .ok [.dictionary part] => some (part.members.map fun one => Rules.valuesFitTheirTypes (around ++ [.dictionary { part with members := [one] }]))
  | _ => none

/-- spec 020 FR2: the values of constants, optional arguments and dictionary members are those of their types (Web IDL §2.5.1, §2.5.3, §2.7). -/
theorem values_cases :
    fit t%"octet a = 255; byte b = -0x80; long c = 017; boolean d = true; float e = 1.5e3; float f = -3.4028235e38; unrestricted double g = NaN;" =
      some (List.replicate 7 true) ∧
    fit t%"DOMString? a = null; DOMString b = \"x\"; sequence<long> c = []; (long or DOMString) d = 3; any e = null; unsigned long long f = 18446744073709551615;" =
      some (List.replicate 6 true) ∧
    fit t%"octet a = 256; byte b = -129; boolean c = 1; double d = Infinity; DOMString e = null; long f = 1.5;" = some (List.replicate 6 false) ∧
    fit t%"float a = 4e38; long b = \"x\"; long c = []; D d = [];" = some (List.replicate 4 false) ∧
    breaks t%"enum K { \"a\" }; dictionary E { K k = \"b\"; };" = some [n%"valuesFitTheirTypes"] := by kernel_decides

/-- An interface with these members. -/
def withMembers (members : Text) : Option (List Name) := breaks (t%"[Exposed=*] interface A { " ++ members ++ t%" };")

/-- spec 020 FR2: attributes, operations, special operations, overloads and collections (Web IDL §2.5). -/
theorem members_cases :
    withMembers t%"const long A = 1; attribute long b; long c(optional long d = 1, long... e); getter long (unsigned long i); readonly attribute long length;" = some [] ∧
    withMembers t%"const long name = 1;" = some [n%"constantsHaveTheirOwnNames"] ∧
    withMembers t%"attribute long a; long a();" = some [n%"attributesHaveTheirOwnNames", n%"operationsHaveTheirOwnNames"] ∧
    withMembers t%"attribute sequence<long> a;" = some [n%"attributesHaveNoValueTypes"] ∧
    withMembers t%"attribute D? a;" = some [n%"attributesHaveNoValueTypes"] ∧
    withMembers t%"undefined a(D? d);" = some [n%"nullableTypesHaveAnInnerType"] := by kernel_decides

/-- spec 020 FR2: operations, special operations and overloads (Web IDL §2.5.3 to §2.5.8). -/
theorem operations_cases :
    withMembers t%"attribute Promise<long> a;" = some [n%"promiseAttributesAreReadOnly"] ∧
    withMembers t%"inherit attribute long a;" = some [n%"inheritedGettersHaveTheSameType"] ∧
    withMembers t%"long ();" = some [n%"operationsWithoutANameAreSpecial"] ∧
    withMembers t%"long a(long b, long b);" = some [n%"argumentsHaveTheirOwnNames"] ∧
    withMembers t%"undefined a(D d);" = some [n%"dictionariesAtTheEndAreOptional"] ∧
    withMembers t%"undefined a(optional D d = {});" = some [] ∧
    withMembers t%"symbol toJSON();" = some [n%"toJSONReturnsAJSONType"] ∧
    withMembers t%"stringifier; stringifier attribute DOMString a;" = some [n%"thereIsOneStringifier"] ∧
    withMembers t%"stringifier attribute long a;" = some [n%"stringifiersAreStrings"] ∧
    withMembers t%"setter undefined (DOMString a, long b);" = some [n%"settersHaveTheirGetter"] ∧
    withMembers t%"getter long (long a);" = some [n%"specialsTakeWhatTheyMust"] ∧
    withMembers t%"getter long (unsigned long a);" = some [n%"indexedInterfacesHaveALength"] ∧
    withMembers t%"undefined a(long b); Promise<long> a();" = some [n%"overloadsAgreeOnPromises"] ∧
    withMembers t%"undefined a(long b); undefined a(double b);" = some [n%"overloadsCanBeToldApart"] ∧
    withMembers t%"undefined a(long b); undefined a(bigint b);" = some [n%"overloadsDoNotMixBigInts"] ∧
    withMembers t%"undefined a(long b, I c); undefined a(double b, DOMString c);" = some [n%"overloadsAgreeBeforeTheIndex"] ∧
    -- "Operations must not be overloaded across interface, partial interface, … definitions", nor across two partial ones
    breaks t%"[Exposed=*] interface A {}; partial interface A { undefined a(); }; partial interface A { undefined a(long b); };" =
      some [n%"overloadsStandTogether"] ∧
    breaks t%"[Exposed=*] interface A {}; partial interface A { undefined a(); undefined a(long b); };" = some [] := by kernel_decides

/-- spec 020 FR2: iterable, maplike and setlike declarations, and types (Web IDL §2.5.9 to §2.5.12, §2.13). -/
theorem collections_and_types_cases :
    withMembers t%"maplike<DOMString, long>; attribute long size;" = some [n%"collectionsKeepTheirNames"] ∧
    withMembers t%"setlike<long>; iterable<DOMString, long>;" = some [n%"thereIsOneCollection"] ∧
    withMembers t%"iterable<long>;" = some [n%"valueIteratorsAreIndexed"] ∧
    withMembers t%"async_iterable<long>(long a);" = some [n%"asyncIterableArgumentsAreOptional"] ∧
    withMembers t%"undefined a(Unknown b);" = some [n%"typesAreDefined"] ∧
    withMembers t%"undefined a(any? b);" = none ∧ breaks t%"typedef any A; dictionary E { A? b; };" = some [n%"nullableTypesHaveAnInnerType"] ∧
    withMembers t%"undefined a(undefined b);" = some [n%"noValueIsUndefined"] ∧
    withMembers t%"undefined a((long or double) b);" = some [n%"unionsAreRight"] ∧
    withMembers t%"undefined a((I or DOMString)? b);" = some [] ∧
    withMembers t%"undefined a(FrozenArray<long> b);" = some [n%"arraysAreOfAttributes"] ∧
    withMembers t%"attribute ObservableArray<long> b;" = some [] := by kernel_decides

/-- spec 020 FR2: extended attributes: their forms, what they stand on, and what they need there (Web IDL §3.3, §3.4). -/
theorem attributes_cases :
    withMembers t%"[Replaceable=a] readonly attribute long b;" = some [n%"attributesHaveTheirForm"] ∧
    withMembers t%"[Replaceable] attribute long b;" = some [n%"attributesStandWhereTheyCan"] ∧
    withMembers t%"[Replaceable, LegacyLenientSetter] readonly attribute long b;" = some [n%"attributesStandApart"] ∧
    withMembers t%"undefined a([Clamp] DOMString b);" = some [n%"typesHaveTheirAttributes"] ∧
    withMembers t%"undefined a([Clamp] octet b, [EnforceRange] long? c);" = some [] ∧
    withMembers t%"undefined a([Clamp] (octet or DOMString) b);" = some [n%"typesHaveTheirAttributes"] ∧
    breaks t%"[Exposed=*] namespace N { [SameObject] readonly attribute I a; };" = some [] ∧
    breaks t%"[Exposed=*, SecureContext] interface A {}; partial interface A { [SecureContext] undefined a(); };" = some [n%"membersDoNotRepeat"] ∧
    breaks t%"[Exposed=*, CrossOriginIsolated] interface A { [SecureContext] undefined a(); };" = some [n%"isolatedIsSecure"] ∧
    breaks t%"[Exposed=*, CrossOriginIsolated] interface A {}; interface mixin M { [SecureContext] undefined a(); }; A includes M;" =
      some [n%"isolatedIsSecure"] ∧
    withMembers t%"[Exposed=Nowhere] attribute long b;" = some [n%"exposedNamesAreGlobal"] ∧
    withMembers t%"[SecureContext] undefined a(long b); undefined a();" = some [n%"overloadsHaveTheSameAttributes"] ∧
    withMembers t%"[Default] object toString2();" = some [n%"defaultStepsAreThere"] ∧
    withMembers t%"[NewObject] long a();" = some [n%"objectsAreNewOrTheSame"] ∧
    withMembers t%"[PutForwards=x] readonly attribute I b;" = some [n%"assignmentsAreForwarded"] ∧
    breaks t%"[Exposed=*, Global=Window] interface Window {}; [Exposed=Window] interface A {}; [Exposed=*] interface B : A {};" = some [n%"exposureIsWithin"] ∧
    breaks t%"[Exposed=*, SecureContext] interface A {}; [Exposed=*] interface B : A {};" = some [n%"inheritingKeepsAttributes"] ∧
    breaks t%"[Exposed=*, Global=A] interface A { constructor(); };" = some [n%"globalInterfacesAreRight"] ∧
    breaks t%"[Exposed=*, LegacyOverrideBuiltIns] interface A {};" = some [n%"namedGettersAreThere"] ∧
    breaks t%"[Exposed=*, LegacyFactoryFunction=I()] interface A {};" = some [n%"globalPropertiesHaveTheirOwnNames"] ∧
    breaks t%"[Exposed=*, LegacyNamespace=N] interface A {};" = some [n%"namespacesOfInterfacesAreThere"] := by kernel_decides

/-- spec 020 FR2: what is no fragment: a token too few, a character that no terminal has, and a comment that does not end (Web IDL, IDL grammar). “The
longest possible match must be used”: `a1` is one identifier, and `long` no identifier. -/
theorem reading_cases :
    breaks t%"interface A {}" = none ∧ breaks t%"interface long {};" = none ∧ breaks t%"interface A {}; /* a" = none ∧
    (match read n%"Definitions" t%"enum a1 { \"x\" }; // b\n/* c **/ typedef long d;" with
      | .ok tree => tree.tokens.map (·.text) == [t%"enum", t%"a1", t%"{", t%"\"x\"", t%"}", t%";", t%"typedef", t%"long", t%"d", t%";"]
      | .error _ => false) = true := by kernel_decides

end Web.Idl.RulesTest
