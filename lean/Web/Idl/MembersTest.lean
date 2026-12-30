import Web.Idl.AroundTest

/-!
# Cases for the members of interfaces in IDL fragments

Each case breaks what it names, and nothing else, as in `RulesTest`: attributes, operations, collections, types and extended attributes. -/

namespace Web.Idl.RulesTest

open Ecma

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

end Web.Idl.RulesTest
