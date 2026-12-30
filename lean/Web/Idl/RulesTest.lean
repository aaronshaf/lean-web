import Web.Idl.AroundTest

/-!
# Cases for IDL fragments

A fragment is read by the text's own grammar, and `Rules.broken` names what it does not satisfy of the text's requirements (Web IDL, Conformance).
Each case breaks what it names, and nothing else. The last ones are fragments of the text itself, and of others, that satisfy everything.
-/

namespace Web.Idl.RulesTest

open Ecma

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

/-- spec 020 FR2: what is no fragment: a token too few, a character that no terminal has, and a comment that does not end (Web IDL, IDL grammar). “The
longest possible match must be used”: `a1` is one identifier, and `long` no identifier. -/
theorem reading_cases :
    breaks t%"interface A {}" = none ∧ breaks t%"interface long {};" = none ∧ breaks t%"interface A {}; /* a" = none ∧
    (match read n%"Definitions" t%"enum a1 { \"x\" }; // b\n/* c **/ typedef long d;" with
      | .ok tree => tree.tokens.map (·.text) == [t%"enum", t%"a1", t%"{", t%"\"x\"", t%"}", t%";", t%"typedef", t%"long", t%"d", t%";"]
      | .error _ => false) = true := by kernel_decides

end Web.Idl.RulesTest
