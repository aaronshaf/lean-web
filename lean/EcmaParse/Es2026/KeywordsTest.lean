import EcmaParse.Es2026.TextsTest

/-!
# What §12.7 says of names and keywords, on programs

Each sentence has programs here that show it, those that it allows and those that it does not, and the kernel parses them with the transcribed grammar. -/

namespace EcmaParse.Es2026.LexicalTest

open Ecma Ecma.Notation Test

/-- spec 015 FR10 (§12.7.1): "Unicode escape sequences are permitted in an |IdentifierName|, where they contribute a single Unicode code point": `\u0061b` and
`\u{61}b` parse, and `\x61` does not. That one "cannot be used to contribute a code point to an |IdentifierName| that would otherwise be invalid" is an early
error (§12.7.1.1), and no question for the grammar. -/
theorem escapes_in_names :
    allParse [u%"\\u0061b", u%"\\u{61}b = 1", u%"a\\u{1D7D8}"] = true ∧ noneParses [u%"\\u0061 b", u%"\\x61", u%"\\u61", u%"\\u{}a"] = true := by
  decide +kernel

/-- "Those that are never allowed as identifiers, namely the |ReservedWord|s listed below except `await` and `yield`". -/
def never : List Utf16 := [u%"break", u%"case", u%"catch", u%"class", u%"const", u%"continue", u%"debugger", u%"default", u%"delete", u%"do", u%"else",
  u%"enum", u%"export", u%"extends", u%"false", u%"finally", u%"for", u%"function", u%"if", u%"import", u%"in", u%"instanceof", u%"new", u%"null", u%"return",
  u%"super", u%"switch", u%"this", u%"throw", u%"true", u%"try", u%"typeof", u%"var", u%"void", u%"while", u%"with"]

/-- "Those that are contextually disallowed as identifiers, in strict mode code". That is an early error (§13.1.1): every one of them is a name for the grammar. -/
def notInStrictCode : List Utf16 := [u%"let", u%"static", u%"implements", u%"interface", u%"package", u%"private", u%"protected", u%"public"]

/-- "Those that are always allowed as identifiers, but also appear as keywords within certain syntactic productions, at places where |Identifier| is not
allowed". -/
def alsoKeywords : List Utf16 := [u%"as", u%"async", u%"from", u%"get", u%"meta", u%"of", u%"set", u%"target"]

/-- One text after the other. -/
def joined (ts : List Utf16) : Utf16 := .ofUnits (ts.flatMap (·.units))

/-- `var x = x;`, a declaration and a reference of a name. -/
def uses (x : Utf16) : Utf16 := joined [u%"var ", x, u%" = ", x, u%";"]

/-- spec 015 FR10 (§12.7.2): "All tokens in the |ReservedWord| list below, except for `await` and `yield`, are unconditionally reserved", whatever is around them. Every
other name of the five categories is one in a script that is not strict, and with an underscore each of the reserved words is as well. A reference to `yield` or
`await` is none within a generator or an async function: "Exceptions for `await` and `yield` are specified in" §13.1, "using parameterized syntactic productions". -/
theorem reserved_words :
    noneParses (never.map uses) = true ∧ allParse ((never.map fun x => joined [x, u%"_"]).map uses) = true ∧
    allParse ((notInStrictCode ++ alsoKeywords ++ [u%"await", u%"yield", u%"Math", u%"window", u%"toString", u%"_"]).map uses) = true ∧
    noneParses [u%"function* g() { yield = 1 }", u%"async function f() { await = 1 }", u%"async function* f() { yield = 1 }"] = true ∧
    allParse [u%"function* g() { await = 1 }", u%"async function f() { yield = 1 }", u%"function f() { yield = await }"] = true := by
  decide +kernel

/-- spec 015 FR10 (§12.7.2): "at places where |Identifier| is not allowed": each of the eight words is a keyword in a program here, and a name in the same one. -/
theorem names_that_are_keywords_too :
    allParse [u%"async function async() {}", u%"var o = { get get() {}, set set(a) {} };", u%"for (var of of of);", u%"function f(target) { new.target }"] = true ∧
    [u%"import as, { as as from } from 'a'; as", u%"import * as meta from 'b'; import.meta"].all (fun s =>
      edition.parse n%"Module" 0 true s.units matches .ok _) = true := by decide +kernel

end EcmaParse.Es2026.LexicalTest
