import EcmaParse.Es2026.Test

/-!
# What §12 says of input elements, on programs

The clauses on white space, line terminators, comments, names and keywords say in words what their grammar and the rules of §12.10 come to. Each sentence has
programs here that show it, those that it allows and those that it does not, and the kernel parses them with the transcribed grammar.
-/

namespace EcmaParse.Es2026.LexicalTest

open Ecma Ecma.Notation Test

/-- Whether each of the texts can be parsed as a |Script|. That it has no early error is another question. -/
def allParse (texts : List Utf16) : Bool := texts.all fun s => script s matches .ok _

/-- Whether each of them is none, by its syntax. -/
def noneParses (texts : List Utf16) : Bool := texts.all fun s => script s matches .error (.syntaxError _)

/-- A text of these code points. -/
def text (cs : List Nat) : Utf16 := .ofUnits (cs.flatMap Utf16.unitsOfCodePoint)

/-- `a`, the code point, `=1`: where the code point stands between two tokens. -/
def between (c : Nat) : Utf16 := text [0x61, c, 0x3D, 0x31]

/-- The code point within a comment, a String, a template, and a regular expression. -/
def within (c : Nat) : List Utf16 :=
  [text [0x2F, 0x2A, c, 0x2A, 0x2F, 0x61], text [0x22, c, 0x22], text [0x60, c, 0x60], text [0x2F, c, 0x2F]]

/-- The white space of Table 30: tabs, form feed, U+FEFF, and the code points of "Space_Separator". -/
def spaces : List Nat := [0x09, 0x0B, 0x0C, 0xFEFF, 0x20, 0xA0, 0x1680, 0x2000, 0x200A, 0x202F, 0x205F, 0x3000]

/-- The line terminators of Table 31. -/
def lines : List Nat := [0x0A, 0x0D, 0x2028, 0x2029]

/-! ## White space and line terminators (§12.1 to §12.3) -/

/-- spec 015 FR10 (§12.1): "All format control characters may be used within comments, and within string literals, template literals, and regular
expression literals": U+200E and U+200F, the two zero width joiners, U+00AD and U+2060. Between tokens they may not stand, but for U+FEFF: "In ECMAScript
source text <ZWNBSP> code points are treated as white space characters … outside of comments, string literals, template literals, and regular
expression literals". -/
theorem format_controls :
    [0x200E, 0x200F, 0x200C, 0x200D, 0xAD, 0x2060, 0xFEFF].all (fun c => allParse (within c)) = true ∧
    noneParses ([0x200E, 0x200F, 0xAD, 0x2060].map between) = true ∧ allParse [between 0xFEFF, text [0xFEFF, 0x61], text [0x61, 0xFEFF]] = true := by
  decide +kernel

/-- spec 015 FR10 (§12.2): "White space code points may occur between any two tokens and at the start or end of input. White space code points may occur within
a |StringLiteral|, a |RegularExpressionLiteral|, a |Template|, or a |TemplateSubstitutionTail| where they are considered significant code points …. They may also
occur within a |Comment|, but cannot appear within any other kind of token": not in a number, a name, or a punctuator. -/
theorem white_space :
    spaces.all (fun c => allParse ([between c, text [c, 0x61], text [0x61, c]] ++ within c)) = true ∧
    spaces.all (fun c => noneParses [text [0x31, c, 0x31], text [0x61, 0x3D, 0x3D, c, 0x3D, 0x62], text [0x61, c, 0x62]]) = true ∧
    allParse [u%"`a${ 1 } `"] = true := by decide +kernel

/-- spec 015 FR10 (§12.3): "In general, line terminators may occur between any two tokens, but there are a few places where they are forbidden by the syntactic
grammar": in `throw a`. "A line terminator cannot occur within any token except a |StringLiteral|, |Template|, or |TemplateSubstitutionTail|. <LF> and <CR> line
terminators cannot occur within a |StringLiteral| token except as part of a |LineContinuation|", but the other two can. "Only the Unicode code
points in" Table 31 "are treated as line terminators": U+0085 and U+000B are none, so no semicolon is inserted after them. -/
theorem line_terminators :
    lines.all (fun c => allParse [between c, text [0x60, c, 0x60], text [0x22, 0x5C, c, 0x22], text [0x61, c, 0x62], text [0x60, 0x24, 0x7B, 0x31, 0x7D, c, 0x60]]) = true ∧
    lines.all (fun c => noneParses [text ([0x74, 0x68, 0x72, 0x6F, 0x77] ++ [c, 0x61]), text [0x2F, 0x61, c, 0x2F], text [0x2F, 0x5C, c, 0x2F]]) = true ∧
    noneParses [text [0x22, 0x0A, 0x22], text [0x22, 0x0D, 0x22]] = true ∧ allParse [text [0x22, 0x2028, 0x22], text [0x22, 0x2029, 0x22]] = true ∧
    noneParses [text [0x61, 0x85, 0x62], text [0x61, 0x0B, 0x62], text [0x61, 0x20, 0x62]] = true ∧
    inserted (text [0x61, 0x0D, 0x0A, 0x62]) = some [1, 4] := by decide +kernel

/-! ## Comments (§12.4, §12.5) -/

/-- spec 015 FR10 (§12.4): "Multi-line comments cannot nest". "Because a single-line comment can contain any Unicode code point except a |LineTerminator| code point …
a single-line comment always consists of all code points from the `//` marker to the end of the line. However, the |LineTerminator| at the end of the
line is not considered to be part of the single-line comment"; "the presence or absence of single-line comments does not affect the process of automatic
semicolon insertion". "Comments behave like white space and are discarded except that, if a |MultiLineComment| contains a line terminator code point,
then the entire comment is considered to be a |LineTerminator|". -/
theorem comments :
    noneParses [u%"/* /* */ */", u%"a /* b */ c", u%"/* a"] = true ∧
    allParse [u%"/* /* */", u%"/*\n*/", u%"/* // */ a", u%"// /* a\nb", u%"// a"] = true ∧
    lines.all (fun c => allParse [text [0x61, 0x2F, 0x2F, 0x62, c, 0x63]] && noneParses [text [0x61, 0x2F, 0x2F, c, 0x3D, 0x2F]]) = true ∧
    inserted u%"a // b\nc" = some [1, 8] ∧ inserted u%"a\nc" = some [1, 3] ∧
    inserted u%"a /*\n*/ c" = some [1, 9] ∧ noneParses [u%"throw /*\n*/ a", u%"a /* */ c"] = true ∧ allParse [u%"throw /* */ a"] = true := by
  decide +kernel

/-- spec 015 FR10 (§12.5): "Hashbang Comments are location-sensitive": one stands at the very start of the text. -/
theorem hashbang :
    allParse [u%"#!a b c\nd", u%"#!", u%"#!/bin/node // a"] = true ∧ noneParses [u%" #!a", u%"\n#!a", u%"/**/#!a", u%"a\n#!b", u%"#!a\n#!b"] = true := by
  decide +kernel

/-! ## Names and keywords (§12.7) -/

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
