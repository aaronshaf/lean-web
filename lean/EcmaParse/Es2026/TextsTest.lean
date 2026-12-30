import EcmaParse.Es2026.Test

/-!
# Texts that are scripts, and texts that are none

What `LexicalTest` and `KeywordsTest` ask the grammar for. -/

namespace EcmaParse.Es2026.LexicalTest

open Ecma Ecma.Notation Test

/-- Whether each of the texts can be parsed as a |Script|. That it has no early error is another question. -/
def allParse (texts : List Utf16) : Bool := texts.all fun s => script s matches .ok _

/-- Whether each of them is none, by its syntax. -/
def noneParses (texts : List Utf16) : Bool := texts.all fun s => script s matches .error (.syntaxError _)

/-- A text of these code points. -/
def text (cs : List Nat) : Utf16 := .ofUnits (cs.flatMap Utf16.unitsOfCodePoint)

end EcmaParse.Es2026.LexicalTest
