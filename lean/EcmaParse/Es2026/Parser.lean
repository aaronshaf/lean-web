import Ecma.Gen.Es2026.Program
import EcmaEngine.Unicode.Identifiers
import EcmaParse.Es2026.Lexical
import EcmaParse.Es2026.Syntactic
import EcmaParse.Es2026.Text
import EcmaParse.Syntax.Correct
import EcmaParse.Syntax.Ops

/-!
# The parser of ES2026
-/

namespace EcmaParse.Es2026
open Ecma Ecma.Notation

/-- The code points that Unicode gives the properties the lexical grammar asks for. -/
def unicode : Unicode where
  idStart := EcmaEngine.Unicode.idStart
  idContinue := EcmaEngine.Unicode.idContinue
  spaceSeparator := EcmaEngine.Unicode.spaceSeparator

/-- The lexer of source text. -/
def lexer : Lexer := .ofTables lexical.tables lexical.grammar unicode

/-- The parser of source text, unless the compiled grammars lack a nonterminal that it needs. -/
def source? : Option Parser := Parser.ofTables lexer syntactic.tables syntactic.grammar

theorem source_isSome : source?.isSome = true := by decide +kernel

/-- The parser of source text. -/
def source : Parser := source?.get source_isSome

/-- The roles of the alternatives, unless a “must cover” rule has a form that is not known. -/
def roles? : Option Roles := rolesOf Ecma.Gen.Es2026.productions Ecma.Gen.Es2026.earlyErrors

theorem roles_isSome : roles?.isSome = true := by decide +kernel

/-- The parser of ES2026. -/
def edition : Edition where
  source := source
  roles := roles?.get roles_isSome
  texts := .ofTables text.tables text.grammar unicode

/-- spec 015 FR2, FR3: the theorems about the parser hold for this one: `Parse.sound ok` says that a
tree it returns is the parse of the source by the transcribed grammar, and the only one, and
`Parse.refuses ok` that a program it refuses has none. -/
theorem ok : source.Ok Ecma.Gen.Es2026.productions := by
  have h : Parser.ofTables lexer syntactic.tables syntactic.grammar = some source :=
    (Option.some_get source_isSome).symm
  refine .of_tables h ⟨lexical.compiled, rfl, ?_⟩ syntactic.compiled (by decide +kernel) ?_
  · intro e he c hc
    have := List.all_eq_true.mp
      (show ((number 0 lexical.tables.elems).all fun e => ((Elem.char? e).map Tab.fits).getD true) =
        true by decide +kernel) e he
    rw [hc] at this; exact this
  · decide +kernel

end EcmaParse.Es2026
