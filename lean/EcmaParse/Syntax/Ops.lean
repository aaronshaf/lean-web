import EcmaParse.Grammar.Ordered
import EcmaParse.Lex.Pattern
import EcmaParse.Syntax.AnnexB
import EcmaParse.Syntax.NodesCorrect

/-!
# The parser as the machine's `ParserOps`

`ParserOps.parse` takes a goal symbol, its parameters and a text in code units, and gives a Parse Node.
Source text goes through the syntactic grammar; the other texts that algorithms parse (numeric strings,
time zone offsets, patterns) are instances of a nonterminal by code points alone.
-/

namespace EcmaParse
open Ecma Ecma.Notation

/-- Everything that an edition's parser needs: the parsers of source text with the roles of their alternatives,
and those of other texts. -/
structure Edition where
  source : Parser
  roles : Roles
  texts : Lexer
  patterns : PatternParser

namespace Edition
variable (E : Edition)

/-- The Parse Node for what the lexical grammar finds in a whole text. -/
def textNode (strict : Bool) : Res (Option Raw) → Except ParseFailure ParseNode
  | .ok (some t) => .ok (Finish.lexNode strict 0 t 0).1
  | .ok none => .error (.syntaxError 0)
  | .ambiguous => .error (.unsupported n%"ambiguous")
  | .limit => .error .limit

/-- Is `goal`, with the parameters `args`, the goal symbol of a pattern without the flags `u` and `v`? Then
[UnicodeMode], the first parameter of |Pattern|, is not set. -/
def isUnitPattern (goal args : Nat) : Bool := Nat.beq goal n%"Pattern" && Nat.beq (args % 2) 0

/-- What the lexical grammar finds in a text that is not source text; `none` when `goal` is not a goal symbol of
such texts. -/
def text (goal args : Nat) (cs : List Ch) : Option (Res (Option Raw)) :=
  if Nat.beq goal n%"Pattern" then E.patterns.parse args cs else E.texts.whole goal args cs

/-- The Parse Node of the text `src`, in UTF-16 code units, as an instance of `goal`. -/
def parse (goal args : Nat) (strict : Bool) (src : List Nat) : Except ParseFailure ParseNode :=
  let cs := if isUnitPattern goal args then separate 0 src else decode 0 src
  match E.text goal args cs with
  | some answer =>
    let answer := textNode strict answer
    if Nat.beq goal n%"Pattern" then AnnexB.adjustPattern args answer else answer
  | none => AnnexB.adjustSource goal strict src (E.source.parse E.roles goal args strict cs)

/-- The parser as the machine takes it. -/
def ops : ParserOps where
  parse := E.parse

/-! ## An edition's parsers are those of one grammar -/

/-- Every parser of the edition follows the grammar `G`, whose rules the machine applies to the trees. In the
grammar of patterns, the alternatives of some nonterminals are considered in order. -/
structure Ok (G : Prods) (E : Edition) : Prop where
  source : E.source.Ok G
  roles : E.roles.Ok G
  texts : E.texts.Ok G
  patterns : ∃ names, E.patterns.Ok (inOrder G names n%"Pattern")

end Edition
end EcmaParse
