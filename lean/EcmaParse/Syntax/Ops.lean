import EcmaParse.Grammar.Ordered
import EcmaParse.Json.Grammar
import EcmaParse.Lex.Pattern
import EcmaParse.Syntax.NodesCorrect

/-!
# The parser as the machine's `ParserOps`

`ParserOps.parse` takes a goal symbol, its parameters and a text in code units, and gives a Parse Node.
Source text goes through the syntactic grammar; the other texts that algorithms parse (numeric strings,
time zone offsets, patterns, JSON) are instances of a nonterminal by code points alone. The grammar of JSON is that of
another standard, and the same for every edition.
-/

namespace EcmaParse
open Ecma Ecma.Notation

/-- Everything that an edition's parser needs: the parsers of source text with the roles of their alternatives,
and those of other texts. -/
structure Edition where
  source : Parser
  roles : Roles
  /-- For the goal symbol |Module|, where the extensions of Annex B do not apply. -/
  module : Parser := source
  moduleRoles : Roles := roles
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
  if Nat.beq goal n%"Pattern" then E.patterns.parse args cs
  else if Nat.beq goal n%"JSONText" then Json.lexer.whole goal args cs
  else E.texts.whole goal args cs

/-- The Parse Node of the text `src`, in UTF-16 code units, as an instance of `goal`. -/
def parse (goal args : Nat) (strict : Bool) (src : List Nat) : Except ParseFailure ParseNode :=
  let cs := if isUnitPattern goal args then separate 0 src else decode 0 src
  match E.text goal args cs with
  | some answer => textNode strict answer
  | none =>
    if Nat.beq goal n%"Module" then E.module.parse E.moduleRoles goal args strict cs
    else E.source.parse E.roles goal args strict cs

/-- Whether the edition parses with this goal symbol and these parameters. -/
def knows (goal args : Nat) : Bool :=
  if Nat.beq goal n%"Pattern" then E.patterns.asked.any fun x => Nat.beq x.1 args
  else if Nat.beq goal n%"JSONText" then (Json.lexer.X.instId goal args).isSome
  else (E.texts.X.instId goal args).isSome ||
    (if Nat.beq goal n%"Module" then (E.module.X.instId goal args).isSome
     else (E.source.X.instId goal args).isSome)

/-- The parser as the machine takes it. -/
def ops : ParserOps where
  parse := E.parse

/-! ## An edition's parsers are those of one grammar -/

/-- The children of an alternative, by what rules can say about them: the nonterminal of each that is one. -/
def children (a : Alternative) : List (Option Name) := (a.symbols.filter Symbol.hasChild).map Symbol.nonterminal?

/-- Whether the alternatives of the nonterminals that `goal` leads to in `G` are in `G'` under the same names, with
the same children. A rule for an alternative of `G'` is then one for the alternative of `G`. -/
def sameAlternatives (G G' : Prods) (goal : Name) : Bool :=
  (reached G (2 ^ 16) [goal] []).all fun nt => match G.find? nt, G'.find? nt with
    | some p, some q => p.alternatives.all fun a => q.alternatives.any fun b =>
        Nat.beq b.id a.id && decide (b.guards = a.guards) && decide (children b = children a)
    | _, _ => false

/-- Every parser of the edition follows the grammar `G`, whose rules the machine applies to the trees. So a tree
never comes with the number of an alternative in another grammar. The grammar of modules may be another one, with the
same alternatives where it has them. In the grammar of patterns, the alternatives of some nonterminals are
considered in order. -/
structure Ok (G : Prods) (E : Edition) : Prop where
  source : E.source.Ok G
  roles : E.roles.Ok G
  module : ∃ G₀, E.module.Ok G₀ ∧ E.moduleRoles.Ok G₀ ∧ sameAlternatives G₀ G n%"Module" = true
  texts : E.texts.Ok G
  patterns : ∃ names, E.patterns.Ok (inOrder G names n%"Pattern")

end Edition
end EcmaParse
