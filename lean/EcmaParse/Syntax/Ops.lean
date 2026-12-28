import EcmaParse.Lex.Whole
import EcmaParse.Syntax.AnnexB
import EcmaParse.Syntax.Finish

/-!
# The parser the machine calls

ParseText (§16.1.5) and the algorithms that parse other texts name a goal symbol. A goal of the
syntactic grammar is parsed from tokens; one of the lexical, RegExp or numeric string grammar from
code points.
-/

namespace EcmaParse
open Ecma Ecma.Notation

/-- Everything that an edition's parser needs: the parser of source text, the grammars of other texts,
and the roles of the alternatives. -/
structure Edition where
  source : Parser
  texts : Lexer
  roles : Roles

namespace Edition
variable (E : Edition)

/-- The Parse Node of a text that is not source text. -/
def parseText (nt : Name) (mask : Nat) (strict : Bool) (src : List Ch) :
    Option (Except ParseFailure ParseNode) :=
  (E.texts.whole nt mask src).map fun
    | .ok (some t) => .ok (Finish.lexNode strict 0 t 0).1
    | .ok none => .error (.syntaxError 0)
    | .ambiguous => .error (.unsupported n%"ambiguous")
    | .limit => .error .limit

/-- The Parse Node of the text `src`, in UTF-16 code units, as an instance of `goal`. -/
def parse (goal args : Nat) (strict : Bool) (src : List Nat) : Except ParseFailure ParseNode :=
  let cs := decode 0 src
  match E.parseText goal args strict cs with
  | some answer => if Nat.beq goal n%"Pattern" then AnnexB.adjustPattern args answer else answer
  | none => AnnexB.adjustSource goal strict src (E.source.parse E.roles goal args strict cs)

/-- The parser as the machine takes it. -/
def ops : ParserOps where
  parse := E.parse

end Edition
end EcmaParse
