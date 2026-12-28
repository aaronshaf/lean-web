import Ecma.ParseNode

/-!
# Programs that need Annex B's syntax

Annex B adds productions to the grammar of a web browser's scripts, and the transcription does not have
them yet. A program that they could make right must not come out as a syntax error, or as another
program (spec 004 FR17). `needsAnnexB` finds the places where they could apply, by the text around them.
It may be wrong in one direction only: a program that Annex B does not change may be called unsupported.
-/

namespace EcmaParse.AnnexB
open Ecma

/-- Does the text start with `p`? -/
def startsWith : (p : List Nat) → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: p, b :: us => Nat.beq a b && startsWith p us

/-- Does the text contain `p`? -/
def contains (p : List Nat) : List Nat → Bool
  | [] => false
  | u :: us => startsWith p (u :: us) || contains p us

/-- Is the text blank from here to the last line terminator, a comment's end included? `before` is the
text before a place, the closest code unit first. -/
def startsLine : (before : List Nat) → Bool
  | [] => true
  | u :: us =>
    if Nat.beq u 0x20 || Nat.beq u 0x09 then startsLine us
    -- `*/`, or a line terminator
    else startsWith [0x2F, 0x2A] (u :: us) || Nat.beq u 0x0A || Nat.beq u 0x0D || Nat.beq u 0x2028 ||
      Nat.beq u 0x2029

/-- Is there a `-->` at the start of a line? -/
def closesComment : (before : List Nat) → List Nat → Bool
  | _, [] => false
  | before, u :: us =>
    (startsWith [0x2D, 0x2D, 0x3E] (u :: us) && startsLine before) || closesComment (u :: before) us

/-- “HTML-like Comments” (Annex B.1.1): `<!--`, and `-->` at the start of a line. -/
def hasHtmlComment (src : List Nat) : Bool :=
  contains [0x3C, 0x21, 0x2D, 0x2D] src || closesComment [] src

/-- Go back over blanks. -/
def skipBlanks : (before : List Nat) → List Nat
  | [] => []
  | u :: us =>
    if Nat.ble u 0x20 then skipBlanks us else u :: us

/-- Go back to before the `(` that closes at a `)`, which is passed; parentheses in comments and strings
count too. -/
def beforeParentheses : (depth : Nat) → (before : List Nat) → List Nat
  | _, [] => []
  | d, u :: us =>
    if Nat.beq u 0x29 then beforeParentheses (d + 1) us
    else if Nat.beq u 0x28 then match d with
      | 0 | 1 => us
      | d + 1 => beforeParentheses d us
    else beforeParentheses d us

/-- “FunctionDeclarations in IfStatement Statement Clauses” (Annex B.3.3): a `function` right after
`else` or `if (…)`. -/
def isIfFunction (before after : List Nat) : Bool :=
  startsWith [0x66, 0x75, 0x6E, 0x63, 0x74, 0x69, 0x6F, 0x6E] after &&
    match skipBlanks before with
    | 0x29 :: us => startsWith [0x66, 0x69] (skipBlanks (beforeParentheses 1 us))
    | us => startsWith [0x65, 0x73, 0x6C, 0x65] us

/-- “Initializers in ForIn Statement Heads” (Annex B.3.5): an `in` that is not allowed. -/
def isForInInitializer (after : List Nat) : Bool := startsWith [0x69, 0x6E] after

/-- Is this script, which the grammar refuses at `stop`, one that Annex B could accept? “This production
only applies when parsing non-strict code.” -/
def couldAccept (src : List Nat) (stop : Nat) : Bool :=
  let after := src.drop stop
  isIfFunction (src.take stop).reverse after || isForInInitializer after

/-- Does the text begin with a Use Strict Directive? -/
def beginsStrict (src : List Nat) : Bool :=
  let text := [0x75, 0x73, 0x65, 0x20, 0x73, 0x74, 0x72, 0x69, 0x63, 0x74]
  startsWith (0x22 :: text ++ [0x22]) src || startsWith (0x27 :: text ++ [0x27]) src

/-- The answer for a pattern: “Regular Expressions Patterns” (Annex B.1.2) are for patterns without the
parameter [UnicodeMode], the first of |Pattern|. `answer` is what the grammar without Annex B says. -/
def adjustPattern (args : Nat) (answer : Except ParseFailure ParseNode) : Except ParseFailure ParseNode :=
  match answer with
  | .error (.syntaxError _) =>
    if Nat.beq (args % 2) 0 then .error (.unsupported n%"Annex B.1.2") else answer
  | _ => answer

/-- The answer for the source text `src`, parsed as an instance of `goal` inside strict mode code or
not. -/
def adjustSource (goal : Nat) (strict : Bool) (src : List Nat) (answer : Except ParseFailure ParseNode) :
    Except ParseFailure ParseNode :=
  if Nat.beq goal n%"Module" then answer
  else if hasHtmlComment src then .error (.unsupported n%"Annex B.1.1")
  else
    match answer with
    | .error (.syntaxError stop) =>
      if !strict && !beginsStrict src && couldAccept src stop then .error (.unsupported n%"Annex B.3")
      else answer
    | _ => answer

end EcmaParse.AnnexB
