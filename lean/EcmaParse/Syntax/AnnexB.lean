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

/-- Go past blanks, forwards in a text or backwards in a reversed one. All other code units than ASCII's
count as blanks: some are. -/
def skipBlanks : (text : List Nat) → List Nat
  | [] => []
  | u :: us =>
    if Nat.ble u 0x20 || Nat.ble 0x80 u then skipBlanks us else u :: us

/-- Could a comment end here? `before` is the text before this place, backwards: `*/`, or `//` in its
line. -/
def commentEnds (before : List Nat) : Bool :=
  startsWith [0x2F, 0x2A] before ||
    contains [0x2F, 0x2F] (before.takeWhile fun u => !(Nat.beq u 0x0A || Nat.beq u 0x0D))

/-- Could the last token before this place be `word`? Both are backwards. -/
def comesAfter (word before : List Nat) : Bool :=
  let before := skipBlanks before
  startsWith word before || commentEnds before

/-- Go back to the `(` that is still open after `depth` others, and give the text from there on and the
text before it, backwards. The inner `none` when there is no such `(`. The outer `none` when a quotation
mark or a slash is in the way: a string, a comment or a regular expression may hold parentheses that do not
count. -/
def openParenthesis : (depth : Nat) → (before inside : List Nat) → Option (Option (List Nat × List Nat))
  | _, [], _ => some none
  | d, u :: us, inside =>
    if [0x22, 0x27, 0x60, 0x2F].any (Nat.beq u) then none
    else if Nat.beq u 0x28 then match d with
      | 0 => some (some (inside, us))
      | d + 1 => openParenthesis d us (u :: inside)
    else openParenthesis (if Nat.beq u 0x29 then d + 1 else d) us (u :: inside)

/-- “FunctionDeclarations in IfStatement Statement Clauses” (Annex B.3.3): could this be a `function`
right after `else` or `if (…)`? The productions have a |FunctionDeclaration| there and no other
declaration, so `function *` is no such place. -/
def isIfFunction (before after : List Nat) : Bool :=
  startsWith [0x66, 0x75, 0x6E, 0x63, 0x74, 0x69, 0x6F, 0x6E] after &&
    !startsWith [0x2A] (skipBlanks (after.drop 8)) &&
    match skipBlanks before with
    | 0x29 :: us => match openParenthesis 0 us [] with
      | none => true
      | some none => false
      | some (some (_, us)) => comesAfter [0x66, 0x69] us
    | us => comesAfter [0x65, 0x73, 0x6C, 0x65] us

/-- Is the code unit an ASCII letter, a digit, `$` or `_`, or does an escape begin with it? -/
def isWordPart (u : Nat) : Bool :=
  (Nat.ble 0x30 u && Nat.ble u 0x39) || (Nat.ble 0x41 u && Nat.ble u 0x5A) ||
    (Nat.ble 0x61 u && Nat.ble u 0x7A) || [0x24, 0x5F, 0x5C].any (Nat.beq u)

/-- “Initializers in ForIn Statement Heads” (Annex B.3.5): could this be the `in` of
`for (var a = b in c)`? -/
def isForInInitializer (before after : List Nat) : Bool :=
  startsWith [0x69, 0x6E] after && !((after.drop 2).head?.map isWordPart).getD false &&
    match openParenthesis 0 before [] with
    | none => true
    | some none => false
    | some (some (inside, us)) =>
      startsWith [0x76, 0x61, 0x72] (skipBlanks inside) && comesAfter [0x72, 0x6F, 0x66] us

/-- Is this script, which the grammar refuses at the start of `after`, one that Annex B could accept? “This
production only applies when parsing non-strict code.” `before` is the text before that place,
backwards. -/
def couldAccept (before after : List Nat) : Bool :=
  isIfFunction before after || isForInInitializer before after

/-- Does the text begin with a Use Strict Directive? A `;` has to come after it: without one, the string
may be a part of an expression. -/
def beginsStrict (src : List Nat) : Bool :=
  let text := [0x75, 0x73, 0x65, 0x20, 0x73, 0x74, 0x72, 0x69, 0x63, 0x74]
  (startsWith (0x22 :: text ++ [0x22]) src || startsWith (0x27 :: text ++ [0x27]) src) &&
    startsWith [0x3B] (skipBlanks (src.drop 12))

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
      if !strict && !beginsStrict src && couldAccept (src.take stop).reverse (src.drop stop) then
        .error (.unsupported n%"Annex B.3")
      else answer
    | _ => answer

end EcmaParse.AnnexB
