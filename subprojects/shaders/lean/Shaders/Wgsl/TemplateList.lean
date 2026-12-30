import Shaders.Wgsl.Comment
import Shaders.Wgsl.Gen.Grammar

/-!
# Template lists

Which `<` and `>` are the ends of a template list, and which are operators: the algorithm of WGSL §3.9. Its steps are quoted where each is
done. “The form of a template parameter is implicitly defined by the template list discovery algorithm below. Generally, they are names,
expressions, or types.”

“The template list discovery algorithm is given below. It uses the following assumptions and properties:” “A template parameter is an
expression, and therefore does not start with either a '<' (U+003C) or a '=' (U+003D) code point.” “An expression does not contain code
points ';' (U+003B), '{' (U+007B), or ':' (U+003A).” “An expression does not contain an assignment.” “The only time a '=' (U+003D) code
point appears is as part of a comparison operation, i.e. in one of '<=', '>=', '==', or '!='. Otherwise, a '=' (U+003D) code point appears
as part of an assignment.” “Template list delimiters respect nested expressions formed by parentheses '(...)', and array indexing '[...]'.
The start and end of a template list must appear at the same nesting level.”
-/

namespace Shaders.Wgsl

open Shaders.Syntax

/-- §3.9: “Let UnclosedCandidate be a record type containing: position, a location in the source text; depth, an integer, the expression
nesting depth at position”. -/
structure UnclosedCandidate where
  position : Nat
  depth : Nat

/-- §3.9: “Let TemplateList be a record type containing: start_position, the source location of the '<' (U+003C) code point that starts this
template list; end_position, the source location of the '>' (U+003E) code point that ends this template list.” -/
structure TemplateList where
  start : Nat
  stop : Nat
deriving DecidableEq, Repr

/-- The longest beginning of a text that is like one of some tokens. -/
def longestOf (tokens : List Token) (text : List Char) : Option Nat :=
  tokens.foldl (fun best t => match best, t.pattern.longest text with
    | some a, some b => some (max a b)
    | none, b => b
    | a, none => a) none

/-- The tokens of the numeric literals (§3.5.2). -/
def numericTokens : List Token := Token.all.filter fun t => match t with
  | .decimal_int_literal_1 | .decimal_int_literal_2 | .hex_int_literal
  | .decimal_float_literal_1 | .decimal_float_literal_2 | .decimal_float_literal_3 | .decimal_float_literal_4
  | .decimal_float_literal_5 | .hex_float_literal_1 | .hex_float_literal_2 | .hex_float_literal_3 => true
  | _ => false

/-- The length of a numeric literal at the beginning of a text, if there is one. Each begins with a digit or a point. -/
def numericLiteral : List Char → Option Nat
  | [] => none
  | c :: rest => if c.isDigit || c = '.' then longestOf numericTokens (c :: rest) else none

/-- The length of an `ident_pattern_token` at the beginning of a text, if there is one. -/
def identifier (text : List Char) : Option Nat := Token.ident_pattern_token.pattern.longest text

/-- What the algorithm keeps from one step to the next, but for the position, which is where the text is that is left. -/
structure Discovery where
  /-- “Initialize a Pending variable to be an empty stack of UnclosedCandidate records.” Its top comes first. -/
  pending : List UnclosedCandidate := []
  /-- “Initialize a NestingDepth integer variable to 0.” -/
  depth : Nat := 0
  /-- “Initialize DiscoveredTemplateLists to an empty list.” The last one comes first. -/
  found : List TemplateList := []

/-- “Pop entries from the Pending stack until it is empty, or until the its top entry has depth < NestingDepth.” -/
def Discovery.pop (d : Discovery) : Discovery := { d with pending := d.pending.dropWhile (d.depth ≤ ·.depth) }

/-- “Set NestingDepth to 0. Remove all entries from the Pending stack.” -/
def Discovery.clear (d : Discovery) : Discovery := { d with pending := [], depth := 0 }

/-- How much blankspace a text begins with. -/
def countBlank (count : Nat) : List Char → Nat
  | [] => count
  | c :: rest => if isBlank c then countBlank (count + 1) rest else count

/-- One of the steps that §3.9 repeats, at a place where the text goes on with `c` and `rest`, and how many code points it passes besides `c`.
The end of the text ends the algorithm, so it does not matter when that is more than there are. -/
def Discovery.step (profile : Profile) (d : Discovery) (place : Nat) (c : Char) (rest : List Char) : Discovery × Nat :=
  -- “Advance CurrentPosition past blankspace, comments, and literals.”
  if isBlank c then (d, 0)
  else if let some n := numericLiteral (c :: rest) then (d, n - 1)
  else if let some n := identifier (c :: rest) then
    -- “If ident_pattern_token matches the text at CurrentPosition, then: Advance CurrentPosition past the ident_pattern_token. Advance
    -- CurrentPosition past blankspace and comments, if present.”
    -- `true` and `false` are literals.
    let isLiteral := ["true".toList, "false".toList].contains ((c :: rest).take n)
    let n := n + countBlank 0 (rest.drop (n - 1))
    -- “If '<' (U+003C) appears at CurrentPosition, then: Push UnclosedCandidate(position=CurrentPosition,depth=NestingDepth) onto the
    -- Pending stack. Advance CurrentPosition to the next code point. If '<' (U+003C) appears at CurrentPosition, then: Pop the top entry
    -- from the Pending stack. Advance CurrentPosition past this code point, and start the next iteration of the loop. If '=' (U+003D)
    -- appears at CurrentPosition, then: Pop the top entry from the Pending stack. Advance CurrentPosition past this code point, and start
    -- the next iteration of the loop. Start the next iteration of the loop.”
    if isLiteral then (d, n - 1)
    else match rest.drop (n - 1) with
      | '<' :: '<' :: _ | '<' :: '=' :: _ => (d, n + 1)
      | '<' :: _ => ({ d with pending := ⟨place + n, d.depth⟩ :: d.pending }, n)
      | _ => (d, n - 1)
  else match c, rest with
    -- “If '>' (U+003E) appears at CurrentPosition then: If Pending is not empty, then let T be its top entry, and if T.depth equals
    -- NestingDepth then: Add TemplateList(start_position=T.position, end_position=CurrentPosition) to DiscoveredTemplateLists. Pop T off the
    -- Pending stack. Advance CurrentPosition past this code point, and start the next iteration of the loop. Otherwise, this code point does
    -- not end a template list: Advance CurrentPosition past this code point. If '=' (U+003D) appears at CurrentPosition then: Advance
    -- CurrentPosition past this code point. Start the next iteration of the loop.”
    | '>', rest =>
      let isOperator := (d, if rest.head? = some '=' then 1 else 0)
      match d.pending with
      | t :: pending => if t.depth = d.depth then ({ d with pending, found := ⟨t.position, place⟩ :: d.found }, 0) else isOperator
      | [] => isOperator
    -- “If '(' (U+0028) or '[' (U+005B) appears at CurrentPosition then: Add 1 to NestingDepth. Advance CurrentPosition past this code point,
    -- and start the next iteration of the loop.”
    | '(', _ | '[', _ => ({ d with depth := d.depth + 1 }, 0)
    -- “If ')' (U+0029) or ']' (U+005D) appears at CurrentPosition then: Pop entries from the Pending stack until it is empty, or until the its
    -- top entry has depth < NestingDepth. Set NestingDepth to 0 or NestingDepth − 1, whichever is larger. Advance CurrentPosition past this
    -- code point, and start the next iteration of the loop.”
    | ')', _ | ']', _ => ({ d.pop with depth := d.depth - 1 }, 0)
    -- “If '!' (U+0021) appears at CurrentPosition then: Advance CurrentPosition past this code point. If '=' (U+003D) appears at
    -- CurrentPosition then: Advance CurrentPosition past this code point. Start the next iteration of the loop.”
    | '!', '=' :: _ => (d, 1)
    -- “If '=' (U+003D) appears at CurrentPosition then: Advance CurrentPosition past this code point. If '=' (U+003D) appears at
    -- CurrentPosition then: Advance CurrentPosition past this code point, and start the next iteration of the loop. Set NestingDepth to 0.
    -- Remove all entries from the Pending stack. Advance CurrentPosition past this code point, and start the next iteration of the loop.”
    -- The last sentence passes over the code point behind the '=' too, whatever it is. With the profile of a browser the step ends behind the '='
    -- (`docs/spec-issues/wgsl-assignment-in-template-lists.md`).
    | '=', '=' :: _ => (d, 1)
    | '=', _ => (d.clear, if profile.looksBehindEquals then 0 else 1)
    -- “If ';' (U+003B) or '{' (U+007B) or ':' (U+003A) appears at CurrentPosition then: Set NestingDepth to 0. Remove all entries from the
    -- Pending stack. Advance CurrentPosition past this code point, and start the next iteration of the loop.”
    | ';', _ | '{', _ | ':', _ => (d.clear, 0)
    -- “If '&&' or '||' matches the text at CurrentPosition then: Pop entries from the Pending stack until it is empty, or until the its top
    -- entry has depth < NestingDepth. Advance CurrentPosition past the two code points, and start the next iteration of the loop.”
    | '&', '&' :: _ | '|', '|' :: _ => (d.pop, 1)
    -- “Advance CurrentPosition past the current code point.”
    | _, _ => (d, 0)

/-- “Repeat the following steps”, from a place on. “This variable will advance forward in the text while executing the
algorithm. When the end of text is reached, terminate the algorithm immediately and have it return DiscoveredTemplateLists.” -/
def Discovery.go (profile : Profile) (d : Discovery) (place : Nat) : List Char → List TemplateList
  | [] => d.found
  | c :: rest =>
    let (d, n) := d.step profile place c rest
    d.go profile (place + n + 1) (rest.drop n)
termination_by text => text.length
decreasing_by simp only [List.length_cons, List.length_drop]; omega

/-- The template lists of a text without comments. “Algorithm: Template list discovery.” “Input: The program source text.” “Output:
DiscoveredTemplateLists, a list of TemplateList records.” “Initialize a CurrentPosition integer variable to 0. It encodes the position of the
code point currently being examined, as a count of the number of code points after the start of the source text.” -/
def templateLists (profile : Profile) (text : List Char) : List TemplateList := ({} : Discovery).go profile 0 text

end Shaders.Wgsl
