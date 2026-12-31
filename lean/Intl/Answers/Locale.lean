import Intl.Answers.Values
import Intl.Implementation

/-!
# Answers about locale identifiers

What ECMA-402 asks UTS #35 about identifiers: whether one is well-formed, its parts, its canonical form, and its likely subtags (§6.2, §9.2,
§15.5).
-/

namespace Intl.Answers

open Ecma

variable {O : Ops}

/-- `MatchesLocaleNonterminal ( _text_, _name_ )`: a production of UTS #35 matches all of a String. -/
def matchesNonterminal (I : Implementation) : Operation O
  | [.str s, .enum n] => .bool (I.grammars.core.accepts n (O.strUnits s))
  | _ => .missing n%"MatchesLocaleNonterminal"

/-- A part of a String, or ~empty~. -/
def partOrEmpty (part : Option (List Nat)) : Answer O :=
  match part with
  | some us => .units us
  | none => .pure (.enum n%"empty")

/-- `LongestLocalePrefix ( _text_, _name_ )`: the longest beginning that a production matches. -/
def longestPrefix (I : Implementation) : Operation O
  | [.str s, .enum n] => partOrEmpty (I.grammars.core.longestPrefix? n (O.strUnits s))
  | _ => .missing n%"LongestLocalePrefix"

/-- `LongestLocaleSubstring ( _text_, _name_ )`: the longest part that a production matches. -/
def longestPart (I : Implementation) : Operation O
  | [.str s, .enum n] => partOrEmpty (I.grammars.core.longestPart? n (O.strUnits s))
  | _ => .missing n%"LongestLocaleSubstring"

/-- `UsesOldLocaleSyntax ( _tag_ )`: the syntax that UTS #35 Part 1 allows only for older data (`#BCP_47_Conformance`). -/
def usesOldSyntax (I : Implementation) : Operation O
  | [tag] => match textOf tag with
    | some tag => .bool (Locale.usesOldSyntax I.grammars.core tag)
    | none => .missing n%"UsesOldLocaleSyntax"
  | _ => .missing n%"UsesOldLocaleSyntax"

/-- The identifier in a String. -/
def idOf (I : Implementation) (v : Val O.toSorts) : Option Locale.Id := (textOf v).bind (Locale.Id.read I.grammars.core)

/-- `ProcessLocaleId ( _tag_ )`: the canonical form of an identifier (UTS #35 Part 1, Annex C). -/
def processLocaleId (I : Implementation) : Operation O
  | [tag] => match (idOf I tag).bind (Locale.canonical I.aliases Locale.fuel) with
    | some id => .text id.toString
    | none => .missing n%"ProcessLocaleId"
  | _ => .missing n%"ProcessLocaleId"

/-- `ProcessLocaleValue ( _key_, _value_ )`: the canonical form of a value of a key of `-u-`. -/
def processLocaleValue (I : Implementation) : Operation O
  | [key, value] => match textOf key, textOf value with
    | some key, some value =>
      match Locale.canonicalExtension I.aliases Locale.fuel (Locale.Extension.unicode [] [(key, value)]).canonicalSyntax with
      | some id => match id.canonicalSyntax with
        | .unicode _ [(_, value)] => .text value
        | _ => .missing n%"ProcessLocaleValue"
      | none => .missing n%"ProcessLocaleValue"
    -- A String that is no text is no other name of a value.
    | _, _ => .pure value
  | _ => .missing n%"ProcessLocaleValue"

/-- `LikelySubtags ( _tag_, ~add~ or ~remove~ )`: an identifier with its likely subtags, or without them; ~error~ where UTS #35 signals an error. -/
def likelySubtags (I : Implementation) : Operation O
  | [tag, .enum how] => match idOf I tag with
    | none => .missing n%"LikelySubtags"
    | some id =>
      let language := match Nat.beq how n%"add" with
        | true => Locale.addLikely I.aliases.likely id.language
        | false => Locale.removeLikely I.aliases.likely .region id.language
      match language with
      | some language => .text { id with language }.toString
      | none => .pure (.enum n%"error")
  | _ => .missing n%"LikelySubtags"

/-- The operations of this module, by the names that the transcription of ECMA-402 calls them by. -/
def ofLocales (I : Implementation) : List (Name × Operation O) :=
  [(n%"MatchesLocaleNonterminal", matchesNonterminal I), (n%"LongestLocalePrefix", longestPrefix I),
    (n%"LongestLocaleSubstring", longestPart I), (n%"UsesOldLocaleSyntax", usesOldSyntax I), (n%"ProcessLocaleId", processLocaleId I),
    (n%"ProcessLocaleValue", processLocaleValue I), (n%"LikelySubtags", likelySubtags I),
    (n%"DefaultLocale", fun _ => .text I.defaultLocale)]

end Intl.Answers
