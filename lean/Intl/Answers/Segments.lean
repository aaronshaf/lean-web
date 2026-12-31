import Intl.Answers.Values
import Intl.Implementation

/-!
# Answers about segments and letters

Where a text is divided into clusters, words and sentences (clause 19), and capital and small letters by language (§20.1.2.1).
-/

namespace Intl.Answers

open Ecma

variable {O : Ops}

/-! ## Segmenter -/

/-- The code points of some code units, each with the place where it begins. A surrogate that is not one of a pair is a code point itself. -/
def placedPoints (us : List Nat) : List (Nat × Nat) :=
  let points := Machine.Prim.codePointsOf us
  (points.foldl (init := (([] : List (Nat × Nat)), 0)) fun (all, i) c => ((i, c) :: all, i + if c > 0xFFFF then 2 else 1)).1.reverse

/-- The kind of segments that a [[SegmenterGranularity]] is. -/
def segmentKind (granularity : String) : String :=
  match granularity with
  | "word" => "WordBreak"
  | "sentence" => "SentenceBreak"
  | _ => "GraphemeClusterBreak"

/-- The boundaries of a text for a locale and a granularity, which are asked one by one. -/
def boundaryOf (I : Implementation) (operation : Name) (find : (places : List Nat) → (isBoundary : Nat → Bool) → (index : Nat) → Option Nat) : Operation O
  | [.str s, index, locale, granularity] => orMissing operation (do
    let us := O.strUnits s
    let placed := placedPoints us
    let points := (placed.map (·.2)).toArray
    -- Where each boundary would be: in front of a code point, and at the end.
    let places := placed.map (·.1) ++ [us.length]
    let rules := I.segments (← nameOfTag I (← textOf locale)) (segmentKind (← textOf granularity))
    some (match find places (rules.isBoundary points) (← intOf index).toNat with
      | some place => .pure (.math (.int place))
      | none => .pure (.enum n%"empty")))
  | _ => .missing operation

/-- `LastBoundaryAtMost ( _string_, _index_, _locale_, _granularity_ )` -/
def lastBoundary (I : Implementation) : Operation O := boundaryOf I n%"LastBoundaryAtMost" fun places isBoundary index =>
  ((places.zipIdx.reverse).find? fun (place, i) => place ≤ index && isBoundary i).map (·.1)

/-- `FirstBoundaryAfter ( _string_, _index_, _locale_, _granularity_ )` -/
def firstBoundary (I : Implementation) : Operation O := boundaryOf I n%"FirstBoundaryAfter" fun places isBoundary index =>
  (places.zipIdx.find? fun (place, i) => index < place && isBoundary i).map (·.1)

/-- Whether a segment is a word: it has a letter or a digit, or is a row of characters that join words, such as `__`. Letters are those of the classes that words are found by (UAX #29, Table 3), ideographs, those of Hiragana, and
those of the scripts without spaces. A mark is none of them. -/
def isWord (db : Unicode.Database) (segment : List Nat) : Bool :=
  let isPart (c : Nat) : Bool := [.ALetter, .Hebrew_Letter, .Katakana, .Numeric].contains (db.wordBreak c) || db.isIdeographic c || db.script c == .Hiragana ||
    (db.lineBreak c == .SA && db.wordBreak c != .Extend)
  segment.any isPart || (segment.filter fun c => db.wordBreak c == .ExtendNumLet).length > 1

/-- `IsWordLike ( _segmenter_, _string_, _start_, _end_ )` -/
def isWordLike : Operation O
  | [_, .str s, first, last] => orMissing n%"IsWordLike" (do
    let (first, last) := ((← intOf first).toNat, (← intOf last).toNat)
    some (.bool (isWord Unicode.reference (Machine.Prim.codePointsOf (((O.strUnits s).take last).drop first)))))
  | _ => .missing n%"IsWordLike"

/-! ## Letters -/

/-- The languages for which the Unicode Standard has mappings of their own (`SpecialCasing.txt`). -/
def caseLocales : List String := ["az", "lt", "tr"]

/-- The code points in a List. -/
def pointsOf (σ : O.Store) (v : Val O.toSorts) : Option (List Nat) := do (← elementsOf σ v).mapM fun v => (intOf v).map (·.toNat)

/-- Code points in capital or small letters, by the mappings of a language if it has any of its own. -/
def inCase (upper : Bool) (language : String) (points : List Nat) : List Nat :=
  let own := if caseLocales.contains language then some language else none
  if upper then Unicode.reference.toUppercase points own else Unicode.reference.toLowercase points own

/-- `LowercaseInLocale ( _codePoints_, _locale_ )` and `UppercaseInLocale ( _codePoints_, _locale_ )` -/
def changeCase (operation : Name) (upper : Bool) : Operation O
  | [points, locale] => fun σ => orMissing operation (do
    some (.list ((inCase upper (← textOf locale) (← pointsOf σ points)).map fun c => .math (.int (c : Nat))))) σ
  | _ => .missing operation

def ofSegments (I : Implementation) : List (Name × Operation O) :=
  [(n%"LastBoundaryAtMost", lastBoundary I), (n%"FirstBoundaryAfter", firstBoundary I), (n%"IsWordLike", isWordLike),
    (n%"LocalesWithCaseMappings", fun _ => .texts caseLocales),
    (n%"LowercaseInLocale", changeCase n%"LowercaseInLocale" false),
    (n%"UppercaseInLocale", changeCase n%"UppercaseInLocale" true)]

end Intl.Answers
