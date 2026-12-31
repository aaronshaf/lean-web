import Intl.Numbers.Format
import Unicode.Casing.Mappings

/-!
# Ranges and approximate numbers

How a locale writes a range such as "3–5 km" (UTS #35 Part 3, `#Number_Range_Formatting`): both numbers, what they have in common once, and the sign between them; and a number that is not exact (`#Approximate_Number_Formatting`).
The text leaves open how much is written once. Here it is as ICU has it, and with it every engine; where that is more than the text recommends is on the page `docs/spec-issues/intl-ambiguous-ranges.md`.
-/

namespace Intl.Numbers

/-- What a part of a formatted number is. -/
inductive PartKind where
  /-- Digits with their separators. -/
  | number
  | sign
  /-- What stands for a power of ten: `E3`, or `K`. -/
  | scientific
  | compact
  /-- A unit or a currency. -/
  | unit
  | literal
deriving DecidableEq, Repr, Inhabited

/-- A part of a formatted number: its type, as ECMA-402 has it (§16.5.4, §16.5.5), and its text. -/
structure Part where
  type : String
  text : String
deriving DecidableEq, Repr, Inhabited

def Part.kind (p : Part) : PartKind :=
  match p.type with
  | "integer" | "group" | "decimal" | "fraction" | "nan" | "infinity" => .number
  | "minusSign" | "plusSign" | "percentSign" | "approximatelySign" => .sign
  | "exponentSeparator" | "exponentMinusSign" | "exponentInteger" => .scientific
  | "compact" => .compact
  | "unit" | "currency" => .unit
  | _ => .literal

/-- What stands in front of something, that itself, and what stands behind it. -/
structure Parts where
  before : List Part
  inner : List Part
  after : List Part
deriving DecidableEq, Repr, Inhabited

/-- The parts from the first one of some kinds to the last one, and what is around them. -/
def Parts.of (isInner : PartKind → Bool) (parts : List Part) : Parts :=
  let isOuter (p : Part) : Bool := !isInner p.kind
  let rest := (parts.dropWhile isOuter).reverse
  { before := parts.takeWhile isOuter, inner := (rest.dropWhile isOuter).reverse, after := (rest.takeWhile isOuter).reverse }

def textOf (parts : List Part) : String := String.join (parts.map (·.text))

/-- Two numbers that are written as a range: what stands in front of both, what each has of its own, and what stands behind both. -/
structure Range where
  before : List Part
  first : List Part
  last : List Part
  after : List Part
deriving DecidableEq, Repr, Inhabited

/-- The category of a range between numbers of two categories (`#Plural_Ranges`): that of the end where nothing is said, and `other` as ICU has it. -/
def rangeCategory (I : Locales) (name first last : String) : String :=
  let all := ((I.data.root "supplemental/pluralRanges").all "plurals").flatMap (·.all "pluralRanges")
  let own (name : String) : Option Data.Element := all.find? fun (e : Data.Element) => (Locale.words ((e.attribute? "locales").getD "")).contains name
  let found := do
    let e ← firstOfChain (Data.parentsOf I.data "plurals") I.aliases.likely own name
    let range ← (e.all "pluralRange").find? fun (r : Data.Element) => r.attribute? "start" == some first && r.attribute? "end" == some last
    range.attribute? "result"
  found.getD (if I.asIcu then "other" else last)

/-- What stands between the two numbers of a range: what the pattern for one has there (`miscPatterns`). -/
def View.rangeSign (v : View) : String :=
  let pattern := (v.text? ["numbers", .of "miscPatterns" [("numberSystem", v.system)], .of "pattern" [("type", "range")]]).getD "{0}–{1}"
  ((((pattern.splitOn "{0}")[1]?).getD "").splitOn "{1}").headD ""

/-- The sign of a range with a space on each side (`#Range_Pattern_Processing`): where the first number has something of its own around it, as in `3K – 5K`, and there is no space yet. -/
def Range.sign (r : Range) (sign : String) : String :=
  let isSpace (c : Option Char) : Bool := c.any fun c => Unicode.reference.isWhiteSpace c.toNat
  if r.first.all fun p => p.kind == .number then sign
  else (if isSpace sign.toList.head? then "" else " ") ++ sign ++ if isSpace sign.toList.getLast? then "" else " "

/-! ## Approximate numbers -/

/-- The pattern for an approximate number: with the place for its sign where a minus sign stands, or in front of the minus or the plus sign that the number has. -/
def Pattern.approximately (p : Pattern) (isNegative hasPlus : Bool) : Subpattern :=
  let replace (q : Piece) (others : List Piece) (s : Subpattern) : Subpattern :=
    let all (ps : List Piece) : List Piece := ps.flatMap fun r => if r == q then others else [r]
    { s with before := all s.before, after := all s.after }
  if isNegative then replace .minus [.approximately, .minus] p.negative
  else replace .plus (if hasPlus then [.approximately, .plus] else [.approximately]) p.withPlus

/-! ## Capitals by context (`#Context_Transform_Elements`) -/

/-- Where a name stands: in a sentence, at its beginning, in a list or a menu, or alone. -/
inductive Context where
  | middle
  | beginning
  | list
  | alone
deriving DecidableEq, Repr, Inhabited

/-- Does a name of a kind, such as `languages`, begin with a capital in a context? At the beginning of a sentence every one does, and in the middle none does by this rule. -/
def isTitlecased (I : Locales) (name usage : String) (context : Context) : Bool :=
  let of (type : String) : Bool :=
    let get (usage : String) : Option String := I.text? name ["contextTransforms", .of "contextTransformUsage" [("type", usage)], .of "contextTransform" [("type", type)]]
    -- What is said of a kind is better than what is said of all.
    (get usage <|> get "all") == some "titlecase-firstword"
  match context with
  | .middle => false
  | .beginning => true
  | .list => of "uiListOrMenu"
  | .alone => of "stand-alone"

/-- A text with its first letter in title case, as its language writes it: `i` is `İ` in Turkish. What stands before it stays. -/
def titlecaseFirst (db : Unicode.Database) (language s : String) : String :=
  let points := s.toList.map (·.toNat)
  let before := points.takeWhile fun c => !db.isCased c
  match points.drop before.length with
  | c :: rest => String.ofList ((before ++ db.mapped .title (some language) before.reverse c rest ++ rest).map Char.ofNat)
  | [] => s

/-- A name as a context asks for it. -/
def inContext (I : Locales) (name usage : String) (context : Context) (s : String) : String :=
  if isTitlecased I name usage context then titlecaseFirst Unicode.reference ((name.splitOn "_").headD "") s else s

end Intl.Numbers
