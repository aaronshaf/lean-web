import Intl.Numbers.Format
import Unicode.Casing.Mappings

/-!
# Ranges and approximate numbers

How a locale writes a range such as "3–5 km" (UTS #35 Part 3, `#Number_Range_Formatting`): both numbers, what they have in common once, and the sign between them; and a number that is not exact (`#Approximate_Number_Formatting`).
-/

namespace Intl.Numbers

/-- What a part of a formatted number is. -/
inductive PartKind where
  /-- Digits with their separators. -/
  | number
  | sign
  /-- What stands for a power of ten, in a compact or a scientific form. -/
  | power
  | unit
  | literal
deriving DecidableEq, Repr, Inhabited

structure Part where
  kind : PartKind
  text : String
deriving DecidableEq, Repr, Inhabited

/-- What stands around a number, and the number with its power of ten. -/
structure Parts where
  before : List Part
  number : List Part
  after : List Part
deriving DecidableEq, Repr, Inhabited

def Parts.of (parts : List Part) : Parts :=
  let isOther (p : Part) : Bool := p.kind != .number && p.kind != .power
  let before := parts.takeWhile isOther
  let rest := (parts.drop before.length).reverse
  let after := (rest.takeWhile isOther).reverse
  { before, number := (rest.drop after.length).reverse, after }

def textOf (parts : List Part) : String := String.join (parts.map (·.text))

/-- Do parts say the same? A unit does in another plural form too, and a sign, a power of ten or a text only as it is. -/
def saySame (a b : List Part) : Bool :=
  a.length == b.length && (a.zip b).all fun (x, y) => x.kind == y.kind && (x.kind == .unit || x.text == y.text)

/-- What two numbers have in common is written once, where it is more than one character (`#Collapsing_Number_Ranges`): in front of the first one, or behind the last one. A compact or scientific form is never left out. `unit`
gives a unit the plural form of the range. -/
def collapse (unit : Part → Part) (first last : Parts) : List Part × List Part :=
  let isLong (ps : List Part) : Bool := (textOf ps).length > 1
  let plural (p : Part) : Part := if p.kind == .unit then unit p else p
  let (before1, before2) := if saySame first.before last.before && isLong first.before then (first.before.map plural, []) else (first.before, last.before)
  let (after1, after2) := if saySame first.after last.after && isLong first.after then ([], last.after.map plural) else (first.after, last.after)
  (before1 ++ first.number ++ after1, before2 ++ last.number ++ after2)

/-- The category of a range between numbers of two categories (`#Plural_Ranges`): that of the end where nothing is said. -/
def rangeCategory (I : Locales) (name first last : String) : String :=
  let all := ((I.data.root "supplemental/pluralRanges").all "plurals").flatMap (·.all "pluralRanges")
  let own (name : String) : Option Data.Element := all.find? fun (e : Data.Element) => (Locale.words ((e.attribute? "locales").getD "")).contains name
  let found := do
    let e ← firstOfChain (Data.parentsOf I.data "plurals") I.aliases.likely own name
    let range ← (e.all "pluralRange").find? fun (r : Data.Element) => r.attribute? "start" == some first && r.attribute? "end" == some last
    range.attribute? "result"
  found.getD last

/-- The pattern for a range (`miscPatterns`), with spaces around its sign where a side of it is no digit and it has none (`#Range_Pattern_Processing`). -/
def View.rangePattern (v : View) (lower upper : String) : String :=
  let pattern := (v.text? ["numbers", .of "miscPatterns" [("numberSystem", v.system)], .of "pattern" [("type", "range")]]).getD "{0}–{1}"
  let isDigit (c : Option Char) : Bool := c.any fun c => Unicode.reference.generalCategory c.toNat == .Nd
  let between := ((((pattern.splitOn "{0}")[1]?).getD "").splitOn "{1}").headD ""
  if (isDigit lower.toList.getLast? && isDigit upper.toList.head?) || between.toList.any fun c => Unicode.reference.isWhiteSpace c.toNat then pattern
  else (pattern.replace "{0}" "{0}\u00A0").replace "{1}" "\u00A0{1}"

/-- A range from two formatted numbers. When both are written the same, it is an approximate number and not a range: `none`. -/
def View.range? (v : View) (unit : Part → Part) (first last : List Part) : Option String :=
  if first == last then none
  else
    let (lower, upper) := collapse unit (.of first) (.of last)
    let (lower, upper) := (textOf lower, textOf upper)
    some (((v.rangePattern lower upper).replace "{0}" lower).replace "{1}" upper)

/-! ## Approximate numbers -/

/-- The pattern for an approximate number: with the sign for it where a minus sign stands, or in front of the minus or the plus sign that the number has. The sign takes the place of a literal, since no pattern
has one of its own for it. -/
def Pattern.approximately (p : Pattern) (sign : String) (isNegative hasPlus : Bool) : Subpattern :=
  let replace (q : Piece) (by_ : List Piece) (ps : List Piece) : List Piece := ps.flatMap fun r => if r == q then by_ else [r]
  if isNegative then { p.negative with before := replace .minus [.literal sign, .minus] p.negative.before, after := replace .minus [.literal sign, .minus] p.negative.after }
  else if hasPlus then { p.withPlus with before := replace .plus [.literal sign, .plus] p.withPlus.before, after := replace .plus [.literal sign, .plus] p.withPlus.after }
  else { p.withPlus with before := replace .plus [.literal sign] p.withPlus.before, after := replace .plus [.literal sign] p.withPlus.after }

/-- The sign of a locale for an approximate number. -/
def View.approximately (v : View) : String := (v.symbol? "approximatelySign").getD "~"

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

/-! ## Laws -/

/-- spec 017 FR17: the number itself with its power of ten is on both sides of a range, whatever is written once. -/
theorem collapse_keeps_numbers (unit : Part → Part) (first last : Parts) :
    (∃ a b, (collapse unit first last).1 = a ++ first.number ++ b) ∧ ∃ a b, (collapse unit first last).2 = a ++ last.number ++ b := by
  unfold collapse
  constructor
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

end Intl.Numbers
