import Intl.Numbers.Plural

/-!
# Number patterns

The patterns of UTS #35 Part 3 (`#Number_Format_Patterns`): what stands before and behind the number, how its digits are grouped, and which
pattern a negative number has or one with an explicit plus sign.
-/

namespace Intl.Numbers

/-- What a pattern has beside its digits (`#Special_Pattern_Characters`). -/
inductive Piece where
  /-- What stands for itself. -/
  | literal (text : String)
  | minus
  | plus
  | percent
  | perMille
  /-- So many `¤`: the symbol, the code, the name, … of the currency. -/
  | currency (signs : Nat)
  /-- The sign of an approximate number, which no pattern of the data has: `#Approximate_Number_Formatting` puts it in. -/
  | approximately
deriving DecidableEq, Repr, Inhabited

/-- A pattern for the numbers of one sign. -/
structure Subpattern where
  before : List Piece
  /-- What stands for the digits: `#,##0.00`. -/
  number : List Char
  after : List Piece
deriving DecidableEq, Repr, Inhabited

/-- A character, and whether it is quoted: then it stands for itself. -/
abbrev PatternChar := Char × Bool

/-- The characters of a pattern without its quotation marks (`#Quoting_Rules`). `isIn` says whether one is open. -/
def readQuotes (isIn : Bool) : List Char → List PatternChar
  | '\'' :: '\'' :: cs => ('\'', true) :: readQuotes isIn cs
  | '\'' :: cs => readQuotes (!isIn) cs
  | c :: cs => (c, isIn) :: readQuotes isIn cs
  | [] => []

/-- A piece behind the others: letters next to each other are one. -/
def addPiece (p : Piece) : List Piece → List Piece
  | .literal t :: ps => match p with
    | .literal s => .literal (s ++ t) :: ps
    | _ => p :: .literal t :: ps
  | .currency n :: ps => match p with
    | .currency m => .currency (m + n) :: ps
    | _ => p :: .currency n :: ps
  | ps => p :: ps

/-- What stands before a number or behind it. -/
def readPieces : List PatternChar → List Piece
  | [] => []
  | (c, isQuoted) :: cs =>
    let p := if isQuoted then Piece.literal c.toString else match c with
      | '-' => .minus
      | '+' => .plus
      | '%' => .percent
      | '‰' => .perMille
      | '¤' => .currency 1
      | c => .literal c.toString
    addPiece p (readPieces cs)

/-- Is a character one of those that stand for digits? -/
def isOfNumber : PatternChar → Bool
  | (c, isQuoted) => !isQuoted && (c.isDigit || c == '#' || c == '@' || c == ',' || c == '.')

/-- The pattern for one sign. The exponent of a scientific pattern is no part of the number here: `E0` is a literal behind it. -/
def readSubpattern (cs : List PatternChar) : Subpattern :=
  let before := cs.takeWhile fun c => !isOfNumber c
  let rest := cs.dropWhile fun c => !isOfNumber c
  { before := readPieces before, number := (rest.takeWhile isOfNumber).map (·.1), after := readPieces (rest.dropWhile isOfNumber) }

/-- A pattern: that of positive numbers, and that of negative ones if it says it. -/
structure Pattern where
  positive : Subpattern
  explicitNegative : Option Subpattern
deriving DecidableEq, Repr, Inhabited

def Pattern.read (s : String) : Pattern :=
  let cs := readQuotes false s.toList
  let isEnd (c : PatternChar) : Bool := c == (';', false)
  let positive := readSubpattern (cs.takeWhile fun c => !isEnd c)
  -- "Trailing semicolons are ignored."
  match (cs.dropWhile fun c => !isEnd c).drop 1 with
  | [] => { positive, explicitNegative := none }
  | negative => { positive, explicitNegative := some { readSubpattern negative with number := positive.number } }

/-- The pattern of negative numbers: without an explicit one, the positive one behind a minus sign. -/
def Pattern.negative (p : Pattern) : Subpattern := p.explicitNegative.getD { p.positive with before := .minus :: p.positive.before }

/-- The pattern with an explicit plus sign (`#Explicit_Plus_Signs`): the negative one with plus signs for its minus signs. Where it has none, as
one with parentheses, a plus sign stands in front of the positive one. -/
def Pattern.withPlus (p : Pattern) : Subpattern :=
  let replace (ps : List Piece) : List Piece := ps.map fun q => if q == .minus then .plus else q
  let n := p.negative
  if n.before.contains .minus || n.after.contains .minus then { n with before := replace n.before, after := replace n.after }
  else { p.positive with before := .plus :: p.positive.before }

/-! ## Grouping -/

/-- How the digits of a number are grouped: how many are in the last group, and how many in each group before it. -/
structure Grouping where
  primary : Nat
  secondary : Nat
deriving DecidableEq, Repr, Inhabited

/-- The grouping that a pattern shows, if it has any: the digits behind its last separator are one group, and those between the last two show how many are in every other one. -/
def Subpattern.grouping (p : Subpattern) : Option Grouping :=
  match ((String.ofList (p.number.takeWhile (· != '.'))).splitOn ",").reverse with
  | last :: before :: more => some { primary := last.length, secondary := if more.isEmpty then last.length else before.length }
  | _ => none

/-- A text in groups from its end: `primary` characters, and then `secondary` ones each time. -/
def groupsBack (size : Nat) : (fuel : Nat) → (reversed : List Nat) → List (List Nat)
  | 0, us => [us]
  | fuel + 1, us => if us.length ≤ size || size == 0 then [us] else us.take size :: groupsBack size fuel (us.drop size)

/-- The groups of an integer, from left to right. There is no separator before fewer than `least` digits (`minimumGroupingDigits`). -/
def Grouping.split (g : Grouping) (least : Nat) (integer : List Nat) : List (List Nat) :=
  if integer.length < g.primary + least || g.primary == 0 then [integer]
  else
    let us := integer.reverse
    ((us.take g.primary :: groupsBack g.secondary us.length (us.drop g.primary)).map List.reverse).reverse

end Intl.Numbers
