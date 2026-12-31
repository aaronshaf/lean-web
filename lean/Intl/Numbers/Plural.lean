import Intl.Syntax.Tree
import Intl.Locale.Data

/-!
# Plural rules

The category of a number in a language (UTS #35 Part 3, `#Language_Plural_Rules`): the operands that a rule can ask about, the conditions as
the grammar there reads them, and the rules of a release.
-/

namespace Intl.Numbers

open Ecma (Name)
open Data (Release)
open Syntax (Grammar Tree)

/-- A number as it is written: decimal digits, how many of them stand behind the point, and the exponent of a compact form (`1.2c6`). -/
structure Written where
  digits : Nat
  scale : Nat
  exponent : Nat := 0
deriving DecidableEq, Repr, Inhabited

/-- Ten to a power. -/
def tenTo (n : Nat) : Nat := 10 ^ n

/-- The digits and how many are behind the point, when the exponent has moved it (`#Operands`). -/
def Written.shifted (w : Written) : Nat × Nat :=
  if w.exponent ≤ w.scale then (w.digits, w.scale - w.exponent) else (w.digits * tenTo (w.exponent - w.scale), 0)

/-- How many zeros end a number, of at most so many digits. -/
def zerosAtEnd : (most n : Nat) → Nat
  | 0, _ => 0
  | most + 1, n => if n % 10 == 0 then zerosAtEnd most (n / 10) + 1 else 0

/-- The value of an operand: digits, and how many are behind the point (`#Operands`). Only `n` can have some there. -/
def Written.operand (w : Written) (c : Nat) : Option (Nat × Nat) :=
  let (digits, scale) := w.shifted
  let fraction := digits % tenTo scale
  let zeros := zerosAtEnd scale fraction
  match Char.ofNat c with
  | 'n' => some (digits, scale)
  | 'i' => some (digits / tenTo scale, 0)
  | 'v' => some (scale, 0)
  | 'w' => some (scale - zeros, 0)
  | 'f' => some (fraction, 0)
  | 't' => some (fraction / tenTo zeros, 0)
  | 'c' | 'e' => some (w.exponent, 0)
  | _ => none

/-- A number that is written with a point or without one, such as `1.20`, and with an exponent, such as `1.2c6`. A sign says nothing. -/
def Written.read (s : String) : Option Written := do
  let s := ((s.replace "-" "").replace "+" "").replace "e" "c"
  let (number, exponent) ← match s.splitOn "c" with
    | [number] => some (number, 0)
    | [number, exponent] => exponent.toNat?.map (number, ·)
    | _ => none
  match number.splitOn "." with
  | [whole] => some { digits := ← whole.toNat?, scale := 0, exponent }
  | [whole, fraction] => some { digits := ← (whole ++ fraction).toNat?, scale := fraction.length, exponent }
  | _ => none

/-- The magnitude of a number that is not 0: ⌊log₁₀ x⌋ -/
def Written.magnitude (w : Written) : Int := (Nat.toDigits 10 w.digits).length - 1 - w.scale + w.exponent

/-! ## Conditions -/

mutual

/-- The values and the ranges of a list, as ranges. -/
def rangesOf : Tree → List (Nat × Nat)
  | .unit _ => []
  | .node n parts =>
    if n == n%"range" then
      match (parts.filter (·.isA n%"value")).map (·.number) with
      | [first, last] => [(first, last)]
      | _ => []
    else if n == n%"value" then [(Tree.number (.node n parts), Tree.number (.node n parts))]
    else rangesOfAll parts

def rangesOfAll : List Tree → List (Nat × Nat)
  | [] => []
  | t :: ts => rangesOf t ++ rangesOfAll ts

end

/-- Does a relation hold (`#Relations`)? A range stands for the integers in it, so a number with a fraction is in none, unless the relation
says `within`. -/
def relationHolds (w : Written) (relation : Tree) : Option Bool := do
  let kind ← relation.parts.head?
  let expr ← (kind.all n%"expr").head?
  let operand ← (expr.all n%"operand").head?
  let (digits, scale) ← w.operand (← operand.units.head?)
  let digits := match (expr.all n%"value").head? with
    | some modulus => digits % (modulus.number * tenTo scale)
    | none => digits
  let isWithin := kind.isA n%"within_relation"
  let isIn := (kind.parts.flatMap rangesOf).any fun (first, last) =>
    first * tenTo scale ≤ digits && digits ≤ last * tenTo scale && (isWithin || digits % tenTo scale == 0)
  -- `not` and `!=`
  let isNot := kind.own.contains 33 || kind.own.contains 116
  some (isIn != isNot)

/-- Does a condition hold: one of its parts, of which every relation holds? -/
def conditionHolds (w : Written) (condition : Tree) : Bool :=
  (condition.all n%"and_condition").any fun all => (all.all n%"relation").all fun relation => relationHolds w relation == some true

/-! ## The rules of a release -/

/-- The categories in the order in which their rules are asked (`#Plural_rules_syntax`). -/
def categories : List String := ["zero", "one", "two", "few", "many", "other"]

/-- The rules of a language: the condition of each category but `other`, in the order of `categories`. -/
abbrev Rules := List (String × Tree)

/-- The condition of a rule, without its samples and without the white space that may stand between its words. -/
def readCondition (numbers : Grammar) (rule : String) : Option Tree :=
  let condition := (rule.splitOn "@").headD ""
  numbers.parse? n%"condition" ((condition.toList.filter fun c => !c.isWhitespace).map (·.toNat))

/-- The rules in an element `pluralRules`. -/
def readRules (numbers : Grammar) (rules : Data.Element) : Rules :=
  categories.filterMap fun category =>
    if category == "other" then none
    else do
      let rule ← (rules.all "pluralRule").find? fun rule => rule.attribute? "count" == some category
      some (category, ← readCondition numbers rule.text)

/-- The category of a number. -/
def Rules.select (rules : Rules) (w : Written) : String :=
  match rules.find? fun (_, condition) => conditionHolds w condition with
  | some (category, _) => category
  | none => "other"

/-- The categories that a language has. -/
def Rules.categories (rules : Rules) : List String := rules.map (·.1) ++ ["other"]

end Intl.Numbers
