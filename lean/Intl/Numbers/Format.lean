import Intl.Locales
import Intl.Numbers.Pattern
import Intl.Syntax.CharSets
import Unicode.Gen.Editions

/-!
# What numbers look like in a locale

The symbols, the patterns, the compact forms, the currencies and the units that the locale data has for numbers (UTS #35 Part 3), and
the pattern strings of ECMA-402 (§16.2.3) that they make.
-/

namespace Intl.Numbers

open Data (Path Step)

/-- A locale by its name in the data, and the numbering system in which its numbers are written. -/
structure View where
  I : Locales
  name : String
  system : String

def View.text? (v : View) (path : Path) : Option String := v.I.text? v.name path

/-- The numbering system that a locale uses when nothing else is said (`#Default_Numbering_System`). -/
def _root_.Intl.Locales.defaultSystem (I : Locales) (name : String) : String :=
  (I.text? name ["numbers", "defaultNumberingSystem"]).getD "latn"

def _root_.Intl.Locales.numbers (I : Locales) (name : String) (system : Option String := none) : View :=
  { I, name, system := system.getD (I.defaultSystem name) }

/-! ## Numbering systems -/

/-- The numbering systems that are only another set of digits, and these (`numberingSystems.xml`). -/
def digitSystems (r : Data.Release) : List (String × String) :=
  ((r.root "supplemental/numberingSystems").path ["numberingSystems", "numberingSystem"]).filterMap fun e =>
    if e.attribute? "type" == some "numeric" then do some (← e.attribute? "id", ← e.attribute? "digits") else none

/-- The value of a character that is a digit: an ASCII digit, or one of these. -/
def digitValue (digits : List Char) (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - 48) else digits.findIdx? (· == c)

/-- The number that a text with digits of some numbering system is, as it is written. -/
def View.written (v : View) (text : String) (exponent : Nat := 0) : Option Written :=
  let digits := match (digitSystems v.I.data).lookup v.system with
    | some digits => digits.toList
    | none => []
  (Written.read (String.ofList (text.toList.map fun c => match digitValue digits c with
    | some d => Char.ofNat (48 + d)
    | none => c))).map fun w => { w with exponent }

/-- The plural category of a formatted number. What is no number, such as the sign for infinity, has `other`. -/
def View.category (v : View) (text : String) (exponent : Nat := 0) : String :=
  match v.written text exponent with
  | some w => (v.I.pluralRules false v.name).select w
  | none => "other"

/-! ## Symbols -/

/-- `#Number_Symbols` -/
def View.symbol? (v : View) (symbol : String) : Option String :=
  v.text? ["numbers", .of "symbols" [("numberSystem", v.system)], symbol]

/-! ## Pattern strings of ECMA-402 -/

/-- The pattern strings for positive numbers with a plus sign, for numbers without a sign, and for negative numbers. -/
structure Signs where
  positive : String
  zero : String
  negative : String
deriving DecidableEq, Repr, Inhabited

def Signs.map (f : String → String) (s : Signs) : Signs := { positive := f s.positive, zero := f s.zero, negative := f s.negative }

/-- The name in braces: a place in a pattern string (§6.10). -/
def place (name : String) : String := "{" ++ name ++ "}"

/-- White space and the marks of bidirectional text. They stay literals where a text gets a name of its own. -/
def isSpacing (c : Char) : Bool := Unicode.reference.isWhiteSpace c.toNat || Unicode.reference.isBidiControl c.toNat

/-- The spacing at the beginning of a text, what is in the middle, and the spacing at the end. -/
def splitSpacing (s : String) : String × String × String :=
  let cs := s.toList
  let before := cs.takeWhile isSpacing
  let rest := (cs.drop before.length).reverse
  let after := (rest.takeWhile isSpacing).reverse
  (String.ofList before, String.ofList (rest.drop after.length).reverse, String.ofList after)

/-- A text of which the middle has a place of its own, if there is one. -/
def withPlace (s : String) (name : String) : String :=
  let (before, middle, after) := splitSpacing s
  if middle == "" then s else before ++ place name ++ after

/-- One sign of a pattern as a pattern string. `currency` is the place of the currency, by whether it is before the number. -/
def Subpattern.string (p : Subpattern) (currency : Bool → String) : String :=
  let piece (isBefore : Bool) : Piece → String
    | .literal t => t
    | .minus => place "minusSign"
    | .plus => place "plusSign"
    | .percent => place "percentSign"
    | .perMille => "‰"
    | .currency _ => place (currency isBefore)
  String.join (p.before.map (piece true)) ++ place "number" ++ String.join (p.after.map (piece false))

def Pattern.signs (p : Pattern) (currency : Bool → String := fun _ => "") : Signs :=
  { positive := p.withPlus.string currency, zero := p.positive.string currency, negative := p.negative.string currency }

/-! ## Patterns of a locale (`#Number_Formats`) -/

/-- The pattern of numbers of a kind, `decimal`, `percent` or `scientific`. -/
def View.pattern? (v : View) (kind : String) : Option Pattern :=
  (v.text? ["numbers", .of (kind ++ "Formats") [("numberSystem", v.system)], (kind ++ "FormatLength" : String), .of (kind ++ "Format") [("type", "standard")],
    .of "pattern" [("type", "standard")]]).map Pattern.read

/-- The formats for amounts of money. -/
def View.currencyFormats (v : View) : Path := ["numbers", .of "currencyFormats" [("numberSystem", v.system)]]

def View.currencyText? (v : View) (sign : String) (alt : List (String × String)) : Option String :=
  v.text? (v.currencyFormats ++ (["currencyFormatLength", .of "currencyFormat" [("type", sign)],
    .of "pattern" (alt ++ [("type", "standard")])] : Path))

def isLetter (c : Char) : Bool := [.Lu, .Ll, .Lt, .Lm, .Lo].contains (Unicode.reference.generalCategory c.toNat)

/-- Does a pattern have the currency before the number? -/
def Subpattern.currencyIsBefore (p : Subpattern) : Bool := p.before.any fun
  | .currency _ => true
  | _ => false

/-- The pattern for amounts of money, `standard` or `accounting`, with this text for the currency: another one where the character of it that is
next to the number is a letter (`alphaNextToNumber`). -/
def View.currencyPattern? (v : View) (sign symbol : String) : Option Pattern := do
  let p := Pattern.read (← v.currencyText? sign [])
  let next := if p.positive.currencyIsBefore then symbol.toList.getLast? else symbol.toList.head?
  if next.any isLetter then (v.currencyText? sign [("alt", "alphaNextToNumber")]).map Pattern.read else some p

/-! ## Compact numbers (`#Compact_Number_Formats`) -/

/-- The pattern for amounts of money of a magnitude (`currencyFormatLength type="short"`), with this text for the currency: another one where the character of it that is next to the number is a letter. -/
def View.compactCurrencyText? (v : View) (symbol : String) (magnitude : Nat) (category : String) : Option String :=
  let own (alt : List (String × String)) : Option String :=
    v.text? ["numbers", .of "currencyFormats" [("numberSystem", v.system)], .of "currencyFormatLength" [("type", "short")], .of "currencyFormat" [("type", "standard")],
      .of "pattern" (alt ++ [("count", category), ("type", toString (tenTo magnitude))])]
  (own []).bind fun text =>
    let p := (Pattern.read text).positive
    let next := if p.currencyIsBefore then symbol.toList.getLast? else symbol.toList.head?
    if next.any isLetter then own [("alt", "alphaNextToNumber")] <|> some text else some text

/-- The pattern for numbers of a magnitude, `short` or `long`. -/
def View.compactText? (v : View) (length : String) (magnitude : Nat) (category : String) : Option String :=
  v.text? ["numbers", .of "decimalFormats" [("numberSystem", v.system)], .of "decimalFormatLength" [("type", length)], .of "decimalFormat" [("type", "standard")],
    .of "pattern" [("count", category), ("type", toString (tenTo magnitude))]]

/-- The greatest magnitude, up to a given one, that has a pattern. -/
def View.compactMagnitude? (v : View) (length : String) : (magnitude : Nat) → Option Nat
  | 0 => none
  | magnitude + 1 => match v.compactText? length (magnitude + 1) "other" with
    | some _ => some (magnitude + 1)
    | none => v.compactMagnitude? length magnitude

/-- No pattern goes beyond this magnitude. -/
def greatestMagnitude : Nat := 24

/-- The power of ten that a compact pattern stands for: its magnitude without the zeros after the first. `0` alone stands for none. -/
def compactExponent (magnitude : Nat) (pattern : String) : Nat :=
  if pattern == "0" then 0
  else magnitude + 1 - ((Pattern.read pattern).positive.number.filter (· == '0')).length

/-- By which power of ten a number of a magnitude is divided. -/
def View.exponentOf (v : View) (length : String) (magnitude : Nat) : Nat :=
  match v.compactMagnitude? length (min magnitude greatestMagnitude) with
  | some m => match v.compactText? length m "other" with
    | some pattern => compactExponent m pattern
    | none => 0
  | none => 0

/-- The magnitudes that are written with an exponent. -/
def View.magnitudesWith (v : View) (length : String) (exponent : Nat) : List Nat :=
  (List.range (greatestMagnitude + 1)).filter fun m => m ≥ exponent && match v.compactText? length m "other" with
    | some pattern => compactExponent m pattern == exponent
    | none => false

/-- The sub-pattern for numbers with an exponent (§16.2.3, [[notationSubPatterns]]): the number, and the place `name` for what stands for the
power of ten. -/
def View.compactSubPattern? (v : View) (length : String) (exponent : Nat) (name : String) : Option String := do
  let p := (Pattern.read (← v.compactText? length (← (v.magnitudesWith length exponent).head?) "other")).positive
  let literal : Piece → String := fun
    | .literal t => t
    | _ => ""
  some (withPlace (String.join (p.before.map literal)) name ++ place "number" ++ withPlace (String.join (p.after.map literal)) name)

/-- What stands for a power of ten beside a number of a magnitude (before it is divided) and a category. -/
def View.compactSymbol? (v : View) (length : String) (exponent magnitude : Nat) (category : String) : Option String := do
  let magnitudes := v.magnitudesWith length exponent
  let magnitude := (magnitudes.reverse.find? (· ≤ magnitude)).getD (← magnitudes.head?)
  let p := (Pattern.read (← v.compactText? length magnitude category)).positive
  let texts := (p.before ++ p.after).filterMap fun
    | .literal t => let (_, middle, _) := splitSpacing t; if middle == "" then none else some middle
    | _ => none
  some (String.join texts)

/-! ## Currencies (`#Currencies`) -/

def currencyPath (code : String) : Path := ["numbers", "currencies", .of "currency" [("type", code)]]

/-- The symbol for a currency, or the narrow one; the code where there is none. -/
def View.currencySymbol (v : View) (code : String) (isNarrow : Bool := false) : String :=
  (v.text? (currencyPath code ++ ([if isNarrow then .of "symbol" [("alt", "narrow")] else "symbol"] : Path))).getD code

/-- The name of a currency beside a number of a category. -/
def View.currencyName (v : View) (code category : String) : String :=
  (v.text? (currencyPath code ++ ([.of "displayName" [("count", category)]] : Path))).getD code

/-- The pattern for a number, `{0}`, and the name of a currency, `{1}`. -/
def View.currencyNamePattern? (v : View) (category : String) : Option String :=
  v.text? (v.currencyFormats ++ ([.of "unitPattern" [("count", category)]] : Path))

/-- A symbol for amounts in a currency, `decimal` or `group`: that of the currency itself, then the one that the locale has for amounts of money, and then that of numbers
(`#Currency-Specific_Decimal_and_Grouping_Overrides`). -/
def View.currencySymbolOf (v : View) (code symbol : String) : Option String :=
  v.text? (currencyPath code ++ ([symbol] : Path)) <|> v.symbol? (if symbol == "decimal" then "currencyDecimal" else "currencyGroup") <|> v.symbol? symbol

/-- The pattern for amounts in a currency that has one of its own, such as one with another place for its symbol. -/
def View.ownCurrencyPattern? (v : View) (code : String) : Option Pattern :=
  (v.text? (currencyPath code ++ ([.of "pattern" [("type", "standard")]] : Path))).map Pattern.read

/-- What stands between a currency and the number beside it when the pattern has nothing there: `insertBetween`, where the currency ends with a character of `currencyMatch` and the number begins with one of
`surroundingMatch` (`#heading-331`). `isBefore` is for a currency before the number. -/
def View.currencySpacing (v : View) (readSet : String → Option Syntax.CharSet) (isBefore : Bool) (currency number : String) : String :=
  let path (which : String) : Path := v.currencyFormats ++ (["currencySpacing", if isBefore then "afterCurrency" else "beforeCurrency", which] : Path)
  let next := if isBefore then currency.toList.getLast? else currency.toList.head?
  let other := if isBefore then number.toList.head? else number.toList.getLast?
  let fits (which : String) (c : Option Char) : Bool := match (v.text? (path which)).bind readSet, c with
    | some set, some c => set.has c.toNat
    | _, _ => false
  if fits "currencyMatch" next && fits "surroundingMatch" other then (v.text? (path "insertBetween")).getD "" else ""

/-- An amount with the code of its currency behind it, where the symbol alone could be of several (`currencyPatternAppendISO`). -/
def View.withCode (v : View) (amount code : String) : String :=
  match v.text? (v.currencyFormats ++ (["currencyPatternAppendISO"] : Path)) with
  | some pattern => (pattern.replace "¤¤" code).replace "{0}" amount
  | none => amount ++ " " ++ code

/-- The name of a currency beside a number (`#heading-330`): that for exactly 0 or 1, if there is one, then that of the category, with the pattern for both. -/
def View.namedAmount (v : View) (code number : String) (w : Written) : String :=
  let isExact := w.digits % tenTo w.scale == 0 && w.digits / tenTo w.scale ≤ 1 && w.exponent == 0
  let explicit : List String := if isExact then [toString (w.digits / tenTo w.scale)] else []
  let category := (v.I.pluralRules false v.name).select w
  let pattern := ((explicit ++ [category]).findSome? v.currencyNamePattern?).getD "{0} {1}"
  (pattern.replace "{0}" number).replace "{1}" ((explicit.findSome? fun n => (v.I.source.document s!"main/{v.name}").bind (·.find? (currencyPath code ++ ([.of "displayName" [("count", n)]] : Path)))
    |>.map (·.text)).getD (v.currencyName code category))

/-- How many digits stand behind the point of an amount in a currency (`#Supplemental_Currency_Data`): 2 where nothing is said. -/
def fractionDigits (r : Data.Release) (code : String) : Nat :=
  let infos := (r.root "supplemental/supplementalData").path ["currencyData", "fractions", "info"]
  let digits (code : String) : Option Nat := (infos.find? fun e => e.attribute? "iso4217" == some code).bind fun e => (e.attribute? "digits").bind (·.toNat?)
  (digits code <|> digits "DEFAULT").getD 2

end Intl.Numbers
