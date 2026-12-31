import Unicode.Collation.Keys
import Unicode.Collation.Rules

/-!
# The settings of a tailoring

UTS #35 Part 5, `#Setting_Options`: what `[keyword value]` in a rule text and the keys of a language tag set. A name or a
value that the table there does not have is an error, and nothing is guessed.
-/

namespace Unicode.Collation

/-- The groups of characters below the letters, in their order (`#Script_Reordering`). -/
inductive CoreGroup where
  | space
  | punctuation
  | symbol
  | currency
  | digit
deriving Repr, DecidableEq, Inhabited

/-- What can be moved by `[reorder …]`: a group, a script by its code, or all that the list does not name. -/
inductive ReorderCode where
  | group (group : CoreGroup)
  | script (code : String)
  | others
deriving Repr, DecidableEq, Inhabited

/-- Which case comes first, when a tailoring says one. -/
inductive CaseFirst where
  | off
  | lower
  | upper
deriving Repr, DecidableEq, Inhabited

/-- The settings, with what the root collation of the locale data has for each: other than in UTS #10, nothing is shifted and
symbols are not variable. -/
structure Options where
  strength : Strength := .tertiary
  isShifted : Bool := false
  isBackwards : Bool := false
  isNormalizing : Bool := false
  hasCaseLevel : Bool := false
  caseFirst : CaseFirst := .off
  isNumeric : Bool := false
  reorder : List ReorderCode := []
  lastVariable : CoreGroup := .punctuation
deriving Repr, DecidableEq, Inhabited

namespace Options

def isOn? : String → Option Bool
  | "on" => some true
  | "off" => some false
  | _ => none

def strength? : String → Option Strength
  | "1" => some .primary
  | "2" => some .secondary
  | "3" => some .tertiary
  | "4" => some .quaternary
  | "I" => some .identical
  | _ => none

def group? : String → Option CoreGroup
  | "space" => some .space
  | "punct" => some .punctuation
  | "symbol" => some .symbol
  | "currency" => some .currency
  | "digit" => some .digit
  | _ => none

/-- A script code is four letters; `Zzzz` is another name of `others`. `Zyyy` and `Zinh` are no scripts that can be moved. -/
def reorderCode? (word : String) : Option ReorderCode := match group? word with
  | some group => some (.group group)
  | none =>
    let own := word.toLower
    if own == "others" || own == "zzzz" then some .others
    else if own.length == 4 && own.toList.all Char.isAlpha && own != "zyyy" && own != "zinh" then some (.script own)
    else none

/-- The settings after one more: `none` when there is no such setting, or none with this value. A list for reordering takes
the place of the one before, is not empty and names nothing twice. -/
def set? (options : Options) : List String → Option Options
  | "reorder" :: codes => do
    let codes ← codes.mapM reorderCode?
    if codes.isEmpty || codes.eraseDups.length != codes.length then none else some { options with reorder := codes }
  | ["strength", value] => (strength? value).map fun strength => { options with strength }
  | ["alternate", "shifted"] => some { options with isShifted := true }
  | ["alternate", "non-ignorable"] => some { options with isShifted := false }
  | ["backwards", "2"] => some { options with isBackwards := true }
  | ["normalization", value] => (isOn? value).map fun isNormalizing => { options with isNormalizing }
  | ["caseLevel", value] => (isOn? value).map fun hasCaseLevel => { options with hasCaseLevel }
  | ["caseFirst", "off"] => some { options with caseFirst := .off }
  | ["caseFirst", "lower"] => some { options with caseFirst := .lower }
  | ["caseFirst", "upper"] => some { options with caseFirst := .upper }
  | ["numericOrdering", value] => (isOn? value).map fun isNumeric => { options with isNumeric }
  | ["maxVariable", value] => match group? value with
    | some .digit | none => none
    | some lastVariable => some { options with lastVariable }
  | _ => none

end Options

end Unicode.Collation
