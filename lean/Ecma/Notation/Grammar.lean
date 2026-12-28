import Ecma.Notation.Name

/-!
# Grammars as data (ECMA-262 §5.1)

A production is kept as the standard writes it: parameters, guards, optional symbols and lookahead
restrictions are data, and the abbreviations of §5.1.5 (`opt`, parameters, `one of`) are not
expanded. The parser gives them their meaning (spec 015 FR1).
-/

namespace Ecma.Notation

/-- Which grammar a production belongs to, told by its punctuation. -/
inductive GrammarKind where
  /-- `:`, the syntactic grammar; its terminals are tokens (§5.1.4). -/
  | syntactic
  /-- `::`, the lexical and RegExp grammars; their terminals are code points (§5.1.2). -/
  | lexical
  /-- `:::`, the numeric string grammar; its terminals are code points (§5.1.3). -/
  | numericString
deriving DecidableEq, Repr, Inhabited

/-- How a right-hand side sets one parameter of the nonterminal it refers to (§5.1.5.4). -/
inductive ArgMode where
  /-- `[+P]`: the parameter is set. -/
  | set
  /-- `[~P]`: the parameter is not set. -/
  | unset
  /-- `[?P]`: as it is in the production being used. -/
  | same
deriving DecidableEq, Repr, Inhabited

/-- One argument of a nonterminal reference: `+In`, `~In` or `?In`. -/
structure Arg where
  /-- The parameter's name. -/
  param : Name
  mode : ArgMode
deriving DecidableEq, Repr, Inhabited

/-- The descriptive phrases that stand for sets of code points (§5.1.5.10). -/
inductive Descriptive where
  /-- “any Unicode code point” -/
  | anyCodePoint
  /-- “any Unicode code point with the Unicode property ‘ID_Start’” -/
  | idStart
  /-- “any Unicode code point with the Unicode property ‘ID_Continue’” -/
  | idContinue
  /-- `<USP>`: “any code point in general category ‘Space_Separator’” (§12.2) -/
  | spaceSeparator
  /-- “any Unicode code point in the inclusive interval from `lo` to `hi`” -/
  | interval (lo hi : Nat)
deriving DecidableEq, Repr, Inhabited

/-- The conditions written `[but only if …]` after a right-hand side. `nt` names the nonterminal of
that right-hand side whose value is compared. -/
inductive OnlyIf where
  /-- “the MV of |nt| ≤ `n`” -/
  | valueAtMost (nt : Name) (n : Nat)
  /-- “the MV of |nt| > `n`” -/
  | valueAbove (nt : Name) (n : Nat)
  /-- “the MV of |nt| is in the inclusive interval from `lo` to `hi`” -/
  | valueIn (nt : Name) (lo hi : Nat)
  /-- “the MV of |nt| is not in the inclusive interval from `lo` to `hi`” -/
  | valueNotIn (nt : Name) (lo hi : Nat)
  /-- “the CapturingGroupNumber of |nt| is ≤ CountLeftCapturingParensWithin(the |Pattern| containing
  |nt|)” (Annex B.1.2) -/
  | groupExists (nt : Name)
deriving DecidableEq, Repr, Inhabited

/-- One symbol of a right-hand side, or a restriction written among the symbols. -/
inductive Symbol where
  /-- Fixed text, as code points. In the syntactic grammar it is one token; in the others, a run of
  code points is a shorthand for one terminal per code point (§5.1.5.1). Code points written by
  their abbreviation (`<LF>`) are given by number. -/
  | terminal (text : List Nat)
  /-- A nonterminal and its arguments, in the order its production declares its parameters. In the
  syntactic grammar it can also be a token of the lexical grammar (|IdentifierName|). -/
  | nonterminal (nt : Name) (args : List Arg)
  /-- An optional symbol, `s?` in the source and `s` with the subscript “opt” in print (§5.1.5.3). -/
  | opt (s : Symbol)
  /-- `s` but not any of `excluded` (§5.1.5.9). -/
  | butNot (s : Symbol) (excluded : List Symbol)
  /-- A set of code points given by a phrase. -/
  | descriptive (d : Descriptive)
  /-- `[no LineTerminator here]` (§5.1.5.8). -/
  | noLineTerminator
  /-- `[lookahead ∈ {…}]` or, when `mustMatch` is false, `[lookahead ∉ {…}]`; one sequence stands
  for `=` and `≠` (§5.1.5.7). A sequence holds terminals and `noLineTerminator`. -/
  | lookahead (mustMatch : Bool) (sequences : List (List Symbol))
  /-- `[lookahead ∈ N]` or `[lookahead ∉ N]`: the sequences the nonterminal can expand to. -/
  | lookaheadNonterminal (mustMatch : Bool) (nt : Name)
  /-- `[but only if …]`. -/
  | onlyIf (c : OnlyIf)
deriving Repr, Inhabited

/-- One alternative of a production. -/
structure Alternative where
  /-- `n%"IfStatement.1"`: the left-hand side's name and the position of the alternative in the
  production as written, from 1. -/
  id : Name
  /-- `[+P]` (true) and `[~P]` (false) in front of the alternative: it is available only when the
  named parameters are set, or not set (§5.1.5.4). -/
  guards : List (Bool × Name)
  /-- The right-hand side; empty for `[empty]` (§5.1.5.6). -/
  symbols : List Symbol
deriving Repr, Inhabited

/-- A production: the alternatives of one nonterminal. -/
structure Production where
  /-- The left-hand side. -/
  nt : Name
  kind : GrammarKind
  /-- The parameters it declares, in order. -/
  params : List Name
  alternatives : List Alternative
deriving Repr, Inhabited

namespace Symbol

/-- The symbol without its `opt`. -/
def body : Symbol → Symbol
  | .opt s => s
  | s => s

/-- Whether the symbol has a child in a Parse Node: terminals, nonterminals and sets of code points
do, restrictions do not. -/
def hasChild : Symbol → Bool
  | .terminal _ | .nonterminal _ _ | .descriptive _ | .butNot _ _ | .opt _ => true
  | .noLineTerminator | .lookahead _ _ | .lookaheadNonterminal _ _ | .onlyIf _ => false

/-- The nonterminal a symbol refers to, through `opt` and `but not`. -/
def nonterminal? : Symbol → Option Name
  | .nonterminal nt _ => some nt
  | .opt s => nonterminal? s
  | .butNot s _ => nonterminal? s
  | _ => none

end Symbol

/-- The nonterminals of a right-hand side, in order. -/
def Alternative.nonterminals (a : Alternative) : List Name :=
  a.symbols.filterMap Symbol.nonterminal?

/-- The sole nonterminal of a chain production's right-hand side: “exactly one nonterminal symbol on
its right-hand side along with zero or more terminal symbols” (§5.1.1). Syntax-directed operations
pass through it when they have no rule for the alternative (§5.2.3). -/
def Alternative.chain? (a : Alternative) : Option Name :=
  match a.nonterminals with
  | [nt] => some nt
  | _ => none

end Ecma.Notation
