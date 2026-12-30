import Ecma.Lower.Table
import EcmaParse.Meta.CompileGrammar
import Web.Gen.Webidl.R202609.Grammar

/-!
# Reading an IDL fragment

“An IDL fragment is a sequence of definitions that matches the |Definitions| grammar symbol” (Web IDL §2). The productions are those of the text, which
`compile_grammar` compiles, and so are the regular expressions of the seven terminals that have one (`Pattern.lean`).
-/

namespace Web.Idl

open Ecma Ecma.Notation EcmaParse Gen.Webidl.R202609

/-- The productions with one for each terminal that a regular expression matches: such a token says itself which of them it is (`Token.classes`), so nothing
asks what this one derives. -/
precompute productions := (.ofEntries (Grammar.productions.toList ++ Grammar.terminals.map fun one =>
  (one.1, { nt := one.1, kind := .lexical, params := [], alternatives := [{ id := one.1, guards := [], symbols := [.nonterminal one.1 []] }] })) : Prods)

compile_grammar fragments := productions, .tokens, [
  (n%"Definitions", 0), (n%"ExtendedAttributeNoArgs", 0), (n%"ExtendedAttributeArgList", 0), (n%"ExtendedAttributeIdent", 0),
  (n%"ExtendedAttributeString", 0), (n%"ExtendedAttributeInteger", 0), (n%"ExtendedAttributeDecimal", 0), (n%"ExtendedAttributeWildcard", 0),
  (n%"ExtendedAttributeIdentList", 0), (n%"ExtendedAttributeIntegerList", 0), (n%"ExtendedAttributeNamedArgList", 0)]

/-- A token: the terminals that it is an instance of, and its scalar values. One of the “other terminal symbols from the grammar” is an instance of none:
“If the longest possible match could match one of the above named terminal symbols or one of the other terminal symbols from the grammar, it must be
tokenized as the latter.” (IDL grammar) -/
structure Token where
  classes : List Name
  text    : List Nat
deriving DecidableEq, Repr, Inhabited

/-- Whether some scalar values begin with others. -/
def startsWith : (text start : List Nat) → Bool
  | _, [] => true
  | [], _ :: _ => false
  | c :: cs, d :: ds => Nat.beq c d && startsWith cs ds

/-- The longest of the tokens that are written as they stand with which a text begins. -/
def longestWritten (text : List Nat) : List (List Nat) → (best : List Nat) → List Nat
  | [], best => best
  | token :: rest, best => match startsWith text token && Nat.blt best.length token.length with
    | true => longestWritten text rest token
    | false => longestWritten text rest best

/-- For each terminal that a regular expression matches, how many scalar values its longest match has here. -/
def lengths (text : List Nat) : List (Name × Nat) := Grammar.terminals.map fun one => (one.1, one.2.longest text)

/-- What a text is not an IDL fragment for. -/
inductive Wrong where
  /-- No token begins at this place. -/
  | noToken (place : Nat)
  /-- The tokens so far are right, and no production has the one with this number next. -/
  | unexpected (token : Nat)
  /-- The tokens end inside a definition. -/
  | ends
  /-- What the parser can not decide: two readings, or more than it takes. -/
  | undecided
deriving DecidableEq, Repr, Inhabited

/-- “When tokenizing, the longest possible match must be used”, and “|whitespace| and |comment| terminals are ignored while parsing” (IDL grammar). `fuel`
bounds the number of tokens. -/
def tokens : (fuel : Nat) → (place : Nat) → List Nat → (acc : List Token) → Except Wrong (List Token)
  | _, _, [], acc => .ok acc.reverse
  | 0, _, _ :: _, _ => .error .undecided
  | fuel + 1, place, c :: cs, acc =>
    let written := longestWritten (c :: cs) Grammar.tokens []
    let found := lengths (c :: cs)
    let n := found.foldl (fun n one => Nat.max n one.2) written.length
    let classes := (found.filter fun one => Nat.beq one.2 n).map (·.1)
    match n with
    | 0 => .error (.noToken place)
    | n => match Nat.beq written.length n with
      | true => tokens fuel (place + n) (cs.drop (n - 1)) (⟨[], written⟩ :: acc)
      | false => match classes.any (Nat.beq n%"whitespace") || classes.any (Nat.beq n%"comment") with
        | true => tokens fuel (place + n) (cs.drop (n - 1)) acc
        | false => tokens fuel (place + n) (cs.drop (n - 1)) (⟨classes, c :: cs.take (n - 1)⟩ :: acc)

/-- Whether a token is what a terminal of the syntactic grammar asks for. -/
def Token.is (token : Token) : Elem → Bool
  | .char c => match token.classes, token.text with
    | [], [d] => Nat.beq c d
    | _, _ => false
  | .semi _ => match token.classes, token.text with
    | [], [0x3B] => true
    | _, _ => false
  | .word text => match token.classes with
    | [] => startsWith token.text text && Nat.beq token.text.length text.length
    | _ :: _ => false
  | .token terminal _ => token.classes.any (Nat.beq terminal)
  | .cls _ => false

/-- A token for the parser: the terminals that it is, each with its place among the tokens. -/
def tok (n : Nat) (token : Token) : Tok :=
  ⟨((number 0 fragments.tables.elems).filter fun one => token.is one.2).map fun one => (one.1, .leaf n (n + 1) 0)⟩

/-- Read the tokens from the one with the number `n` on. -/
def feed : (n : Nat) → List Token → St → Except Wrong St
  | _, [], st => .ok st
  | n, token :: rest, st => match st.feed fragments.grammar (tok n token) fun _ _ => false with
    | none => .error (.unexpected n)
    | some (.ok st) => feed (n + 1) rest st
    | some _ => .error .undecided

/-- The parse tree of some tokens as an instance of a nonterminal. -/
def treeOf (goal : Name) (all : List Token) : Except Wrong Raw :=
  match fragments.tables.instId goal 0 with
  | none => .error .undecided
  | some A => match all with
    | [] => match fragments.tables.empties.get? A with
      | some tree => .ok tree
      | none => .error .ends
    | _ => match St.init fragments.grammar [A] fun _ _ => false with
      | .ok st => match feed 0 all st with
        | .ok st => match st.result A with
          | some tree => .ok tree
          | none => .error .ends
        | .error why => .error why
      | _ => .error .undecided

/-- A parse tree with the tokens at its leaves. The name of a node is that of its alternative, `Definition.1`; an optional symbol that is not there is
an empty one. -/
inductive Tree where
  | token (token : Token)
  | node (alternative : Name) (kids : List Tree)
deriving Repr, Inhabited

mutual
def named (all : List Token) : Raw → Tree
  | .absent => .node 0 []
  | .leaf n _ _ => match all[n]? with
    | some token => .token token
    | none => .node 0 []
  | .node alternative _ kids => .node alternative (namedAll all kids)
def namedAll (all : List Token) : List Raw → List Tree
  | [] => []
  | one :: more => named all one :: namedAll all more
end

/-- Reads some scalar values as a nonterminal of the grammar. -/
def read (goal : Name) (text : List Nat) : Except Wrong Tree :=
  match tokens (text.length + 1) 0 text [] with
  | .ok all => (treeOf goal all).map (named all)
  | .error why => .error why

/-- The tokens of a tree, in order. -/
def Tree.tokens : Tree → List Token
  | .token one => [one]
  | .node _ kids => all kids
where
  all : List Tree → List Token
    | [] => []
    | one :: more => one.tokens ++ all more

end Web.Idl
