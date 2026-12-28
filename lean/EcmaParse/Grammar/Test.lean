import EcmaParse.Grammar.Permit
import EcmaParse.Meta.CompileGrammar

/-!
# Cases for reading and compiling a grammar

A small grammar in the notation's types that uses each abbreviation of §5.1.5 once, compiled by
`compile_grammar` and run in the kernel.
-/

namespace EcmaParse.Grammar.Test
open Ecma Ecma.Notation

/-- The text `s` as code points. -/
def t (s : List Nat) : Symbol := .terminal s

/--
```
Word ::
  Letter
  Word Letter
Letter :: one of
  `a` `b`
Reserved :: `ab`
Item[P] :
  [+P] `;`
  [~P] Name
  `(` Name? Rest[?P] `)`
Rest[P] :
  [empty]
  [lookahead ≠ `(`] Item[~P]
  `,` [no LineTerminator here] Item[+P]
Name : Word but not Reserved
EmptyStatement : `;`
``` -/
def grammar : List Production := [
  { nt := n%"Item", kind := .syntactic, params := [n%"P"], alternatives := [
      { id := n%"Item.1", guards := [(true, n%"P")], symbols := [t [0x3B]] },
      { id := n%"Item.2", guards := [(false, n%"P")], symbols := [.nonterminal n%"Name" []] },
      { id := n%"Item.3", guards := [], symbols := [
          t [0x28], .opt (.nonterminal n%"Name" []), .nonterminal n%"Rest" [⟨n%"P", .same⟩], t [0x29]] }] },
  { nt := n%"Name", kind := .syntactic, params := [], alternatives := [
      { id := n%"Name.1", guards := [], symbols := [
          .butNot (.nonterminal n%"Word" []) [.nonterminal n%"Reserved" []]] }] },
  { nt := n%"Rest", kind := .syntactic, params := [n%"P"], alternatives := [
      { id := n%"Rest.1", guards := [], symbols := [] },
      { id := n%"Rest.2", guards := [], symbols := [
          .lookahead false [[t [0x28]]], .nonterminal n%"Item" [⟨n%"P", .unset⟩]] },
      { id := n%"Rest.3", guards := [], symbols := [
          t [0x2C], .noLineTerminator, .nonterminal n%"Item" [⟨n%"P", .set⟩]] }] },
  { nt := n%"Word", kind := .lexical, params := [], alternatives := [
      { id := n%"Word.1", guards := [], symbols := [.nonterminal n%"Letter" []] },
      { id := n%"Word.2", guards := [], symbols := [.nonterminal n%"Word" [], .nonterminal n%"Letter" []] }] },
  { nt := n%"Letter", kind := .lexical, params := [], alternatives := [
      { id := n%"Letter.1", guards := [], symbols := [t [0x61]] },
      { id := n%"Letter.2", guards := [], symbols := [t [0x62]] }] },
  { nt := n%"Reserved", kind := .lexical, params := [], alternatives := [
      { id := n%"Reserved.1", guards := [], symbols := [t [0x61, 0x62]] }] },
  { nt := n%"EmptyStatement", kind := .syntactic, params := [], alternatives := [
      { id := n%"EmptyStatement.1", guards := [], symbols := [t [0x3B]] }] }]

/-- The productions, in the order of their names as numbers. -/
def G : Prods := .ofSorted (grammar.map fun p => (p.nt, p))

/-- The names are in order. -/
example : G.ordered = true := by decide +kernel

/-- The meaning of the alternatives of `nt` with parameters `mask`. -/
def read (lv : Level) (nt : Name) (mask : Nat) : List (Option (List Part)) :=
  match grammar.find? (·.nt == nt) with
  | none => []
  | some p => p.alternatives.map (readAlternative G lv p mask)

/-- Is this the reading of the only available alternative? -/
def onlyReading (r : List (Option (List Part))) (f : List Part → Bool) : Bool :=
  match r.filterMap id with
  | [ps] => f ps
  | _ => false

/-- spec 015 FR1 (§5.1.5.4): a guard decides which alternatives an instance has. -/
example : (read .tokens n%"Item" 1).map (·.isSome) = [true, false, true] ∧
    (read .tokens n%"Item" 0).map (·.isSome) = [false, true, true] := by decide +kernel

/-- spec 015 FR1 (§5.1.5.9): in the syntactic grammar `but not` excludes tokens by their text. -/
example : onlyReading (read .tokens n%"Name" 0) (fun
    | [.elem (.token nt [[0x61, 0x62]])] => nt == n%"Word"
    | _ => false) = true := by decide +kernel

/-- spec 015 FR1 (§5.1.5.1): a run of code points is one terminal of the lexical grammar. -/
example : onlyReading (read .codePoints n%"Reserved" 0) (fun
    | [.text [0x61, 0x62]] => true | _ => false) = true := by decide +kernel

/-- spec 015 FR4 (§12.10.1): the semicolon of an empty statement is told apart from others. -/
example : onlyReading (read .tokens n%"EmptyStatement" 0) (fun
      | [.elem (.semi .never)] => true | _ => false) = true ∧
    (read .tokens n%"Item" 1).head? matches some (some [.elem (.semi .free)]) := by decide +kernel

compile_grammar syn := G, .tokens, [(n%"Item", 0), (n%"Item", 1), (n%"EmptyStatement", 0)]
compile_grammar lex := G, .codePoints, [(n%"Word", 0), (n%"Reserved", 0)]

/-- spec 015 FR1: the kernel checked that the compiled grammar is what `compile` makes of the
grammar, so `compile_correct` applies to it. -/
example : Compiled G .tokens syn.tables syn.grammar := compile_spec syn.compiled

/-- spec 015 FR1: |Rest| can match nothing, in both of its instances, and nothing else can. -/
example : (List.range syn.tables.size).filter
    (fun A => (syn.tables.empties.get? A).isSome) =
      (List.range syn.tables.size).filter
        (fun A => ((syn.tables.insts.get? A).map (·.1 == n%"Rest")).getD false) ∧
    ((List.range syn.tables.size).filter
      (fun A => (syn.tables.empties.get? A).isSome)).length = 2 := by decide +kernel

end EcmaParse.Grammar.Test
