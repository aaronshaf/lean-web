import EcmaEngine.BothTextsTest

/-!
# No `:` follows the name of a binding (§17.1)

One of the extensions that are forbidden, looked for in the grammar; the others are in `ExtensionsTest`, and the kernel looks for them beside each other. -/

namespace EcmaEngine.ExtensionsTest

open Ecma Ecma.Notation Everywhere

/-- The productions of the syntactic grammar. -/
def syntactic (P : Notation.Program) : List Production := (P.productions.toList.map (·.2)).filter fun p => match p.kind with
  | .syntactic => true
  | _ => false

/-- Whether a symbol can stand for nothing: one that is optional, a restriction, or a nonterminal that has an alternative without symbols. -/
def canBeEmpty (P : Notation.Program) (s : Symbol) : Bool := match s with
  | .opt _ => true
  | s => !s.hasChild || match s.nonterminal? with
    | some x => (alternatives P x).any fun a => !a.symbols.any (·.hasChild)
    | none => false

/-- Whether a symbol is one of these nonterminals. -/
def isOneOf (xs : List Name) (s : Symbol) : Bool := match s.nonterminal? with
  | some x => xs.contains x
  | none => false

/-- Whether symbols can end with one of these nonterminals: the last one, or the one before it when that can stand for nothing. They are given the last one first. -/
def endWith (P : Notation.Program) (xs : List Name) : List Symbol → Bool
  | [] => false
  | s :: ss => isOneOf xs s || canBeEmpty P s && endWith P xs ss

/-- The nonterminals whose instances can end with an instance of one of `xs`, to a depth of `fuel`. -/
def ending (P : Notation.Program) : (fuel : Nat) → (xs : List Name) → List Name
  | 0, xs => xs
  | fuel + 1, xs => ending P fuel (xs ++ ((syntactic P).filter fun p => !xs.contains p.nt && p.alternatives.any (endWith P xs ·.symbols.reverse)).map (·.nt))

/-- Whether the first token of symbols can be a `:`, where none of the nonterminals begins with one. -/
def beginsWithColon (P : Notation.Program) : List Symbol → Bool
  | [] => false
  | s :: ss => (match s.body with | .terminal [0x3A] => true | _ => false) || canBeEmpty P s && beginsWithColon P ss

/-- Whether a `:` can come right after an instance of one of these nonterminals. -/
def hasColonAfter (P : Notation.Program) (xs : List Name) : List Symbol → Bool
  | [] => false
  | s :: ss => isOneOf xs s && beginsWithColon P ss || hasColonAfter P xs ss

/-- Whether an alternative of the syntactic grammar lets a `:` follow a |BindingIdentifier|, by the nonterminals that end with one, or whether one begins with a `:` or there are more such
nonterminals than those. -/
def letsColonFollow (P : Notation.Program) : Bool :=
  let xs := ending P 9 [n%"BindingIdentifier"]
  (ending P 1 xs).length != xs.length || (syntactic P).any fun p => p.alternatives.any fun a => beginsWithColon P a.symbols || hasColonAfter P xs a.symbols

/-- ES2026 with one more alternative of a nonterminal. -/
def withAlternative (P : Notation.Program) (nt : Name) (symbols : List Symbol) : Notation.Program :=
  { P with productions := .ofEntries (P.productions.toList.map fun (x, p) =>
      (x, if Nat.beq x nt then { p with alternatives := p.alternatives ++ [{ id := nt * 256 ^ 4 + n%".new", guards := [], symbols }] } else p)) }

/-- spec 010 FR12 (§17.1): "The Syntactic Grammar must not be extended in any manner that allows the token `:` to immediately follow source text that is matched by the
|BindingIdentifier| nonterminal symbol." The type of a variable, `let a: b`, would be such an extension, and that of a parameter. -/
theorem no_colon_after_a_binding : programs.all (!letsColonFollow ·) = true ∧
    [(n%"LexicalBinding", [Symbol.nonterminal n%"BindingIdentifier" [], .terminal [0x3A], .nonterminal n%"BindingIdentifier" []]),
      (n%"FormalParameter", [.nonterminal n%"BindingElement" [], .opt (.nonterminal n%"Initializer" []), .terminal [0x3A]]),
      (n%"Initializer", [.terminal [0x3A], .nonterminal n%"AssignmentExpression" []])].all
        (fun (nt, ss) => letsColonFollow (withAlternative Ecma.Gen.Es2026.program nt ss)) = true := by decide +kernel

end EcmaEngine.ExtensionsTest
