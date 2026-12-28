import EcmaParse.Grammar.Compile

/-!
# What the parser's definitions assume of a transcription

`Meaning.lean` fixes two things that the standard says in prose about its own grammar. Each is a
question to the transcribed productions, asked again for every edition.
-/

namespace EcmaParse
open Ecma Ecma.Notation

/-- Restrictions are read with one goal symbol, because “it is considered an editorial error for a
token sequence … to appear in a lookahead restriction … if the choices of lexical goal symbols to use
could change” the answer (§5.1.5.7). The goal symbols read text differently only where it starts with
`/` or `}` (§12), so no token of a restriction may. -/
def goalsAgree (checks : List Check) : Bool :=
  checks.all fun
    | .lookahead _ seqs => seqs.all (·.all token)
    | _ => true
where
  token : Ahead → Bool
    | .elem (.word (c :: _)) => !(Nat.beq c 0x2F || Nat.beq c 0x7D)
    | .elem _ => false
    | .noLineTerminator => true

/-- The arguments that a symbol gives |LexicalDeclaration|, when it refers to it. -/
def lexicalDeclaration? : Symbol → Option (List Arg)
  | .nonterminal nt args => if Nat.beq nt n%"LexicalDeclaration" then some args else none
  | .opt s => lexicalDeclaration? s
  | .butNot s _ => lexicalDeclaration? s
  | _ => none

/-- Is the argument for `In` given in this way? -/
def setsIn (mode : ArgMode) (args : List Arg) : Bool :=
  args.any fun a => Nat.beq a.param n%"In" && decide (a.mode = mode)

/-- `semiOf` marks the semicolons of a `for` header by where they are written. That finds both of them
when each alternative of |ForStatement| writes two, or one and a |LexicalDeclaration| without the
parameter `In`, whose own semicolon is the first; and when that instance is found nowhere else. -/
def forHeaderOnly (G : Prods) : Bool :=
  G.toList.all fun (nt, p) =>
    if Nat.beq nt n%"ForStatement" then
      p.alternatives.all fun a =>
        let semicolons := a.symbols.filter fun | .terminal [0x3B] => true | _ => false
        let declarations := a.symbols.filterMap lexicalDeclaration?
        Nat.beq (semicolons.length + declarations.length) 2 && declarations.all (setsIn .unset)
    else p.alternatives.all fun a => (a.symbols.filterMap lexicalDeclaration?).all (setsIn .set)

/-- Every semicolon that the alternatives of `nt` write themselves, in any of its instances. -/
def semicolonsOf (G : Prods) (nt : Name) : List Semi :=
  match G.find? nt with
  | none => []
  | some p =>
    (List.range (2 ^ p.params.length)).flatMap fun mask =>
      p.alternatives.flatMap fun a =>
        ((readAlternative G .tokens p mask a).getD []).filterMap fun
          | .elem (.semi s) => some s
          | _ => none

end EcmaParse
