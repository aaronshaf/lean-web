import EcmaParse.Lex.Apart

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
`/` or `}` (§12; `Parser.Ok.alike`), so no token of a restriction may. -/
def goalsAgree (checks : List Check) : Bool :=
  checks.all fun
    | .lookahead _ seqs => seqs.all (·.all token)
    | _ => true
where
  token : Ahead → Bool
    | .elem (.word (c :: _)) => !isApart c
    | .elem _ => false
    | .noLineTerminator => true

/-- The arguments that a symbol gives a declaration that the header of a `for` statement can start with, when it refers to one. -/
def headDeclaration? : Symbol → Option (List Arg)
  | .nonterminal nt args => if headDeclarations.any (Nat.beq nt) then some args else none
  | .opt s => headDeclaration? s
  | .butNot s _ => headDeclaration? s
  | _ => none

/-- Is the argument for `In` given in this way? -/
def setsIn (mode : ArgMode) (args : List Arg) : Bool :=
  args.any fun a => Nat.beq a.param n%"In" && decide (a.mode = mode)

/-- `semiOf` marks the semicolons of a `for` header by where they are written. That finds both of them
when each alternative of |ForStatement| writes two, or one and a declaration without the
parameter `In`, whose own semicolon is the first; and when that instance is found nowhere else, but as the only
part of another such declaration: a |UsingDeclaration| is a |LexicalDeclaration|, with the same parameters. -/
def forHeaderOnly (G : Prods) : Bool :=
  G.toList.all fun (nt, p) =>
    if Nat.beq nt n%"ForStatement" then
      p.alternatives.all fun a =>
        let semicolons := a.symbols.filter fun | .terminal [0x3B] => true | _ => false
        let declarations := a.symbols.filterMap headDeclaration?
        Nat.beq (semicolons.length + declarations.length) 2 && declarations.all (setsIn .unset)
    else if headDeclarations.any (Nat.beq nt) then
      p.alternatives.all fun a => (a.symbols.filterMap headDeclaration?).all (setsIn .same) &&
        ((a.symbols.filterMap headDeclaration?).isEmpty || Nat.beq a.symbols.length 1)
    else p.alternatives.all fun a => (a.symbols.filterMap headDeclaration?).all (setsIn .set)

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
