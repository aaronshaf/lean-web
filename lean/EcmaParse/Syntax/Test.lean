import EcmaParse.Meta.CompileGrammar
import EcmaParse.Syntax.AnnexB
import EcmaParse.Syntax.Correct
import EcmaParse.Syntax.Nodes
import Ecma.Utf16

/-!
# Cases for goal symbols, restrictions, semicolon insertion and blocks

A language of a dozen productions that has what makes tokens hard: a `/` that divides or starts a
regular expression, statements that start like expressions, a hashbang comment.
-/

namespace EcmaParse.Syntax.Test
open Ecma Ecma.Notation

/-- The text `s` as a terminal. -/
def t (s : Utf16) : Symbol := .terminal s.units

/-- An instance of `nt`. -/
def n (nt : Name) : Symbol := .nonterminal nt []

/-- A production without parameters: its alternatives' names and right-hand sides. -/
def rule (nt : Name) (kind : GrammarKind) (alternatives : List (Name × List Symbol)) : Production :=
  { nt, kind, params := [],
    alternatives := alternatives.map fun (id, symbols) => { id, guards := [], symbols } }

/-- The productions, in the order of their names as numbers. A |Statement| that starts with
`function`, `{` or `let [` is not an |ExpressionStatement|, although |Expression| derives all three. -/
def productions : List Production := [
  rule n%"Block" .syntactic [(n%"Block.1", [t u%"{", t u%"}"])],
  rule n%"Letter" .lexical [
    (n%"Letter.1", [.descriptive (.interval 0x61 0x7A)])],
  rule n%"Script" .syntactic [(n%"Script.1", [.opt (n n%"StatementList")])],
  rule n%"Comment" .lexical [(n%"Comment.1", [t u%"/**/"])],
  rule n%"Statement" .syntactic [
    (n%"Statement.1", [n n%"Block"]), (n%"Statement.2", [n n%"EmptyStatement"]),
    (n%"Statement.3", [n n%"LetDeclaration"]), (n%"Statement.4", [n n%"FunctionDeclaration"]),
    (n%"Statement.5", [n n%"ExpressionStatement"])],
  rule n%"Expression" .syntactic [
    (n%"Expression.1", [.butNot (n n%"IdentifierName") [t u%"function"]]),
    (n%"Expression.2", [n n%"RegularExpressionLiteral"]),
    (n%"Expression.3", [n n%"Block"]),
    (n%"Expression.4", [t u%"function", .opt (n n%"IdentifierName"), t u%"(", t u%")", n n%"Block"]),
    (n%"Expression.5", [n n%"Expression", t u%"[", n n%"Expression", t u%"]"]),
    (n%"Expression.6", [n n%"Expression", t u%"/", n n%"IdentifierName"]),
    (n%"Expression.7", [n n%"IdentifierName", t u%"=", n n%"Expression"]),
    (n%"Expression.8", [n n%"NumericLiteral"])],
  rule n%"Punctuator" .lexical ([
      (n%"Punctuator.1", u%"{"), (n%"Punctuator.2", u%"}"), (n%"Punctuator.3", u%"("),
      (n%"Punctuator.4", u%")"), (n%"Punctuator.5", u%"["), (n%"Punctuator.6", u%"]"),
      (n%"Punctuator.7", u%";"), (n%"Punctuator.8", u%"=")].map fun (id, s) => (id, [t s])),
  rule n%"WhiteSpace" .lexical [(n%"WhiteSpace.1", [t u%" "])],
  rule n%"CommonToken" .lexical [
    (n%"CommonToken.1", [n n%"IdentifierName"]), (n%"CommonToken.2", [n n%"Punctuator"]),
    (n%"CommonToken.3", [n n%"NumericLiteral"])],
  rule n%"DecimalDigit" .lexical [(n%"DecimalDigit.1", [.descriptive (.interval 0x30 0x39)])],
  rule n%"StatementList" .syntactic [
    (n%"StatementList.1", [n n%"Statement"]),
    (n%"StatementList.2", [n n%"StatementList", n n%"Statement"])],
  rule n%"EmptyStatement" .syntactic [(n%"EmptyStatement.1", [t u%";"])],
  rule n%"IdentifierName" .lexical [
    (n%"IdentifierName.1", [n n%"Letter"]),
    (n%"IdentifierName.2", [n n%"IdentifierName", n n%"Letter"])],
  rule n%"LetDeclaration" .syntactic [
    (n%"LetDeclaration.1",
      [t u%"let", t u%"[", n n%"IdentifierName", t u%"]", t u%"=", n n%"Expression", t u%";"])],
  rule n%"LineTerminator" .lexical [(n%"LineTerminator.1", [t u%"\n"])],
  rule n%"NumericLiteral" .lexical [
    (n%"NumericLiteral.1", [n n%"DecimalDigit"]),
    (n%"NumericLiteral.2", [n n%"NumericLiteral", n n%"DecimalDigit"])],
  rule n%"HashbangComment" .lexical [(n%"HashbangComment.1", [t u%"#!", .opt (n n%"IdentifierName")])],
  rule n%"IdentifierStart" .lexical [(n%"IdentifierStart.1", [n n%"Letter"])],
  rule n%"InputElementDiv" .lexical [
    (n%"InputElementDiv.1", [n n%"WhiteSpace"]), (n%"InputElementDiv.2", [n n%"LineTerminator"]),
    (n%"InputElementDiv.3", [n n%"Comment"]), (n%"InputElementDiv.4", [n n%"CommonToken"]),
    (n%"InputElementDiv.5", [t u%"/"])],
  rule n%"InputElementRegExp" .lexical [
    (n%"InputElementRegExp.1", [n n%"WhiteSpace"]),
    (n%"InputElementRegExp.2", [n n%"LineTerminator"]), (n%"InputElementRegExp.3", [n n%"Comment"]),
    (n%"InputElementRegExp.4", [n n%"CommonToken"]),
    (n%"InputElementRegExp.5", [n n%"RegularExpressionLiteral"])],
  rule n%"ExpressionStatement" .syntactic [
    (n%"ExpressionStatement.1",
      [.lookahead false [[t u%"{"], [t u%"function"], [t u%"let", t u%"["]], n n%"Expression", t u%";"])],
  rule n%"FunctionDeclaration" .syntactic [
    (n%"FunctionDeclaration.1",
      [t u%"function", n n%"IdentifierName", t u%"(", t u%")", n n%"Block"])],
  rule n%"InputElementTemplateTail" .lexical [
    (n%"InputElementTemplateTail.1", [n n%"InputElementDiv"])],
  rule n%"RegularExpressionLiteral" .lexical [
    (n%"RegularExpressionLiteral.1", [t u%"/", n n%"IdentifierName", t u%"/"])],
  rule n%"InputElementHashbangOrRegExp" .lexical [
    (n%"InputElementHashbangOrRegExp.1", [n n%"InputElementRegExp"]),
    (n%"InputElementHashbangOrRegExp.2", [n n%"HashbangComment"])],
  rule n%"InputElementRegExpOrTemplateTail" .lexical [
    (n%"InputElementRegExpOrTemplateTail.1", [n n%"InputElementRegExp"])]]

def G : Prods := .ofSorted (productions.map fun p => (p.nt, p))

/-- The names are in order. -/
example : G.ordered = true := by decide +kernel

compile_grammar syn := G, .tokens, [(n%"Script", 0)]
compile_grammar lex := G, .codePoints,
  [(n%"InputElementDiv", 0), (n%"InputElementRegExp", 0), (n%"InputElementRegExpOrTemplateTail", 0),
   (n%"InputElementTemplateTail", 0), (n%"InputElementHashbangOrRegExp", 0), (n%"WhiteSpace", 0),
   (n%"LineTerminator", 0), (n%"Comment", 0), (n%"HashbangComment", 0), (n%"IdentifierName", 0),
   (n%"RegularExpressionLiteral", 0), (n%"NumericLiteral", 0), (n%"IdentifierStart", 0),
   (n%"DecimalDigit", 0)]

/-- The parser of this language; its only code points are ASCII. -/
def P : Option Parser :=
  Parser.ofTables (.ofTables lex.tables lex.grammar ⟨fun _ => false, fun _ => false, fun _ => false, 0⟩)
    syn.tables syn.grammar

/-- What the parser finds: the tokens, each with where it starts and ends, or where it refuses the
source. -/
inductive Found where
  | tokens (ts : List (Nat × Nat))
  | refused (at_ : Nat)
  | stopped
deriving DecidableEq, Repr

/-- Parse a |Script|. -/
def parse (src : Utf16) : Found :=
  match P with
  | none => .stopped
  | some P => match P.run n%"Script" 0 (decode 0 src.units) with
    | some (.tree ts _) => .tokens (ts.map fun k => (k.start, k.stop))
    | some (.syntaxError n) => .refused n
    | _ => .stopped

-- the longest source below is a number of 17 code units
set_option exponentiation.threshold 1000

/-- spec 015 FR1: after a hashbang comment, a restriction at the start of a script sees the first
token. |InputElementDiv| cannot read `#!`: a parser that used it there took the first program for an
|ExpressionStatement| and found two trees for each of the others. -/
theorem hashbang_cases :
    parse u%"#!x\nfunction(){};" = .refused 12 ∧
    parse u%"#!x\nfunction f(){};" =
      .tokens [(4, 12), (13, 14), (14, 15), (15, 16), (16, 17), (17, 18), (18, 19)] ∧
    parse u%"#!x\n{};" = .tokens [(4, 5), (5, 6), (6, 7)] ∧
    parse u%"#!x\nlet [a] = b;" =
      .tokens [(4, 7), (8, 9), (9, 10), (10, 11), (12, 13), (14, 15), (15, 16)] := by
  decide +kernel

/-- spec 015 FR1: the same programs without the comment, and one where the comment is not at the
start. -/
theorem restriction_cases :
    parse u%"function(){};" = .refused 8 ∧
    parse u%"{};" = .tokens [(0, 1), (1, 2), (2, 3)] ∧
    parse u%"let a" = .refused 4 ∧
    parse u%"let[a]=b" = .tokens [(0, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 8)] ∧
    parse u%"a\n#!x" = .refused 2 := by
  decide +kernel

/-- spec 015 FR1: a `/` starts a regular expression where the grammar permits one, and divides where it
does not (§12). -/
theorem goal_symbol_cases :
    parse u%"/a/" = .tokens [(0, 3), (3, 3)] ∧
    parse u%"a\n/a/b" = .tokens [(0, 1), (2, 3), (3, 4), (4, 5), (5, 6), (6, 6)] ∧
    parse u%"/a//a" = .tokens [(0, 3), (3, 4), (4, 5), (5, 5)] := by
  decide +kernel

/-- spec 015 FR4: a semicolon is inserted after a line terminator, a comment with a line terminator in
it not included here, before `}` and at the end; nowhere else, and never as an empty statement
(§12.10.1). -/
theorem semicolon_cases :
    parse u%"a\nb" = .tokens [(0, 1), (1, 1), (2, 3), (3, 3)] ∧
    parse u%"a b" = .refused 2 ∧
    parse u%"a/**/b" = .refused 5 ∧
    parse u%"a={}" = .tokens [(0, 1), (1, 2), (2, 3), (3, 4), (4, 4)] ∧
    parse u%"\n" = .tokens [] ∧
    parse u%"function f()\n" = .refused 12 := by
  decide +kernel

/-- spec 015 FR1: no identifier or digit comes right after a number (§12.9.3). The place is the number's:
it is no token there. -/
theorem number_cases :
    parse u%"a[1]" = .tokens [(0, 1), (1, 2), (2, 3), (3, 4), (4, 4)] ∧
    parse u%"a[1b]" = .refused 2 ∧
    parse u%"1\nb" = .tokens [(0, 1), (1, 1), (2, 3), (3, 3)] := by
  decide +kernel

/-! ## Blocks that the text does not have -/

/-- The productions from a |Statement| down to a |FunctionDeclaration|, and an |IfStatement| whose second
alternative has a |FunctionDeclaration| where the first has a |Statement|. -/
def blockProductions : List Production := [
  rule n%"Block" .syntactic [(n%"Block.1", [t u%"{", .opt (n n%"StatementList"), t u%"}"])],
  rule n%"Statement" .syntactic [
    (n%"Statement.1", [n n%"IfStatement"]), (n%"Statement.2", [n n%"BlockStatement"])],
  rule n%"Declaration" .syntactic [(n%"Declaration.1", [n n%"HoistableDeclaration"])],
  rule n%"IfStatement" .syntactic [
    (n%"IfStatement.1", [t u%"if", n n%"Statement"]),
    (n%"IfStatement.2", [t u%"if", n n%"FunctionDeclaration"])],
  rule n%"StatementList" .syntactic [(n%"StatementList.1", [n n%"StatementListItem"])],
  rule n%"BlockStatement" .syntactic [(n%"BlockStatement.1", [n n%"Block"])],
  rule n%"StatementListItem" .syntactic [
    (n%"StatementListItem.1", [n n%"Statement"]), (n%"StatementListItem.2", [n n%"Declaration"])],
  rule n%"FunctionDeclaration" .syntactic [(n%"FunctionDeclaration.1", [t u%"function"])],
  rule n%"HoistableDeclaration" .syntactic [(n%"HoistableDeclaration.1", [n n%"FunctionDeclaration"])]]

def B : Prods := .ofSorted (blockProductions.map fun p => (p.nt, p))

/-- The names are in order. -/
example : B.ordered = true := by decide +kernel

/-- What the alternatives of a grammar say when |IfStatement|'s second one is processed as the first. -/
def blockRoles (G : Prods) : Option Roles :=
  rolesOf G .leaf (.ofSorted [(n%"IfStatement.2", n%"IfStatement.1")])

/-- spec 015 FR4: a |FunctionDeclaration| where a |Statement| belongs gets the nodes of a block around it
(§B.3.3). They match its text, the braces have none, and their numbers go on from the last one. -/
theorem block_cases :
    ((blockRoles B).bind fun R => (R.role n%"IfStatement.2").block).map (fun b =>
        (b.alt, Finish.inBlocks b 0
          [.term 0 2, .node 5 n%"FunctionDeclaration.1" 0 false 3 9 [.term 3 9] []] 6)) =
      some (n%"IfStatement.1", [.term 0 2,
        .node 6 n%"Statement.2" 0 false 3 9 [.node 7 n%"BlockStatement.1" 0 false 3 9
          [.node 8 n%"Block.1" 0 false 3 9 [.term 3 3,
            .node 9 n%"StatementList.1" 0 false 3 9 [.node 10 n%"StatementListItem.2" 0 false 3 9
              [.node 11 n%"Declaration.1" 0 false 3 9 [.node 12 n%"HoistableDeclaration.1" 0 false 3 9
                [.node 5 n%"FunctionDeclaration.1" 0 false 3 9 [.term 3 9] []] []] []] []] [],
            .term 9 9] []] []] []], 13) ∧
    (blockRoles B).map (Roles.check B) = some true := by
  decide +kernel

/-- spec 015 FR4: a grammar that has no block to put the function in is not compiled, and nor is one whose
|IfStatement| has no |Statement| in that place: neither becomes a program without a block. -/
theorem no_block_cases :
    (blockRoles (.ofSorted (blockProductions.tail.map fun p => (p.nt, p)))).isNone = true ∧
    (rolesOf B .leaf (.ofSorted [(n%"IfStatement.2", n%"IfStatement.2")])).isNone = true := by
  decide +kernel

/-- spec 004 FR17: where Annex B.3.3 or B.3.5 could apply, by the text around a place. A comment, a string
or a regular expression in the way leaves it open, and then the answer is that they could. -/
theorem annex_b_places :
    ([(u%"if (a(b)) ", u%"function f() {}"), (u%"if (a) b; else ", u%"function f() {}"),
      (u%"if (a) /* b */ ", u%"function f() {}"), (u%"if (a) // b\n", u%"function f() {}"),
      (u%"if (a) b; else // c\n", u%"function f() {}"), (u%"if (/[(]/.a) ", u%"function f() {}"),
      (u%"if (')') ", u%"function f() {}"), (u%"if /**/ (a) ", u%"function f() {}"),
      (u%"for (var a = 0 ", u%"in b);"), (u%"for (var a = 'x' ", u%"in b);"),
      (u%"for /**/ (var a = (0) ", u%"in b);")].all fun (before, after) =>
        AnnexB.couldAccept before.units.reverse after.units) = true ∧
    ([(u%"if (a) ", u%"function* f() {}"), (u%"while (a) ", u%"function f() {}"),
      (u%"(a) ", u%"function f() {}"), (u%"var ", u%"in = 1"), (u%"", u%"instanceof = 1"),
      (u%"for (let a = 0 ", u%"in b);"), (u%"for (a = 0 ", u%"in b);"),
      (u%"while (var a = 0 ", u%"in b);")].any fun (before, after) =>
        AnnexB.couldAccept before.units.reverse after.units) = false ∧
    AnnexB.beginsStrict u%"'use strict' ; a".units = true ∧
    AnnexB.beginsStrict u%"'use strict'\n+ 1".units = false := by
  decide +kernel

end EcmaParse.Syntax.Test
