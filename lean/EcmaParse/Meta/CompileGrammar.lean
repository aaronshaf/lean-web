import Lean.Elab.Command
import Lean.Meta.Eval
import EcmaParse.Engine.Twice
import EcmaParse.Grammar.Check
import EcmaParse.Grammar.Discover
import EcmaParse.Lex.Pattern
import EcmaParse.Syntax.Parser
import EcmaParse.Syntax.Roles

/-!
# `compile_grammar`

`compile_grammar Name := G, lv, goals` compiles a grammar once, when the file is built, and
writes the result out as data:

* `Name.tables : Tables`, the numbers of instances, elements and restrictions;
* `Name.grammar : CG`, the engine's grammar;
* `Name.compiled : Compiled G lv Name.tables Name.grammar`: the engine's grammar means what the grammar
  means.

Nothing here is trusted. The kernel checks the data with the functions of `Grammar/Check.lean`, in one
theorem for every few instances, so that no declaration needs much memory; what this command computes
wrongly, the kernel refuses. Without this, every run in the kernel would compile the grammar again.
-/

namespace EcmaParse.Meta
open Lean Elab Command Term Meta
open Ecma.Notation (Descriptive OnlyIf)

deriving instance ToExpr for Descriptive
deriving instance ToExpr for OnlyIf
deriving instance ToExpr for Semi
deriving instance ToExpr for Elem
deriving instance ToExpr for Ahead
deriving instance ToExpr for Check
deriving instance ToExpr for Ecma.Notation.NameMap
deriving instance ToExpr for Tab
deriving instance ToExpr for Raw
deriving instance ToExpr for Sym
deriving instance ToExpr for EcmaParse.Prod
deriving instance ToExpr for Tables

deriving instance ToExpr for Cover
deriving instance ToExpr for Ecma.Notation.ArgMode
deriving instance ToExpr for Ecma.Notation.Arg
deriving instance ToExpr for Ecma.Notation.Symbol
deriving instance ToExpr for Ecma.Notation.Alternative
deriving instance ToExpr for Ecma.Notation.GrammarKind
deriving instance ToExpr for Ecma.Notation.Production
deriving instance ToExpr for Passing
deriving instance ToExpr for Around
deriving instance ToExpr for Block
deriving instance ToExpr for Role
deriving instance ToExpr for TokElem
deriving instance ToExpr for LexIds
deriving instance ToExpr for Kid
deriving instance ToExpr for Thread
deriving instance ToExpr for Lexer.Goal
deriving instance ToExpr for Lexer.Asked
deriving instance ToExpr for Goals
deriving instance ToExpr for Twice

/-- A numeral of data is a literal of the kernel, without the instance that `toExpr` puts around it: a
grammar has a hundred thousand of them. -/
def bareNumerals (e : Expr) : Expr :=
  e.replace fun
    | .app (.app (.app (.const ``OfNat.ofNat _) _) (.lit n)) _ => some (.lit n)
    | _ => none

/-- Add a definition whose value is data. -/
def addData (name : Lean.Name) (type value : Expr) : CommandElabM Unit :=
  liftCoreM <| addAndCompile <| .defnDecl {
    name, levelParams := [], type, value := bareNumerals value, hints := .abbrev, safety := .safe }

/-- A table of productions, each production by its name. -/
def prodTable (names : Std.HashMap Nat Expr) (index : EcmaParse.Prod → Nat) :
    Tab (List EcmaParse.Prod) → Expr
  | .nil => mkApp (Lean.mkConst ``Tab.nil) ty
  | .node v l r =>
    let v := match v with
      | none => mkApp (Lean.mkConst ``Option.none [0]) ty
      | some ps => mkApp2 (Lean.mkConst ``Option.some [0]) ty <|
        ps.foldr (fun p e => mkApp3 (Lean.mkConst ``List.cons [0]) prod (names.getD (index p) prod) e)
          (mkApp (Lean.mkConst ``List.nil [0]) prod)
    mkApp4 (Lean.mkConst ``Tab.node) ty v (prodTable names index l) (prodTable names index r)
where
  prod := Lean.mkConst ``EcmaParse.Prod
  ty := mkApp (Lean.mkConst ``List [0]) prod

/-- Evaluate a term of a known type. -/
unsafe def evalAsUnsafe (α : Type) (type value : Expr) : TermElabM α :=
  Meta.evalExpr α type value

@[implemented_by evalAsUnsafe]
opaque evalAs (α : Type) (type value : Expr) : TermElabM α

/-- A rank for each nonterminal: larger than those of the other nonterminals its productions start with,
as far as that is possible. The kernel's check does not rely on it. -/
partial def ranks (c : CG) (n : Nat) : Tab Nat := Id.run do
  let mut table : Tab Nat := .nil
  let mut rank : Std.HashMap Nat Nat := {}
  for a in List.range n do
    rank := visit rank a
  for (a, r) in rank.toList do table := table.set a r
  return table
where
  visit (rank : Std.HashMap Nat Nat) (a : Nat) : Std.HashMap Nat Nat := Id.run do
    if rank.contains a then return rank
    -- in the way of a cycle, a nonterminal that is being visited has rank 0
    let mut rank := rank.insert a 0
    let mut r := 0
    for q in c.prodsOf a do
      if let some b := CG.firstN c.tail q then
        if b != a then
          rank := visit rank b
          r := max r (rank.getD b 0 + 1)
    return rank.insert a r

/-- How many instances one theorem is about. -/
def chunk : Nat := 100

/-- Add `name : e = true`, which the kernel checks by running `e`. -/
def addCheck (name : Lean.Name) (e : Expr) : CommandElabM Expr := liftTermElabM do
  let e := bareNumerals e
  let true_ := Lean.mkConst ``Bool.true
  let type := mkApp3 (Lean.mkConst ``Eq [1]) (Lean.mkConst ``Bool) e true_
  let value := mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) true_
  addDecl <| .thmDecl { name, levelParams := [], type, value }
  return Lean.mkConst name

/-- Add theorems that say, together, that the check `p` holds of all numbers below `n`; the result is a
proof of `Checked.Below p n`. -/
def addBelow (name : Lean.Name) (p : Expr) (n : Nat) : CommandElabM Expr := do
  let mut proof := mkApp (Lean.mkConst ``Checked.Below.zero) p
  let mut a := 0
  while a < n do
    let k := min chunk (n - a)
    let h ← addCheck (name.num a) (mkApp3 (Lean.mkConst ``Checked.range) p (toExpr k) (toExpr a))
    proof := mkApp5 (Lean.mkConst ``Checked.Below.more) p (toExpr a) proof (toExpr k) h
    a := a + k
  return proof

syntax (name := compileGrammar) "compile_grammar " ident " := " term ", " term ", " term : command

@[command_elab compileGrammar]
def elabCompileGrammar : CommandElab := fun stx => do
  let `(command| compile_grammar $id := $g, $lv, $goals) := stx | throwUnsupportedSyntax
  let ns := (← getCurrNamespace) ++ id.getId
  let (gE, lvE, x, c) ← liftTermElabM do
    let gE ← instantiateMVars (← elabTermEnsuringType g (Lean.mkConst ``Prods))
    let lvE ← instantiateMVars (← elabTermEnsuringType lv (Lean.mkConst ``Level))
    synthesizeSyntheticMVarsNoPostponing
    let pairs ← mkAppM ``List #[← mkAppM ``_root_.Prod #[Lean.mkConst ``Nat, Lean.mkConst ``Nat]]
    let goalsE ← elabTermEnsuringType goals pairs
    synthesizeSyntheticMVarsNoPostponing
    let goalsE ← instantiateMVars goalsE
    let r ← mkAppM ``discover #[gE, lvE, goalsE]
    let r ← evalAs (Except (Array String) Tables) (← inferType r) r
    match r with
    | .error ps => throwError "cannot compile this grammar:{indentD (.joinSep (ps.toList.map toMessageData) "\n")}"
    | .ok x =>
      let e ← mkAppM ``compile #[gE, lvE, toExpr x]
      match ← evalAs (Option CG) (← inferType e) e with
      | none => throwError "the grammar does not compile; `compile` refuses one of its alternatives"
      | some c => return (gE, lvE, x, c)
  let tablesName := ns ++ `tables
  addData tablesName (Lean.mkConst ``Tables) (toExpr x)
  -- the productions, one definition each, shared by the tables
  let ps := (List.range (x.size + x.texts.length)).flatMap c.prodsOf
  let mut names : Std.HashMap Nat Expr := {}
  let key (p : EcmaParse.Prod) : Nat := (hash (p.lhs, p.alt, p.args, toString (repr p.rhs))).toNat
  let mut i := 0
  for p in ps do
    let n := (ns ++ `prods).num i
    addData n (Lean.mkConst ``EcmaParse.Prod) (toExpr p)
    names := names.insert (key p) (Lean.mkConst n)
    i := i + 1
  let table := prodTable names key
  let grammar := mkAppN (Lean.mkConst ``CG.mk)
    #[table c.prods, toExpr c.pre, table c.spec, table c.startT, table c.startN, toExpr c.tail, toExpr c.size, toExpr c.most]
  let grammarName := ns ++ `grammar
  addData grammarName (Lean.mkConst ``CG) grammar
  let xE := Lean.mkConst tablesName
  let cE := Lean.mkConst grammarName
  let n := x.size + x.texts.length
  let check := ns ++ `check
  let insts ← addBelow (check ++ `inst) (mkAppN (Lean.mkConst ``Checked.inst) #[gE, lvE, xE, cE]) x.size
  let texts ← addCheck (check ++ `texts)
    (mkAppN (Lean.mkConst ``Checked.texts) #[xE, cE, toExpr x.size, toExpr x.texts])
  let rankName := ns ++ `ranks
  addData rankName (mkApp (Lean.mkConst ``Tab) (Lean.mkConst ``Nat)) (toExpr (ranks c n))
  let rankE := Lean.mkConst rankName
  let nts ← addBelow (check ++ `nonterminal)
    (mkAppN (Lean.mkConst ``Checked.nonterminal) #[cE, rankE, toExpr n]) n
  let bounds ← addCheck (check ++ `bounds) (mkApp2 (Lean.mkConst ``Checked.bounds) cE (toExpr n))
  let startT ← addCheck (check ++ `startT) (mkApp (Lean.mkConst ``Checked.startT) cE)
  let startN ← addCheck (check ++ `startN) (mkApp (Lean.mkConst ``Checked.startN) cE)
  let spec ← addCheck (check ++ `spec) (mkApp (Lean.mkConst ``Checked.spec) cE)
  liftTermElabM do
    addDecl <| .thmDecl {
      name := ns ++ `compiled, levelParams := []
      type := mkAppN (Lean.mkConst ``Compiled) #[gE, lvE, xE, cE]
      value := mkAppN (Lean.mkConst ``Checked.compiled)
        #[gE, lvE, xE, cE, rankE, insts, texts, nts, bounds, startT, startN, spec] }

/-! ## Values computed once -/

/-- `precompute x := e` evaluates `e` when the file is built and defines `x` as the result, written out as
data. The kernel checks `x_eq : e = x`, once. -/
syntax (name := precomputeValue) (docComment)? "precompute " ident " := " term : command

/-- `precompute x from e`, for an optional `e`, defines `x` as what it holds; `x_eq : e = some x`. -/
syntax (name := precomputeSome) (docComment)? "precompute " ident " from " term : command

/-- Evaluate an expression and write the value as an expression. -/
unsafe def evalToExprUnsafe (type e inst : Expr) : TermElabM Expr := do
  let quoted ← Meta.mkAppOptM ``toExpr #[type, inst, e]
  Meta.evalExpr Expr (Lean.mkConst ``Expr) quoted

@[implemented_by evalToExprUnsafe]
opaque evalToExpr (type e inst : Expr) : TermElabM Expr

/-- The definition and the theorem of a `precompute` command. -/
def addPrecomputed (stx : Syntax) (optional : Bool) : CommandElabM Unit := do
  let name := (← getCurrNamespace) ++ stx[2].getId
  let (type, e, value) ← liftTermElabM do
    let e ← elabTerm stx[4] none
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let type ← whnfR (← inferType e)
    let inst ← synthInstance (mkApp (Lean.mkConst ``ToExpr [0]) type)
    return (type, e, ← evalToExpr type e inst)
  if optional then
    let_expr Option.some α v := value | throwError "the value is `none`"
    addData name α v
    liftTermElabM do
      let rhs := mkApp2 (Lean.mkConst ``Option.some [0]) α (Lean.mkConst name)
      addDecl <| .thmDecl { name := name.appendAfter "_eq", levelParams := [], type := ← mkEq e rhs
                            value := ← mkEqRefl rhs }
  else
    addData name type value
    liftTermElabM do
      addDecl <| .thmDecl { name := name.appendAfter "_eq", levelParams := []
                            type := ← mkEq e (Lean.mkConst name), value := ← mkEqRefl (Lean.mkConst name) }
  if let some doc := stx[0].getOptional? then
    liftTermElabM <| Lean.addDocString name mkNullNode ⟨doc⟩

/-- `hint x := e` defines `x` as the value of `e`, written out as data, and proves nothing about it: for tables that
are cheaper to check than to compute. -/
syntax (name := hintValue) (docComment)? "hint " ident " := " term : command

@[command_elab hintValue]
def elabHint : CommandElab := fun stx => do
  let name := (← getCurrNamespace) ++ stx[2].getId
  let (type, value) ← liftTermElabM do
    let e ← elabTerm stx[4] none
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let type ← whnfR (← inferType e)
    return (type, ← evalToExpr type e (← synthInstance (mkApp (Lean.mkConst ``ToExpr [0]) type)))
  addData name type value
  if let some doc := stx[0].getOptional? then
    liftTermElabM <| Lean.addDocString name mkNullNode ⟨doc⟩

@[command_elab precomputeValue]
def elabPrecomputeValue : CommandElab := fun stx => addPrecomputed stx false

@[command_elab precomputeSome]
def elabPrecomputeSome : CommandElab := fun stx => addPrecomputed stx true


/-! ## The tables of a parser

The lexer and the parser look things up in tables that follow from the compiled grammars. They are written out
as data too, so that a proof about a program does not compute them again. -/

/-- `compile_lexer l := G, U` defines `l : Lexer`, the lexer of the compiled lexical grammar `G` with the sets
of code points `U`; `l_eq` says that it is what `Lexer.ofTables` makes. -/
syntax (name := compileLexer) (docComment)? "compile_lexer " ident " := " ident ", " ident : command

/-- `compile_parser p := l, G` defines `p : Parser`, the parser of the compiled syntactic grammar `G` over the
lexer `l`; `p_eq` says that it is what `Parser.ofTables` makes. -/
syntax (name := compileParser) (docComment)? "compile_parser " ident " := " ident ", " ident : command

@[command_elab compileLexer]
def elabCompileLexer : CommandElab := fun stx => do
  let `(command| $[$doc:docComment]? compile_lexer $l := $g, $u) := stx | throwUnsupportedSyntax
  let new (x : Lean.Name) : Ident := mkIdentFrom l (l.getId ++ x)
  let eq (x : Lean.Name) : Ident := mkIdentFrom l ((l.getId ++ x).appendAfter "_eq")
  let tables := mkIdentFrom g (g.getId ++ `tables)
  let grammar := mkIdentFrom g (g.getId ++ `grammar)
  elabCommand (← `(command| precompute $(new `chars) := Tab.file Elem.char? (number 0 ($tables).elems)))
  elabCommand (← `(command| precompute $(new `classes) :=
    (number 0 ($tables).elems).filter fun e => (Elem.char? e).isNone))
  elabCommand (← `(command| precompute $(new `ascii) :=
    EcmaParse.Lexer.asciiOf $u $(new `chars) $(new `classes)))
  elabCommand (← `(command| $[$doc:docComment]? def $l : EcmaParse.Lexer where
    X := $tables
    C := $grammar
    chars := $(new `chars)
    classes := $(new `classes)
    ascii := $(new `ascii)
    U := $u))
  elabCommand (← `(command| theorem $(eq .anonymous) : $l = .ofTables $tables $grammar $u := by
    simp only [$l:ident, EcmaParse.Lexer.ofTables, $(eq `chars):ident, $(eq `classes):ident,
      $(eq `ascii):ident]))

@[command_elab compileParser]
def elabCompileParser : CommandElab := fun stx => do
  let `(command| $[$doc:docComment]? compile_parser $p := $l, $g) := stx | throwUnsupportedSyntax
  let new (x : Lean.Name) : Ident := mkIdentFrom p (p.getId ++ x)
  let eq (x : Lean.Name) : Ident := mkIdentFrom p ((p.getId ++ x).appendAfter "_eq")
  let tables := mkIdentFrom g (g.getId ++ `tables)
  let grammar := mkIdentFrom g (g.getId ++ `grammar)
  -- the lexer's nonterminals that the parser asks for, and the elements of the grammar by what they are
  elabCommand (← `(command| precompute $(new `ids) from EcmaParse.Parser.lexIds $l))
  elabCommand (← `(command| precompute $(new `toks) from
    EcmaParse.Parser.tokElems $l (number 0 ($tables).elems)))
  elabCommand (← `(command| precompute $(new `words) := Tab.file Elem.word? (number 0 ($tables).elems)))
  elabCommand (← `(command| precompute $(new `semis) :=
    EcmaParse.Parser.semiElems (number 0 ($tables).elems)))
  elabCommand (← `(command| precompute $(new `regExp) :=
    EcmaParse.Parser.elemsOf n%"RegularExpressionLiteral" (number 0 ($tables).elems)))
  elabCommand (← `(command| precompute $(new `tail) :=
    EcmaParse.Parser.elemsOf n%"TemplateMiddle" (number 0 ($tables).elems) ++
      EcmaParse.Parser.elemsOf n%"TemplateTail" (number 0 ($tables).elems)))
  elabCommand (← `(command| precompute $(new `goals) :=
    EcmaParse.Parser.goalsOf $l $(new `ids) $(new `toks) $(new `regExp) $(new `tail)))
  elabCommand (← `(command| precompute $(new `checks) := number 0 ($tables).checks))
  elabCommand (← `(command| $[$doc:docComment]? def $p : EcmaParse.Parser where
    L := $l
    X := $tables
    C := $grammar
    words := $(new `words)
    semis := $(new `semis)
    toks := $(new `toks)
    ids := $(new `ids)
    regExp := $(new `regExp)
    tail := $(new `tail)
    goals := $(new `goals)
    checks := $(new `checks)))
  elabCommand (← `(command| theorem $(eq .anonymous) :
      EcmaParse.Parser.ofTables $l $tables $grammar = some $p := by
    simp only [EcmaParse.Parser.ofTables, $(eq `ids):ident, $(eq `toks):ident, $(eq `words):ident,
      $(eq `semis):ident, $(eq `regExp):ident, $(eq `tail):ident, $(eq `goals):ident, $(eq `checks):ident]
    rfl))

/-- `compile_patterns p := l, G, masks` defines `p : PatternParser`, the parser of patterns over the lexer `l` of the
grammar `G`, for the goal symbol |Pattern| with each of the parameters `masks`. `p.first` and `p.reach` are what
`PatternParser.Ok.of_check` checks it with. -/
syntax (name := compilePatterns) (docComment)? "compile_patterns " ident " := " ident ", " ident ", " term : command

@[command_elab compilePatterns]
def elabCompilePatterns : CommandElab := fun stx => do
  let `(command| $[$doc:docComment]? compile_patterns $p := $l, $g, $masks) := stx | throwUnsupportedSyntax
  let new (x : Lean.Name) : Ident := mkIdentFrom p (p.getId ++ x)
  elabCommand (← `(command| hint $(new `first) := EcmaParse.CG.firsts ($l).C (EcmaParse.PatternParser.size $l) 16))
  elabCommand (← `(command| hint $(new `asked) := (EcmaParse.PatternParser.findAsked $l $(new `first) $masks).1))
  elabCommand (← `(command| hint $(new `reach) := (EcmaParse.PatternParser.findAsked $l $(new `first) $masks).2))
  elabCommand (← `(command| hint $(new `groups) := EcmaParse.PatternParser.groupsOf $g))
  elabCommand (← `(command| $[$doc:docComment]? def $p : EcmaParse.PatternParser where
    lexer := $l
    asked := $(new `asked)
    groups := $(new `groups)))

end EcmaParse.Meta
