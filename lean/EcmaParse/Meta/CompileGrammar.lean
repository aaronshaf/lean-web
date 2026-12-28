import Lean
import EcmaParse.Grammar.Discover

/-!
# `compile_grammar`

`compile_grammar Name := G, lv, goals` compiles a grammar once, when the file is built, and
writes the result out as data:

* `Name.tables : Tables`, the numbers of instances, elements and restrictions;
* `Name.grammar : CG`, the engine's grammar;
* `Name.compiled : compile G lv Name.tables = some Name.grammar`, checked by the kernel, which
  runs `compile` itself. Nothing here is trusted: what this command computes wrongly, the kernel
  refuses.

Without this, every run in the kernel would compile the grammar again.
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

/-- Add a definition whose value is data. -/
def addData (name : Lean.Name) (type value : Expr) : CommandElabM Unit :=
  liftCoreM <| addAndCompile <| .defnDecl {
    name, levelParams := [], type, value, hints := .abbrev, safety := .safe }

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
    #[table c.prods, toExpr c.pre, table c.spec, table c.startT, table c.startN, toExpr c.tail]
  let grammarName := ns ++ `grammar
  addData grammarName (Lean.mkConst ``CG) grammar
  liftTermElabM do
    let some := mkApp2 (Lean.mkConst ``Option.some [0]) (Lean.mkConst ``CG) (Lean.mkConst grammarName)
    let type ← mkEq (mkAppN (Lean.mkConst ``compile) #[gE, lvE, Lean.mkConst tablesName]) some
    addDecl <| .thmDecl {
      name := ns ++ `compiled, levelParams := [], type, value := ← mkEqRefl some }

end EcmaParse.Meta
