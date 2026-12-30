import Lean.Elab.Command
import Lean.Meta.Eval
import Ecma.Lower.Literal
import Ecma.Machine.Run

/-!
# The `literal_program` command

`literal_program Q := lower p parser for ids` defines `Q`, the machine's program for the standard `p`, with literal code for
the algorithms `ids`, and proves

`Q.eq_lower : lower p parser = Q`.

A theorem about a run states `lower p parser`, rewrites with `Q.eq_lower`, and leaves the kernel to run literal code (spec
011 FR14). The algorithms that are not in `ids` are in `Q` as well, but the kernel has to lower each of them where a run
calls it. Compiled code lowers the program here, and the kernel checks everything it gives; nothing it did is trusted.
-/

namespace Ecma.Meta

open Lean Meta Elab Command

/-! ## Values as terms -/

/-- A number is a literal, which the kernel computes with directly. -/
local instance : ToExpr Nat := ⟨mkRawNatLit, mkConst ``Nat⟩

local instance : ToExpr Int where
  toTypeExpr := mkConst ``Int
  toExpr
    | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
    | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)

local instance {α : Type} [ToExpr α] : ToExpr (Array α) where
  toTypeExpr := mkApp (mkConst ``Array [0]) (toTypeExpr α)
  toExpr a := mkApp2 (mkConst ``Array.mk [0]) (toTypeExpr α) (toExpr a.toList)

instance : ToExpr Utf16 where
  toTypeExpr := mkConst ``Utf16
  toExpr s := mkApp3 (mkConst ``Utf16.mk) (toExpr s.length) (toExpr s.bits)
    (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true))

/-- A search tree as a term, from the terms of its values. -/
def treeExpr {α : Type} (type : Expr) (value : Ecma.Name → α → Expr) : Notation.NameMap α → Expr
  | .leaf => mkApp (mkConst ``Notation.NameMap.leaf) type
  | .node k v l r => mkApp5 (mkConst ``Notation.NameMap.node) type (toExpr k) (value k v) (treeExpr type value l)
      (treeExpr type value r)

instance {α : Type} [ToExpr α] : ToExpr (Notation.NameMap α) where
  toTypeExpr := mkApp (mkConst ``Notation.NameMap) (toTypeExpr α)
  toExpr := treeExpr (toTypeExpr α) fun _ v => toExpr v

-- One by one: each needs the instances before it.
deriving instance ToExpr for Notation.NumberLit
deriving instance ToExpr for Notation.Lit
deriving instance ToExpr for Notation.Prim
deriving instance ToExpr for Notation.Pred
deriving instance ToExpr for Notation.Action
deriving instance ToExpr for Notation.Compare
deriving instance ToExpr for Notation.CompletionKind
deriving instance ToExpr for Notation.Kind
deriving instance ToExpr for Notation.Ty
deriving instance ToExpr for Notation.AltPattern
deriving instance ToExpr for Notation.ParamMode
deriving instance ToExpr for Machine.Sameness
deriving instance ToExpr for Machine.Exp
deriving instance ToExpr for Machine.Test
deriving instance ToExpr for Machine.Callee
deriving instance ToExpr for Machine.Search
deriving instance ToExpr for Machine.Instr
deriving instance ToExpr for Machine.Line
deriving instance ToExpr for Machine.ProcKind
deriving instance ToExpr for Machine.OnLimit
deriving instance ToExpr for Machine.Shortcut
deriving instance ToExpr for Machine.Proc
deriving instance ToExpr for Machine.Def
deriving instance ToExpr for Machine.Rule
deriving instance ToExpr for Machine.SdoTable
deriving instance ToExpr for Notation.Schema
deriving instance ToExpr for Notation.PropKey
deriving instance ToExpr for Notation.FunctionObject
deriving instance ToExpr for Notation.PropValue
deriving instance ToExpr for Notation.PropertyDef
deriving instance ToExpr for Notation.IntrinsicKind
deriving instance ToExpr for Notation.SlotValue
deriving instance ToExpr for Notation.Intrinsic
deriving instance ToExpr for Lower.Source

/-! ## What compiled code computes -/

/-- The algorithms that the next `n` steps of a run call, each once, and `seen` before them: what `literal_program`
needs for a theorem about that run. `last` is the algorithm of the step before. A step that needs a choice ends it. -/
def calledBy {M : Model} {H : HostOps M} (P : Machine.Program) :
    (n : Nat) → Machine.Config M H → (last : AlgId) → (seen : List AlgId) → List AlgId
  | 0, _, _, seen => seen
  | n + 1, c, last, seen =>
    let id := match c.frames with
      | .alg id .. :: _ => id
      | _ => last
    let seen := match id == last || seen.contains id with
      | true => seen
      | false => id :: seen
    match Machine.step P H c with
    | .next c => calledBy P n c id seen
    | _ => seen

/-- The parts of a lowered program. -/
structure Parts where
  sources : Notation.NameMap Lower.Source
  /-- The definitions that become literals. -/
  literals : List (AlgId × Lower.Source × List (AlgId × Machine.Def))
  sdos : Notation.NameMap Machine.SdoTable
  earlyErrors : Notation.NameMap (List Machine.Rule)
  schemas : Notation.NameMap Notation.Schema
  objects : Notation.NameMap (List (Ecma.Name × AlgId))
  slots : Notation.NameMap (List Ecma.Name)
  tables : Notation.NameMap (List (Notation.Lit × Notation.Lit))
  symbols : List Ecma.Name
  intrinsics : List Notation.Intrinsic
  globals : List Notation.PropertyDef

/-- The parts of `lower p parser`, with the definitions of the algorithms `ids`. -/
def parts (p : Notation.Program) (ids : List AlgId) : Parts :=
  let sources := .ofEntries (Lower.sources p)
  let owners := Notation.NameMap.sorted (ids.map fun id => (Machine.ownerOf 8 id, ()))
  { sources
    literals := owners.filterMap fun (o, _) => (sources.find? o).map fun s => (o, s, s.define p)
    sdos := p.sdos.mapWith fun _ o => Lower.lowerSdo p.productions o
    earlyErrors := p.earlyErrors.mapWith fun alt cs => Lower.earlyRules p.productions alt 1 cs
    schemas := p.schemas
    objects := p.objects
    slots := p.slots
    tables := p.tables
    symbols := p.symbols
    intrinsics := p.intrinsics.toList.map (·.2)
    globals := p.globals }

/-! ## The definitions and the proof -/

/-- A constant that only the kernel evaluates. -/
def addLiteral (name : Lean.Name) (type value : Expr) : MetaM Expr := do
  addDecl (.defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe })
  modifyEnv (addNoncomputable · name)
  return mkConst name

/-- The theorem `a = b`, which the kernel checks by evaluating both sides. -/
def addEvaluated (name : Lean.Name) (type a b : Expr) : MetaM Expr := do
  addDecl (.thmDecl {
    name, levelParams := []
    type := mkApp3 (mkConst ``Eq [1]) type a b
    value := mkApp2 (mkConst ``Eq.refl [1]) type b })
  return mkConst name

/-- The theorem that each of the pairs is equal, and a proof for each pair. -/
def addAllEvaluated (name : Lean.Name) (type : Expr) (pairs : List (Expr × Expr)) : MetaM (List Expr) := do
  let rec conjunction : List (Expr × Expr) → Expr × Expr
    | [] => (mkConst ``True, mkConst ``True.intro)
    | (a, b) :: rest =>
      let eq := mkApp3 (mkConst ``Eq [1]) type a b
      let refl := mkApp2 (mkConst ``Eq.refl [1]) type b
      let (p, h) := conjunction rest
      (mkAnd eq p, mkApp4 (mkConst ``And.intro) eq p refl h)
  let rec parts : List (Expr × Expr) → Expr → List Expr
    | [], _ => []
    | (a, b) :: rest, h =>
      let eq := mkApp3 (mkConst ``Eq [1]) type a b
      let p := (conjunction rest).1
      mkApp3 (mkConst ``And.left) eq p h :: parts rest (mkApp3 (mkConst ``And.right) eq p h)
  let (statement, proof) := conjunction pairs
  addDecl (.thmDecl { name, levelParams := [], type := statement, value := proof })
  return parts pairs (mkConst name)

/-- How many algorithms one theorem lowers. The kernel frees its memory after each theorem. -/
def chunk : Nat := 24

/-- `l` in lists of `n`. -/
def chunksOf {α : Type} (n : Nat) (l : List α) : List (List α) :=
  let rec go : (fuel : Nat) → List α → List (List α)
    | 0, _ => []
    | _, [] => []
    | fuel + 1, l => l.take n :: go fuel (l.drop n)
  go l.length l

/-- Defines the literal program `name` with these parts and proves `name.eq_lower`. The standard and the parser are the
values of the constants `name.standard` and `name.parser`. -/
def literalProgram (name : Lean.Name) (parts : Parts) : MetaM Unit := do
  let p := (← getConstInfo (name ++ `standard)).value!
  let parser := (← getConstInfo (name ++ `parser)).value!
  let code := toTypeExpr (List (AlgId × Machine.Def))
  -- where the definitions come from
  let sourceType := mkConst ``Lower.Source
  let sources ← addLiteral (name ++ `sources) (toTypeExpr (Notation.NameMap Lower.Source)) (toExpr parts.sources)
  let sorted := mkApp2 (mkConst ``Notation.NameMap.ofEntries) sourceType (mkApp (mkConst ``Lower.sources) p)
  let hs ← addEvaluated (name ++ `sources_eq) (toTypeExpr (Notation.NameMap Lower.Source)) sorted sources
  -- the literal code
  let define (s : Lower.Source) : Expr := mkApp2 (mkConst ``Lower.Source.define) p (toExpr s)
  let mut proofs : Std.HashMap Ecma.Name (Expr × Expr) := {}
  let mut i := 1
  for group in chunksOf chunk parts.literals do
    let mut pairs := []
    for (o, s, defs) in group do
      let c ← addLiteral (name ++ `code ++ .mkSimple (Ecma.Name.toString o)) code (toExpr defs)
      pairs := pairs ++ [(define s, c)]
    let hs ← addAllEvaluated (name ++ .mkSimple s!"code_eq_{i}") code pairs
    for ((o, _), (_, c), h) in group.zip (pairs.zip hs) do
      proofs := proofs.insert o (c, h)
    i := i + 1
  -- the table of the definitions: the tree, the tree before literals took their places, and why they are equal
  let node (k v l r : Expr) := mkApp5 (mkConst ``Notation.NameMap.node) code k v l r
  let refl (type a : Expr) := mkApp2 (mkConst ``Eq.refl [1]) type a
  let treeType := toTypeExpr (Notation.NameMap (List (AlgId × Machine.Def)))
  let rec table : Notation.NameMap Lower.Source → Expr × Expr × Expr
    | .leaf =>
      let leaf := mkApp (mkConst ``Notation.NameMap.leaf) code
      (leaf, leaf, refl treeType leaf)
    | .node k s l r =>
      let (l, l₀, hl) := table l
      let (r, r₀, hr) := table r
      let v₀ := define s
      let (v, hv) := (proofs.get? k).getD (v₀, refl code v₀)
      let k := toExpr k
      (node k v l r, node k v₀ l₀ r₀, mkAppN (mkConst ``Notation.NameMap.node_congr) #[code, k, v₀, v, l₀, l, r₀, r, hv, hl, hr])
  let (tree, _, h) := table parts.sources
  let defs ← addLiteral (name ++ `defs) treeType tree
  let lowered := mkApp4 (mkConst ``Notation.NameMap.mapWith) sourceType code
    (.lam `x (mkConst ``Ecma.Name) (.lam `s sourceType (mkApp2 (mkConst ``Lower.Source.define) p (.bvar 0)) .default) .default)
    sources
  addDecl (.thmDecl {
    name := name ++ `defs_eq, levelParams := [], type := mkApp3 (mkConst ``Eq [1]) treeType lowered defs, value := h })
  let hd := mkConst (name ++ `defs_eq)
  -- the other tables
  let of (f : Lean.Name) := mkApp (mkConst f) p
  let other {α : Type} [ToExpr α] (field : Lean.Name) (v : α) (e : Expr) : MetaM (Expr × Expr) := do
    let c ← addLiteral (name ++ field) (toTypeExpr α) (toExpr v)
    return (c, ← addEvaluated (name ++ field.appendAfter "_eq") (toTypeExpr α) e c)
  let productions := of ``Notation.Program.productions
  let sdoMap := mkApp4 (mkConst ``Notation.NameMap.mapWith) (mkConst ``Notation.Sdo) (mkConst ``Machine.SdoTable)
    (.lam `x (mkConst ``Ecma.Name) (.lam `o (mkConst ``Notation.Sdo)
      (mkApp2 (mkConst ``Lower.lowerSdo) productions (.bvar 0)) .default) .default) (of ``Notation.Program.sdos)
  let cases := mkApp (mkConst ``List [0]) (mkConst ``Notation.EarlyCase)
  let earlyMap := mkApp4 (mkConst ``Notation.NameMap.mapWith) cases (toTypeExpr (List Machine.Rule))
    (.lam `alt (mkConst ``Ecma.Name) (.lam `cs cases
      (mkApp4 (mkConst ``Lower.earlyRules) productions (.bvar 1) (toExpr 1) (.bvar 0)) .default) .default)
    (of ``Notation.Program.earlyErrors)
  let (sdos, h₁) ← other `sdos parts.sdos sdoMap
  let (earlyErrors, h₂) ← other `earlyErrors parts.earlyErrors earlyMap
  let (schemas, h₃) ← other `schemas parts.schemas (of ``Notation.Program.schemas)
  let (objects, h₄) ← other `objects parts.objects (of ``Notation.Program.objects)
  let (slots, h₅) ← other `slots parts.slots (of ``Notation.Program.slots)
  let (tables, h₆) ← other `tables parts.tables (of ``Notation.Program.tables)
  let (symbols, h₇) ← other `symbols parts.symbols (of ``Notation.Program.symbols)
  let pair := toTypeExpr (Ecma.Name × Notation.Intrinsic)
  let intrinsic := mkConst ``Notation.Intrinsic
  let second := .lam `x pair (mkApp3 (mkConst ``Prod.snd [0, 0]) (mkConst ``Ecma.Name) intrinsic (.bvar 0)) .default
  let intrinsicList := mkApp4 (mkConst ``List.map [0, 0]) pair intrinsic second
    (mkApp2 (mkConst ``Notation.NameMap.toList) intrinsic (of ``Notation.Program.intrinsics))
  let (intrinsics, h₈) ← other `intrinsics parts.intrinsics intrinsicList
  let (globals, h₉) ← other `globals parts.globals (of ``Notation.Program.globals)
  -- the program
  let fields := #[defs, sdos, earlyErrors, schemas, objects, slots, tables, symbols, intrinsics, globals]
  let program := mkConst ``Machine.Program
  let q ← addLiteral name program (mkApp2 (mkAppN (mkConst ``Machine.Program.mk) fields) parser (mkApp (mkConst ``Machine.noIndex) defs))
  addDecl (.thmDecl {
    name := name ++ `eq_lower, levelParams := []
    type := mkApp3 (mkConst ``Eq [1]) program (mkApp2 (mkConst ``Ecma.lower) p parser) q
    value := mkAppN (mkConst ``lower_eq) (#[p, parser, sources] ++ fields ++ #[hs, hd, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉]) })

/-- `literal_program Q := lower p parser for ids` defines `Q`, the program `lower p parser` with literal code for the
algorithms `ids`, and proves `Q.eq_lower : lower p parser = Q`. The standard `p` should be a constant, since every
theorem here repeats it, and one whose tables are literals: `link_literal` makes one of several standards. -/
syntax (name := literalProgramCommand)
  "literal_program " ident " := " &"lower " term:max ppSpace term:max " for " term : command

/-- Defines `name` as the closed term `stx` of the type `type`, for the kernel. -/
def addClosed (name : Lean.Name) (type : Expr) (stx : Term) : TermElabM Unit := do
  let e ← Term.elabTermEnsuringType stx type
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if e.hasFVar || e.hasMVar then throwErrorAt stx "expected a closed term"
  discard (addLiteral name type e)

elab_rules : command
  | `(literal_program $q := lower $p $parser for $ids) => do
    let name := (← getCurrNamespace) ++ q.getId
    liftTermElabM do
      addClosed (name ++ `standard) (mkConst ``Notation.Program) p
      addClosed (name ++ `parser) (mkConst ``ParserOps) parser
    -- `run_meta` evaluates the parts, so that nothing here is unsafe
    elabCommand (← `(run_meta literalProgram $(quote name) (parts $p $ids)))

end Ecma.Meta
