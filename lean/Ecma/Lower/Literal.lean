import Ecma.Lower.Program

/-!
# Lowered programs as literals

The kernel can lower a program, but it does so again in every theorem that runs one. `literal_program`
(`Ecma.Meta.Literal`) writes the lowered code down as constants once, and proves that the literal program is the lowered
one (spec 011 FR14). This is the part of that proof that is the same for every program.
-/

namespace Ecma

open Notation

/-- A tree with equal parts in place of parts. -/
theorem Notation.NameMap.node_congr {α : Type} {k : Name} {v v' : α} {l l' r r' : NameMap α} (hv : v = v')
    (hl : l = l') (hr : r = r') : NameMap.node k v l r = NameMap.node k v' l' r' := by
  rw [hv, hl, hr]

/-- spec 011 FR14: a lowered program is the program of its parts: `sources` is the table of where its definitions come from, `defs` that
table with each source lowered, and the others are the tables of the notation. -/
theorem lower_eq {p : Notation.Program} {parser : ParserOps} {sources : NameMap Lower.Source}
    {defs : NameMap (List (AlgId × Machine.Def))} {sdos : NameMap Machine.SdoTable}
    {earlyErrors : NameMap (List Machine.Rule)} {schemas : NameMap Schema}
    {objects : NameMap (List (Name × AlgId))} {slots : NameMap (List Name)}
    {tables : NameMap (List (Lit × Lit))} {symbols : List Name} {intrinsics : List Intrinsic}
    {globals : List PropertyDef}
    (hs : .ofEntries (Lower.sources p) = sources)
    (hd : sources.mapWith (fun _ s => s.define p) = defs)
    (h₁ : p.sdos.mapWith (fun _ o => Lower.lowerSdo p.productions o) = sdos)
    (h₂ : p.earlyErrors.mapWith (fun alt cs => Lower.earlyRules p.productions alt 1 cs) = earlyErrors)
    (h₃ : p.schemas = schemas) (h₄ : p.objects = objects) (h₅ : p.slots = slots) (h₆ : p.tables = tables)
    (h₇ : p.symbols = symbols) (h₈ : p.intrinsics.toList.map (·.2) = intrinsics) (h₉ : p.globals = globals) :
    lower p parser =
      { defs, sdos, earlyErrors, schemas, objects, slots, tables, symbols, intrinsics, globals, parser } := by
  subst hs hd h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  exact congrArg (Machine.Program.mk _ _ _ _ _ _ _ _ _ _ _) (Quot.sound trivial)

end Ecma
