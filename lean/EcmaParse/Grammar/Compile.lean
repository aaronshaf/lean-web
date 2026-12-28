import EcmaParse.Grammar.Meaning
import EcmaParse.Engine.Tables

/-!
# Compiling a grammar for the engine

`compile` expands a grammar of the standard into productions of the engine: one nonterminal per
instance with its parameters, one production per way of deciding the optional symbols, nonterminals
that can match nothing decided in the same way. `Correct.lean` proves that the result derives what
the grammar derives.

The numbers that instances, elements and checks get come from tables that are computed first
(`Tables`, by `discover`) and that `compile` does not trust: every use of a number is checked
against the table it stands for.
-/

namespace EcmaParse
open Ecma Ecma.Notation

/-- Whether two trees are the same. -/
def Raw.same : Raw → Raw → Bool
  | .absent, .absent => true
  | .leaf a b c, .leaf a' b' c' => Nat.beq a a' && Nat.beq b b' && Nat.beq c c'
  | .node a b ks, .node a' b' ks' => Nat.beq a a' && Nat.beq b b' && all ks ks'
  | _, _ => false
where
  all : List Raw → List Raw → Bool
    | [], [] => true
    | k :: ks, k' :: ks' => k.same k' && all ks ks'
    | _, _ => false

/-- What the numbers in a compiled grammar stand for, and ways to find them. -/
structure Tables where
  /-- Instances: a nonterminal and its set parameters. -/
  insts : Tab (Name × Nat)
  /-- What a terminal stands for. -/
  elems : List Elem
  /-- What a check stands for. -/
  checks : List Check
  /-- Runs of code points; the number of the first is `textBase`. -/
  texts : List (List Nat)
  /-- The tree of an instance that matches nothing, for the instances that can. -/
  empties : Tab Raw
  /-- The number of instances. -/
  size : Nat
  /-- Finding an instance: by name, then by parameters. -/
  instIds : NameMap (List (Nat × Nat))
  /-- Finding an element, a check: by `Elem.key` and `Check.key`. -/
  elemIds : NameMap Nat
  checkIds : NameMap Nat
  /-- Nonterminals whose instances in last position are tail calls. -/
  tail : Nat
deriving Inhabited

/-- Mix a number into a key. The modulus is a prime, so every digit of a packed name counts. -/
def mix (a b : Nat) : Nat := (a * 1000003 + b + 1) % (2 ^ 61 - 1)

namespace Descriptive

def key : Descriptive → Nat
  | .anyCodePoint => 1
  | .idStart => 2
  | .idContinue => 3
  | .spaceSeparator => 4
  | .interval lo hi => mix (mix 5 lo) hi

end Descriptive

/-- A number to look an element up by. Two elements may have the same. -/
def Elem.key : Elem → Nat
  | .char c => mix 1 c
  | .cls d => mix 2 (Descriptive.key d)
  | .word text => text.foldl mix 3
  | .semi .free => 4
  | .semi .doWhile => 5
  | .semi .never => 6
  | .token nt excluded => excluded.foldl (fun k t => t.foldl mix (mix k 0)) (mix 7 nt)

/-- A number to look a check up by. Two checks may have the same. -/
def Check.key : Check → Nat
  | .noLineTerminator => 1
  | .lookahead must seqs =>
    seqs.foldl (fun k s => s.foldl (fun k x =>
      match x with
      | .noLineTerminator => mix k 1
      | .elem e => mix k e.key) (mix k 0)) (if must then 2 else 3)
  | .butNot texts => texts.foldl (fun k s => s.foldl (fun k e => mix k e.key) (mix k 0)) 4
  | .onlyIf c =>
    match c with
    | .valueAtMost nt n => mix (mix 5 nt) n
    | .valueAbove nt n => mix (mix 6 nt) n
    | .valueIn nt lo hi => mix (mix (mix 7 nt) lo) hi
    | .valueNotIn nt lo hi => mix (mix (mix 8 nt) lo) hi
    | .groupExists nt => mix 9 nt
  | .notAhead nt mask => mix (mix 10 nt) mask

namespace Tables

/-- The number of an element, checked. -/
def elemId (X : Tables) (e : Elem) : Option Nat :=
  match X.elemIds.find? e.key with
  | none => none
  | some a =>
    match X.elems[a]? with
    | none => none
    | some e' => if e' = e then some a else none

/-- The number of a check, checked. -/
def checkId (X : Tables) (c : Check) : Option Nat :=
  match X.checkIds.find? c.key with
  | none => none
  | some a =>
    match X.checks[a]? with
    | none => none
    | some c' => if c' = c then some a else none

/-- The number of an instance, checked. -/
def instId (X : Tables) (nt : Name) (mask : Nat) : Option Nat :=
  match X.instIds.find? nt with
  | none => none
  | some ms =>
    match ms.find? fun m => Nat.beq m.1 mask with
    | none => none
    | some (_, A) =>
      match X.insts.get? A with
      | none => none
      | some (nt', mask') =>
        if Nat.beq nt' nt && Nat.beq mask' mask && Nat.blt A X.size then some A else none

/-- The number of a run of code points: the runs are numbered after the instances. -/
def textId (X : Tables) (cs : List Nat) : Option Nat := go X.texts X.size
where
  go : List (List Nat) → Nat → Option Nat
    | [], _ => none
    | t :: ts, a => if t = cs then some a else go ts (a + 1)

end Tables

/-- Everything a part can be, as symbols of the engine: with an optional symbol there or not, with
an instance that matches something or nothing. -/
def expandPart (G : Prods) (X : Tables) (env : Name → Bool) : Part → Option (List Sym)
  | .elem e => (X.elemId e).map fun a => [.t a]
  | .text cs => (X.textId cs).map fun A => [.n A]
  | .check c => (X.checkId c).map fun k => [.z k]
  | .opt p => (expandPart G X env p).map (.e .absent :: ·)
  | .inst nt args =>
    match G.find? nt with
    | none => none
    | some p =>
      match X.instId nt (argMask env args p.params) with
      | none => none
      | some A =>
        match X.empties.get? A with
        | none => some [.n A]
        | some t => some [.n A, .e t]

/-- Everything a right-hand side can be. -/
def expand (G : Prods) (X : Tables) (env : Name → Bool) : List Part → Option (List (List Sym))
  | [] => some [[]]
  | p :: ps =>
    match expandPart G X env p, expand G X env ps with
    | some xs, some ys => some (xs.flatMap fun x => ys.map (x :: ·))
    | _, _ => none

/-- The trees of a right-hand side that matches nothing, latest first in front of `ks`. `none` when
it has a restriction: such right-hand sides are not compiled. -/
def emptyKids : List Sym → List Raw → Option (List Raw)
  | [], ks => some ks
  | .e r :: ss, ks => emptyKids ss (r :: ks)
  | _ :: _, _ => none

/-- The productions of an alternative in an instance `A` with parameters `mask`, and the trees with
which it matches nothing. `none` when the alternative cannot be compiled. -/
def compileAlt (G : Prods) (lv : Level) (X : Tables) (p : Production) (A mask : Nat)
    (a : Alternative) : Option (List Prod × List Raw) :=
  let env := isSet p.params mask
  if available env a.guards then
    match readAlternative G lv p mask a with
    | none => none
    | some ps =>
      match expand G X env ps with
      | none => none
      | some rhss =>
        let eating := rhss.filter (·.any Sym.eats)
        let idle := rhss.filter fun r => !r.any Sym.eats
        match allSome (fun r => emptyKids r []) idle with
        | none => none
        | some kss =>
          some (eating.map (fun rhs => { lhs := A, alt := a.id, args := mask, rhs }),
            kss.map fun ks => .node a.id mask ks.reverse)
  else some ([], [])

/-- The productions of the alternatives of an instance, and the trees with which it matches
nothing. -/
def compileAlts (G : Prods) (lv : Level) (X : Tables) (p : Production) (A mask : Nat) :
    List Alternative → Option (List Prod × List Raw)
  | [] => some ([], [])
  | a :: as =>
    match compileAlt G lv X p A mask a, compileAlts G lv X p A mask as with
    | some (ps, ts), some (ps', ts') => some (ps ++ ps', ts ++ ts')
    | _, _ => none

/-- Is the table's tree for "nothing" the only one? -/
def sameEmpty : List Raw → Option Raw → Bool
  | [], none => true
  | [t], some t' => t.same t'
  | _, _ => false

/-- The productions of the instances from number `A` on, `n` of them. -/
def compileInsts (G : Prods) (lv : Level) (X : Tables) : (n A : Nat) → Option (List Prod)
  | 0, _ => some []
  | n + 1, A =>
    match X.insts.get? A with
    | none => none
    | some (nt, mask) =>
      match G.find? nt with
      | none => none
      | some p =>
        match compileAlts G lv X p A mask p.alternatives, compileInsts G lv X n (A + 1) with
        | some (ps, ts), some ps' =>
          -- the tables are right about what matches nothing
          if sameEmpty ts (X.empties.get? A) then some (ps ++ ps') else none
        | _, _ => none

/-- The productions of the runs of code points, numbered from `A`. -/
def compileTexts (X : Tables) : Nat → List (List Nat) → Option (List Prod)
  | _, [] => some []
  | A, cs :: ts =>
    match allSome (fun c => X.elemId (.char c)) cs, compileTexts X (A + 1) ts with
    | some as, some ps => some ({ lhs := A, alt := 0, args := 0, rhs := as.map .t } :: ps)
    | _, _ => none

/-- Compile a grammar, with the numbers that `X` gives. -/
def compile (G : Prods) (lv : Level) (X : Tables) : Option CG :=
  match compileInsts G lv X X.size 0, compileTexts X X.size X.texts with
  | some ps, some ps' => CG.build (ps ++ ps') X.tail
  | _, _ => none

end EcmaParse
