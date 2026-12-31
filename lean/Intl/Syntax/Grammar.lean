import Ecma.Ops

/-!
# Grammars as data

The productions of UTS #35 in the notation that its Part 1 describes at `#EBNF`: what a right side is, and which texts it matches. The productions
themselves are generated from the text (`Intl.Data.Gen.Syntax`), and `Intl.Syntax.Accepts` finds out what they match.

A text is a list of code units, as ECMA-402 gives it.
-/

namespace Intl.Syntax

open Ecma (Name find?)

/-- The right side of a production. -/
inductive Expression where
  /-- `"root"`: these code units. -/
  | text (units : List Nat)
  /-- `[0-9 A-Z a-z]`: one code unit in one of these ranges. -/
  | set (ranges : List (Nat × Nat))
  /-- What the production of a name says. -/
  | name (n : Name)
  /-- One after the other. -/
  | sequence (a b : Expression)
  /-- `a | b` -/
  | choice (a b : Expression)
  /-- `a{least,most}`, or `a{least,}` without a `most`; `a?`, `a*` and `a+` are such. -/
  | repeated (a : Expression) (least : Nat) (most : Option Nat)
deriving DecidableEq, Repr, Inhabited

/-- The right side of each name. -/
abbrev Productions := List (Name × Expression)

/-- Is a code unit in one of some ranges? -/
def isIn (c : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (first, last) :: rest => (Nat.ble first c && Nat.ble c last) || isIn c rest

/-- Whether an expression matches a text, all of it. -/
inductive Matches (g : Productions) : Expression → List Nat → Prop
  | text (units : List Nat) : Matches g (.text units) units
  | set {ranges : List (Nat × Nat)} {c : Nat} (h : isIn c ranges = true) : Matches g (.set ranges) [c]
  | name {n : Name} {e : Expression} {s : List Nat} (hn : find? n g = some e) (h : Matches g e s) : Matches g (.name n) s
  | sequence {a b : Expression} {s t : List Nat} (ha : Matches g a s) (hb : Matches g b t) : Matches g (.sequence a b) (s ++ t)
  | left {a b : Expression} {s : List Nat} (h : Matches g a s) : Matches g (.choice a b) s
  | right {a b : Expression} {s : List Nat} (h : Matches g b s) : Matches g (.choice a b) s
  /-- Some parts, one after the other, each of which the expression matches, and as many as it says. -/
  | repeated {a : Expression} {least : Nat} {most : Option Nat} {parts : List (List Nat)} (h : ∀ p ∈ parts, Matches g a p)
      (hl : least ≤ parts.length) (hm : ∀ m, most = some m → parts.length ≤ m) : Matches g (.repeated a least most) parts.flatten

/-! ## Grammars without left recursion

A search for a match has to come to an end. It does when no name leads to itself before a character is read, and that a table of productions is such can
be computed from it. -/

/-- Whether an expression can match a text without a character, when the names say so of themselves. -/
def canBeEmpty (known : Name → Bool) : Expression → Bool
  | .text units => units.isEmpty
  | .set _ => false
  | .name n => known n
  | .sequence a b => canBeEmpty known a && canBeEmpty known b
  | .choice a b => canBeEmpty known a || canBeEmpty known b
  | .repeated a least _ => Nat.beq least 0 || canBeEmpty known a

/-- The same of a name, over so many names. It says yes where that is not enough to find out. -/
def nameCanBeEmpty (g : Productions) : (names : Nat) → Name → Bool
  | 0, _ => true
  | names + 1, n => match find? n g with
    | some e => canBeEmpty (nameCanBeEmpty g names) e
    | none => false

/-- The names that are asked where an expression begins, before a character is read. -/
def firstNames (g : Productions) : Expression → List Name
  | .text _ | .set _ => []
  | .name n => [n]
  | .sequence a b => firstNames g a ++ if canBeEmpty (nameCanBeEmpty g g.length) a then firstNames g b else []
  | .choice a b => firstNames g a ++ firstNames g b
  | .repeated a _ _ => firstNames g a

/-- How many names lead from one to the next before a character is read, at most `names`. -/
def rankOver (g : Productions) : (names : Nat) → Name → Nat
  | 0, _ => 0
  | names + 1, n => match find? n g with
    | some e => ((firstNames g e).map (rankOver g names)).foldr Nat.max 0 + 1
    | none => 0

def rank (g : Productions) (n : Name) : Nat := rankOver g g.length n

/-- Whether every name has a higher rank than those that it leads to before a character is read. Then none leads to itself. -/
def isRanked (g : Productions) : Bool :=
  g.all fun (n, e) => (firstNames g e).all fun other => (find? other g).isNone || Nat.blt (rank g other) (rank g n)

/-- The productions of a text, without left recursion. -/
structure Grammar where
  productions : Productions
  isRanked : isRanked productions = true

theorem rankOver_le (g : Productions) : ∀ (names : Nat) (n : Name), rankOver g names n ≤ names
  | 0, _ => Nat.le_refl 0
  | names + 1, n => by
    unfold rankOver
    split
    · next e _ =>
      have : ∀ ns : List Name, (ns.map (rankOver g names)).foldr Nat.max 0 ≤ names := by
        intro ns
        induction ns with
        | nil => exact Nat.zero_le _
        | cons n ns ih => exact Nat.max_le.mpr ⟨rankOver_le g names n, ih⟩
      exact Nat.succ_le_succ (this _)
    · exact Nat.zero_le _

/-- An expression that matches a text without a character is one that can. -/
theorem Matches.canBeEmpty {g : Productions} {e : Expression} (h : Matches g e []) :
    ∀ names, canBeEmpty (nameCanBeEmpty g names) e = true := by
  suffices ∀ {e s}, Matches g e s → s = [] → ∀ names, Syntax.canBeEmpty (nameCanBeEmpty g names) e = true from this h rfl
  intro e s h
  induction h with
  | text units => rintro rfl _; rfl
  | set => intro h; cases h
  | name hn _ ih =>
    intro hs names
    cases names with
    | zero => rfl
    | succ names => simp only [Syntax.canBeEmpty, nameCanBeEmpty, hn]; exact ih hs names
  | sequence _ _ iha ihb =>
    intro hs names
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hs
    simp [Syntax.canBeEmpty, iha rfl names, ihb rfl names]
  | left _ ih => intro hs names; simp [Syntax.canBeEmpty, ih hs names]
  | right _ ih => intro hs names; simp [Syntax.canBeEmpty, ih hs names]
  | @repeated _ least _ parts _ hl _ ih =>
    intro hs names
    cases parts with
    | nil => simp only [List.length_nil, Nat.le_zero] at hl; subst hl; rfl
    | cons p parts =>
      have hp : p = [] := (List.append_eq_nil_iff.mp hs).1
      simp [Syntax.canBeEmpty, ih p (by simp) hp names]

end Intl.Syntax
