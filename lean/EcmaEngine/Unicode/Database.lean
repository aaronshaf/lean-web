import Ecma.Unicode
import EcmaEngine.Gen.Unicode.Case
import EcmaEngine.Gen.Unicode.Normalization
import EcmaEngine.Gen.Unicode.Properties

/-!
# The Unicode Character Database

The data that `Ecma.Unicode` asks for, from the generated tables (spec 012 FR6).
-/

namespace EcmaEngine.Unicode

open Ecma (Name Chars)
open EcmaEngine.Gen.Unicode

/-- The single code point that a table has for this one, or this one. -/
def single (t : Table) (c : Nat) : Nat :=
  match t.find c with
  | some [d] => d
  | _ => c

/-- The values that a table has for a code point, or `none_`. -/
def valuesOr (t : Table) (none_ : List Nat) (c : Nat) : List Nat :=
  match t.find c with
  | some vs => vs
  | none => none_

/-- The value of a name in a list of pairs. -/
def named {α : Type} (name : Name) : List (Name × α) → Option α
  | [] => none
  | (n, a) :: rest => match Nat.beq n name with
    | true => some a
    | false => named name rest

/-- The second item after `c`, in a list of pairs. -/
def paired (c : Nat) : List Nat → Option Nat
  | d :: p :: rest => match Nat.beq d c with
    | true => some p
    | false => paired c rest
  | _ => none

/-- The names and the code points of the values of a property, by its name or its alias (PropertyAliases.txt). -/
def valuesOfProperty (property : Name) : Option (List (Name × Name) × List (Name × List Nat)) :=
  match Nat.beq property n%"General_Category" || Nat.beq property n%"gc",
      Nat.beq property n%"Script" || Nat.beq property n%"sc",
      Nat.beq property n%"Script_Extensions" || Nat.beq property n%"scx" with
  | true, _, _ => some (generalCategoriesNames, generalCategories)
  | _, true, _ => some (scriptsNames, scripts)
  | _, _, true => some (scriptExtensionsNames, scriptExtensions)
  | _, _, _ => none

/-- `map` of an ASCII letter, one of the 26 from `first` on, and any other code point itself. -/
def asciiLetter (first : Nat) (map : Nat → Nat) (c : Nat) : Nat :=
  match Nat.ble first c && Nat.blt c (first + 26) with
  | true => map c
  | false => c

def upperOf (c : Nat) : List Nat :=
  match Nat.blt c 128 with
  | true => [asciiLetter 0x61 (· - 32) c]
  | false => valuesOr upper [c] c

def lowerOf (c : Nat) : List Nat :=
  match Nat.blt c 128 with
  | true => [asciiLetter 0x41 (· + 32) c]
  | false => valuesOr lower [c] c

def foldOf (c : Nat) : Nat :=
  match Nat.blt c 128 with
  | true => asciiLetter 0x41 (· + 32) c
  | false => single fold c

/-- spec 012 FR6: the shortcuts for ASCII say what the database says. -/
theorem ascii_eq (c : Nat) :
    upperOf c = valuesOr upper [c] c ∧ lowerOf c = valuesOr lower [c] c ∧ foldOf c = single fold c := by
  have h : ∀ n < 128, [asciiLetter 0x61 (· - 32) n] = valuesOr upper [n] n ∧
      [asciiLetter 0x41 (· + 32) n] = valuesOr lower [n] n ∧ asciiLetter 0x41 (· + 32) n = single fold n := by
    decide +kernel
  unfold upperOf lowerOf foldOf
  split
  · next hlt => exact h c (by simpa [Nat.blt_eq] using hlt)
  · exact ⟨rfl, rfl, rfl⟩

/-- The code points that simple case folding changes. -/
@[irreducible] def foldedSet : Chars := Chars.ofOrdered fold.keys

/-- The database of the version that the version set names. -/
def database : Ecma.Unicode where
  upper := upperOf
  lower := lowerOf
  isCased := cased.contains
  isCaseIgnorable := caseIgnorable.contains
  fold := foldOf
  foldSources := valuesOr foldSources []
  folded := foldedSet
  upperSources := valuesOr upperSources []
  decomposition c := match decompositions.find c with
    | some (kind :: cs) => some (Nat.beq kind 1, cs)
    | _ => none
  combiningClass c := match combiningClasses.find c with
    | some [k] => k
    | _ => 0
  composite l c := match composites.find l with
    | some pairs => paired c pairs
    | none => none
  canonicalValue property value := match valuesOfProperty property with
    | some (names, _) => named value names
    | none => none
  withValue property value := match valuesOfProperty property with
    | some (_, sets) => (named value sets).map intervals
    | none => none
  withProperty property := match named property binaryProperties with
    | some set => some ⟨intervals set, []⟩
    | none => (named property stringProperties).map fun s =>
      ⟨intervals s.1, (sequences s.2).foldr Ecma.CharSet.insert []⟩

/-! ## The inverse mappings are complete -/

/-- spec 012 FR6: a code point whose simple case folding is another one is among the sources of that one. -/
theorem mem_foldSources (c : Nat) : database.fold c = c ∨ c ∈ database.foldSources (database.fold c) := by
  have h : fold.all (fun c vs => match vs with
      | [d] => (valuesOr foldSources [] d).contains c
      | _ => false) = true := by decide +kernel
  show foldOf c = c ∨ c ∈ valuesOr foldSources [] (foldOf c)
  rw [(ascii_eq c).2.2]
  cases hf : fold.find c with
  | none => left; unfold single; rw [hf]
  | some vs =>
    have := Table.of_find h hf
    match vs, this with
    | [d], this =>
      right
      have hd : single fold c = d := by unfold single; rw [hf]
      rw [hd]
      exact List.contains_iff_mem.1 this

theorem fold_increasing : Chars.isIncreasing fold.keys = true := by decide +kernel
theorem fold_found : fold.keys.all (fun c => (fold.find c).isSome) = true := by decide +kernel
theorem fold_other : fold.all (fun c vs => match vs with
    | [d] => !Nat.beq d c
    | _ => false) = true := by decide +kernel

theorem mem_foldedSet (c : Nat) : foldedSet.contains c = true ↔ c ∈ fold.keys := by
  unfold foldedSet
  exact Chars.contains_ofOrdered fold_increasing c

/-- spec 012 FR6: the code points that simple case folding changes are the ones it does not leave as they are. -/
theorem folded_iff (c : Nat) : database.folded.contains c = true ↔ database.fold c ≠ c := by
  have fold_eq : database.fold c = single fold c := (ascii_eq c).2.2
  rw [show database.folded = foldedSet from rfl, fold_eq, mem_foldedSet]
  constructor
  · intro hc
    have := List.all_eq_true.1 fold_found c hc
    cases hf : fold.find c with
    | none => rw [hf] at this; cases this
    | some vs =>
      have := Table.of_find fold_other hf
      match vs, this with
      | [d], hd =>
        have hs : single fold c = d := by unfold single; rw [hf]
        rw [hs]
        intro h
        subst h
        simp at hd
  · intro hc
    cases hf : fold.find c with
    | none => exact absurd (by unfold single; rw [hf]) hc
    | some vs => exact Table.mem_keys hf

/-- spec 012 FR6: a code point whose uppercase is only another one is among the sources of that one. -/
theorem mem_upperSources {c d : Nat} (hc : database.upper c = [d]) : d = c ∨ c ∈ database.upperSources d := by
  have h : upper.all (fun c vs => match vs with
      | [d] => (valuesOr upperSources [] d).contains c
      | _ => true) = true := by decide +kernel
  replace hc : upperOf c = [d] := hc
  rw [(ascii_eq c).1] at hc
  show d = c ∨ c ∈ valuesOr upperSources [] d
  unfold valuesOr at hc
  split at hc
  · next vs hf =>
    subst hc
    have := Table.of_find h hf
    exact .inr (List.contains_iff_mem.1 this)
  · cases hc
    exact .inl rfl

/-- spec 012 FR6: the sets for the contexts of case conversion are search trees, so a lookup finds what is in them. -/
theorem cased_ordered : cased.ordered 0 0x10FFFF = true ∧ caseIgnorable.ordered 0 0x10FFFF = true := by decide +kernel

end EcmaEngine.Unicode
