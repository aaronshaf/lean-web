import Check.Tactic.KernelCopy

/-!
# Copies for the kernel, on small functions

`kernel_copy` on a function for each thing that it treats in its own way. The equations are theorems that the kernel has
checked already when the command is done. What is tested here is that the copy computes the same, and that it does not
have what the kernel is slow with (spec 050 FR10, spec 011 FR14).
-/

namespace Check.Tactic.Test.KernelCopy

open Lean Meta

/-- A type with a recursive argument, one with a list of itself in it. -/
inductive Tree where
  | leaf (n : Nat)
  | node (children : List Tree)

mutual
/-- Structural recursion through a nested type. -/
def sum : Tree → Nat
  | .leaf n => n
  | .node ts => sumAll ts
def sumAll : List Tree → Nat
  | [] => 0
  | t :: ts => sum t + sumAll ts
end

/-- A match on two things, with a default case. -/
def kind : Nat → Option Bool → Nat
  | 0, _ => 0
  | n + 1, some true => n
  | _, _ => 7

/-- Decisions by a `Bool` and by a proposition, and equality through an instance. -/
def decide' (a b : Nat) : Nat :=
  if a == b then 1 else if a < b then 2 else bif a.ble 9 && !(b == 0) then 3 else 4

/-- A recursive call on a part that is put together again. -/
def everyOther : List Nat → List Nat
  | a :: b :: rest => a :: everyOther (b :: rest) |>.drop (b - b)
  | short => short

/-- A structure whose fields are read and updated in a loop. -/
structure State where
  total : Nat
  steps : Nat
deriving DecidableEq

def loop : Nat → State → State
  | 0, s => s
  | n + 1, s => loop n { s with total := s.total + n, steps := s.steps.succ }

/-- Everything together, as a function that takes another one. -/
def whole (f : Nat → Nat) (t : Tree) : Nat × State :=
  let n := sum t
  (kind (f n) (some (decide' n 4 == 2)), loop n ⟨(everyOther [n, 2, 3]).length, 0⟩)

kernel_copy whole' := whole

/-- spec 050 FR10: the copy is equal to the original, for every argument. -/
theorem copy_is_equal (f : Nat → Nat) (t : Tree) : whole f t = whole' f t := by
  rw [whole'_eq]

/-- spec 050 FR10: and it computes the same. -/
theorem copy_computes : whole' (· + 1) (.node [.leaf 1, .node [.leaf 2, .leaf 3]]) = (7, ⟨18, 6⟩) := by
  decide +kernel

/-- The definitions that an expression unfolds to, down to the functions on numbers that the kernel knows. -/
partial def below (e : Expr) (seen : NameSet) : MetaM NameSet := do
  let mut seen := seen
  for n in e.getUsedConstants do
    if seen.contains n || Check.KernelCopy.native.contains n then continue
    seen := seen.insert n
    if let .defnInfo d ← getConstInfo n then seen ← below d.value seen
  return seen

/-- What the kernel is slow with: matchers, the recursion that Lean compiles functions to, and `Decidable`. -/
def isSlow (n : Name) : MetaM Bool := do
  if ← isMatcher n then return true
  return isCasesOnRecursor (← getEnv) n || isBRecOnRecursor (← getEnv) n || n matches .str _ "below"
    || [``ite, ``dite, ``cond, ``Decidable.rec, ``instBEqOfDecidableEq, ``instDecidableEqNat].contains n

/-- spec 050 FR10: a copy has only recursors, constructors, and the functions on numbers that the kernel knows. -/
def copy_has_nothing_slow : MetaM Unit := do
  let slow (n : Name) : MetaM (List Name) := do (← below (mkConst n) {}).toList.filterM isSlow
  if (← slow ``whole).length < 5 then throwError "the original has too little that is slow for a test"
  let left ← slow ``whole'
  unless left.isEmpty do throwError "the copy has {left}"

run_meta copy_has_nothing_slow

/-- A function that `without` names, and one that calls it. -/
def named (n : Nat) : Nat := kind n (some true) + 1
def caller (n : Nat) : Nat := named (n + 2) + sum (.leaf n)

kernel_copy caller' := caller without named

/-- spec 050 FR10: a copy that leaves a function as it is computes the same. -/
theorem copy_without_computes : caller 5 = caller' 5 ∧ caller' 5 = 12 := ⟨by rw [← caller'_eq], by decide +kernel⟩

/-- spec 050 FR10: `without` leaves exactly what it names: `named` is still there, and `sum` is not. -/
def copy_leaves_what_it_is_told : MetaM Unit := do
  let there ← below (mkConst ``caller') {}
  unless there.contains ``named do throwError "`named` was copied"
  if there.contains ``sum then throwError "`sum` was not copied"

run_meta copy_leaves_what_it_is_told

end Check.Tactic.Test.KernelCopy
