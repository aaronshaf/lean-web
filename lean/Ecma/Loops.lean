/-!
# Loops for compiled code

A function that calls itself on the rest of a list, and then does something with what that gives, takes a stack frame for each element. The lists of a
program can have millions. For such a function there is another one that goes through the list in a loop, with what it has so far in an accumulator,
the last first. A `@[csimp]` theorem beside it says that both give the same, and then compiled code runs the loop. Definitions and proofs keep the
function that says best what is meant.
-/

namespace Ecma

variable {α β : Type}

/-- `f` of each element, if there is one for all. `done` has those of the elements before. -/
@[specialize] def eachOnto (f : α → Option β) : (done : List β) → List α → Option (List β)
  | done, [] => some done.reverse
  | done, a :: as => match f a with
    | some b => eachOnto f (b :: done) as
    | none => none

/-- What a loop that starts with nothing done has to be: every function that asks `f` of each element, one after the other, and gives all that came. -/
def IsLoop (loop : (α → Option β) → List α → Option (List β)) : Prop :=
  ∀ (f : α → Option β) (g : List α → Option (List β)), g [] = some [] →
    (∀ a as, g (a :: as) = match f a, g as with | some b, some bs => some (b :: bs) | _, _ => none) → ∀ as, g as = loop f as

/-- spec 011 FR17: a function that does this by calling itself is the loop. -/
theorem eq_eachOnto : IsLoop (α := α) (β := β) fun f as => eachOnto f [] as := by
  intro f g h₀ h₁ as
  suffices h : ∀ (as : List α) (done : List β), eachOnto f done as = (g as).map (done.reverse ++ ·) by
    show g as = eachOnto f [] as
    rw [h as []]; cases g as <;> simp
  intro as
  induction as with
  | nil => intro done; simp [eachOnto, h₀]
  | cons a as ih =>
    intro done
    rw [eachOnto, h₁]
    cases f a with
    | none => rfl
    | some b =>
      simp only [ih]
      cases g as <;> simp

/-- Without turning what is done around at the end. -/
def turnedAround (f : α → Option β) : (done : List β) → List α → Option (List β)
  | done, [] => some done
  | done, a :: as => match f a with
    | some b => turnedAround f (b :: done) as
    | none => none

/-- With what came before the first element that has nothing. -/
def upToNone (f : α → Option β) : (done : List β) → List α → Option (List β)
  | done, [] => some done.reverse
  | done, a :: as => match f a with
    | some b => upToNone f (b :: done) as
    | none => some done.reverse

/-- spec 011 FR17, spec 005 FR13: `eq_eachOnto` refuses a loop that gives the elements the other way round, and one that stops where `f` has
nothing and gives what it has. -/
theorem not_isLoop : ¬ IsLoop (α := Nat) (β := Nat) (fun f as => turnedAround f [] as) ∧
    ¬ IsLoop (α := Nat) (β := Nat) (fun f as => upToNone f [] as) := by
  have all : ∀ (a : Nat) as, some (a :: as) = match some a, some as with | some b, some bs => some (b :: bs) | _, _ => none := fun _ _ => rfl
  refine ⟨fun h => absurd (h some some rfl all [1, 2]) (by decide), fun h => ?_⟩
  let first : List Nat → Option (List Nat) := fun as => match as with | [] => some [] | _ :: _ => none
  exact absurd (h (fun _ => none) first rfl (fun _ _ => rfl) [1]) (by decide)

end Ecma
