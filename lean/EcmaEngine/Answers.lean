import EcmaEngine.Model

/-!
# A model with more answers

The exact model knows what ECMA-262 says, and calendars. What an implementation has beside that, such as time zones or locales, answers to operations by their names: `withAnswers` is
the exact model that asks it first.
-/

namespace EcmaEngine

open Ecma

/-- What an implementation answers to an operation: as `Ecma.Ops.implementation`, with the exact model's values. -/
abbrev Answers := Name → List (Val sorts) → Store → Option (Except Name (Val sorts × Store))

/-- The carriers and operations of the exact model, with these answers before its own. -/
@[reducible] def opsWith (p : Profile) (answers : Answers) : Ops :=
  { ops p with implementation := fun operation args σ => match answers operation args σ with
      | some answer => some answer
      | none => (ops p).implementation operation args σ }

theorem keyIs_with (p : Profile) (answers : Answers) : (opsWith p answers).keyIs = (ops p).keyIs := by
  funext a b
  cases a <;> cases b <;> rfl

/-- spec 011 FR3: no law of a model is about its answers, so with any it is a model. -/
theorem lawsWith (p : Profile) (answers : Answers) : Laws (opsWith p answers) :=
  { laws p with
    prop_isSome := by rw [keyIs_with]; exact (laws p).prop_isSome
    setProp_eq := by rw [keyIs_with]; exact (laws p).setProp_eq
    removeProp_eq := by rw [keyIs_with]; exact (laws p).removeProp_eq }

def withAnswers (p : Profile) (answers : Answers) : Model := { opsWith p answers with laws := lawsWith p answers }

/-- Two sources of answers, the first one asked first. -/
def Answers.orElse (one two : Answers) : Answers := fun operation args σ => match one operation args σ with
  | some answer => some answer
  | none => two operation args σ

end EcmaEngine
