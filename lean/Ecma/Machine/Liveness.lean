import Ecma.Machine.Run

/-!
# Executions that are oblivious to WeakRefs (§9.9.2)

"For some set of objects and/or symbols _S_ a _hypothetical WeakRef-oblivious_ execution with respect to _S_ is an execution whereby the abstract operation WeakRefDeref of a WeakRef whose
referent is an element of _S_ always returns *undefined*." No program runs like that: whether a set is live is a question about all executions that could follow.
-/

namespace Ecma.Machine.Liveness

variable {M : Model} {H : HostOps M}

/-- The next step calls WeakRefDeref of a WeakRef whose referent is an element of `S`. -/
def Derefs (P : Program) (S : Value M → Prop) (c : Config M H) : Prop :=
  ∃ r, nextCall P c = some (n%"WeakRefDeref", [.obj r]) ∧ S (M.field c.store r n%"WeakRefTarget")

/-- A step of such an execution: a call of WeakRefDeref of such a WeakRef returns *undefined* at once, whenever the WeakRef was made, and every other step is one of the machine. -/
inductive ObliviousStep (P : Program) (H : HostOps M) (S : Value M → Prop) : Config M H → Option H.Choice → Config M H → Prop where
  | deref {c alg pc L dst fs p d args vs σ} (i : Runs1 P c alg pc L dst fs p (.call d (.alg n%"WeakRefDeref") args)) (h : evalArgs (env P c fs) L args c.store = .ok vs σ)
      (hd : Derefs P S c) : ObliviousStep P H S c none { tick c with frames := .alg alg (pc + 1) (setLocal L d .undefined) dst :: fs, store := σ }
  | other {c x c'} (h : Step P H c x c') (hd : ¬Derefs P S c) : ObliviousStep P H S c x c'

/-- Such an execution, from one configuration to another. -/
inductive ObliviousReaches (P : Program) (H : HostOps M) (S : Value M → Prop) : Config M H → List H.Choice → Config M H → Prop where
  | refl {c} : ObliviousReaches P H S c [] c
  | step {c c' c'' x cs} (h : ObliviousStep P H S c x c') (hr : ObliviousReaches P H S c' cs c'') : ObliviousReaches P H S c (x.toList ++ cs) c''

/-- §9.9.2: "always returns *undefined*": after a step that calls WeakRefDeref of such a WeakRef, the caller goes on with *undefined*. -/
theorem deref_is_undefined {P : Program} {S : Value M → Prop} {c c' : Config M H} {x : Option H.Choice} (h : ObliviousStep P H S c x c') (hd : Derefs P S c) :
    x = none ∧ ∃ alg pc L dst fs d, c'.frames = .alg alg (pc + 1) (setLocal L d .undefined) dst :: fs ∧ c.frames = .alg alg pc L dst :: fs := by
  cases h with
  | deref i _ _ => exact ⟨rfl, _, _, _, _, _, _, rfl, i.frames⟩
  | other _ hn => exact absurd hd hn

/-- An execution that is oblivious to nothing is one of the machine. -/
theorem oblivious_to_nothing {P : Program} {c c' : Config M H} {cs : List H.Choice} : ObliviousReaches P H (fun _ => False) c cs c' ↔ Reaches P H c cs c' := by
  have hn (c : Config M H) : ¬Derefs P (fun _ => False) c := fun ⟨_, _, h⟩ => h
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | step h _ ih => cases h with
      | deref _ _ hd => exact absurd hd (hn _)
      | other h _ => exact .step h ih
  · intro h
    induction h with
    | refl => exact .refl
    | step h _ ih => exact .step (.other h (hn _)) ih

end Ecma.Machine.Liveness
