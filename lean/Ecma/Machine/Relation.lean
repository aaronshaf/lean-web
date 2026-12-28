import Ecma.Machine.Step

/-!
# The step relation

What a step does, instruction by instruction, for proofs by cases (spec 011 FR6). `step_spec` says it is
the same transition as the function `Machine.step`.
-/

namespace Ecma.Machine

open Notation

variable {M : Model}

/-- `c` is about to run the instruction `i`, which comes from the step `p` of the algorithm `alg`: its
activation has the position `pc`, the locals `L` and the destination `dst`, above the frames `fs`. -/
structure Runs1 (P : Program) {H : HostOps M} (c : Config M H) (alg : AlgId) (pc : Nat) (L : Locals M)
    (dst : Nat) (fs : List (Frame M.toSorts)) (p : StepPath) (i : Instr) : Prop where
  frames : c.frames = .alg alg pc L dst :: fs
  fetch : fetch P alg pc = some ⟨p, i⟩

/-- What the expressions of the innermost activation can read. -/
def env (P : Program) {H : HostOps M} (c : Config M H) (fs : List (Frame M.toSorts)) : Env M :=
  ⟨P, fs, c.context, c.agent⟩

/-- `c` with one more step counted. -/
def tick {H : HostOps M} (c : Config M H) : Config M H := { c with steps := c.steps + 1 }

/-- One step from `c` to `c'`, which takes the choice `x` if there is one (spec 011 FR6). -/
inductive Step (P : Program) (H : HostOps M) : Config M H → Option H.Choice → Config M H → Prop where
  | eval {c alg pc L dst fs p d e v σ}
      (i : Runs1 P c alg pc L dst fs p (.eval d e))
      (h : eval (env P c fs) L e c.store = .ok v σ) :
      Step P H c none { tick c with
        frames := .alg alg (pc + 1) (L.setIfInBounds d v) dst :: fs, store := σ }
  | setFieldRecord {c alg pc L dst fs p r f e a v σ}
      (i : Runs1 P c alg pc L dst fs p (.setField r f e))
      (h : evalAll (env P c fs) L [r, e] c.store = .ok [.record a, v] σ) :
      Step P H c none { tick c with
        frames := .alg alg (pc + 1) L dst :: fs, store := M.setField σ a f v }
  | setFieldObject {c alg pc L dst fs p r f e a v σ}
      (i : Runs1 P c alg pc L dst fs p (.setField r f e))
      (h : evalAll (env P c fs) L [r, e] c.store = .ok [.obj a, v] σ) :
      Step P H c none { tick c with
        frames := .alg alg (pc + 1) L dst :: fs, store := M.setField σ a f v }
  | setElem {c alg pc L dst fs p l j e a n v σ}
      (i : Runs1 P c alg pc L dst fs p (.setElem l j e))
      (h : evalAll (env P c fs) L [l, j, e] c.store = .ok [.list a, .math (.int (.ofNat n)), v] σ)
      (hn : Nat.blt n (M.length σ a) = true) :
      Step P H c none { tick c with
        frames := .alg alg (pc + 1) L dst :: fs, store := M.setElem σ a n v }
  | act {c alg pc L dst fs p a args vs σ σ' cx}
      (i : Runs1 P c alg pc L dst fs p (.act a args))
      (h : evalArgs (env P c fs) L args c.store = .ok vs σ)
      (ha : Act.run a vs σ c.context = .ok σ' cx) :
      Step P H c none { tick c with
        frames := .alg alg (pc + 1) L dst :: fs, store := σ', context := cx }
  /-- A call of an algorithm with steps puts its activation on top. -/
  | call {c alg pc L dst fs p d f args vs σ t q c'}
      (i : Runs1 P c alg pc L dst fs p (.call d f args))
      (h : evalArgs (env P c fs) L args c.store = .ok vs σ)
      (hd : tooDeep (env P c fs) f = false)
      (ht : resolve (env P c fs) σ f vs = .ok t)
      (hp : P.defs.find? t.alg = some (.proc q))
      (hc : startProc q t.args t.lenient (.alg alg (pc + 1) L dst :: fs) d
        { tick c with store := σ } = .ok c') :
      Step P H c none c'
  /-- One function call too many throws a *RangeError* (spec 011 FR8). -/
  | callTooDeep {c alg pc L dst fs p d f args vs σ e σ'}
      (i : Runs1 P c alg pc L dst fs p (.call d f args))
      (h : evalArgs (env P c fs) L args c.store = .ok vs σ)
      (hd : tooDeep (env P c fs) f = true)
      (he : Prim.newError (env P c fs) [.enum n%"RangeError"] σ = .ok e σ') :
      Step P H c none { tick c with
        frames := .alg alg (pc + 1) (L.setIfInBounds d (.throw e)) dst :: fs, store := σ' }
  /-- A host-defined operation returns a value. -/
  | host {c alg pc L dst fs p d f args vs σ t v σ' s}
      (i : Runs1 P c alg pc L dst fs p (.call d f args))
      (h : evalArgs (env P c fs) L args c.store = .ok vs σ)
      (hd : tooDeep (env P c fs) f = false)
      (ht : resolve (env P c fs) σ f vs = .ok t)
      (hp : P.defs.find? t.alg = some .host)
      (ho : H.op t.alg t.args (c.steps + 1) σ c.host = .value v σ' s) :
      Step P H c none { tick c with
        frames := .alg alg (pc + 1) (L.setIfInBounds d v) dst :: fs, store := σ', host := s }
  /-- A host-defined operation goes on as an algorithm of the program. -/
  | hostCall {c alg pc L dst fs p d f args vs σ t a as σ' s q c'}
      (i : Runs1 P c alg pc L dst fs p (.call d f args))
      (h : evalArgs (env P c fs) L args c.store = .ok vs σ)
      (hd : tooDeep (env P c fs) f = false)
      (ht : resolve (env P c fs) σ f vs = .ok t)
      (hp : P.defs.find? t.alg = some .host)
      (ho : H.op t.alg t.args (c.steps + 1) σ c.host = .call a as σ' s)
      (ha : P.defs.find? a = some (.proc q))
      (hc : startProc q as false (.alg alg (pc + 1) L dst :: fs) d
        { tick c with store := σ', host := s } = .ok c') :
      Step P H c none c'
  /-- A host-defined operation takes the choice `x`. -/
  | hostChoice {c alg pc L dst fs p d f args vs σ t answer x v σ' s}
      (i : Runs1 P c alg pc L dst fs p (.call d f args))
      (h : evalArgs (env P c fs) L args c.store = .ok vs σ)
      (hd : tooDeep (env P c fs) f = false)
      (ht : resolve (env P c fs) σ f vs = .ok t)
      (hp : P.defs.find? t.alg = some .host)
      (ho : H.op t.alg t.args (c.steps + 1) σ c.host = .choose answer)
      (hx : answer x = some (v, σ', s)) :
      Step P H c (some x) { tick c with
        frames := .alg alg (pc + 1) (L.setIfInBounds d v) dst :: fs, store := σ', host := s }
  /-- A return puts the value in the caller's local. -/
  | ret {c alg pc L dst fs p e v σ fs'}
      (i : Runs1 P c alg pc L dst fs p (.ret e))
      (h : eval (env P c fs) L e c.store = .ok v σ)
      (hr : deliver fs dst v = some fs') :
      Step P H c none { tick c with frames := fs', store := σ }
  /-- `?` of a normal completion is its value. -/
  | unwrap {c alg pc L dst fs p d e v w σ}
      (i : Runs1 P c alg pc L dst fs p (.returnIfAbrupt d e))
      (h : eval (env P c fs) L e c.store = .ok (.completion n%"normal" v w) σ) :
      Step P H c none { tick c with
        frames := .alg alg (pc + 1) (L.setIfInBounds d v) dst :: fs, store := σ }
  /-- `?` of an abrupt completion returns it. -/
  | propagate {c alg pc L dst fs p d e t v w σ fs'}
      (i : Runs1 P c alg pc L dst fs p (.returnIfAbrupt d e))
      (h : eval (env P c fs) L e c.store = .ok (.completion t v w) σ)
      (ht : t ≠ n%"normal")
      (hr : deliver fs dst (.completion t v w) = some fs') :
      Step P H c none { tick c with frames := fs', store := σ }
  /-- `!` of a normal completion is its value. -/
  | mustBeNormal {c alg pc L dst fs p d e v w σ}
      (i : Runs1 P c alg pc L dst fs p (.mustBeNormal d e))
      (h : eval (env P c fs) L e c.store = .ok (.completion n%"normal" v w) σ) :
      Step P H c none { tick c with
        frames := .alg alg (pc + 1) (L.setIfInBounds d v) dst :: fs, store := σ }
  | jump {c alg pc L dst fs p to}
      (i : Runs1 P c alg pc L dst fs p (.jump to)) :
      Step P H c none { tick c with frames := .alg alg to L dst :: fs }
  | branchYes {c alg pc L dst fs p t no σ}
      (i : Runs1 P c alg pc L dst fs p (.branch t no))
      (h : test (env P c fs) L t c.store = .ok true σ) :
      Step P H c none { tick c with frames := .alg alg (pc + 1) L dst :: fs, store := σ }
  | branchNo {c alg pc L dst fs p t no σ}
      (i : Runs1 P c alg pc L dst fs p (.branch t no))
      (h : test (env P c fs) L t c.store = .ok false σ) :
      Step P H c none { tick c with frames := .alg alg no L dst :: fs, store := σ }
  | nextElement {c alg pc L dst fs p x r exit v vs}
      (i : Runs1 P c alg pc L dst fs p (.next x r exit))
      (h : local? L r = .rest (v :: vs)) :
      Step P H c none { tick c with
        frames := .alg alg (pc + 1) ((L.setIfInBounds r (.rest vs)).setIfInBounds x v) dst :: fs }
  | noElement {c alg pc L dst fs p x r exit}
      (i : Runs1 P c alg pc L dst fs p (.next x r exit))
      (h : local? L r = .rest []) :
      Step P H c none { tick c with frames := .alg alg exit L dst :: fs }
  | assert {c alg pc L dst fs p t σ}
      (i : Runs1 P c alg pc L dst fs p (.assert t))
      (h : test (env P c fs) L t c.store = .ok true σ) :
      Step P H c none { tick c with frames := .alg alg (pc + 1) L dst :: fs, store := σ }

variable {P : Program} {H : HostOps M}

/-- The step function on a configuration whose next instruction is known. -/
theorem step_of_runs1 {c : Config M H} {alg pc L dst fs p i} (h : Runs1 P c alg pc L dst fs p i) :
    step P H c = exec P H alg pc L dst fs (tick c) p (env P c fs) i := by
  obtain ⟨frames, context, agent, store, host, steps⟩ := c
  obtain ⟨hf, hp⟩ := h
  cases hf
  simp only [step, hp]
  rfl

theorem beq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  rw [← Bool.not_eq_true, Nat.beq_eq]; exact h

theorem eq_of_beq {a b : Nat} (h : Nat.beq a b = true) : a = b := by
  rwa [Nat.beq_eq] at h

theorem ne_of_beq_false {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := by
  rwa [← Bool.not_eq_true, Nat.beq_eq] at h

/-- The step relation gives what the step function gives. -/
theorem step_of_Step {c c' : Config M H} {x} (h : Step P H c x c') :
    (step P H c = .next c' ∧ x = none) ∨
      ∃ k y, step P H c = .needs k ∧ x = some y ∧ k y = some c' := by
  cases h with
  | hostChoice i h hd ht hp ho hx =>
    have hs := step_of_runs1 (H := H) i
    simp only [exec, h, hd, ht, enter, hp, tick, ho] at hs
    exact .inr ⟨_, _, hs, rfl, by simp only [hx]; rfl⟩
  | setElem i h hn =>
    refine .inl ⟨?_, rfl⟩
    rw [step_of_runs1 i]
    simp only [exec, tick, h, hn]
  | propagate i h ht hr =>
    refine .inl ⟨?_, rfl⟩
    rw [step_of_runs1 i]
    simp only [exec, tick, h, beq_false ht, returnTo, hr]
  | eval i | setFieldRecord i | setFieldObject i | act i | call i | callTooDeep i | host i | hostCall i
  | ret i | unwrap i | mustBeNormal i | jump i | branchYes i | branchNo i | nextElement i | noElement i
  | assert i =>
    refine .inl ⟨?_, rfl⟩
    rw [step_of_runs1 i]
    simp_all [exec, tick, enter, returnTo, deliver]

/-- What `returnTo` gives when it gives a configuration. -/
theorem returnTo_next {fs : List (Frame M.toSorts)} {dst v} {c c' : Config M H}
    (h : returnTo fs dst v c = .next c') :
    ∃ fs', deliver fs dst v = some fs' ∧ c' = { c with frames := fs' } := by
  unfold returnTo at h
  split at h
  · next fs' hd => cases h; exact ⟨fs', hd, rfl⟩
  · cases h

theorem returnTo_not_needs {fs : List (Frame M.toSorts)} {dst v} {c : Config M H} {k} :
    returnTo fs dst v c ≠ .needs k := by
  unfold returnTo; split <;> simp

/-- When the step function gives a configuration, the step relation holds without a choice. -/
theorem Step_of_next {c c' : Config M H} (h : step P H c = .next c') : Step P H c none c' := by
  unfold step at h
  split at h
  case h_2 => cases h
  next id pc L dst fs hf =>
  split at h
  case h_2 => cases h
  next l hl =>
  obtain ⟨p, i⟩ := l
  have r : Runs1 P c id pc L dst fs p i := ⟨hf, hl⟩
  cases i with
  | eval d e =>
    simp only [exec] at h
    split at h
    · next hv => cases h; exact .eval r hv
    · cases h
  | setField a f e =>
    simp only [exec] at h
    split at h
    · next hv => cases h; exact .setFieldRecord r hv
    · next hv => cases h; exact .setFieldObject r hv
    · cases h
    · cases h
  | setElem l j e =>
    simp only [exec] at h
    split at h
    · next hv =>
      split at h
      · next hn => cases h; exact .setElem r hv hn
      · cases h
    · cases h
    · cases h
  | act a args =>
    simp only [exec] at h
    split at h
    · next hv =>
      split at h
      · next ha => cases h; exact .act r hv ha
      · cases h
    · cases h
  | call d f args =>
    simp only [exec] at h
    split at h
    case h_2 => cases h
    next vs σ hv =>
    split at h
    · next hd =>
      split at h
      · next he =>
        obtain ⟨fs', hf', rfl⟩ := returnTo_next h
        simp only [deliver, Option.some.injEq] at hf'
        subst hf'
        exact .callTooDeep r hv hd he
      · cases h
    · next hd =>
      split at h
      case h_2 => cases h
      next t ht =>
      unfold enter at h
      split at h
      · next q hp =>
        split at h
        · next hc => cases h; exact .call r hv hd ht hp hc
        · cases h
      · next hp =>
        split at h
        · next ho =>
          obtain ⟨fs', hf', rfl⟩ := returnTo_next h
          simp only [deliver, Option.some.injEq] at hf'
          subst hf'
          exact .host r hv hd ht hp ho
        · next ho =>
          split at h
          · next ha =>
            split at h
            · next hc => cases h; exact .hostCall r hv hd ht hp ho ha hc
            · cases h
          · cases h
          · cases h
        · cases h
        · cases h
      · cases h
  | ret e =>
    simp only [exec] at h
    split at h
    · next hv =>
      obtain ⟨fs', hf', rfl⟩ := returnTo_next h
      exact .ret r hv hf'
    · cases h
  | returnIfAbrupt d e =>
    simp only [exec] at h
    split at h
    · next hv =>
      split at h
      · next ht =>
        obtain rfl := eq_of_beq ht
        cases h; exact .unwrap r hv
      · next ht =>
        obtain ⟨fs', hf', rfl⟩ := returnTo_next h
        exact .propagate r hv (ne_of_beq_false ht) hf'
    · cases h
    · cases h
  | mustBeNormal d e =>
    simp only [exec] at h
    split at h
    · next hv =>
      split at h
      · next ht =>
        obtain rfl := eq_of_beq ht
        cases h; exact .mustBeNormal r hv
      · cases h
    · cases h
    · cases h
  | jump to =>
    simp only [exec] at h
    cases h; exact .jump r
  | branch t no =>
    simp only [exec] at h
    split at h
    · next hv => cases h; exact .branchYes r hv
    · next hv => cases h; exact .branchNo r hv
    · cases h
  | next x l exit =>
    simp only [exec] at h
    split at h
    · next hv => cases h; exact .nextElement r hv
    · next hv => cases h; exact .noElement r hv
    · cases h
  | assert t =>
    simp only [exec] at h
    split at h
    · next hv => cases h; exact .assert r hv
    · cases h
    · cases h

/-- When the step function asks for a choice, the step relation holds with each choice that is
allowed. -/
theorem Step_of_needs {c c' : Config M H} {k x} (h : step P H c = .needs k) (hx : k x = some c') :
    Step P H c (some x) c' := by
  unfold step at h
  split at h
  case h_2 => cases h
  next id pc L dst fs hf =>
  split at h
  case h_2 => cases h
  next l hl =>
  obtain ⟨p, i⟩ := l
  have r : Runs1 P c id pc L dst fs p i := ⟨hf, hl⟩
  cases i with
  | call d f args =>
    simp only [exec] at h
    split at h
    case h_2 => cases h
    next vs σ hv =>
    split at h
    · split at h
      · exact absurd h returnTo_not_needs
      · cases h
    next hd =>
    split at h
    case h_2 => cases h
    next t ht =>
    unfold enter at h
    split at h
    · split at h <;> cases h
    · next hp =>
      split at h
      · exact absurd h returnTo_not_needs
      · split at h
        · split at h <;> cases h
        · cases h
        · cases h
      · next answer ho =>
        cases h
        simp only at hx
        split at hx
        · next v σ' s ha =>
          simp only [returnChoice, deliver, Option.some.injEq] at hx
          subst hx
          exact .hostChoice r hv hd ht hp ho ha
        · cases hx
      · cases h
    · cases h
  | _ =>
    exfalso
    simp only [exec] at h
    repeat' (first | (cases h; done) | exact returnTo_not_needs h | split at h)

/-- spec 011 FR6: the executable step function and the step relation proofs use are the same
transition. -/
theorem step_spec {c c' : Config M H} {x : Option H.Choice} :
    Step P H c x c' ↔ (step P H c = .next c' ∧ x = none) ∨
      ∃ k y, step P H c = .needs k ∧ x = some y ∧ k y = some c' := by
  constructor
  · exact step_of_Step
  · rintro (⟨h, rfl⟩ | ⟨k, y, h, rfl, hy⟩)
    · exact Step_of_next h
    · exact Step_of_needs h hy

/-- spec 011 FR7: a step is determined by the configuration and the choice it takes. -/
theorem Step.deterministic {c c₁ c₂ : Config M H} {x} (h₁ : Step P H c x c₁) (h₂ : Step P H c x c₂) :
    c₁ = c₂ := by
  rcases step_spec.1 h₁ with ⟨s₁, rfl⟩ | ⟨k₁, y₁, s₁, rfl, e₁⟩ <;>
    rcases step_spec.1 h₂ with ⟨s₂, hx⟩ | ⟨k₂, y₂, s₂, hx, e₂⟩
  · rw [s₁] at s₂; cases s₂; rfl
  · cases hx
  · cases hx
  · rw [s₁] at s₂; cases s₂; cases hx; rw [e₁] at e₂; cases e₂; rfl

end Ecma.Machine
