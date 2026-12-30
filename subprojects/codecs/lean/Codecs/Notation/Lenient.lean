import Codecs.Notation.Link

/-!
# Two ways to run

A run ends as soon as something is stored or given back that is not there. That finds what a text, or our reading of it, forgets. But a text can also calculate
with what is not there yet, and drop it later: AV1 filters samples beside a block that are not decoded, and takes the results zero times (§7.11.3.4). So a decoder
runs *lenient* code, which goes on with nothing in the place of the number until it decides what is done, or is shown.

Where the strict run comes to its end, the lenient one does the same (`Linked.call_lenient`).
-/

namespace Codecs.Notation

/-- The same code, that also stores and gives back what is not there. -/
def Cmd.lenient : Cmd → Cmd
  | .seq a b => .seq a.lenient b.lenient
  | .put x a _ => .copy x a
  | .putShared x a _ => .copyShared x a
  | .putItem home indices a _ site => .putItem home indices a true site
  | .putSharedItem x i a _ site => .putSharedItem x i a true site
  | .putSharedItem2 x i j a _ site => .putSharedItem2 x i j a true site
  | .putSharedItem3 x i j k a _ site => .putSharedItem3 x i j k a true site
  | .putArray home indices a site => .copyArrayTo home indices a site
  | .giveNumber a _ site => .giveNumber a true site
  | .giveArray a _ site => .giveArray a true site
  | .branch c yes no site => .branch c yes.lenient no.lenient site
  | .loop before c body next site => .loop before.lenient c body.lenient next.lenient site
  | .doLoop body before c site => .doLoop body.lenient before.lenient c site
  | c => c

def Linked.lenient (l : Linked) : Linked := { l with bodies := l.bodies.map fun b => { b with run := b.run.lenient } }

/-! ## They agree -/

/-- `g` does what `f` does wherever `f` does not stop. -/
def Follows (f g : State → State) : Prop := ∀ s, (f s).signal ≠ .stopped → g s = f s

@[simp] theorem State.signal_stop (s : State) (why : Stop) : (s.stop why).signal = .stopped := rfl

@[simp] theorem State.signal_missing (s : State) (site : Site) : (s.missing site).signal = .stopped := rfl

theorem turning_follows {question question' body body' : State → State} (c : Num) (site : Site)
    (hq : Follows question question') (hb : Follows body body') (turns : Nat) :
    Follows (turning question c body site turns) (turning question' c body' site turns) := by
  induction turns with
  | zero => intro s h; simp [turning] at h
  | succ n ih =>
    intro s h
    have hs : (question s).signal ≠ .stopped := by
      intro stop
      simp [turning, stop] at h
    simp only [turning] at h ⊢
    rw [hq s hs]
    split
    · rfl
    · rename_i on
      simp only [on] at h
      split
      · rfl
      · rename_i there
        simp only [there] at h
        split
        · rfl
        · rename_i more
          simp only [more] at h
          have hb' : (body (question s)).signal ≠ .stopped := by
            intro stop
            simp [stop] at h
          rw [hb _ hb']
          split
          · rename_i on'
            simp only [on'] at h
            exact ih _ h
          · rfl
          · rfl

theorem framed_follows {run run' : State → State} (all : List Arg) (targets : List Target) (h : Follows run run') :
    Follows (framed run all targets) (framed run' all targets) := by
  intro s hs
  simp only [framed] at hs ⊢
  split
  · rfl
  · rename_i on
    rw [ite_eq_right on] at hs
    rw [h]
    intro stop
    simp [stop] at hs

theorem Cmd.run_lenient {call call' : Nat → State → State} (h : ∀ f, Follows (call f) (call' f)) (c : Cmd) :
    Follows (c.run call) (c.lenient.run call') := by
  induction c with
  | seq a b iha ihb =>
    intro s hs
    simp only [Cmd.lenient, Cmd.run] at hs ⊢
    have ha : (a.run call s).signal ≠ .stopped := by
      intro stop
      simp [stop] at hs
    rw [iha s ha]
    split
    · rename_i on
      simp only [on] at hs
      exact ihb _ hs
    · rfl
  | branch c yes no site iha ihb =>
    intro s hs
    simp only [Cmd.lenient, Cmd.run] at hs ⊢
    split
    · rfl
    · rename_i there
      simp only [there] at hs
      split
      · rename_i zero
        simp only [zero] at hs
        exact ihb _ hs
      · rename_i more
        simp only [more] at hs
        exact iha _ hs
  | loop before c body next site ihq ihb ihn =>
    intro s hs
    simp only [Cmd.lenient, Cmd.run] at hs ⊢
    refine turning_follows c site ihq ?_ turns s hs
    intro s hs
    simp only at hs ⊢
    have hb : (body.run call s).signal ≠ .stopped := by
      intro stop
      simp [stop] at hs
    rw [ihb s hb]
    split
    · rename_i on
      simp only [on] at hs
      exact ihn _ hs
    · rfl
  | doLoop body before c site ihb ihq =>
    intro s hs
    simp only [Cmd.lenient, Cmd.run] at hs ⊢
    have hb : (body.run call s).signal ≠ .stopped := by
      intro stop
      simp [stop] at hs
    rw [ihb s hb]
    split
    · rename_i on
      simp only [on] at hs
      exact turning_follows c site ihq ihb turns _ hs
    · rfl
    · rfl
  | call f all targets => exact framed_follows all targets (h f)
  | put x a site | putShared x a site =>
    intro s hs
    simp only [Cmd.lenient, Cmd.run] at hs ⊢
    split at hs <;> simp_all
  | putItem home indices a isCopy site | putSharedItem x i a isCopy site | putSharedItem2 x i j a isCopy site
  | putSharedItem3 x i j k a isCopy site | giveNumber a isCopy site =>
    intro s hs
    simp only [Cmd.lenient, Cmd.run] at hs ⊢
    split at hs <;> simp_all
  | putArray home indices a site =>
    intro s hs
    simp only [Cmd.lenient, Cmd.run] at hs ⊢
    split at hs
    · simp at hs
    · rename_i there _
      simp only [there]
    · rename_i there _
      simp only [there]
  | giveArray a isCopy site =>
    intro s hs
    simp only [Cmd.lenient, Cmd.run] at hs ⊢
    split at hs <;> simp_all
  | _ => intro s hs; rfl

theorem runs_lenient (bodies : Array Body) (depth f : Nat) :
    Follows (runs bodies depth f) (runs (bodies.map fun b => { b with run := b.run.lenient }) depth f) := by
  induction depth generalizing f with
  | zero => intro s hs; simp [runs] at hs
  | succ depth ih =>
    intro s hs
    simp only [runs, Array.size_map, Array.getElem_map] at hs ⊢
    split
    · rename_i there
      rw [dite_eq_left there] at hs
      exact Cmd.run_lenient ih _ _ hs
    · rfl

/-- spec 068 FR21: where a strict run comes to its end, a lenient one does the same. -/
theorem Linked.call_lenient (l : Linked) (f : String) (all : List Int) : Follows (l.call f all) (l.lenient.call f all) := by
  intro s hs
  simp only [Linked.call, Linked.lenient] at hs ⊢
  cases named : l.names.callees[f]? with
  | none => rfl
  | some callee =>
    simp only [named] at hs ⊢
    split
    · rename_i fits
      exact framed_follows _ _ (runs_lenient _ _ _) s (by simpa only [fits, ite_true] using hs)
    · rfl

end Codecs.Notation
