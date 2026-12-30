import Compression.Format
import Compression.Steady

/-!
# A decoder uses exactly the bytes of its stream

For every format whose readers are steady (spec 062 FR4): what is decoded follows from the bytes that are used, whatever comes
after them; fewer bytes are never a whole stream; and a run that stopped for want of input goes on where it was. The limits
only cut the output short (spec 062 FR2).
-/

namespace Compression

variable {σ ε : Type}

/-- What a format keeps to. -/
structure Format.Lawful (F : Format σ ε) : Prop where
  /-- The next element follows from the bits that it takes. -/
  steady : ∀ s out, (F.next s out).Settled
  /-- Every element brings the end nearer. -/
  budget : ∀ {s out data pos p s' pos'}, pos ≤ 8 * data.size → F.next s out data pos = .ok (.more p s') pos' →
    F.budget (8 * data.size - pos') (F.settle s') < F.budget (8 * data.size - pos) s

namespace Format

variable {F : Format σ ε}

/-- The fuel does not matter when it is more than the budget. -/
theorem run_fuel (hF : F.Lawful) (limits : Limits) (data : ByteArray) :
    ∀ (fuel fuel' pos : Nat) (out : ByteArray) (s : σ), pos ≤ 8 * data.size →
      F.budget (8 * data.size - pos) s < fuel → F.budget (8 * data.size - pos) s < fuel' →
      F.run limits data fuel pos out s = F.run limits data fuel' pos out s
  | 0, _, _, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, fuel' + 1, pos, out, s, hp, h, h' => by
    unfold run
    split
    · rfl
    · rfl
    · next pos' hn =>
      split
      · rfl
      · split
        · next p s' _ =>
          split
          · rfl
          · have := hF.budget hp hn
            exact run_fuel hF limits data fuel fuel' pos' _ _ ((hF.steady s out).inside hp hn) (by omega) (by omega)
        · rfl

/-- A property of runs, from what one element does. -/
theorem runFrom_induction (hF : F.Lawful) (limits : Limits) (data : ByteArray) {P : Nat → ByteArray → σ → Prop}
    (step : ∀ pos out s, pos ≤ 8 * data.size →
      (∀ p s' pos', F.next s out data pos = .ok (.more p s') pos' →
        limits.exceeded ((pos' + 7) / 8) (out.size + p.size) = none → limits.refuses (F.window s') = false →
        P pos' (p.add out) (F.settle s')) → P pos out s)
    {pos : Nat} (hp : pos ≤ 8 * data.size) (out : ByteArray) (s : σ) : P pos out s := by
  have key : ∀ n pos out s, pos ≤ 8 * data.size → F.budget (8 * data.size - pos) s < n → P pos out s := by
    intro n
    induction n with
    | zero => intro pos out s _ h; exact absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro pos out s hp h
      refine step pos out s hp fun p s' pos' hn _ _ => ?_
      have := hF.budget hp hn
      exact ih pos' _ _ ((hF.steady s out).inside hp hn) (by omega)
  exact key _ pos out s hp (Nat.lt_succ_self _)

/-! ### One element of a run -/

section Element

variable {limits : Limits} {data : ByteArray} {pos : Nat} {out : ByteArray} {s : σ}

theorem runFrom_needsInput (hn : F.next s out data pos = .needsInput) :
    F.runFrom limits data pos out s = ⟨.needsInput, pos, out, s⟩ := by
  unfold runFrom run
  simp only [hn]

theorem runFrom_error {e : ε} (hn : F.next s out data pos = .error e) :
    F.runFrom limits data pos out s = ⟨.error e, pos, out, s⟩ := by
  unfold runFrom run
  simp only [hn]

theorem runFrom_limit {element : Next σ} {pos' : Nat} {l : Limit} {n : Nat}
    (hn : F.next s out data pos = .ok element pos')
    (hl : limits.exceeded ((pos' + 7) / 8) (out.size + element.piece.size) = some (l, n)) :
    F.runFrom limits data pos out s = ⟨.limit l, pos', (element.piece.take (n - out.size)).add out, s⟩ := by
  unfold runFrom run
  simp only [hn, hl]

theorem runFrom_last {p : Piece} {pos' : Nat} (hn : F.next s out data pos = .ok (.last p) pos')
    (hl : limits.exceeded ((pos' + 7) / 8) (out.size + p.size) = none) :
    F.runFrom limits data pos out s = ⟨.done, pos', p.add out, s⟩ := by
  unfold runFrom run
  simp only [hn, Next.piece, hl]

theorem runFrom_window {p : Piece} {s' : σ} {pos' : Nat} (hn : F.next s out data pos = .ok (.more p s') pos')
    (hl : limits.exceeded ((pos' + 7) / 8) (out.size + p.size) = none) (hw : limits.refuses (F.window s') = true) :
    F.runFrom limits data pos out s = ⟨.limit .window, pos', p.add out, s'⟩ := by
  unfold runFrom run
  simp only [hn, Next.piece, hl, hw, ite_true]

theorem runFrom_step (hF : F.Lawful) (hp : pos ≤ 8 * data.size) {p : Piece} {s' : σ} {pos' : Nat}
    (hn : F.next s out data pos = .ok (.more p s') pos')
    (hl : limits.exceeded ((pos' + 7) / 8) (out.size + p.size) = none) (hw : limits.refuses (F.window s') = false) :
    F.runFrom limits data pos out s = F.runFrom limits data pos' (p.add out) (F.settle s') := by
  unfold runFrom
  conv => lhs; unfold run
  simp only [hn, Next.piece, hl, hw, Bool.false_eq_true, ite_false]
  exact run_fuel hF limits data _ _ pos' _ _ ((hF.steady s out).inside hp hn) (hF.budget hp hn) (Nat.lt_succ_self _)

end Element

/-! ### Whole runs -/

/-- A run goes forward and stays inside of the input. -/
theorem runFrom_pos (hF : F.Lawful) (limits : Limits) (data : ByteArray) {pos : Nat} (hp : pos ≤ 8 * data.size)
    (out : ByteArray) (s : σ) :
    pos ≤ (F.runFrom limits data pos out s).pos ∧ (F.runFrom limits data pos out s).pos ≤ 8 * data.size := by
  refine runFrom_induction hF limits data (P := fun pos out s => pos ≤ (F.runFrom limits data pos out s).pos ∧
    (F.runFrom limits data pos out s).pos ≤ 8 * data.size) (fun pos out s hp ih => ?_) hp out s
  have hs := hF.steady s out
  cases hn : F.next s out data pos with
  | needsInput => rw [runFrom_needsInput hn]; exact ⟨Nat.le_refl _, hp⟩
  | error e => rw [runFrom_error hn]; exact ⟨Nat.le_refl _, hp⟩
  | ok element pos' =>
    cases hl : limits.exceeded ((pos' + 7) / 8) (out.size + element.piece.size) with
    | some l => rw [runFrom_limit hn hl]; exact ⟨hs.forward hn, hs.inside hp hn⟩
    | none =>
      cases element with
      | last p => rw [runFrom_last hn hl]; exact ⟨hs.forward hn, hs.inside hp hn⟩
      | more p s' =>
        cases hw : limits.refuses (F.window s') with
        | true => rw [runFrom_window hn hl hw]; exact ⟨hs.forward hn, hs.inside hp hn⟩
        | false =>
          rw [runFrom_step hF hp hn hl hw]
          have := ih p s' pos' hn hl hw
          exact ⟨Nat.le_trans (hs.forward hn) this.1, this.2⟩

/-- What spec 062 FR2 asks of the bound on the elements of a run, which `runFrom` gives it: that it is never reached. A run
whose steps are used up ends as if it needed input (`Format.run`), and so this says that a run ends like that only where the
reader asks for more. -/
def HasSteps (F : Format σ ε) : Prop := ∀ limits data pos out s, pos ≤ 8 * data.size →
  let stop := F.runFrom limits data pos out s
  stop.why = .needsInput → F.next stop.state stop.out data stop.pos = .needsInput

/-- spec 062 FR2: a run never stops for want of steps. -/
theorem hasSteps (hF : F.Lawful) : F.HasSteps := by
  intro limits data pos out s hp
  refine runFrom_induction hF limits data (P := fun pos out s => (F.runFrom limits data pos out s).why = .needsInput →
    F.next (F.runFrom limits data pos out s).state (F.runFrom limits data pos out s).out data
      (F.runFrom limits data pos out s).pos = .needsInput) (fun pos out s hp ih => ?_) hp out s
  cases hn : F.next s out data pos with
  | needsInput => rw [runFrom_needsInput hn]; exact fun _ => hn
  | error e => rw [runFrom_error hn]; nofun
  | ok element pos' =>
    cases hl : limits.exceeded ((pos' + 7) / 8) (out.size + element.piece.size) with
    | some l => rw [runFrom_limit hn hl]; nofun
    | none =>
      cases element with
      | last p => rw [runFrom_last hn hl]; nofun
      | more p s' =>
        cases hw : limits.refuses (F.window s') with
        | true => rw [runFrom_window hn hl hw]; nofun
        | false => rw [runFrom_step hF hp hn hl hw]; exact ih p s' pos' hn hl hw

/-- A run that is done, or stopped by a limit, follows from the bytes before the position where it stops. -/
theorem runFrom_same (hF : F.Lawful) (limits : Limits) (data data' : ByteArray) {pos : Nat} (hp : pos ≤ 8 * data.size)
    (out : ByteArray) (s : σ) (hw : (F.runFrom limits data pos out s).why ≠ .needsInput)
    (he : ∀ e, (F.runFrom limits data pos out s).why ≠ .error e)
    (hd : Agree data data' (8 * (((F.runFrom limits data pos out s).pos + 7) / 8))) :
    F.runFrom limits data' pos out s = F.runFrom limits data pos out s := by
  refine runFrom_induction hF limits data (P := fun pos out s => (F.runFrom limits data pos out s).why ≠ .needsInput →
    (∀ e, (F.runFrom limits data pos out s).why ≠ .error e) →
    Agree data data' (8 * (((F.runFrom limits data pos out s).pos + 7) / 8)) →
    F.runFrom limits data' pos out s = F.runFrom limits data pos out s) (fun pos out s hp ih hw he hd => ?_) hp out s hw he hd
  have hp' : pos ≤ 8 * data'.size := by
    have := (runFrom_pos hF limits data hp out s).1
    have := hd.right
    omega
  have hs := hF.steady s out
  cases hn : F.next s out data pos with
  | needsInput => rw [runFrom_needsInput hn] at hw; exact absurd rfl hw
  | error e => rw [runFrom_error hn] at he; exact absurd rfl (he e)
  | ok element pos' =>
    cases hl : limits.exceeded ((pos' + 7) / 8) (out.size + element.piece.size) with
    | some l =>
      rw [runFrom_limit hn hl] at hd ⊢
      rw [runFrom_limit (hs.same hn hd) hl]
    | none =>
      cases element with
      | last p =>
        rw [runFrom_last hn hl] at hd ⊢
        rw [runFrom_last (hs.same hn hd) hl]
      | more p s' =>
        cases hr : limits.refuses (F.window s') with
        | true =>
          rw [runFrom_window hn hl hr] at hd ⊢
          rw [runFrom_window (hs.same hn hd) hl hr]
        | false =>
          rw [runFrom_step hF hp hn hl hr] at hw he hd ⊢
          have hf := (runFrom_pos hF limits data (hs.inside hp hn) (p.add out) (F.settle s')).1
          rw [runFrom_step hF hp' (hs.same hn (hd.mono (by omega))) hl hr]
          exact ih p s' pos' hn hl hr hw he hd

/-- Where a run that needed more input stops when it goes on with this one, and any other one where it stopped. -/
def _root_.Compression.Stop.goOn (F : Format σ ε) (limits : Limits) (data : ByteArray) (stop : Stop σ ε) : Stop σ ε :=
  match stop.why with
  | .needsInput => F.runFrom limits data stop.pos stop.out stop.state
  | _ => stop

/-- What a run does when more input follows: a run that needed input goes on where it stopped, and any other one ends as it
did. -/
theorem runFrom_more (hF : F.Lawful) (limits : Limits) (data data' : ByteArray) (hd : Agree data data' (8 * data.size))
    {pos : Nat} (hp : pos ≤ 8 * data.size) (out : ByteArray) (s : σ) :
    F.runFrom limits data' pos out s = (F.runFrom limits data pos out s).goOn F limits data' := by
  refine runFrom_induction hF limits data (P := fun pos out s => F.runFrom limits data' pos out s =
    (F.runFrom limits data pos out s).goOn F limits data') (fun pos out s hp ih => ?_) hp out s
  have hp' : pos ≤ 8 * data'.size := Nat.le_trans hp hd.right
  have hs := hF.steady s out
  cases hn : F.next s out data pos with
  | needsInput => rw [runFrom_needsInput hn]; rfl
  | error e => rw [runFrom_error hn, runFrom_error (hs.error hp hn hd)]; rfl
  | ok element pos' =>
    have hi := hs.inside hp hn
    have hn' := hs.same hn (hd.mono (by omega))
    cases hl : limits.exceeded ((pos' + 7) / 8) (out.size + element.piece.size) with
    | some l => rw [runFrom_limit hn hl, runFrom_limit hn' hl]; rfl
    | none =>
      cases element with
      | last p => rw [runFrom_last hn hl, runFrom_last hn' hl]; rfl
      | more p s' =>
        cases hw : limits.refuses (F.window s') with
        | true => rw [runFrom_window hn hl hw, runFrom_window hn' hl hw]; rfl
        | false =>
          rw [runFrom_step hF hp hn hl hw, runFrom_step hF hp' hn' hl hw]
          exact ih p s' pos' hn hl hw

end Format

end Compression
