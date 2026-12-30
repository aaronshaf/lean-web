import Compression.Decode

/-!
# The beginning of what a stream decodes to

Who asks for a stream may know how many bytes there is room for, as an image does. Then the bytes that follow in the input are
not looked at, and need not be right.
-/

namespace Compression

variable {σ ε : Type}

/-- An element with as much of its piece as `n` bytes have room for. -/
def Next.take (n : Nat) : Next σ → Next σ
  | more p s => .more (p.take n) s
  | last p => .last (p.take n)

/-- A format's streams as far as the first `n` bytes of their output. -/
@[inline] def Format.upTo (F : Format σ ε) (n : Nat) : Format σ ε where
  start := F.start
  next s out := if n ≤ out.size then pure (.last .nothing) else do
    let element ← F.next s out
    pure (element.take (n - out.size))
  settle := F.settle
  budget := F.budget
  window := F.window

/-! ## Pieces that are cut -/

namespace Piece

theorem take_all {p : Piece} {n : Nat} (h : p.size ≤ n) : p.take n = p := by
  cases p with
  | nothing => rfl
  | byte b => cases n with
    | zero => exact absurd h (Nat.not_succ_le_zero 0)
    | succ n => rfl
  | copy length distance => show copy (min n length) distance = _; rw [Nat.min_eq_right (show length ≤ n from h)]
  | bytes bs =>
    show bytes (bs.extract 0 n) = _
    rw [show n = max n bs.size from (Nat.max_eq_left h).symm, ByteArray.extract_zero_max_size]

theorem take_take (p : Piece) {m n : Nat} (h : m ≤ n) : (p.take n).take m = p.take m := by
  cases p with
  | nothing => rfl
  | byte b => cases m with
    | zero => cases n <;> rfl
    | succ m => cases n with
      | zero => exact absurd h (Nat.not_succ_le_zero m)
      | succ n => rfl
  | copy length distance => show copy (min m (min n length)) distance = _; rw [← Nat.min_assoc, Nat.min_eq_left h]; rfl
  | bytes bs =>
    show bytes ((bs.extract 0 n).extract 0 m) = _
    rw [ByteArray.extract_extract, Nat.zero_add, Nat.zero_add, Nat.min_eq_left h]
    rfl

/-- An output that goes on begins with what a cut piece adds. -/
theorem extract_take (p : Piece) (out more : ByteArray) {n : Nat} (h : out.size ≤ n) (h' : n ≤ out.size + p.size) :
    (p.add out ++ more).extract 0 n = (p.take (n - out.size)).add out := by
  obtain ⟨bs, hb⟩ := p.take_grows (n - out.size) out
  have hs : ((p.take (n - out.size)).add out).size = n := by rw [size_add, size_take]; omega
  rw [hb, ByteArray.append_assoc]
  generalize (p.take (n - out.size)).add out = begun at hs
  exact ByteArray.extract_append_eq_left hs.symm

end Piece

/-! ## Limits of a smaller output -/

/-- A smaller output that is over a limit too is over the same one. -/
theorem Limits.exceeded_less {l : Limits} {used size size' : Nat} {name : Limit} {n : Nat}
    (h : l.exceeded used size = some (name, n)) (hn : n < size') (hs : size' ≤ size) :
    l.exceeded used size' = some (name, n) := by
  obtain ⟨output, ratio, _⟩ := l
  unfold exceeded at h ⊢
  cases output <;> cases ratio <;> simp only [reduceCtorEq] at h ⊢
  all_goals (repeat' split at h) <;> simp_all <;> (repeat' split) <;> simp_all <;> omega

namespace Format

variable {F : Format σ ε}

theorem upTo_full {n : Nat} {s : σ} {out : ByteArray} (h : n ≤ out.size) (data : ByteArray) (pos : Nat) :
    (F.upTo n).next s out data pos = .ok (.last .nothing) pos := by
  show (if n ≤ out.size then _ else _ : Reader ε (Next σ)) data pos = _
  rw [ite_eq_left h]
  rfl

theorem upTo_next {n : Nat} {s : σ} {out : ByteArray} (h : ¬ n ≤ out.size) (data : ByteArray) (pos : Nat) :
    (F.upTo n).next s out data pos = match F.next s out data pos with
      | .ok element pos' => .ok (element.take (n - out.size)) pos'
      | .needsInput => .needsInput
      | .error e => .error e := by
  show (if n ≤ out.size then _ else _ : Reader ε (Next σ)) data pos = _
  rw [ite_eq_right h]
  show Reader.bind _ _ data pos = _
  unfold Reader.bind
  cases F.next s out data pos <;> rfl

/-- What a cut format reads next is what the whole one does. -/
theorem upTo_more {n : Nat} {s : σ} {out data : ByteArray} {pos : Nat} {p : Piece} {s' : σ} {pos' : Nat}
    (h : (F.upTo n).next s out data pos = .ok (.more p s') pos') : ∃ p', F.next s out data pos = .ok (.more p' s') pos' := by
  by_cases hn : n ≤ out.size
  · rw [upTo_full hn] at h; cases h
  · rw [upTo_next hn] at h
    cases hf : F.next s out data pos with
    | needsInput => rw [hf] at h; cases h
    | error e => rw [hf] at h; cases h
    | ok element _ =>
      rw [hf] at h
      cases element <;> cases h
      exact ⟨_, rfl⟩

theorem lawful_upTo (hF : F.Lawful) (n : Nat) : (F.upTo n).Lawful where
  steady s out := by
    show (if n ≤ out.size then _ else _ : Reader ε (Next σ)).Settled
    split
    · exact (Reader.steady_pure _).settled
    · exact Reader.settled_bind (hF.steady s out) fun _ => (Reader.steady_pure _).settled
  budget hp h := by
    obtain ⟨p', h⟩ := upTo_more h
    exact hF.budget hp h

/-- The run of a cut format beside the one of the whole format, from an output that fits, when streams do not say their window. -/
theorem runFrom_upTo (hF : F.Lawful) (hw : ∀ s, F.window s = 0) (limits : Limits) (data : ByteArray) (n : Nat) {pos : Nat}
    (hp : pos ≤ 8 * data.size) (out : ByteArray) (s : σ) (ho : out.size ≤ n) (ha : limits.Allows ((pos + 7) / 8) out.size) :
    ((F.runFrom limits data pos out s).out.size < n →
      (F.upTo n).runFrom limits data pos out s = F.runFrom limits data pos out s) ∧
    (n ≤ (F.runFrom limits data pos out s).out.size → ((F.upTo n).runFrom limits data pos out s).why = .done ∧
      ((F.upTo n).runFrom limits data pos out s).out = (F.runFrom limits data pos out s).out.extract 0 n) := by
  have hG := lawful_upTo hF n
  have free (s : σ) : limits.refuses (F.window s) = false := (congrArg limits.refuses (hw s)).trans limits.refuses_zero
  -- When there is no room left, the run is done.
  have full {pos : Nat} {out : ByteArray} (s : σ) (ho : out.size = n) (ha : limits.Allows ((pos + 7) / 8) out.size) :
      (F.upTo n).runFrom limits data pos out s = ⟨.done, pos, out, s⟩ :=
    runFrom_last (upTo_full (by omega) data pos) (Limits.exceeded_none.2 ha)
  refine runFrom_induction hF limits data (P := fun pos out s => out.size ≤ n → limits.Allows ((pos + 7) / 8) out.size →
    ((F.runFrom limits data pos out s).out.size < n →
      (F.upTo n).runFrom limits data pos out s = F.runFrom limits data pos out s) ∧
    (n ≤ (F.runFrom limits data pos out s).out.size → ((F.upTo n).runFrom limits data pos out s).why = .done ∧
      ((F.upTo n).runFrom limits data pos out s).out = (F.runFrom limits data pos out s).out.extract 0 n))
    (fun pos out s hp ih ho ha => ?_) hp out s ho ha
  by_cases hn : n ≤ out.size
  · have ho : out.size = n := by omega
    obtain ⟨bs, hb⟩ := runFrom_grows hF limits data hp out s
    rw [full s ho ha]
    refine ⟨fun h => ?_, fun _ => ⟨rfl, ?_⟩⟩
    · rw [hb, ByteArray.size_append] at h; omega
    · rw [hb, ← ho]; exact (ByteArray.extract_append_eq_left rfl).symm
  have hG' := upTo_next (F := F) (s := s) hn data pos
  cases hf : F.next s out data pos with
  | needsInput =>
    rw [hf] at hG'
    rw [runFrom_needsInput hf, runFrom_needsInput hG']
    exact ⟨fun _ => rfl, fun h => absurd h hn⟩
  | error e =>
    rw [hf] at hG'
    rw [runFrom_error hf, runFrom_error hG']
    exact ⟨fun _ => rfl, fun h => absurd h hn⟩
  | ok element pos' =>
    rw [hf] at hG'
    have hle := (hF.steady s out).forward hf
    have hu : (pos + 7) / 8 ≤ (pos' + 7) / 8 := by omega
    have hsize : (element.take (n - out.size)).piece = element.piece.take (n - out.size) := by cases element <;> rfl
    have hcut : out.size + (element.take (n - out.size)).piece.size ≤ out.size + element.piece.size := by
      rw [hsize, Piece.size_take]; omega
    cases hl : limits.exceeded ((pos' + 7) / 8) (out.size + element.piece.size) with
    | some l =>
      obtain ⟨l, m⟩ := l
      obtain ⟨hm, hlt⟩ := Limits.exceeded_some hl
      -- The output is as long as the limit allows.
      have hom : out.size ≤ m := by
        have := ha.mono hu (Nat.le_refl _)
        rcases Nat.lt_or_ge m out.size with h | h
        · have := (Limits.exceeded_less hl h (Nat.le_add_right _ _)).symm.trans (Limits.exceeded_none.2 this)
          cases this
        · exact h
      rw [runFrom_limit hf hl]
      have hs : ((element.piece.take (m - out.size)).add out).size = m := by rw [Piece.size_add, Piece.size_take]; omega
      rw [hs]
      rcases Nat.lt_or_ge m n with h | h
      · have hl' := Limits.exceeded_less hl (size' := out.size + (element.take (n - out.size)).piece.size)
          (by rw [hsize, Piece.size_take]; omega) hcut
        rw [runFrom_limit hG' hl', hsize, Piece.take_take _ (by omega)]
        exact ⟨fun _ => rfl, fun h' => absurd h' (by omega)⟩
      · refine ⟨fun h' => absurd h' (by omega), fun _ => ?_⟩
        have htotal : out.size + (element.take (n - out.size)).piece.size = n := by rw [hsize, Piece.size_take]; omega
        have hn' : limits.Allows ((pos' + 7) / 8) n := hm.mono (Nat.le_refl _) h
        have hl' := Limits.exceeded_none.2 (htotal.symm ▸ hn')
        have he : ((element.piece.take (m - out.size)).add out).extract 0 n = (element.piece.take (n - out.size)).add out := by
          have := Piece.extract_take (element.piece.take (m - out.size)) out .empty ho (by rw [Piece.size_take]; omega)
          rw [ByteArray.append_empty, Piece.take_take _ (by omega)] at this
          exact this
        rw [he]
        cases element with
        | last p => rw [runFrom_last hG' hl']; exact ⟨rfl, rfl⟩
        | more p s' =>
          have htotal : ((p.take (n - out.size)).add out).size = n := (Piece.size_add _ _).trans htotal
          rw [runFrom_step hG hp hG' hl' (free _), full _ htotal (htotal.symm ▸ hn')]
          exact ⟨rfl, rfl⟩
    | none =>
      have hall := Limits.exceeded_none.1 hl
      have hl' := Limits.exceeded_none.2 (hall.mono (Nat.le_refl _) hcut)
      cases element with
      | last p =>
        rw [runFrom_last hf hl, runFrom_last hG' hl']
        refine ⟨fun h => ?_, fun h => ⟨rfl, ?_⟩⟩
        · rw [Piece.size_add] at h
          rw [Piece.take_all (by omega)]
        · rw [Piece.size_add] at h
          have := Piece.extract_take p out .empty ho h
          rw [ByteArray.append_empty] at this
          exact this.symm
      | more p s' =>
        rw [runFrom_step hF hp hf hl (free _)]
        rcases Nat.lt_or_ge n (out.size + p.size) with h | h
        · -- The piece has more than there is room for.
          have htotal : out.size + (p.take (n - out.size)).size = n := by rw [Piece.size_take]; omega
          obtain ⟨bs, hb⟩ := runFrom_grows hF limits data ((hF.steady s out).inside hp hf) (p.add out) (F.settle s')
          have hall' : limits.Allows ((pos' + 7) / 8) ((p.take (n - out.size)).add out).size := by
            rw [Piece.size_add]; exact hall.mono (Nat.le_refl _) hcut
          rw [runFrom_step hG hp hG' hl' (free _), full _ (by rw [Piece.size_add]; exact htotal) hall', hb]
          refine ⟨fun h' => ?_, fun _ => ⟨rfl, (Piece.extract_take p out bs ho (by omega)).symm⟩⟩
          rw [ByteArray.size_append, Piece.size_add] at h'
          omega
        · have hG' : (F.upTo n).next s out data pos = .ok (.more p s') pos' := by
            rw [hG']
            show Read.ok (Next.more (p.take _) s') pos' = _
            rw [Piece.take_all (by omega)]
          rw [runFrom_step hG hp hG' hl (free _)]
          exact ih p s' pos' hf hl (free _) (by rw [Piece.size_add]; exact h) (by rw [Piece.size_add]; exact hall)

/-- What it means that `part` is the beginning of `all`, as far as `n` bytes: when there are as many it has them and is done,
and when there are fewer it is the same in everything. -/
def IsUpTo (n : Nat) (part all : Decoded ε) : Prop :=
  (all.output.size < n → part = all) ∧ (n ≤ all.output.size → part.ended = .done ∧ part.output = all.output.extract 0 n)

theorem decode_upTo (hF : F.Lawful) (hw : ∀ s, F.window s = 0) (data : ByteArray) (limits : Limits) (n : Nat) :
    IsUpTo n ((F.upTo n).decode data limits) (F.decode data limits) := by
  have ⟨less, more⟩ := runFrom_upTo hF hw limits data n (Nat.zero_le _) .empty F.start (Nat.zero_le _)
    ⟨fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _⟩
  refine ⟨fun h => ?_, more⟩
  exact congrArg (fun stop : Stop σ ε => (⟨stop.out, (stop.pos + 7) / 8, stop.why⟩ : Decoded ε)) (less h)

/-- A cut format reads the same in states in which the whole one does. -/
theorem same_upTo {τ : Type} {G : Format τ ε} {R : σ → τ → Prop} {s : σ} {t : τ} {out data : ByteArray} {pos : Nat}
    (h : Same R (F.next s out data pos) (G.next t out data pos)) (n : Nat) :
    Same R ((F.upTo n).next s out data pos) ((G.upTo n).next t out data pos) := by
  by_cases hn : n ≤ out.size
  · rw [upTo_full hn, upTo_full hn]
    exact .last _ _
  · rw [upTo_next hn, upTo_next hn]
    generalize F.next s out data pos = r at h
    generalize G.next t out data pos = r' at h
    cases h with
    | needsInput => exact .needsInput
    | error e => exact .error e
    | last p pos => exact .last _ _
    | more h => exact .more h

end Format

end Compression
