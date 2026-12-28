import Compression.Output

/-!
# What holds of every decoder

For a format whose readers are steady and whose elements come to an end (`Format.Lawful`), whatever the input is:

* a stream that is decoded is exactly the bytes that are used: what follows changes nothing, and fewer bytes are no stream
  (spec 062 FR4);
* when more input follows, a decoder can go on from where it stopped, and the output only grows;
* the output stays inside of the limits, and is what the stream says as far as it goes (spec 062 FR2).
-/

namespace Compression

variable {σ ε : Type}

/-! ## Inputs that begin with the same bytes -/

theorem agree_of_extract {data data' : ByteArray} {n : Nat} (hn : n ≤ data.size)
    (h : data'.extract 0 n = data.extract 0 n) : Agree data data' (8 * n) := by
  have hs : n ≤ data'.size := by
    have := congrArg ByteArray.size h
    rw [ByteArray.size_extract, ByteArray.size_extract] at this
    omega
  refine ⟨by omega, by omega, fun i hi => ?_⟩
  have hi : i / 8 < n := by omega
  have get (a : ByteArray) (ha : n ≤ a.size) : a[i / 8]! = (a.extract 0 n)[i / 8]! := by
    have he : i / 8 < (a.extract 0 n).size := by rw [ByteArray.size_extract]; omega
    rw [getElem!_pos a (i / 8) (by omega), getElem!_pos (a.extract 0 n) (i / 8) he, ByteArray.getElem_extract]
    simp only [Nat.zero_add]
  rw [bit_eq, bit_eq, get data hn, get data' hs, h]

namespace Format

variable {F : Format σ ε}

/-! ## Runs -/

/-- A run changes nothing of the output that it starts with. -/
theorem runFrom_grows (hF : F.Lawful) (limits : Limits) (data : ByteArray) {pos : Nat} (hp : pos ≤ 8 * data.size)
    (out : ByteArray) (s : σ) : ∃ bs, (F.runFrom limits data pos out s).out = out ++ bs := by
  refine runFrom_induction hF limits data (P := fun pos out s => ∃ bs, (F.runFrom limits data pos out s).out = out ++ bs)
    (fun pos out s hp ih => ?_) hp out s
  have same : ∃ bs, out = out ++ bs := ⟨.empty, ByteArray.append_empty.symm⟩
  cases hn : F.next s out data pos with
  | needsInput => rw [runFrom_needsInput hn]; exact same
  | error e => rw [runFrom_error hn]; exact same
  | ok element pos' =>
    cases hl : limits.exceeded ((pos' + 7) / 8) (out.size + element.piece.size) with
    | some l => rw [runFrom_limit hn hl]; exact Piece.grows _ _
    | none =>
      cases element with
      | last p => rw [runFrom_last hn hl]; exact Piece.grows _ _
      | over l => rw [runFrom_over hn hl]; exact same
      | more p s' =>
        rw [runFrom_step hF hp hn hl]
        obtain ⟨bs, h⟩ := ih p s' pos' hn hl
        obtain ⟨bs', h'⟩ := p.grows out
        exact ⟨bs' ++ bs, by rw [h, h', ByteArray.append_assoc]⟩

/-- A run keeps to its limits when it starts inside of them. -/
theorem runFrom_allows (hF : F.Lawful) (limits : Limits) (data : ByteArray) {pos : Nat} (hp : pos ≤ 8 * data.size)
    (out : ByteArray) (s : σ) (ha : limits.Allows ((pos + 7) / 8) out.size) :
    limits.Allows (((F.runFrom limits data pos out s).pos + 7) / 8) (F.runFrom limits data pos out s).out.size := by
  refine runFrom_induction hF limits data (P := fun pos out s => limits.Allows ((pos + 7) / 8) out.size →
    limits.Allows (((F.runFrom limits data pos out s).pos + 7) / 8) (F.runFrom limits data pos out s).out.size)
    (fun pos out s hp ih ha => ?_) hp out s ha
  cases hn : F.next s out data pos with
  | needsInput => rw [runFrom_needsInput hn]; exact ha
  | error e => rw [runFrom_error hn]; exact ha
  | ok element pos' =>
    cases hl : limits.exceeded ((pos' + 7) / 8) (out.size + element.piece.size) with
    | some l =>
      obtain ⟨l, n⟩ := l
      rw [runFrom_limit hn hl]
      have he := Limits.exceeded_some hl
      simp only [Piece.size_add, Piece.size_take]
      rcases Nat.le_total out.size n with h | h
      · rw [show out.size + min (n - out.size) element.piece.size = n by omega]
        exact he.1
      · rw [show out.size + min (n - out.size) element.piece.size = out.size by omega]
        have hf := (hF.steady s out).forward hn
        exact ⟨ha.1, fun r hr => Nat.le_trans (ha.2 r hr) (Nat.mul_le_mul_left r (by omega))⟩
    | none =>
      have within := Limits.exceeded_none.1 hl
      cases element with
      | last p => rw [runFrom_last hn hl]; simp only [Piece.size_add]; exact within
      | over l => rw [runFrom_over hn hl]; exact within
      | more p s' =>
        rw [runFrom_step hF hp hn hl]
        exact ih p s' pos' hn hl (by rw [Piece.size_add]; exact within)

theorem exceeded_unlimited (used size : Nat) : ({} : Limits).exceeded used size = none := rfl

/-- Limits only cut the output short. -/
theorem runFrom_cut (hF : F.Lawful) (limits : Limits) (data : ByteArray) {pos : Nat} (hp : pos ≤ 8 * data.size)
    (out : ByteArray) (s : σ) :
    (∃ bs, (F.runFrom {} data pos out s).out = (F.runFrom limits data pos out s).out ++ bs) ∧
    ((∀ l, (F.runFrom limits data pos out s).why ≠ .limit l) →
      F.runFrom {} data pos out s = F.runFrom limits data pos out s) := by
  refine runFrom_induction hF limits data (P := fun pos out s =>
    (∃ bs, (F.runFrom {} data pos out s).out = (F.runFrom limits data pos out s).out ++ bs) ∧
    ((∀ l, (F.runFrom limits data pos out s).why ≠ .limit l) →
      F.runFrom {} data pos out s = F.runFrom limits data pos out s)) (fun pos out s hp ih => ?_) hp out s
  have same (out : ByteArray) : ∃ bs, out = out ++ bs := ⟨.empty, ByteArray.append_empty.symm⟩
  cases hn : F.next s out data pos with
  | needsInput => rw [runFrom_needsInput hn, runFrom_needsInput hn]; exact ⟨same _, fun _ => rfl⟩
  | error e => rw [runFrom_error hn, runFrom_error hn]; exact ⟨same _, fun _ => rfl⟩
  | ok element pos' =>
    cases hl : limits.exceeded ((pos' + 7) / 8) (out.size + element.piece.size) with
    | some l =>
      rw [runFrom_limit hn hl]
      refine ⟨?_, fun h => absurd rfl (h l.1)⟩
      obtain ⟨bs', h'⟩ := element.piece.take_grows (l.2 - out.size) out
      cases element with
      | last p => rw [runFrom_last hn (exceeded_unlimited _ _)]; exact ⟨bs', h'⟩
      | over l => rw [runFrom_over hn (exceeded_unlimited _ _)]; exact ⟨bs', h'⟩
      | more p s' =>
        rw [runFrom_step hF hp hn (exceeded_unlimited _ _)]
        obtain ⟨bs, h⟩ := runFrom_grows hF {} data ((hF.steady s out).inside hp hn) (p.add out) (F.settle s')
        exact ⟨bs' ++ bs, by rw [h, show p.add out = _ from h', ByteArray.append_assoc]⟩
    | none =>
      cases element with
      | last p =>
        rw [runFrom_last hn hl, runFrom_last hn (exceeded_unlimited _ _)]
        exact ⟨same _, fun _ => rfl⟩
      | over l =>
        rw [runFrom_over hn hl, runFrom_over hn (exceeded_unlimited _ _)]
        exact ⟨same _, fun _ => rfl⟩
      | more p s' =>
        rw [runFrom_step hF hp hn hl, runFrom_step hF hp hn (exceeded_unlimited _ _)]
        exact ih p s' pos' hn hl

/-! ## Decoding -/

/-- What is used is part of the input. -/
theorem decode_used (hF : F.Lawful) (data : ByteArray) (limits : Limits) : (F.decode data limits).used ≤ data.size := by
  have := (runFrom_pos hF limits data (Nat.zero_le _) .empty F.start).2
  show ((F.runFrom limits data 0 .empty F.start).pos + 7) / 8 ≤ data.size
  omega

/-- spec 062 FR4: whatever has the bytes of a stream at its beginning decodes to the same: a decoder depends on the bytes that it
uses and on no others. -/
theorem decode_same (hF : F.Lawful) {data data' : ByteArray} {limits : Limits} (hd : (F.decode data limits).ended = .done)
    (h : data'.extract 0 (F.decode data limits).used = data.extract 0 (F.decode data limits).used) :
    F.decode data' limits = F.decode data limits := by
  replace hd : (F.runFrom limits data 0 .empty F.start).why = .done := hd
  have ha := agree_of_extract (decode_used hF data limits) h
  have := runFrom_same hF limits data data' (Nat.zero_le _) .empty F.start (by rw [hd]; nofun) (by rw [hd]; nofun) ha
  unfold decode
  rw [this]

/-- spec 062 FR4: what follows a stream changes nothing. -/
theorem decode_append (hF : F.Lawful) {data : ByteArray} {limits : Limits} (hd : (F.decode data limits).ended = .done)
    (more : ByteArray) : F.decode (data ++ more) limits = F.decode data limits := by
  refine decode_same hF hd ?_
  have := decode_used hF data limits
  rw [ByteArray.extract_append, show (F.decode data limits).used - data.size = 0 by omega, Nat.zero_sub,
    ByteArray.extract_same, ByteArray.append_empty]

/-- spec 062 FR4: the bytes that are used are a stream by themselves, with the same output. -/
theorem decode_extract (hF : F.Lawful) {data : ByteArray} {limits : Limits} (hd : (F.decode data limits).ended = .done) :
    F.decode (data.extract 0 (F.decode data limits).used) limits = F.decode data limits := by
  refine decode_same hF hd ?_
  rw [ByteArray.extract_extract, Nat.zero_add, Nat.zero_add, Nat.min_self]

/-- When the input is only the beginning of another one, a decoder can go on from where it stopped. -/
theorem decode_more (hF : F.Lawful) (data more : ByteArray) (limits : Limits) :
    F.runFrom limits (data ++ more) 0 .empty F.start =
      (F.runFrom limits data 0 .empty F.start).goOn F limits (data ++ more) := by
  refine runFrom_more hF limits data (data ++ more) (agree_of_extract (Nat.le_refl _) ?_) (Nat.zero_le _) .empty F.start
  rw [ByteArray.extract_append, Nat.sub_self, Nat.zero_sub, ByteArray.extract_same, ByteArray.append_empty]

/-- spec 062 FR4: fewer bytes than those of a stream are no stream: the decoder needs more input. -/
theorem decode_needsInput (hF : F.Lawful) {data : ByteArray} {limits : Limits} (hd : (F.decode data limits).ended = .done)
    {n : Nat} (hn : n < (F.decode data limits).used) : (F.decode (data.extract 0 n) limits).ended = .needsInput := by
  replace hd : (F.runFrom limits data 0 .empty F.start).why = .done := hd
  replace hn : n < ((F.runFrom limits data 0 .empty F.start).pos + 7) / 8 := hn
  have hs := decode_used hF data limits
  replace hs : ((F.runFrom limits data 0 .empty F.start).pos + 7) / 8 ≤ data.size := hs
  have hsize : (data.extract 0 n).size = n := by rw [ByteArray.size_extract]; omega
  have hm := decode_more hF (data.extract 0 n) (data.extract n data.size) limits
  rw [ByteArray.extract_append_extract, Nat.zero_min, ByteArray.extract_zero_max_size] at hm
  show (F.runFrom limits (data.extract 0 n) 0 .empty F.start).why = .needsInput
  have hp := (runFrom_pos hF limits (data.extract 0 n) (Nat.zero_le _) .empty F.start).2
  rw [hsize] at hp
  cases hw : (F.runFrom limits (data.extract 0 n) 0 .empty F.start).why with
  | needsInput => rfl
  | done | error | limit =>
    unfold Stop.goOn at hm
    rw [hw] at hm
    simp only at hm
    rw [hm] at hn
    omega

/-- The output for the beginning of an input is the beginning of its output. -/
theorem decode_grows (hF : F.Lawful) (data more : ByteArray) (limits : Limits) :
    ∃ bs, (F.decode (data ++ more) limits).output = (F.decode data limits).output ++ bs := by
  show ∃ bs, (F.runFrom limits (data ++ more) 0 .empty F.start).out = (F.runFrom limits data 0 .empty F.start).out ++ bs
  rw [decode_more hF]
  unfold Stop.goOn
  split
  · refine runFrom_grows hF limits _ ?_ _ _
    have := (runFrom_pos hF limits data (Nat.zero_le _) .empty F.start).2
    rw [ByteArray.size_append]
    omega
  · exact ⟨.empty, ByteArray.append_empty.symm⟩

/-- spec 062 FR2: the output of a run with limits is inside of them. -/
theorem decode_allows (hF : F.Lawful) (data : ByteArray) (limits : Limits) :
    limits.Allows (F.decode data limits).used (F.decode data limits).output.size :=
  runFrom_allows hF limits data (Nat.zero_le _) .empty F.start ⟨fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _⟩

/-- spec 062 FR2: the output of a run with limits is the beginning of what the stream says. -/
theorem decode_cut (hF : F.Lawful) (data : ByteArray) (limits : Limits) :
    ∃ bs, (F.decode data).output = (F.decode data limits).output ++ bs :=
  (runFrom_cut hF limits data (Nat.zero_le _) .empty F.start).1

/-- A format that holds its streams to a limit of its own (`Next.over`) decodes as the one that does not, unless the limit stops
the run. -/
theorem decode_over {G : Format σ ε} (hF : F.Lawful) (hG : G.Lawful) (hs : F.start = G.start) (hw : F.settle = G.settle)
    (hn : ∀ s out data pos, F.next s out data pos = G.next s out data pos ∨
      ∃ l pos', F.next s out data pos = .ok (.over l) pos')
    {data : ByteArray} {limits : Limits} (h : ∀ l, (F.decode data limits).ended ≠ .limit l) :
    G.decode data limits = F.decode data limits := by
  have key : ∀ {pos : Nat} (hp : pos ≤ 8 * data.size) (out : ByteArray) (s : σ),
      (∀ l, (F.runFrom limits data pos out s).why ≠ .limit l) →
      G.runFrom limits data pos out s = F.runFrom limits data pos out s := by
    intro pos hp out s
    refine runFrom_induction hF limits data (P := fun pos out s =>
      (∀ l, (F.runFrom limits data pos out s).why ≠ .limit l) →
      G.runFrom limits data pos out s = F.runFrom limits data pos out s) (fun pos out s hp ih h => ?_) hp out s
    rcases hn s out data pos with he | ⟨l, pos', he⟩
    · cases hf : F.next s out data pos with
      | needsInput => rw [runFrom_needsInput hf, runFrom_needsInput (he ▸ hf)]
      | error e => rw [runFrom_error hf, runFrom_error (he ▸ hf)]
      | ok element pos' =>
        cases hl : limits.exceeded ((pos' + 7) / 8) (out.size + element.piece.size) with
        | some l => rw [runFrom_limit hf hl, runFrom_limit (he ▸ hf) hl]
        | none =>
          cases element with
          | last p => exact (runFrom_last (he ▸ hf) hl).trans (runFrom_last hf hl).symm
          | over l => exact (runFrom_over (he ▸ hf) hl).trans (runFrom_over hf hl).symm
          | more p s' =>
            rw [runFrom_step hF hp hf hl] at h ⊢
            rw [runFrom_step hG hp (he ▸ hf) hl, ← hw]
            exact ih p s' pos' hf hl h
    · cases hl : limits.exceeded ((pos' + 7) / 8) out.size with
      | some l' => rw [runFrom_limit he hl] at h; exact absurd rfl (h _)
      | none => rw [runFrom_over he hl] at h; exact absurd rfl (h _)
  unfold decode
  rw [← hs, key (Nat.zero_le _) .empty F.start h]

/-- An error that no element is in the states that a run can get to is not how the run ends. -/
theorem decode_ne_error (hF : F.Lawful) {I : σ → Prop} {e : ε} (start : I F.start)
    (step : ∀ s out data pos, I s → F.next s out data pos ≠ .error e ∧
      ∀ p s' pos', F.next s out data pos = .ok (.more p s') pos' → I (F.settle s'))
    (data : ByteArray) (limits : Limits) : (F.decode data limits).ended ≠ .error e := by
  show (F.runFrom limits data 0 .empty F.start).why ≠ .error e
  refine runFrom_induction hF limits data (P := fun pos out s => I s → (F.runFrom limits data pos out s).why ≠ .error e)
    (fun pos out s hp ih hi => ?_) (Nat.zero_le _) .empty F.start start
  obtain ⟨hne, hi'⟩ := step s out data pos hi
  cases hn : F.next s out data pos with
  | needsInput => rw [runFrom_needsInput hn]; nofun
  | error e' => rw [runFrom_error hn]; intro h; cases h; exact hne hn
  | ok element pos' =>
    cases hl : limits.exceeded ((pos' + 7) / 8) (out.size + element.piece.size) with
    | some l => rw [runFrom_limit hn hl]; nofun
    | none =>
      cases element with
      | last p => rw [runFrom_last hn hl]; nofun
      | over l => rw [runFrom_over hn hl]; nofun
      | more p s' => rw [runFrom_step hF hp hn hl]; exact ih p s' pos' hn hl (hi' p s' pos' hn)

/-- The same element, after which the states belong together. -/
inductive Same {τ : Type} (R : σ → τ → Prop) : Read ε (Next σ) → Read ε (Next τ) → Prop where
  | needsInput : Same R .needsInput .needsInput
  | error (e : ε) : Same R (.error e) (.error e)
  | last (p : Piece) (pos : Nat) : Same R (.ok (.last p) pos) (.ok (.last p) pos)
  | over (l : Limit) (pos : Nat) : Same R (.ok (.over l) pos) (.ok (.over l) pos)
  | more {p : Piece} {s : σ} {t : τ} {pos : Nat} (h : R s t) : Same R (.ok (.more p s) pos) (.ok (.more p t) pos)

/-- Two formats decode to the same when they read the same elements in states that belong together. -/
theorem decode_simulation {τ : Type} {G : Format τ ε} (hF : F.Lawful) (hG : G.Lawful) {R : σ → τ → Prop}
    (start : R F.start G.start) (step : ∀ s t out data pos, R s t →
      Same (fun s t => R (F.settle s) (G.settle t)) (F.next s out data pos) (G.next t out data pos))
    (data : ByteArray) (limits : Limits) : F.decode data limits = G.decode data limits := by
  have key : ∀ (t : τ), R F.start t →
      (F.runFrom limits data 0 .empty F.start).out = (G.runFrom limits data 0 .empty t).out ∧
      (F.runFrom limits data 0 .empty F.start).pos = (G.runFrom limits data 0 .empty t).pos ∧
      (F.runFrom limits data 0 .empty F.start).why = (G.runFrom limits data 0 .empty t).why := by
    refine runFrom_induction hF limits data (P := fun pos out s => ∀ t, R s t →
      (F.runFrom limits data pos out s).out = (G.runFrom limits data pos out t).out ∧
      (F.runFrom limits data pos out s).pos = (G.runFrom limits data pos out t).pos ∧
      (F.runFrom limits data pos out s).why = (G.runFrom limits data pos out t).why)
      (fun pos out s hp ih t hr => ?_) (Nat.zero_le _) .empty F.start
    generalize hn : F.next s out data pos = r
    generalize hm : G.next t out data pos = r'
    have := step s t out data pos hr
    rw [hn, hm] at this
    cases this with
    | needsInput => rw [runFrom_needsInput hn, runFrom_needsInput hm]; exact ⟨rfl, rfl, rfl⟩
    | error e => rw [runFrom_error hn, runFrom_error hm]; exact ⟨rfl, rfl, rfl⟩
    | last p pos' =>
      cases hl : limits.exceeded ((pos' + 7) / 8) (out.size + p.size) with
      | some l => rw [runFrom_limit hn hl, runFrom_limit hm hl]; exact ⟨rfl, rfl, rfl⟩
      | none => rw [runFrom_last hn hl, runFrom_last hm hl]; exact ⟨rfl, rfl, rfl⟩
    | over l pos' =>
      cases hl : limits.exceeded ((pos' + 7) / 8) out.size with
      | some l' => rw [runFrom_limit hn hl, runFrom_limit hm hl]; exact ⟨rfl, rfl, rfl⟩
      | none => rw [runFrom_over hn hl, runFrom_over hm hl]; exact ⟨rfl, rfl, rfl⟩
    | @more p s' t' pos' h =>
      cases hl : limits.exceeded ((pos' + 7) / 8) (out.size + p.size) with
      | some l => rw [runFrom_limit hn hl, runFrom_limit hm hl]; exact ⟨rfl, rfl, rfl⟩
      | none => rw [runFrom_step hF hp hn hl, runFrom_step hG hp hm hl]; exact ih p s' pos' hn hl _ h
  obtain ⟨h1, h2, h3⟩ := key G.start start
  unfold decode
  simp only [h1, h2, h3]

/-- spec 062 FR2: limits change nothing unless they stop the run. -/
theorem decode_unlimited (hF : F.Lawful) {data : ByteArray} {limits : Limits}
    (h : ∀ l, (F.decode data limits).ended ≠ .limit l) : F.decode data = F.decode data limits := by
  unfold decode
  rw [(runFrom_cut hF limits data (Nat.zero_le _) .empty F.start).2 h]

end Format

end Compression
