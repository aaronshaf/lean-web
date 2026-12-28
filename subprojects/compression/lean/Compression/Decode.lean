import Compression.Output

/-!
# What holds of every decoder

For a format whose readers are steady and whose elements come to an end (`Format.Lawful`), whatever the input is:

* a decoder is `Faithful` to its streams, or `FaithfulToFiles` (spec 062 FR4): what is decoded is exactly the bytes that are used,
  an error stays one whatever follows, and when more input follows, a decoder can go on from where it stopped;
* and it `Obeys` its limits (spec 062 FR2): each stops a stream that says or asks for more, and no other one.
-/

namespace Compression

variable {σ ε : Type}

/-- Whether a run has come to an end where nothing is wrong and nothing is missing: the stream is complete, or a limit stops
it. -/
def End.isSettled : End ε → Bool
  | done | limit _ => true
  | needsInput | error _ => false

/-- What spec 062 FR4 asks of a decoder, whatever the input is. That it goes on from where it stopped is a matter of its format
(`Format.decode_more`). `Compression.WrongTest` has decoders that differ from a right one in one thing each, and are none of
these.

It does not say that there are streams: a decoder that refuses every input is faithful too. What the ones here decode to is held
to the texts by their tests, and to other decoders by the suites. Nor does it say how much is used when a run needs more input
or finds an error, only that it is no more than there is (`Decoded.used`). -/
structure Faithful (limits : Limits) (decode : ByteArray → Decoded ε) : Prop where
  /-- A stream is exactly the bytes that are used, and so is what a limit stops: whatever has the same bytes at its beginning
  decodes to the same, -/
  same : ∀ {data data'}, (decode data).ended.isSettled → data'.extract 0 (decode data).used = data.extract 0 (decode data).used →
    decode data' = decode data
  /-- and fewer of them ask for more, however it ends. -/
  fewer : ∀ {data n}, n < (decode data).used → (decode (data.extract 0 n)).ended = .needsInput
  /-- An input that is refused is refused whatever follows it, with the same error. -/
  refused : ∀ {data more e}, (decode data).ended = .error e → decode (data ++ more) = decode data
  /-- The output for the beginning of an input is the beginning of its output, -/
  grows : ∀ data more, ∃ bs, (decode (data ++ more)).output = (decode data).output ++ bs
  /-- and inside of the limits. -/
  allows : ∀ data, limits.Allows (decode data).used (decode data).output.size
  /-- What is used is a part of the input. -/
  used : ∀ data, (decode data).used ≤ data.size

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
      | more p s' =>
        cases hw : limits.refuses (F.window s') with
        | true => rw [runFrom_window hn hl hw]; exact Piece.grows _ _
        | false =>
          rw [runFrom_step hF hp hn hl hw]
          obtain ⟨bs, h⟩ := ih p s' pos' hn hl hw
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
      | more p s' =>
        have within : limits.Allows ((pos' + 7) / 8) (p.add out).size := by rw [Piece.size_add]; exact within
        cases hw : limits.refuses (F.window s') with
        | true => rw [runFrom_window hn hl hw]; exact within
        | false => rw [runFrom_step hF hp hn hl hw]; exact ih p s' pos' hn hl hw within

theorem exceeded_unlimited (used size : Nat) : ({} : Limits).exceeded used size = none := rfl

theorem refuses_unlimited (size : Nat) : ({} : Limits).refuses size = false := rfl

/-- How a run ends that is held to limits, beside the same run without any. -/
def EndsAtLimits (F : Format σ ε) (limits : Limits) (data : ByteArray) (held all : Stop σ ε) : Prop :=
  match held.why with
  /- A limit of the output stops a run when there is as much as it allows, and the stream says more. -/
  | .limit .output => limits.output = some held.out.size ∧ held.out.size < all.out.size
  | .limit .ratio => ∃ r, limits.ratio = some r ∧ held.out.size = r * ((held.pos + 7) / 8) ∧ held.out.size < all.out.size
  /- The one of the window stops it in a state that asks for more, from where the run without limits goes on. -/
  | .limit .window => ∃ n, limits.window = some n ∧ n < F.window held.state ∧
      all = F.runFrom {} data held.pos held.out (F.settle held.state)
  /- And limits change nothing else. -/
  | _ => all = held

/-- Limits stop a run where the first of them is reached, and nowhere else. -/
theorem runFrom_limits (hF : F.Lawful) (limits : Limits) (data : ByteArray) {pos : Nat} (hp : pos ≤ 8 * data.size)
    (out : ByteArray) (s : σ) (ha : limits.Allows ((pos + 7) / 8) out.size) :
    EndsAtLimits F limits data (F.runFrom limits data pos out s) (F.runFrom {} data pos out s) := by
  refine runFrom_induction hF limits data (P := fun pos out s => limits.Allows ((pos + 7) / 8) out.size →
    EndsAtLimits F limits data (F.runFrom limits data pos out s) (F.runFrom {} data pos out s))
    (fun pos out s hp ih ha => ?_) hp out s ha
  cases hn : F.next s out data pos with
  | needsInput => rw [runFrom_needsInput hn, runFrom_needsInput hn]; exact rfl
  | error e => rw [runFrom_error hn, runFrom_error hn]; exact rfl
  | ok element pos' =>
    have hu : (pos + 7) / 8 ≤ (pos' + 7) / 8 := by have := (hF.steady s out).forward hn; omega
    cases hl : limits.exceeded ((pos' + 7) / 8) (out.size + element.piece.size) with
    | some l =>
      obtain ⟨l, n⟩ := l
      -- The output has the size that the limit allows, and with the whole element it would have more.
      have hlt := (Limits.exceeded_some hl).2
      have hle : out.size ≤ n := Limits.exceeded_most (ha.mono hu (Nat.le_refl _)) hl
      have hs : ((element.piece.take (n - out.size)).add out).size = n := by rw [Piece.size_add, Piece.size_take]; omega
      have all : (element.piece.add out).size ≤ (F.runFrom {} data pos out s).out.size := by
        cases element with
        | last p => rw [runFrom_last hn (exceeded_unlimited _ _)]; exact Nat.le_refl _
        | more p s' =>
          rw [runFrom_step hF hp hn (exceeded_unlimited _ _) (refuses_unlimited _)]
          obtain ⟨bs, h⟩ := runFrom_grows hF {} data ((hF.steady s out).inside hp hn) (p.add out) (F.settle s')
          rw [h, ByteArray.size_append]
          exact Nat.le_add_right _ _
      rw [Piece.size_add] at all
      have more : ((element.piece.take (n - out.size)).add out).size < (F.runFrom {} data pos out s).out.size := by omega
      rw [runFrom_limit hn hl]
      have named := Limits.exceeded_name hl
      cases l with
      | window => cases named
      | output => exact ⟨named.trans (congrArg some hs.symm), more⟩
      | ratio => obtain ⟨r, hr, he⟩ := named; exact ⟨r, hr, hs.trans he, more⟩
    | none =>
      cases element with
      | last p => rw [runFrom_last hn hl, runFrom_last hn (exceeded_unlimited _ _)]; exact rfl
      | more p s' =>
        rw [runFrom_step hF hp hn (exceeded_unlimited _ _) (refuses_unlimited _)]
        cases hw : limits.refuses (F.window s') with
        | true =>
          rw [runFrom_window hn hl hw]
          obtain ⟨n, h, hlt⟩ := Limits.refuses_some hw
          exact ⟨n, h, hlt, rfl⟩
        | false =>
          rw [runFrom_step hF hp hn hl hw]
          exact ih p s' pos' hn hl hw (by rw [Piece.size_add]; exact Limits.exceeded_none.1 hl)

/-- A run without limits goes on with what a run with limits gives. -/
theorem runFrom_cut (hF : F.Lawful) (limits : Limits) (data : ByteArray) {pos : Nat} (hp : pos ≤ 8 * data.size)
    (out : ByteArray) (s : σ) : ∃ bs, (F.runFrom {} data pos out s).out = (F.runFrom limits data pos out s).out ++ bs := by
  refine runFrom_induction hF limits data (P := fun pos out s =>
    ∃ bs, (F.runFrom {} data pos out s).out = (F.runFrom limits data pos out s).out ++ bs) (fun pos out s hp ih => ?_) hp out s
  have same (out : ByteArray) : ∃ bs, out = out ++ bs := ⟨.empty, ByteArray.append_empty.symm⟩
  cases hn : F.next s out data pos with
  | needsInput => rw [runFrom_needsInput hn, runFrom_needsInput hn]; exact same _
  | error e => rw [runFrom_error hn, runFrom_error hn]; exact same _
  | ok element pos' =>
    have grows (p : Piece) (s' : σ) :=
      runFrom_grows hF {} data ((hF.steady s out).inside hp hn) (p.add out) (F.settle s')
    cases hl : limits.exceeded ((pos' + 7) / 8) (out.size + element.piece.size) with
    | some l =>
      rw [runFrom_limit hn hl]
      obtain ⟨bs', h'⟩ := element.piece.take_grows (l.2 - out.size) out
      cases element with
      | last p => rw [runFrom_last hn (exceeded_unlimited _ _)]; exact ⟨bs', h'⟩
      | more p s' =>
        rw [runFrom_step hF hp hn (exceeded_unlimited _ _) (refuses_unlimited _)]
        obtain ⟨bs, h⟩ := grows p s'
        exact ⟨bs' ++ bs, by rw [h, show p.add out = _ from h', ByteArray.append_assoc]⟩
    | none =>
      cases element with
      | last p => rw [runFrom_last hn hl, runFrom_last hn (exceeded_unlimited _ _)]; exact same _
      | more p s' =>
        rw [runFrom_step hF hp hn (exceeded_unlimited _ _) (refuses_unlimited _)]
        cases hw : limits.refuses (F.window s') with
        | true => rw [runFrom_window hn hl hw]; exact grows p s'
        | false => rw [runFrom_step hF hp hn hl hw]; exact ih p s' pos' hn hl hw

/-! ## Decoding -/

/-- What is used is part of the input. -/
theorem decode_used (hF : F.Lawful) (data : ByteArray) (limits : Limits) : (F.decode data limits).used ≤ data.size := by
  have := (runFrom_pos hF limits data (Nat.zero_le _) .empty F.start).2
  show ((F.runFrom limits data 0 .empty F.start).pos + 7) / 8 ≤ data.size
  omega

/-- A run that has come to an end follows from the bytes that are used. -/
theorem run_same (hF : F.Lawful) {data data' : ByteArray} {limits : Limits} (hd : (F.decode data limits).ended.isSettled)
    (h : data'.extract 0 (F.decode data limits).used = data.extract 0 (F.decode data limits).used) :
    F.runFrom limits data' 0 .empty F.start = F.runFrom limits data 0 .empty F.start := by
  replace hd : (F.runFrom limits data 0 .empty F.start).why.isSettled := hd
  exact runFrom_same hF limits data data' (Nat.zero_le _) .empty F.start (fun h => by rw [h] at hd; cases hd)
    (fun e h => by rw [h] at hd; cases hd) (agree_of_extract (decode_used hF data limits) h)

/-- spec 062 FR4: whatever has the bytes of a stream at its beginning decodes to the same: a decoder depends on the bytes that it
uses and on no others. -/
theorem decode_same (hF : F.Lawful) {data data' : ByteArray} {limits : Limits} (hd : (F.decode data limits).ended.isSettled)
    (h : data'.extract 0 (F.decode data limits).used = data.extract 0 (F.decode data limits).used) :
    F.decode data' limits = F.decode data limits := by
  have := run_same hF hd h
  unfold decode
  rw [this]

/-- spec 062 FR4: what follows a stream changes nothing. -/
theorem decode_append (hF : F.Lawful) {data : ByteArray} {limits : Limits} (hd : (F.decode data limits).ended.isSettled)
    (more : ByteArray) : F.decode (data ++ more) limits = F.decode data limits := by
  refine decode_same hF hd ?_
  have := decode_used hF data limits
  rw [ByteArray.extract_append, show (F.decode data limits).used - data.size = 0 by omega, Nat.zero_sub,
    ByteArray.extract_same, ByteArray.append_empty]

/-- spec 062 FR4: the bytes that are used are a stream by themselves, with the same output. -/
theorem decode_extract (hF : F.Lawful) {data : ByteArray} {limits : Limits} (hd : (F.decode data limits).ended.isSettled) :
    F.decode (data.extract 0 (F.decode data limits).used) limits = F.decode data limits := by
  refine decode_same hF hd ?_
  rw [ByteArray.extract_extract, Nat.zero_add, Nat.zero_add, Nat.min_self]

/-- What spec 062 FR4 and FR12 ask of input that comes in pieces: a run that stopped for want of it goes on where it stopped,
and gives what a run over all of it gives. -/
def Resumes (F : Format σ ε) : Prop := ∀ data more limits,
  F.runFrom limits (data ++ more) 0 .empty F.start = (F.runFrom limits data 0 .empty F.start).goOn F limits (data ++ more)

/-- spec 062 FR4, FR12: when the input is only the beginning of another one, a decoder can go on from where it stopped. -/
theorem decode_more (hF : F.Lawful) : F.Resumes := by
  intro data more limits
  refine runFrom_more hF limits data (data ++ more) (agree_of_extract (Nat.le_refl _) ?_) (Nat.zero_le _) .empty F.start
  rw [ByteArray.extract_append, Nat.sub_self, Nat.zero_sub, ByteArray.extract_same, ByteArray.append_empty]

/-- spec 062 FR4: fewer bytes than those that are used are no stream: the decoder needs more input. -/
theorem decode_needsInput (hF : F.Lawful) {data : ByteArray} {limits : Limits} {n : Nat} (hn : n < (F.decode data limits).used) :
    (F.decode (data.extract 0 n) limits).ended = .needsInput := by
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

/-- spec 062 FR4: an input that is refused is refused whatever follows it, with the same error. -/
theorem decode_refused (hF : F.Lawful) {data : ByteArray} {limits : Limits} {e : ε} (hd : (F.decode data limits).ended = .error e)
    (more : ByteArray) : F.decode (data ++ more) limits = F.decode data limits := by
  replace hd : (F.runFrom limits data 0 .empty F.start).why = .error e := hd
  have hm := decode_more hF data more limits
  unfold Stop.goOn at hm
  rw [hd] at hm
  exact congrArg (fun stop : Stop σ ε => (⟨stop.out, (stop.pos + 7) / 8, stop.why⟩ : Decoded ε)) hm

/-- spec 062 FR4: every lawful format has a faithful decoder. -/
theorem faithful (hF : F.Lawful) (limits : Limits) : Faithful limits (F.decode · limits) where
  same := decode_same hF
  fewer hn := decode_needsInput hF hn
  refused hd := decode_refused hF hd _
  grows data more := decode_grows hF data more limits
  allows data := decode_allows hF data limits
  used data := decode_used hF data limits

/-- spec 062 FR2: the output of a run with limits is the beginning of what the stream says. -/
theorem decode_cut (hF : F.Lawful) (data : ByteArray) (limits : Limits) :
    ∃ bs, (F.decode data).output = (F.decode data limits).output ++ bs :=
  runFrom_cut hF limits data (Nat.zero_le _) .empty F.start

/-- What spec 062 FR2 asks of a decoder that is held to limits, beside the same one without any (`all`). `Compression.WrongTest`
has decoders that keep to their limits, and are none of these. -/
structure Obeys (limits : Limits) (window : ByteArray → Nat) (held all : ByteArray → Decoded ε) : Prop where
  /-- A limit of the output stops a stream when there is as much as it allows, and the stream says more. -/
  output : ∀ {data}, (held data).ended = .limit .output →
    limits.output = some (held data).output.size ∧ (held data).output.size < (all data).output.size
  ratio : ∀ {data}, (held data).ended = .limit .ratio →
    ∃ r, limits.ratio = some r ∧ (held data).output.size = r * (held data).used ∧ (held data).output.size < (all data).output.size
  /-- The one of the window stops it exactly when it asks for a larger one: for `window` bytes, and for 0 when it does not say. -/
  window : ∀ {data}, (held data).ended = .limit .window ↔ ∃ n, limits.window = some n ∧ n < window data
  /-- What was decoded before a limit is the beginning of what the stream says, -/
  cut : ∀ data, ∃ bs, (all data).output = (held data).output ++ bs
  /-- and limits that do not stop a stream change nothing. -/
  same : ∀ {data}, (∀ l, (held data).ended ≠ .limit l) → all data = held data

/-- A limit of the window stops no run whose states ask for none that is over it. -/
theorem runFrom_ne_window (hF : F.Lawful) {limits : Limits} {data : ByteArray} {I : σ → Prop}
    (step : ∀ s out pos p s' pos', I s → F.next s out data pos = .ok (.more p s') pos' →
      limits.refuses (F.window s') = false ∧ I (F.settle s'))
    {pos : Nat} (hp : pos ≤ 8 * data.size) (out : ByteArray) (s : σ) (hi : I s) :
    (F.runFrom limits data pos out s).why ≠ .limit .window := by
  refine runFrom_induction hF limits data (P := fun pos out s => I s → (F.runFrom limits data pos out s).why ≠ .limit .window)
    (fun pos out s hp ih hi => ?_) hp out s hi
  cases hn : F.next s out data pos with
  | needsInput => rw [runFrom_needsInput hn]; nofun
  | error e => rw [runFrom_error hn]; nofun
  | ok element pos' =>
    cases hl : limits.exceeded ((pos' + 7) / 8) (out.size + element.piece.size) with
    | some l =>
      obtain ⟨l, _⟩ := l
      rw [runFrom_limit hn hl]
      intro h
      cases h
      exact Limits.exceeded_name hl
    | none =>
      cases element with
      | last p => rw [runFrom_last hn hl]; nofun
      | more p s' =>
        obtain ⟨hw, hi'⟩ := step s out pos p s' pos' hi hn
        rw [runFrom_step hF hp hn hl hw]
        exact ih p s' pos' hn hl hw hi'

/-- Every lawful format obeys the limits of its output, and changes nothing else. -/
theorem obeys_of_window (hF : F.Lawful) (limits : Limits) (window : ByteArray → Nat)
    (hw : ∀ data, (F.decode data limits).ended = .limit .window ↔ ∃ n, limits.window = some n ∧ n < window data) :
    Obeys limits window (F.decode · limits) (F.decode ·) := by
  have key data := runFrom_limits hF limits data (Nat.zero_le _) .empty F.start
    ⟨fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _⟩
  refine ⟨fun {data} h => ?_, fun {data} h => ?_, fun {data} => hw data, fun data => decode_cut hF data limits,
    fun {data} h => ?_⟩
  · have := key data
    unfold EndsAtLimits at this
    rw [show (F.runFrom limits data 0 .empty F.start).why = _ from h] at this
    exact this
  · have := key data
    unfold EndsAtLimits at this
    rw [show (F.runFrom limits data 0 .empty F.start).why = _ from h] at this
    exact this
  · have := key data
    unfold EndsAtLimits at this
    have : F.runFrom {} data 0 .empty F.start = F.runFrom limits data 0 .empty F.start := by
      cases hw : (F.runFrom limits data 0 .empty F.start).why with
      | limit l => exact absurd hw (h l)
      | done | needsInput | error => rw [hw] at this; exact this
    unfold decode
    rw [this]

/-- spec 062 FR2: a format whose streams do not say their window obeys its limits. -/
theorem obeys (hF : F.Lawful) (hw : ∀ s, F.window s = 0) (limits : Limits) :
    Obeys limits (fun _ => 0) (F.decode · limits) (F.decode ·) := by
  refine obeys_of_window hF limits _ fun data => ⟨fun h => absurd h ?_, fun ⟨n, _, h⟩ => absurd h (Nat.not_lt_zero n)⟩
  exact runFrom_ne_window hF (I := fun _ => True)
    (fun _ _ _ _ s' _ _ _ => ⟨(congrArg limits.refuses (hw s')).trans limits.refuses_zero, trivial⟩) (Nat.zero_le _) _ _ trivial

/-- What a format keeps to whose streams say their window in their first element. -/
structure SaysWindow (F : Format σ ε) : Prop where
  /-- That element adds nothing to the output. -/
  nothing : ∀ {data p s' pos'}, F.next F.start .empty data 0 = .ok (.more p s') pos' →
    p.size = 0 ∧ F.window (F.settle s') = F.window s'
  /-- No other one asks for a larger window. -/
  later : ∀ {s out data pos p s' pos'}, s ≠ F.start → F.next s out data pos = .ok (.more p s') pos' →
    F.window s' ≤ F.window s ∧ F.window (F.settle s') = F.window s'
  /-- And a stream has one beginning. -/
  once : ∀ {s out data pos p s' pos'}, F.next s out data pos = .ok (.more p s') pos' → F.settle s' ≠ F.start

/-- The window that a stream asks for in its first element. -/
def asked (F : Format σ ε) (data : ByteArray) : Nat :=
  match F.next F.start .empty data 0 with
  | .ok (.more _ s) _ => F.window s
  | _ => 0

/-- spec 062 FR2: a format whose streams say their window obeys its limits. -/
theorem obeys_asked (hF : F.Lawful) (hs : F.SaysWindow) (limits : Limits) :
    Obeys limits F.asked (F.decode · limits) (F.decode ·) := by
  refine obeys_of_window hF limits _ fun data => ?_
  show (F.runFrom limits data 0 .empty F.start).why = _ ↔ _
  unfold asked
  cases hn : F.next F.start .empty data 0 with
  | needsInput => rw [runFrom_needsInput hn]; exact ⟨nofun, fun ⟨n, _, h⟩ => absurd h (Nat.not_lt_zero n)⟩
  | error e => rw [runFrom_error hn]; exact ⟨nofun, fun ⟨n, _, h⟩ => absurd h (Nat.not_lt_zero n)⟩
  | ok element pos' =>
    cases element with
    | last p =>
      refine ⟨fun h => absurd h ?_, fun ⟨n, _, h⟩ => absurd h (Nat.not_lt_zero n)⟩
      cases hl : limits.exceeded ((pos' + 7) / 8) ((ByteArray.empty).size + p.size) with
      | some l =>
        obtain ⟨l, _⟩ := l
        rw [runFrom_limit hn hl]
        intro h
        cases h
        exact Limits.exceeded_name hl
      | none => rw [runFrom_last hn hl]; nofun
    | more p s' =>
      obtain ⟨hp, hk⟩ := hs.nothing hn
      have hl : limits.exceeded ((pos' + 7) / 8) ((ByteArray.empty).size + p.size) = Option.none := by
        rw [hp]
        exact Limits.exceeded_none.2 ⟨fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _⟩
      cases hw : limits.refuses (F.window s') with
      | true => rw [runFrom_window hn hl hw]; exact ⟨fun _ => Limits.refuses_some hw, fun _ => rfl⟩
      | false =>
        rw [runFrom_step hF (Nat.zero_le _) hn hl hw]
        refine ⟨fun h => absurd h ?_, fun ⟨n, hm, hlt⟩ => ?_⟩
        · refine runFrom_ne_window hF (I := fun s => s ≠ F.start ∧ F.window s ≤ F.window s')
            (fun s out pos p t pos' hi hn => ?_) ((hF.steady _ _).inside (Nat.zero_le _) hn) _ _ ⟨hs.once hn, Nat.le_of_eq hk⟩
          obtain ⟨hle, hkeep⟩ := hs.later hi.1 hn
          exact ⟨Limits.refuses_mono hw (Nat.le_trans hle hi.2), hs.once hn, hkeep ▸ Nat.le_trans hle hi.2⟩
        · unfold Limits.refuses at hw
          rw [hm, Option.any_some, decide_eq_false_iff_not] at hw
          exact absurd hlt hw

/-! ## Files of streams -/

/-- That a format goes on after each stream: a run over it ends with its input, or at an error or a limit, and not by itself. -/
def GoesOn (F : Format σ ε) : Prop := ∀ {s out data pos p pos'}, F.next s out data pos ≠ .ok (.last p) pos'

theorem runFrom_goes_on (hF : F.Lawful) (hg : F.GoesOn) (limits : Limits) (data : ByteArray) {pos : Nat}
    (hp : pos ≤ 8 * data.size) (out : ByteArray) (s : σ) : (F.runFrom limits data pos out s).why ≠ .done := by
  refine runFrom_induction hF limits data (P := fun pos out s => (F.runFrom limits data pos out s).why ≠ .done)
    (fun pos out s hp ih => ?_) hp out s
  cases hn : F.next s out data pos with
  | needsInput => rw [runFrom_needsInput hn]; nofun
  | error e => rw [runFrom_error hn]; nofun
  | ok element pos' =>
    cases hl : limits.exceeded ((pos' + 7) / 8) (out.size + element.piece.size) with
    | some l => rw [runFrom_limit hn hl]; nofun
    | none =>
      cases element with
      | last p => exact absurd hn hg
      | more p s' =>
        cases hw : limits.refuses (F.window s') with
        | true => rw [runFrom_window hn hl hw]; nofun
        | false => rw [runFrom_step hF hp hn hl hw]; exact ih p s' pos' hn hl hw

/-- What spec 062 FR4 asks of a decoder of files, where what follows a stream is another one. -/
structure FaithfulToFiles (limits : Limits) (decode : ByteArray → Decoded ε) : Prop where
  /-- A file that is taken is used whole. -/
  whole : ∀ {data}, (decode data).ended = .done → (decode data).used = data.size
  /-- One that is refused is refused whatever follows it, with the same error. -/
  refused : ∀ {data more e}, (decode data).ended = .error e → decode (data ++ more) = decode data
  /-- The output for the beginning of an input is the beginning of its output, -/
  grows : ∀ data more, ∃ bs, (decode (data ++ more)).output = (decode data).output ++ bs
  /-- and inside of the limits. -/
  allows : ∀ data, limits.Allows (decode data).used (decode data).output.size
  /-- What is used is a part of the input. -/
  used : ∀ data, (decode data).used ≤ data.size

/-- How a file ends, by the run over it. -/
theorem decodeAll_ended (F : Format σ ε) (isBetween : σ → Bool) (data : ByteArray) (limits : Limits) :
    (F.decodeAll isBetween data limits).ended = .done ∧ (F.runFrom limits data 0 .empty F.start).why = .needsInput ∧
      (F.runFrom limits data 0 .empty F.start).pos = 8 * data.size ∨
    (F.decodeAll isBetween data limits).ended = (F.runFrom limits data 0 .empty F.start).why := by
  unfold decodeAll
  generalize F.runFrom limits data 0 .empty F.start = stop
  obtain ⟨why, pos, out, state⟩ := stop
  cases why with
  | needsInput =>
    dsimp only
    split
    · next h =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact .inl ⟨rfl, rfl, h.2⟩
    · exact .inr rfl
  | done | error | limit => exact .inr rfl

/-- spec 062 FR4: every lawful format that goes on after its streams has a faithful decoder of files. -/
theorem faithful_to_files (hF : F.Lawful) (hg : F.GoesOn) (isBetween : σ → Bool) (limits : Limits) :
    FaithfulToFiles limits (F.decodeAll isBetween · limits) where
  whole {data} h := by
    rcases F.decodeAll_ended isBetween data limits with ⟨_, _, hp⟩ | he
    · show ((F.runFrom limits data 0 .empty F.start).pos + 7) / 8 = _
      omega
    · exact absurd (he.symm.trans h) (runFrom_goes_on hF hg limits data (Nat.zero_le _) _ _)
  refused {data more e} h := by
    rcases F.decodeAll_ended isBetween data limits with ⟨hd, _⟩ | he
    · exact absurd (hd.symm.trans h) nofun
    · have hw := he.symm.trans h
      have hm := decode_more hF data more limits
      unfold Stop.goOn at hm
      rw [hw] at hm
      show F.decodeAll isBetween (data ++ more) limits = F.decodeAll isBetween data limits
      unfold decodeAll
      simp only [hm, hw]
  grows data more := decode_grows hF data more limits
  allows data := decode_allows hF data limits
  used data := decode_used hF data limits

/-- spec 062 FR2: a file obeys limits that are those of all of it, when its streams do not say their window. -/
theorem obeys_in_files (hF : F.Lawful) (hw : ∀ s, F.window s = 0) (isBetween : σ → Bool) (limits : Limits) :
    Obeys limits (fun _ => 0) (F.decodeAll isBetween · limits) (F.decodeAll isBetween ·) := by
  have all := obeys hF hw limits
  -- The one ends at a limit when the run does.
  have limit {data l} (h : (F.decodeAll isBetween data limits).ended = .limit l) : (F.decode data limits).ended = .limit l := by
    rcases F.decodeAll_ended isBetween data limits with ⟨hd, _⟩ | he
    · exact absurd (hd.symm.trans h) nofun
    · exact he.symm.trans h
  refine ⟨fun h => all.output (limit h), fun h => all.ratio (limit h), fun {data} => ?_, all.cut, fun {data} h => ?_⟩
  · exact ⟨fun h => all.window.1 (limit h), fun ⟨n, _, h⟩ => absurd h (Nat.not_lt_zero n)⟩
  · have free l : (F.decode data limits).ended ≠ .limit l := by
      rcases F.decodeAll_ended isBetween data limits with ⟨_, hn, _⟩ | he
      · exact fun h => nomatch hn.symm.trans h
      · exact fun hl => h l (he.trans hl)
    have key := runFrom_limits hF limits data (Nat.zero_le _) .empty F.start
      ⟨fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _⟩
    unfold EndsAtLimits at key
    have : F.runFrom {} data 0 .empty F.start = F.runFrom limits data 0 .empty F.start := by
      cases hw : (F.runFrom limits data 0 .empty F.start).why with
      | limit l => exact absurd hw (free l)
      | done | needsInput | error => rw [hw] at key; exact key
    show F.decodeAll isBetween data {} = F.decodeAll isBetween data limits
    unfold decodeAll
    rw [this]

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
      | more p s' =>
        cases hw : limits.refuses (F.window s') with
        | true => rw [runFrom_window hn hl hw]; nofun
        | false => rw [runFrom_step hF hp hn hl hw]; exact ih p s' pos' hn hl hw (hi' p s' pos' hn)

/-- The same element, after which the states belong together. -/
inductive Same {τ : Type} (R : σ → τ → Prop) : Read ε (Next σ) → Read ε (Next τ) → Prop where
  | needsInput : Same R .needsInput .needsInput
  | error (e : ε) : Same R (.error e) (.error e)
  | last (p : Piece) (pos : Nat) : Same R (.ok (.last p) pos) (.ok (.last p) pos)
  | more {p : Piece} {s : σ} {t : τ} {pos : Nat} (h : R s t) : Same R (.ok (.more p s) pos) (.ok (.more p t) pos)

theorem Same.mono {τ : Type} {R R' : σ → τ → Prop} {r : Read ε (Next σ)} {r' : Read ε (Next τ)} (h : Same R r r')
    (hR : ∀ {s t}, R s t → R' s t) : Same R' r r' := by
  cases h with
  | needsInput => exact .needsInput
  | error e => exact .error e
  | last p pos => exact .last p pos
  | more h => exact .more (hR h)

/-- Two formats decode to the same when they read the same elements in states that belong together. -/
theorem decode_simulation {τ : Type} {G : Format τ ε} (hF : F.Lawful) (hG : G.Lawful) {R : σ → τ → Prop}
    (start : R F.start G.start) (step : ∀ s t out data pos, R s t →
      Same (fun s t => F.window s = G.window t ∧ R (F.settle s) (G.settle t)) (F.next s out data pos) (G.next t out data pos))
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
    | @more p s' t' pos' h =>
      cases hl : limits.exceeded ((pos' + 7) / 8) (out.size + p.size) with
      | some l => rw [runFrom_limit hn hl, runFrom_limit hm hl]; exact ⟨rfl, rfl, rfl⟩
      | none =>
        cases hw : limits.refuses (F.window s') with
        | true => rw [runFrom_window hn hl hw, runFrom_window hm hl (h.1 ▸ hw)]; exact ⟨rfl, rfl, rfl⟩
        | false => rw [runFrom_step hF hp hn hl hw, runFrom_step hG hp hm hl (h.1 ▸ hw)]; exact ih p s' pos' hn hl hw _ h.2
  obtain ⟨h1, h2, h3⟩ := key G.start start
  unfold decode
  simp only [h1, h2, h3]

end Format

end Compression
