import Compression.Decode

/-!
# Files are streams one after the other

A format of files reads what the format of one stream does, wherever in the file the stream is (`Format.Repeats`). From that it
follows what a file comes to: each of its streams is decoded by itself, up to one that is not whole or not right
(`FaithfulToFiles`, spec 062 FR4). The limits are those of the whole file (spec 062 FR2).
-/

namespace Compression

variable {σ τ ε : Type}

/-- What a file comes to by the decoder of one stream, without limits: `InFile one data d` says that `d` is it. There is
nothing else that it can come to (`InFile.unique`). -/
inductive InFile (one : ByteArray → Decoded ε) : (data : ByteArray) → Decoded ε → Prop where
  /-- One stream that takes all of the bytes, or what is no whole stream. -/
  | single {data} : ((one data).ended = .done → (one data).used = data.size) → InFile one data (one data)
  /-- A whole stream, and what follows it. -/
  | after {first rest d} : (one first).ended = .done → (one first).used = first.size → 0 < rest.size → InFile one rest d →
      InFile one (first ++ rest) ⟨(one first).output ++ d.output, first.size + d.used, d.ended⟩

/-- What spec 062 FR4 asks of a decoder of files, where `one` is the decoder of a stream, without limits.
`Compression.WrongTest` has decoders that are none. -/
structure FaithfulToFiles (limits : Limits) (one decode : ByteArray → Decoded ε) : Prop where
  /-- A file that no limit stops comes to what its streams do: it is taken when it is one whole stream or more, and otherwise it
  ends as the first one does that is not whole. -/
  streams : ∀ {data}, (∀ l, (decode data).ended ≠ .limit l) → InFile one data (decode data)
  /-- One that a limit stops is stopped by the bytes that are used, whatever follows them, -/
  stopped : ∀ {data data' l}, (decode data).ended = .limit l →
    data'.extract 0 (decode data).used = data.extract 0 (decode data).used → decode data' = decode data
  /-- and fewer than are used are a file, or ask for more. -/
  fewer : ∀ {data n}, n < (decode data).used →
    (decode (data.extract 0 n)).ended = .needsInput ∨ (decode (data.extract 0 n)).ended = .done
  /-- One that is refused is refused whatever follows it, with the same error. -/
  refused : ∀ {data more e}, (decode data).ended = .error e → decode (data ++ more) = decode data
  /-- The output for the beginning of an input is the beginning of its output, -/
  grows : ∀ data more, ∃ bs, (decode (data ++ more)).output = (decode data).output ++ bs
  /-- and inside of the limits. -/
  allows : ∀ data, limits.Allows (decode data).used (decode data).output.size
  /-- What is used is a part of the input. -/
  used : ∀ data, (decode data).used ≤ data.size

theorem extract_first {a b : ByteArray} : (a ++ b).extract 0 a.size = a := by
  rw [ByteArray.extract_append_eq_left rfl]

theorem extract_rest {a b : ByteArray} : (a ++ b).extract a.size (a ++ b).size = b := by
  rw [ByteArray.size_append, ByteArray.extract_append, Nat.sub_self, Nat.add_sub_cancel_left, ByteArray.extract_zero_size,
    ByteArray.extract_eq_empty_iff.2 (by omega), ByteArray.empty_append]

/-- When the first stream of a file is known to take the bytes that it uses, what the file comes to is one thing. -/
theorem InFile.unique {one : ByteArray → Decoded ε} {limits : Limits} (hf : Faithful limits one) {data : ByteArray}
    {d d' : Decoded ε} (h : InFile one data d) (h' : InFile one data d') : d = d' := by
  -- A stream decodes to the same when something follows it.
  have first {a b : ByteArray} (hd : (one a).ended = .done) (hu : (one a).used = a.size) : one (a ++ b) = one a := by
    exact hf.same (data := a) (data' := a ++ b) (by rw [hd]; rfl) (by rw [hu, extract_first, ByteArray.extract_zero_size])
  induction h generalizing d' with
  | @single data hs =>
    generalize he : data = all at h'
    cases h' with
    | single => subst he; rfl
    | @after a b _ hd hu h0 _ =>
      subst he
      rw [first hd hu, hd, hu, ByteArray.size_append] at hs
      exact absurd (hs rfl) (by omega)
  | @after a b e hd hu h0 _ ih =>
    generalize he : a ++ b = all at h'
    cases h' with
    | single hs =>
      subst he
      rw [first hd hu, hd, hu, ByteArray.size_append] at hs
      exact absurd (hs rfl) (by omega)
    | @after a' b' e' hd' hu' h0' h' =>
      have : a = a' := by
        have h1 := first (b := b) hd hu
        rw [he, first (b := b') hd' hu'] at h1
        have hsize : a'.size = a.size := by rw [← hu, ← hu', h1]
        have := congrArg (fun x : ByteArray => x.extract 0 a.size) he
        rwa [extract_first, ← hsize, extract_first] at this
      subst this
      have : b = b' := by
        have h1 := congrArg (fun x : ByteArray => x.extract a.size x.size) he
        rwa [extract_rest, extract_rest] at h1
      subst this
      rw [ih h']

/-! ## Pieces after some more output -/

theorem append_push (a b : ByteArray) (x : UInt8) : (a ++ b).push x = a ++ b.push x := by
  apply ByteArray.ext
  simp only [ByteArray.data_push, ByteArray.data_append, Array.append_push]

theorem copyBack_append (before : ByteArray) (distance : Nat) : ∀ (length : Nat) (out : ByteArray), distance ≤ out.size →
    copyBack distance length (before ++ out) = before ++ copyBack distance length out
  | 0, _, _ => rfl
  | length + 1, out, h => by
    rw [copyBack, copyBack, ByteArray.size_append,
      show before.size + out.size - distance = before.size + (out.size - distance) by omega, getElem!_append_add, append_push,
      copyBack_append before distance length _ (by rw [ByteArray.size_push]; omega)]

/-- That a piece takes nothing from before the output that it is added to. -/
def Piece.Within (out : ByteArray) : Piece → Prop
  | copy _ distance => distance ≤ out.size
  | _ => True

theorem Piece.add_append (before : ByteArray) {out : ByteArray} {p : Piece} (h : p.Within out) :
    p.add (before ++ out) = before ++ p.add out := by
  cases p with
  | nothing => rfl
  | byte b => exact append_push ..
  | copy length distance => exact copyBack_append before distance length out h
  | bytes bs => exact ByteArray.append_assoc

theorem copyFrom_append (known before out : ByteArray) (distance : Nat) : ∀ (length : Nat) (bytes : ByteArray),
    copyFrom known (before ++ out) before.size distance length bytes = copyFrom known out 0 distance length bytes
  | 0, _ => rfl
  | length + 1, bytes => by
    unfold copyFrom
    dsimp only
    rw [ByteArray.size_append, Nat.add_sub_cancel_left, Nat.sub_zero, copyFrom_append known before out distance length]
    generalize known.size + out.size + bytes.size - distance = i
    congr 2
    split
    · rfl
    rw [Nat.add_zero, Nat.add_comm _ before.size, getElem!_append_add]
    by_cases h : i - known.size < out.size
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega), Nat.add_sub_add_left]

/-! ## Formats of files -/

namespace Format

/-- An element of a stream as one of a file: `place` gives the state in the file, and after the last one another stream may
begin. `start` is how much output comes before the stream, and `size` how much comes before the element. -/
def inFile (place : Nat → σ → τ) (start size : Nat) (first : σ) : Read ε (Next σ) → Read ε (Next τ)
  | .ok (.more p s) pos => .ok (.more p (place start s)) pos
  | .ok (.last p) pos => .ok (.more p (place (size + p.size) first)) pos
  | .needsInput => .needsInput
  | .error e => .error e

/-- How a format of files belongs to the one of their streams. -/
structure Repeats (F : Format σ ε) (G : Format τ ε) (isBetween : τ → Bool) (place : Nat → σ → τ) : Prop where
  start : G.start = place 0 F.start
  /-- An element is read as in the stream, whatever the output before it is, -/
  next : ∀ before out s data pos, G.next (place before.size s) (before ++ out) data pos =
    inFile place before.size (before.size + out.size) F.start (F.next s out data pos)
  /-- and takes nothing from that. -/
  within : ∀ {s out data pos element pos'}, F.next s out data pos = .ok element pos' → element.piece.Within out
  settle : ∀ n s, G.settle (place n s) = place n (F.settle s)
  settle_start : F.settle F.start = F.start
  between : ∀ {n s}, isBetween (place n s) = true ↔ s = F.start
  /-- A stream has a byte at least, -/
  waits : ∀ data, F.next F.start .empty data (8 * data.size) = .needsInput
  /-- ends where a byte does, -/
  whole : ∀ {s out data pos p pos'}, F.next s out data pos = .ok (.last p) pos' → pos' % 8 = 0
  /-- and has one beginning. -/
  once : ∀ {s out data pos p s' pos'}, F.next s out data pos = .ok (.more p s') pos' → F.settle s' ≠ F.start

variable {F : Format σ ε} {G : Format τ ε} {isBetween : τ → Bool} {place : Nat → σ → τ}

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

/-- A run over a file goes over a stream in it as over the stream alone, and then on. -/
theorem runFrom_in_file (hF : F.Lawful) (hG : G.Lawful) (h : F.Repeats G isBetween place) (before given : ByteArray)
    (data : ByteArray) {pos : Nat} (hp : pos ≤ 8 * data.size) (out : ByteArray) (s : σ) :
    let stop := F.runFrom {} data pos out s
    G.runFrom {} (given ++ data) (8 * given.size + pos) (before ++ out) (place before.size s) =
      match stop.why with
      | .done => G.runFrom {} (given ++ data) (8 * given.size + stop.pos) (before ++ stop.out)
          (place (before ++ stop.out).size F.start)
      | why => ⟨why, 8 * given.size + stop.pos, before ++ stop.out, place before.size stop.state⟩ := by
  refine runFrom_induction hF {} data (P := fun pos out s =>
    let stop := F.runFrom {} data pos out s
    G.runFrom {} (given ++ data) (8 * given.size + pos) (before ++ out) (place before.size s) =
      match stop.why with
      | .done => G.runFrom {} (given ++ data) (8 * given.size + stop.pos) (before ++ stop.out)
          (place (before ++ stop.out).size F.start)
      | why => ⟨why, 8 * given.size + stop.pos, before ++ stop.out, place before.size stop.state⟩)
    (fun pos out s hp ih => ?_) hp out s
  have hp' : 8 * given.size + pos ≤ 8 * (given ++ data).size := by rw [ByteArray.size_append]; omega
  have hn' := h.next before out s (given ++ data) (8 * given.size + pos)
  rw [(hF.steady s out).moved] at hn'
  dsimp only
  cases hn : F.next s out data pos with
  | needsInput => rw [hn] at hn'; rw [runFrom_needsInput hn, runFrom_needsInput hn']
  | error e => rw [hn] at hn'; rw [runFrom_error hn, runFrom_error hn']
  | ok element pos' =>
    have ha := Piece.add_append before (h.within hn)
    rw [hn] at hn'
    cases element with
    | last p =>
      rw [runFrom_last hn (exceeded_unlimited _ _), runFrom_step hG hp' hn' (exceeded_unlimited _ _) (refuses_unlimited _),
        h.settle, h.settle_start]
      dsimp only [Next.piece] at ha ⊢
      rw [ha, ByteArray.size_append, Piece.size_add, Nat.add_assoc]
    | more p s' =>
      rw [runFrom_step hF hp hn (exceeded_unlimited _ _) (refuses_unlimited _),
        runFrom_step hG hp' hn' (exceeded_unlimited _ _) (refuses_unlimited _), h.settle, show p.add _ = _ from ha]
      exact ih p s' pos' hn (exceeded_unlimited _ _) (refuses_unlimited _)

/-- A run that waits in the state in which a stream begins has not begun one. -/
theorem runFrom_at_start (hF : F.Lawful) (once : ∀ {s out data pos p s' pos'}, F.next s out data pos = .ok (.more p s') pos' →
    F.settle s' ≠ F.start) (data : ByteArray) {pos : Nat} (hp : pos ≤ 8 * data.size) (out : ByteArray) (s : σ) :
    (F.runFrom {} data pos out s).why = .needsInput → (F.runFrom {} data pos out s).state = F.start →
      s = F.start ∧ (F.runFrom {} data pos out s).pos = pos ∧ (F.runFrom {} data pos out s).out = out := by
  refine runFrom_induction hF {} data (P := fun pos out s => (F.runFrom {} data pos out s).why = .needsInput →
    (F.runFrom {} data pos out s).state = F.start →
      s = F.start ∧ (F.runFrom {} data pos out s).pos = pos ∧ (F.runFrom {} data pos out s).out = out)
    (fun pos out s hp ih => ?_) hp out s
  cases hn : F.next s out data pos with
  | needsInput => rw [runFrom_needsInput hn]; exact fun _ hs => ⟨hs, rfl, rfl⟩
  | error e => rw [runFrom_error hn]; nofun
  | ok element pos' =>
    cases element with
    | last p => rw [runFrom_last hn (exceeded_unlimited _ _)]; nofun
    | more p s' =>
      rw [runFrom_step hF hp hn (exceeded_unlimited _ _) (refuses_unlimited _)]
      exact fun hw hs => absurd (ih p s' pos' hn (exceeded_unlimited _ _) (refuses_unlimited _) hw hs).1 (once hn)

/-- A run that is done ends where a byte does. -/
theorem runFrom_done_whole (hF : F.Lawful) (whole : ∀ {s out data pos p pos'}, F.next s out data pos = .ok (.last p) pos' →
    pos' % 8 = 0) (data : ByteArray) {pos : Nat} (hp : pos ≤ 8 * data.size) (out : ByteArray) (s : σ) :
    (F.runFrom {} data pos out s).why = .done → (F.runFrom {} data pos out s).pos % 8 = 0 := by
  refine runFrom_induction hF {} data (P := fun pos out s => (F.runFrom {} data pos out s).why = .done →
    (F.runFrom {} data pos out s).pos % 8 = 0) (fun pos out s hp ih => ?_) hp out s
  cases hn : F.next s out data pos with
  | needsInput => rw [runFrom_needsInput hn]; nofun
  | error e => rw [runFrom_error hn]; nofun
  | ok element pos' =>
    cases element with
    | last p => rw [runFrom_last hn (exceeded_unlimited _ _)]; exact fun _ => whole hn
    | more p s' =>
      rw [runFrom_step hF hp hn (exceeded_unlimited _ _) (refuses_unlimited _)]
      exact ih p s' pos' hn (exceeded_unlimited _ _) (refuses_unlimited _)

/-- What a run over a file ends with is what is left of the file comes to, after some of its bytes and their output. -/
theorem rest_of_file (hF : F.Lawful) (hG : G.Lawful) (h : F.Repeats G isBetween place) : ∀ (n : Nat)
    (given left before : ByteArray), left.size < n → (left.size = 0 → given.size = 0) →
    let stop := G.runFrom {} (given ++ left) (8 * given.size) before (place before.size F.start)
    let isWhole := match stop.why with
      | .needsInput => isBetween stop.state && 0 < stop.pos && stop.pos = 8 * (given ++ left).size
      | _ => false
    ∃ d, InFile (F.decode ·) left d ∧ stop.out = before ++ d.output ∧ (stop.pos + 7) / 8 = given.size + d.used ∧
      (if isWhole then .done else stop.why) = d.ended := by
  intro n
  induction n with
  | zero => intro _ _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro given left before hn h0
    have run := runFrom_in_file hF hG h before given left (Nat.zero_le _) .empty F.start
    dsimp only at run ⊢
    rw [ByteArray.append_empty, Nat.add_zero] at run
    rw [run]
    -- What the first stream of what is left comes to.
    have hsize : (given ++ left).size = given.size + left.size := ByteArray.size_append
    cases hd : (F.runFrom {} left 0 .empty F.start).why with
    | done =>
      dsimp only
      have hu := decode_used hF left {}
      have hd' : (F.decode left).ended = .done := hd
      have hw := runFrom_done_whole hF h.whole left (Nat.zero_le _) .empty F.start hd
      have used : (F.runFrom {} left 0 .empty F.start).pos = 8 * (F.decode left).used := by
        show _ = 8 * (((F.runFrom {} left 0 .empty F.start).pos + 7) / 8)
        omega
      rw [used, show (F.runFrom {} left 0 .empty F.start).out = (F.decode left).output from rfl, ← Nat.mul_add]
      by_cases hall : (F.decode left).used = left.size
      · -- It is the last one: the run waits where another one would begin.
        refine ⟨F.decode left, .single fun _ => hall, ?_⟩
        have hn := h.next (before ++ (F.decode left).output) .empty F.start (given ++ left) (8 * (given ++ left).size)
        rw [h.waits, ByteArray.append_empty] at hn
        rw [hall, ← hsize, runFrom_needsInput hn]
        dsimp only
        have pos : 0 < left.size := Nat.pos_of_ne_zero fun h0 => by
          have hn := h.waits left
          rw [h0] at hn
          rw [runFrom_needsInput hn] at hd
          cases hd
        rw [h.between.2 rfl, decide_eq_true (by omega : 0 < 8 * (given ++ left).size), decide_eq_true rfl, hsize]
        exact ⟨rfl, by omega, hd'.symm⟩
      · have he := decode_extract hF (limits := {}) (data := left) (by rw [hd']; rfl)
        have hfirst : (left.extract 0 (F.decode left).used).size = (F.decode left).used := by rw [ByteArray.size_extract]; omega
        have hrest : (left.extract (F.decode left).used left.size).size = left.size - (F.decode left).used := by
          rw [ByteArray.size_extract]; omega
        have pos : 0 < (F.decode left).used := Nat.pos_of_ne_zero fun h0 => by
          rw [h0, ByteArray.extract_same] at he
          have hn : F.next F.start .empty .empty 0 = .needsInput := h.waits .empty
          have : (F.runFrom {} .empty 0 .empty F.start).why = .done := by
            show (F.decode .empty).ended = _
            rw [he]
            exact hd'
          rw [runFrom_needsInput hn] at this
          cases this
        have split : left.extract 0 (F.decode left).used ++ left.extract (F.decode left).used left.size = left := by
          rw [ByteArray.extract_append_extract, Nat.zero_min, ByteArray.extract_zero_max_size]
        obtain ⟨d, hi, ho, hp, hw⟩ := ih (given ++ left.extract 0 (F.decode left).used)
          (left.extract (F.decode left).used left.size) (before ++ (F.decode left).output) (by omega) (by omega)
        rw [ByteArray.append_assoc, split, ByteArray.size_append, hfirst] at ho hp hw
        have file := InFile.after (one := (F.decode ·)) (by rw [he]; exact hd') (by rw [he, hfirst]) (by omega) hi
        refine ⟨_, split ▸ file, ?_, ?_, ?_⟩
        · rw [ho, he, ByteArray.append_assoc]
        · rw [hp, hfirst, Nat.add_assoc]
        · exact hw
    | needsInput =>
      refine ⟨F.decode left, .single fun hd' => ?_, rfl, ?_, ?_⟩
      · exact nomatch hd.symm.trans hd'
      · show (8 * given.size + (F.runFrom {} left 0 .empty F.start).pos + 7) / 8 =
          given.size + ((F.runFrom {} left 0 .empty F.start).pos + 7) / 8
        omega
      · dsimp only
        rw [show (F.decode left).ended = .needsInput from hd, hsize]
        -- It is not between two streams at the end of the input: then there would be nothing left, and nothing was given.
        refine ite_eq_right fun hw => ?_
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        have := (runFrom_at_start hF h.once left (Nat.zero_le _) .empty F.start hd (h.between.1 hw.1.1)).2.1
        omega
    | error e =>
      refine ⟨F.decode left, .single fun hd' => ?_, rfl, ?_, ?_⟩
      · exact nomatch hd.symm.trans hd'
      · show (8 * given.size + (F.runFrom {} left 0 .empty F.start).pos + 7) / 8 =
          given.size + ((F.runFrom {} left 0 .empty F.start).pos + 7) / 8
        omega
      · exact hd.symm
    | limit l =>
      refine ⟨F.decode left, .single fun hd' => ?_, rfl, ?_, ?_⟩
      · exact nomatch hd.symm.trans hd'
      · show (8 * given.size + (F.runFrom {} left 0 .empty F.start).pos + 7) / 8 =
          given.size + ((F.runFrom {} left 0 .empty F.start).pos + 7) / 8
        omega
      · exact hd.symm

/-- spec 062 FR4: a file comes to what its streams do, each decoded by itself. -/
theorem files_are_streams (hF : F.Lawful) (hG : G.Lawful) (h : F.Repeats G isBetween place) (data : ByteArray) :
    InFile (F.decode ·) data (G.decodeAll isBetween data) := by
  obtain ⟨d, hi, ho, hp, hw⟩ := rest_of_file hF hG h (data.size + 1) .empty data .empty (Nat.lt_succ_self _) (fun _ => rfl)
  rw [ByteArray.empty_append, show 8 * (ByteArray.empty).size = 0 from rfl, show (ByteArray.empty).size = 0 from rfl,
    ← h.start] at ho hp hw
  rw [ByteArray.empty_append] at ho
  rw [Nat.zero_add] at hp
  have : G.decodeAll isBetween data = d := by
    obtain ⟨output, used, ended⟩ := d
    exact Decoded.mk.injEq .. |>.mpr ⟨ho, hp, hw⟩
  rw [this]
  exact hi

/-- spec 062 FR4: a whole stream before a file adds its output and its bytes to the file's, and nothing else. -/
theorem decodeAll_append (hF : F.Lawful) (hG : G.Lawful) (h : F.Repeats G isBetween place) {first rest : ByteArray}
    (hd : (F.decode first).ended = .done) (hu : (F.decode first).used = first.size) (h0 : 0 < rest.size) :
    let file := G.decodeAll isBetween rest
    G.decodeAll isBetween (first ++ rest) = ⟨(F.decode first).output ++ file.output, first.size + file.used, file.ended⟩ :=
  InFile.unique (faithful hF {}) (files_are_streams hF hG h _) (.after hd hu h0 (files_are_streams hF hG h rest))

/-- A limit that does not stop a file changes nothing. -/
theorem run_without_limits (hG : G.Lawful) {data : ByteArray} {limits : Limits}
    (h : ∀ l, (G.decodeAll isBetween data limits).ended ≠ .limit l) :
    G.runFrom {} data 0 .empty G.start = G.runFrom limits data 0 .empty G.start := by
  have free l : (G.runFrom limits data 0 .empty G.start).why ≠ .limit l := by
    rcases G.decodeAll_ended isBetween data limits with ⟨_, hn, _⟩ | he
    · exact fun h => nomatch hn.symm.trans h
    · exact fun hl => h l (he.trans hl)
  have key := runFrom_limits hG limits data (Nat.zero_le _) .empty G.start
    ⟨fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _⟩
  unfold EndsAtLimits at key
  cases hw : (G.runFrom limits data 0 .empty G.start).why with
  | limit l => exact absurd hw (free l)
  | done | needsInput | error => rw [hw] at key; exact key

/-- spec 062 FR4: every format of files has a faithful decoder of them. -/
theorem faithful_to_files (hF : F.Lawful) (hG : G.Lawful) (h : F.Repeats G isBetween place) (limits : Limits) :
    FaithfulToFiles limits (F.decode ·) (G.decodeAll isBetween · limits) where
  streams {data} hl := by
    have : G.decodeAll isBetween data limits = G.decodeAll isBetween data := by
      unfold decodeAll
      rw [run_without_limits hG hl]
    rw [this]
    exact files_are_streams hF hG h data
  stopped {data data' l} hl hd := by
    have hw : (G.runFrom limits data 0 .empty G.start).why = .limit l := by
      rcases G.decodeAll_ended isBetween data limits with ⟨hd, _⟩ | he
      · exact nomatch hd.symm.trans hl
      · exact he.symm.trans hl
    have := run_same hG (data := data) (data' := data') (limits := limits)
      (by rw [show (G.decode data limits).ended = .limit l from hw]; rfl) hd
    show G.decodeAll isBetween data' limits = G.decodeAll isBetween data limits
    unfold decodeAll
    simp only [this, hw]
  fewer {data n} hn := by
    have hw : (G.runFrom limits (data.extract 0 n) 0 .empty G.start).why = .needsInput := decode_needsInput hG hn
    rcases G.decodeAll_ended isBetween (data.extract 0 n) limits with ⟨hd, _⟩ | he
    · exact .inr hd
    · exact .inl (he.trans hw)
  refused {data more e} hl := by
    rcases G.decodeAll_ended isBetween data limits with ⟨hd, _⟩ | he
    · exact absurd (hd.symm.trans hl) nofun
    · have hw := he.symm.trans hl
      have hm := decode_more hG data more limits
      unfold Stop.goOn at hm
      rw [hw] at hm
      show G.decodeAll isBetween (data ++ more) limits = G.decodeAll isBetween data limits
      unfold decodeAll
      simp only [hm, hw]
  grows data more := decode_grows hG data more limits
  allows data := decode_allows hG data limits
  used data := decode_used hG data limits

/-- spec 062 FR2: a file obeys limits that are those of all of it, when its streams do not say their window. -/
theorem obeys_in_files (hG : G.Lawful) (hw : ∀ s, G.window s = 0) (isBetween : τ → Bool) (limits : Limits) :
    Obeys limits (fun _ => 0) (G.decodeAll isBetween · limits) (G.decodeAll isBetween ·) := by
  have all := obeys hG hw limits
  -- The one ends at a limit when the run does.
  have limit {data l} (h : (G.decodeAll isBetween data limits).ended = .limit l) : (G.decode data limits).ended = .limit l := by
    rcases G.decodeAll_ended isBetween data limits with ⟨hd, _⟩ | he
    · exact absurd (hd.symm.trans h) nofun
    · exact he.symm.trans h
  refine ⟨fun h => all.output (limit h), fun h => all.ratio (limit h), fun {data} => ?_, all.cut, fun {data} h => ?_⟩
  · exact ⟨fun h => all.window.1 (limit h), fun ⟨n, _, h⟩ => absurd h (Nat.not_lt_zero n)⟩
  · show G.decodeAll isBetween data {} = G.decodeAll isBetween data limits
    unfold decodeAll
    rw [run_without_limits hG h]

end Format

end Compression
