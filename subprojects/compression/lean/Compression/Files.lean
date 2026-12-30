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

theorem copyFrom_append (known before out : ByteArray) (start distance : Nat) : ∀ (length : Nat) (bytes : ByteArray),
    copyFrom known (before ++ out) (before.size + start) distance length bytes = copyFrom known out start distance length bytes
  | 0, _ => rfl
  | length + 1, bytes => by
    unfold copyFrom
    dsimp only
    rw [ByteArray.size_append, Nat.add_sub_add_left, copyFrom_append known before out start distance length]
    generalize known.size + (out.size - start) + bytes.size - distance = i
    congr 2
    split
    · rfl
    rw [Nat.add_left_comm, getElem!_append_add]
    by_cases h : i - known.size + start < out.size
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
  /-- ends where a byte does (`runFrom_done_whole`, `runFrom_whole`), -/
  whole : ∀ data, (F.runFrom {} data 0 .empty F.start).why = .done → (F.runFrom {} data 0 .empty F.start).pos % 8 = 0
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

/-- A run ends where a byte does when every element does that begins there. -/
theorem runFrom_whole (hF : F.Lawful) (whole : ∀ {s out data pos element pos'}, F.next s out data pos = .ok element pos' →
    pos % 8 = 0 → pos' % 8 = 0) (limits : Limits) (data : ByteArray) {pos : Nat} (hp : pos ≤ 8 * data.size) (out : ByteArray)
    (s : σ) : pos % 8 = 0 → (F.runFrom limits data pos out s).pos % 8 = 0 := by
  refine runFrom_induction hF limits data (P := fun pos out s => pos % 8 = 0 → (F.runFrom limits data pos out s).pos % 8 = 0)
    (fun pos out s hp ih h8 => ?_) hp out s
  cases hn : F.next s out data pos with
  | needsInput => rw [runFrom_needsInput hn]; exact h8
  | error e => rw [runFrom_error hn]; exact h8
  | ok element pos' =>
    cases hl : limits.exceeded ((pos' + 7) / 8) (out.size + element.piece.size) with
    | some l => rw [runFrom_limit hn hl]; exact whole hn h8
    | none =>
      cases element with
      | last p => rw [runFrom_last hn hl]; exact whole hn h8
      | more p s' =>
        cases hw : limits.refuses (F.window s') with
        | true => rw [runFrom_window hn hl hw]; exact whole hn h8
        | false => rw [runFrom_step hF hp hn hl hw]; exact ih p s' pos' hn hl hw (whole hn h8)

/-- A run that is done ends where a byte does when the last element does. -/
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
      have hw := h.whole left hd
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

/-- What may be written for an input as streams one after the other, one at least, when `each` says what may be written as one. -/
inductive _root_.Compression.InSeries (each : (input stream : ByteArray) → Prop) : (input data : ByteArray) → Prop where
  | one {input stream} : each input stream → InSeries each input stream
  | more {input stream input' data} : each input stream → InSeries each input' data → InSeries each (input ++ input') (stream ++ data)

theorem _root_.Compression.InSeries.mono {each each' : (input stream : ByteArray) → Prop}
    (h : ∀ {input stream}, each input stream → each' input stream) {input data : ByteArray} (hs : InSeries each input data) :
    InSeries each' input data := by
  induction hs with
  | one hs => exact .one (h hs)
  | more hs _ ih => exact .more (h hs) ih

/-- spec 062 FR3, FR4: such a file decodes to all of the input, when each stream of it decodes to its part. -/
theorem _root_.Compression.InSeries.decodes (hF : F.Lawful) (hG : G.Lawful) (h : F.Repeats G isBetween place)
    {each : (input stream : ByteArray) → Prop} (whole : ∀ {input stream}, each input stream →
      F.decode stream = ⟨input, stream.size, .done⟩) {input data : ByteArray} (hs : InSeries each input data) :
    G.decodeAll isBetween data = ⟨input, data.size, .done⟩ ∧ 0 < data.size := by
  have whole {input stream} (hs : each input stream) : F.decode stream = ⟨input, stream.size, .done⟩ ∧ 0 < stream.size := by
    refine ⟨whole hs, Nat.pos_of_ne_zero fun h0 => ?_⟩
    have hd : (F.runFrom {} stream 0 .empty F.start).why = .done := congrArg Decoded.ended (whole hs)
    have hw := h.waits stream
    rw [h0, Nat.mul_zero] at hw
    rw [runFrom_needsInput hw] at hd
    cases hd
  induction hs with
  | @one input stream hs =>
    have ⟨hd, h0⟩ := whole hs
    refine ⟨?_, h0⟩
    rw [← hd]
    exact InFile.unique (faithful hF {}) (files_are_streams hF hG h stream) (.single fun _ => by rw [hd])
  | @more input stream input' data hs _ ih =>
    have ⟨hd, h0⟩ := whole hs
    refine ⟨?_, by rw [ByteArray.size_append]; omega⟩
    rw [decodeAll_append hF hG h (by rw [hd]) (by rw [hd]) ih.2, hd, ih.1, ByteArray.size_append]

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

/-- spec 062 FR2: a file obeys limits that are those of all of it, with `asks` for what its streams ask for. -/
theorem obeys_in_files (hG : G.Lawful) (isBetween : τ → Bool) (limits : Limits) (asks : ByteArray → Nat → Prop)
    (hw : ∀ data, (G.decode data limits).ended = .limit .window ↔ ∃ n, limits.window = some n ∧ asks data n) :
    Obeys limits asks (G.decodeAll isBetween · limits) (G.decodeAll isBetween ·) := by
  have all := obeys_of_window hG limits asks hw
  -- The one ends at a limit when the run does.
  have limit {data l} (h : (G.decodeAll isBetween data limits).ended = .limit l) : (G.decode data limits).ended = .limit l := by
    rcases G.decodeAll_ended isBetween data limits with ⟨hd, _⟩ | he
    · exact absurd (hd.symm.trans h) nofun
    · exact he.symm.trans h
  refine ⟨fun h => all.output (limit h), fun h => all.ratio (limit h), fun {data} => ?_, all.cut, fun {data} h => ?_⟩
  · refine ⟨fun h => all.window.1 (limit h), fun h => ?_⟩
    rcases G.decodeAll_ended isBetween data limits with ⟨_, hn, _⟩ | he
    · exact nomatch hn.symm.trans ((hw data).2 h)
    · exact he.trans ((hw data).2 h)
  · show G.decodeAll isBetween data {} = G.decodeAll isBetween data limits
    unfold decodeAll
    rw [run_without_limits hG h]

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

/-- What a format of files keeps to whose streams take whole bytes and say their window in their first element. -/
structure SaysWindows (F : Format σ ε) (isBetween : σ → Bool) : Prop where
  /-- Between two streams a decoder is in the state that it starts in, -/
  between : ∀ {s}, isBetween s = true ↔ s = F.start
  /-- and a stream has a byte at least. -/
  waits : ∀ out data, F.next F.start out data (8 * data.size) = .needsInput
  /-- The first element adds nothing to the output. -/
  first : ∀ {out data pos p s' pos'}, F.next F.start out data pos = .ok (.more p s') pos' →
    p.size = 0 ∧ F.window (F.settle s') = F.window s'
  /-- No other one asks for a larger window. -/
  later : ∀ {s out data pos p s' pos'}, s ≠ F.start → F.next s out data pos = .ok (.more p s') pos' →
    F.window s' ≤ F.window s ∧ F.window (F.settle s') = F.window s'
  /-- Every element ends where a byte does. -/
  bytes : ∀ {s out data pos element pos'}, F.next s out data pos = .ok element pos' → pos % 8 = 0 → pos' % 8 = 0

/-- That the first element of a stream asks for the same window whatever the output before it is. -/
def SaysTheSame (F : Format σ ε) : Prop :=
  ∀ out data pos, F.said (F.next F.start out data pos) = F.said (F.next F.start .empty data pos)

/-- A stream of a file asks for a window of more than `n` bytes: the first one, or one that comes after a file which is taken.
`F` is the format of one stream, and so says where the streams before end, and what the bytes that follow them ask for. `decode`
is the decoder of files with the limits of the output only, which may stop it before it gets there. -/
def AsksInFile (F : Format σ ε) (decode : ByteArray → Decoded ε) (data : ByteArray) (n : Nat) : Prop :=
  n < F.asked data ∨ ∃ before rest, data = before ++ rest ∧ (decode before).ended = .done ∧
    InFile (F.decode ·) before (decode before) ∧ n < F.asked rest

/-- A limit of the window stops a run, or changes nothing. -/
theorem runFrom_without_window (hF : F.Lawful) (limits : Limits) (data : ByteArray) {pos : Nat} (hp : pos ≤ 8 * data.size)
    (out : ByteArray) (s : σ) : (F.runFrom limits data pos out s).why = .limit .window ∨
      F.runFrom limits data pos out s = F.runFrom { limits with window := none } data pos out s := by
  refine runFrom_induction hF limits data (P := fun pos out s => (F.runFrom limits data pos out s).why = .limit .window ∨
    F.runFrom limits data pos out s = F.runFrom { limits with window := none } data pos out s)
    (fun pos out s hp ih => ?_) hp out s
  cases hn : F.next s out data pos with
  | needsInput => rw [runFrom_needsInput hn, runFrom_needsInput hn]; exact .inr rfl
  | error e => rw [runFrom_error hn, runFrom_error hn]; exact .inr rfl
  | ok element pos' =>
    cases hl : limits.exceeded ((pos' + 7) / 8) (out.size + element.piece.size) with
    | some l => rw [runFrom_limit hn hl, runFrom_limit (limits := { limits with window := none }) hn hl]; exact .inr rfl
    | none =>
      cases element with
      | last p => rw [runFrom_last hn hl, runFrom_last (limits := { limits with window := none }) hn hl]; exact .inr rfl
      | more p s' =>
        cases hw : limits.refuses (F.window s') with
        | true => rw [runFrom_window hn hl hw]; exact .inl rfl
        | false =>
          rw [runFrom_step hF hp hn hl hw, runFrom_step (limits := { limits with window := none }) hF hp hn hl rfl]
          exact ih p s' pos' hn hl hw

/-- How a file ends that is taken: between two streams, at the end of the input. -/
theorem decodeAll_done (hF : F.Lawful) (hg : F.GoesOn) {isBetween : σ → Bool} {data : ByteArray} {limits : Limits}
    (h : (F.decodeAll isBetween data limits).ended = .done) : ∃ out s, 0 < data.size ∧ isBetween s = true ∧
      F.runFrom limits data 0 .empty F.start = ⟨.needsInput, 8 * data.size, out, s⟩ := by
  have never := runFrom_goes_on hF hg limits data (Nat.zero_le _) .empty F.start
  unfold decodeAll at h
  generalize F.runFrom limits data 0 .empty F.start = stop at h never
  obtain ⟨why, pos, out, s⟩ := stop
  cases why with
  | needsInput =>
    dsimp only at h
    split at h
    · next hw =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
      obtain ⟨⟨hb, h0⟩, rfl⟩ := hw
      exact ⟨out, s, by omega, hb, rfl⟩
    · cases h
  | done => exact absurd rfl never
  | error | limit => cases h

/-- Where a stream begins in a file, a limit of the window stops the run when the stream asks for more. -/
theorem runFrom_asked (hF : F.Lawful) {isBetween : σ → Bool} (hs : F.SaysWindows isBetween) (same : F.SaysTheSame)
    {limits : Limits} {data : ByteArray} {i n : Nat} (hn : limits.window = some n) (ha : n < F.askedAt data i) {out : ByteArray}
    (ho : limits.Allows i out.size) : (F.runFrom limits data (8 * i) out F.start).why = .limit .window := by
  unfold askedAt at ha
  rw [← same out] at ha
  cases hr : F.next F.start out data (8 * i) with
  | needsInput | error => rw [hr] at ha; exact absurd ha (Nat.not_lt_zero n)
  | ok element pos' =>
    cases element with
    | last p => rw [hr] at ha; exact absurd ha (Nat.not_lt_zero n)
    | more p s' =>
      rw [hr] at ha
      have hf := (hF.steady _ _).forward hr
      have hl : limits.exceeded ((pos' + 7) / 8) (out.size + p.size) = Option.none := by
        rw [(hs.first hr).1]
        exact Limits.exceeded_none.2 (ho.mono (by omega) (Nat.le_refl _))
      have hw : limits.refuses (F.window s') = true := by
        unfold Limits.refuses
        rw [hn, Option.any_some]
        exact decide_eq_true ha
      rw [runFrom_window hr hl hw]

/-- A limit of the window stops a run over a file exactly where a stream asks for more that begins after a file which is taken. -/
theorem window_in_run (hF : F.Lawful) (hg : F.GoesOn) {isBetween : σ → Bool} (hs : F.SaysWindows isBetween)
    (same : F.SaysTheSame) (limits : Limits) (data : ByteArray) :
    (F.decode data limits).ended = .limit .window ↔ ∃ n, limits.window = some n ∧
      ∃ i ≤ data.size, (i = 0 ∨ (F.decodeAll isBetween (data.extract 0 i) { limits with window := none }).ended = .done) ∧
        n < F.askedAt data i := by
  have none_used used : limits.Allows used (ByteArray.empty).size := ⟨fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _⟩
  constructor
  · -- Up to every state that the run gets to, the bytes before are what it was decoded from, without a limit of the window.
    have key := runFrom_induction hF limits data (P := fun pos out s => pos % 8 = 0 →
      (s ≠ F.start → limits.refuses (F.window s) = false) →
      F.runFrom { limits with window := none } (data.extract 0 (pos / 8)) 0 .empty F.start =
        F.runFrom { limits with window := none } (data.extract 0 (pos / 8)) pos out s →
      (F.runFrom limits data pos out s).why = .limit .window → ∃ n, limits.window = some n ∧
        ∃ i ≤ data.size, (i = 0 ∨ (F.decodeAll isBetween (data.extract 0 i) { limits with window := none }).ended = .done) ∧
          n < F.askedAt data i) (fun pos out s hp ih h8 hr hb h => ?_)
      (Nat.zero_le _) .empty F.start rfl (fun h => absurd rfl h) rfl
    · exact key
    cases hn : F.next s out data pos with
    | needsInput => rw [runFrom_needsInput hn] at h; cases h
    | error e => rw [runFrom_error hn] at h; cases h
    | ok element pos' =>
      cases hl : limits.exceeded ((pos' + 7) / 8) (out.size + element.piece.size) with
      | some l =>
        obtain ⟨l, _⟩ := l
        rw [runFrom_limit hn hl] at h
        cases h
        exact (Limits.exceeded_name hl).elim
      | none =>
        cases element with
        | last p => exact absurd hn hg
        | more p s' =>
          have hin := (hF.steady s out).inside hp hn
          have hfw := (hF.steady s out).forward hn
          have h8' := hs.bytes hn h8
          have hsize : (data.extract 0 (pos / 8)).size = pos / 8 := by rw [ByteArray.size_extract]; omega
          have hsize' : (data.extract 0 (pos' / 8)).size = pos' / 8 := by rw [ByteArray.size_extract]; omega
          cases hw : limits.refuses (F.window s') with
          | true =>
            obtain ⟨n, hlim, hlt⟩ := Limits.refuses_some hw
            -- Only the first element of a stream can ask for more, so the bytes before it are a file.
            have : s = F.start := Classical.byContradiction fun hne => by
              have := Limits.refuses_mono (hr hne) (hs.later hne hn).1
              rw [this] at hw
              cases hw
            subst this
            refine ⟨n, hlim, pos / 8, by omega, ?_, ?_⟩
            · by_cases h0 : pos = 0
              · exact .inl (by omega)
              · right
                have hwait := hs.waits out (data.extract 0 (pos / 8))
                rw [hsize, show 8 * (pos / 8) = pos by omega] at hwait
                show (F.decodeAll isBetween (data.extract 0 (pos / 8)) { limits with window := none }).ended = _
                unfold decodeAll
                rw [hb, runFrom_needsInput hwait]
                dsimp only
                rw [hsize, hs.between.2 rfl, decide_eq_true (by omega : 0 < pos), decide_eq_true (by omega : pos = 8 * (pos / 8))]
                rfl
            · unfold askedAt
              rw [show 8 * (pos / 8) = pos by omega, ← same out, hn]
              exact hlt
          | false =>
            rw [runFrom_step hF hp hn hl hw] at h
            refine ih p s' pos' hn hl hw h8' (fun _ => ?_) ?_ h
            · by_cases hstart : s = F.start
              · subst hstart; rw [(hs.first hn).2]; exact hw
              · rw [(hs.later hstart hn).2]; exact hw
            · -- With the bytes of the element too, the run gets to where it was, and one element further.
              have hagree : Agree (data.extract 0 (pos / 8)) (data.extract 0 (pos' / 8))
                  (8 * (data.extract 0 (pos / 8)).size) := by
                rw [hsize]
                exact agree_extract_extract data (by omega) (by omega)
              have hn' : F.next s out (data.extract 0 (pos' / 8)) pos = .ok (.more p s') pos' :=
                (hF.steady s out).same hn (agree_extract data (by omega) (by omega))
              rw [runFrom_more hF _ _ _ hagree (Nat.zero_le _) .empty F.start, hb,
                ← runFrom_more hF _ _ _ hagree (by omega) out s]
              exact runFrom_step (limits := { limits with window := none }) hF (by omega) hn' hl rfl
  · rintro ⟨n, hn, i, hi, h, ha⟩
    show (F.runFrom limits data 0 .empty F.start).why = _
    rcases h with rfl | h
    · exact runFrom_asked hF hs same hn ha (none_used 0)
    · obtain ⟨out, s, h0, hb, hr⟩ := decodeAll_done hF hg h
      have hsize : (data.extract 0 i).size = i := by rw [ByteArray.size_extract]; omega
      obtain rfl := hs.between.1 hb
      have hagree : Agree (data.extract 0 i) data (8 * (data.extract 0 i).size) := by
        rw [hsize]
        exact (agree_extract data hi (Nat.le_refl _)).symm
      rw [runFrom_more hF limits _ _ hagree (Nat.zero_le _) .empty F.start]
      rcases runFrom_without_window hF limits (data.extract 0 i) (Nat.zero_le _) .empty F.start with hw | hw
      · unfold Stop.goOn
        rw [hw]
        exact hw
      · have allowed := runFrom_allows hF limits (data.extract 0 i) (Nat.zero_le _) .empty F.start (none_used _)
        rw [hw, hr] at allowed ⊢
        dsimp only at allowed
        rw [hsize, show (8 * i + 7) / 8 = i by omega] at allowed
        unfold Stop.goOn
        dsimp only
        rw [hsize]
        exact runFrom_asked hF hs same hn ha allowed

/-- The first element of a stream in a file asks for the window that it asks for by itself. -/
theorem said_start (hs : G.SaysWindows isBetween) (h : F.Repeats G isBetween place)
    (hw : ∀ n s, G.window (place n s) = F.window s) (h0 : F.window F.start = 0) (out data : ByteArray) (pos : Nat) :
    G.said (G.next G.start out data pos) = F.said (F.next F.start .empty data pos) := by
  have hn := h.next out .empty F.start data pos
  rw [ByteArray.append_empty, hs.between.1 (h.between.2 rfl)] at hn
  rw [hn]
  cases F.next F.start .empty data pos with
  | needsInput | error => rfl
  | ok element pos => cases element with
    | more p s => exact hw _ _
    | last p => exact (hw _ _).trans h0

theorem says_the_same (hs : G.SaysWindows isBetween) (h : F.Repeats G isBetween place)
    (hw : ∀ n s, G.window (place n s) = F.window s) (h0 : F.window F.start = 0) : G.SaysTheSame := fun out data pos => by
  rw [said_start hs h hw h0, said_start hs h hw h0]

/-- What the stream that begins in a file after some whole bytes asks for is what it asks for by itself. -/
theorem askedAt_append (hF : F.Lawful) (hs : G.SaysWindows isBetween) (h : F.Repeats G isBetween place)
    (hw : ∀ n s, G.window (place n s) = F.window s) (h0 : F.window F.start = 0) (before rest : ByteArray) :
    G.askedAt (before ++ rest) before.size = F.asked rest := by
  unfold asked askedAt
  rw [said_start hs h hw h0, show 8 * before.size = 8 * before.size + 0 from rfl, (hF.steady F.start .empty).moved, Nat.mul_zero]
  cases F.next F.start .empty rest 0 with
  | needsInput | error => rfl
  | ok element pos => cases element <;> rfl

/-- spec 062 FR2: a limit of the window stops a file exactly when one of its streams asks for more: the first one, or one that
comes after a file which is taken. -/
theorem window_in_files (hF : F.Lawful) (hG : G.Lawful) (hg : G.GoesOn) (hs : G.SaysWindows isBetween)
    (h : F.Repeats G isBetween place) (hw : ∀ n s, G.window (place n s) = F.window s) (h0 : F.window F.start = 0)
    (limits : Limits) (data : ByteArray) : (G.decode data limits).ended = .limit .window ↔
      ∃ n, limits.window = some n ∧ F.AsksInFile (G.decodeAll isBetween · { limits with window := none }) data n := by
  have first (data : ByteArray) : G.askedAt data 0 = F.asked data := by
    have := askedAt_append hF hs h hw h0 .empty data
    rwa [ByteArray.empty_append] at this
  rw [window_in_run hG hg hs (says_the_same hs h hw h0)]
  refine exists_congr fun n => and_congr_right fun _ => ⟨fun ⟨i, hi, hd, ha⟩ => ?_, fun hd => ?_⟩
  · rcases hd with rfl | hd
    · exact .inl (first data ▸ ha)
    · have hsize : (data.extract 0 i).size = i := by rw [ByteArray.size_extract]; omega
      have split : data = data.extract 0 i ++ data.extract i data.size := by
        rw [ByteArray.extract_append_extract, Nat.zero_min, ByteArray.extract_zero_max_size]
      refine .inr ⟨_, _, split, hd, (faithful_to_files hF hG h _).streams (by rw [hd]; nofun), ?_⟩
      rw [← askedAt_append hF hs h hw h0, ← split, hsize]
      exact ha
  · rcases hd with ha | ⟨before, rest, rfl, hd, _, ha⟩
    · exact ⟨0, Nat.zero_le _, .inl rfl, first data ▸ ha⟩
    · refine ⟨before.size, by rw [ByteArray.size_append]; omega, .inr ?_, ?_⟩
      · rw [extract_first]; exact hd
      · rw [askedAt_append hF hs h hw h0]; exact ha

/-- What a whole stream asks for is the same whatever follows it. -/
theorem asked_append (hF : F.Lawful) {data : ByteArray} (hd : (F.decode data).ended = .done) (more : ByteArray) :
    F.asked (data ++ more) = F.asked data := by
  replace hd : (F.runFrom {} data 0 .empty F.start).why = .done := hd
  unfold asked askedAt
  rw [Nat.mul_zero]
  cases hn : F.next F.start .empty data 0 with
  | needsInput => rw [runFrom_needsInput hn] at hd; cases hd
  | error e => rw [runFrom_error hn] at hd; cases hd
  | ok element pos =>
    have inside := (hF.steady F.start .empty).inside (Nat.zero_le _) hn
    have agree : Agree data (data ++ more) (8 * data.size) :=
      agree_of_extract (Nat.le_refl _) (by rw [extract_first, ByteArray.extract_zero_size])
    rw [(hF.steady F.start .empty).same hn (agree.mono (by omega))]

/-- A file of whole streams asks for no more than the one of them that asks for the most. -/
theorem _root_.Compression.InSeries.asks (hF : F.Lawful) (h : F.Repeats G isBetween place) {each : (input stream : ByteArray) → Prop}
    {n : Nat} (whole : ∀ {input stream}, each input stream → F.decode stream = ⟨input, stream.size, .done⟩ ∧ F.asked stream ≤ n)
    {decode : ByteArray → Decoded ε} {input data : ByteArray} (hs : InSeries each input data) : ¬ F.AsksInFile decode data n := by
  have same {a b : ByteArray} (he : (F.decode a).ended = .done) (hu : (F.decode a).used = a.size) :
      F.decode (a ++ b) = F.decode a :=
    (faithful hF {}).same (by rw [he]; rfl) (by rw [hu, extract_first, ByteArray.extract_zero_size])
  -- A whole stream that such a file begins with is its first one.
  have rest {input data : ByteArray} (hs : InSeries each input data) {a b : ByteArray} (hab : data = a ++ b)
      (he : (F.decode a).ended = .done) (hu : (F.decode a).used = a.size) : b.size = 0 ∨ ∃ input', InSeries each input' b := by
    have used := congrArg Decoded.used (same (b := b) he hu)
    rw [hu, ← hab] at used
    cases hs with
    | one hs =>
      rw [(whole hs).1] at used
      have := congrArg ByteArray.size hab
      rw [ByteArray.size_append] at this
      exact .inl (by dsimp only at used; omega)
    | @more _ stream input' data' hs hs' =>
      have ⟨hw, _⟩ := whole hs
      rw [same (by rw [hw]) (by rw [hw]), hw] at used
      have second := congrArg (fun d : ByteArray => d.extract a.size d.size) hab
      rw [extract_rest, ← show stream.size = a.size from used, extract_rest] at second
      exact .inr ⟨input', second ▸ hs'⟩
  have first {input data : ByteArray} (hs : InSeries each input data) : F.asked data ≤ n := by
    cases hs with
    | one hs => exact (whole hs).2
    | more hs _ => rw [asked_append hF (by rw [(whole hs).1])]; exact (whole hs).2
  rintro (ha | ⟨before, after, rfl, he, hi, ha⟩)
  · exact absurd ha (Nat.not_lt.2 (first hs))
  · generalize decode before = d at he hi
    induction hi generalizing input with
    | single hu =>
      rcases rest hs rfl he (hu he) with h0 | ⟨_, hs'⟩
      · -- Nothing asks for nothing.
        have := h.waits after
        rw [h0, Nat.mul_zero] at this
        unfold asked askedAt at ha
        rw [Nat.mul_zero, this] at ha
        exact absurd ha (Nat.not_lt_zero _)
      · exact absurd ha (Nat.not_lt.2 (first hs'))
    | @after first' more d h1 h2 h3 _ ih =>
      rcases rest hs (ByteArray.append_assoc) h1 h2 with h0 | ⟨_, hs'⟩
      · rw [ByteArray.size_append] at h0
        omega
      · exact ih hs' he

end Format

end Compression
