import Compression.Brotli.Stream
import Compression.Decode

/-!
# What holds of the Brotli decoder
-/

namespace Compression.Brotli

open Reader

/-! ## Its readers are steady -/

theorem steady_codeOf (most : Nat) (lengths : List Nat) (e : Error) : (codeOf most lengths e).Steady := by
  unfold codeOf
  steady

theorem steady_readSymbols (a : Alphabet) (count : Nat) (read : List Nat) : (readSymbols a count read).Steady := by
  induction count generalizing read with
  | zero => exact steady_pure _
  | succ count ih =>
    unfold readSymbols
    steady
    exact ih _

theorem steady_readSimple (a : Alphabet) : (readSimple a).Steady := by
  unfold readSimple
  steady
  all_goals first | exact steady_readSymbols _ _ _ | exact steady_codeOf _ _ _

theorem steady_readCodeLengthLength : readCodeLengthLength.Steady := by
  unfold readCodeLengthLength
  steady

theorem steady_readCodeLengthLengths (order : List Nat) (used : Nat) (lengths : List Nat) :
    (readCodeLengthLengths order used lengths).Steady := by
  induction order generalizing used lengths with
  | nil => exact steady_pure _
  | cons s order ih =>
    unfold readCodeLengthLengths
    have := steady_readCodeLengthLength
    steady
    all_goals exact ih _ _

theorem steady_readCodeLengthCode (skip : Nat) : (readCodeLengthCode skip).Steady := by
  unfold readCodeLengthCode
  steady
  all_goals first | exact steady_readCodeLengthLengths _ _ _ | exact steady_codeOf _ _ _

theorem steady_readLengths (code : Code) (fuel left used previous : Nat) (r : Repeat) (read : List Nat) :
    (readLengths code fuel left used previous r read).Steady := by
  induction fuel generalizing left used previous r read with
  | zero => unfold readLengths; steady
  | succ fuel ih =>
    unfold readLengths
    have := code.steady_read (ε := Error)
    steady
    all_goals exact ih _ _ _ _ _

theorem steady_readCode (a : Alphabet) : (readCode a).Steady := by
  unfold readCode readComplex
  steady
  all_goals first
    | exact steady_readSimple _
    | exact steady_readCodeLengthCode _
    | exact steady_readLengths _ _ _ _ _ _ _
    | exact steady_codeOf _ _ _

theorem steady_readCodes (a : Alphabet) (count : Nat) (read : Array Code) : (readCodes a count read).Steady := by
  induction count generalizing read with
  | zero => exact steady_pure _
  | succ count ih => exact steady_bind (steady_readCode a) fun _ => ih _

theorem steady_readWindow (rules : Rules) : (readWindow rules).Steady := by
  unfold readWindow
  steady

theorem steady_readLength (count bits least : Nat) (e : Error) : (readLength count bits least e).Steady := by
  unfold readLength
  steady

theorem steady_readKind : readKind.Steady := by
  unfold readKind
  steady
  all_goals exact steady_readLength _ _ _ _

theorem steady_readCount : readCount.Steady := by
  unfold readCount
  steady

theorem steady_readBlockCount (code : Code) : (readBlockCount code).Steady := by
  unfold readBlockCount
  have := code.steady_read (ε := Error)
  steady

theorem steady_readTypes : readTypes.Steady := by
  unfold readTypes
  steady
  all_goals first
    | exact steady_readCount
    | exact steady_readCode _
    | exact steady_readBlockCount _

theorem Types.steady_next (t : Types) (b : Block) : (t.next b).Steady := by
  unfold next switch
  steady
  all_goals first
    | exact Full.steady_read _
    | exact steady_readBlockCount _

theorem steady_readMapValues (code : Code) (runs fuel left : Nat) (read : List Nat) :
    (readMapValues code runs fuel left read).Steady := by
  induction fuel generalizing left read with
  | zero => exact steady_pure _
  | succ fuel ih =>
    unfold readMapValues
    have := code.steady_read (ε := Error)
    steady
    all_goals exact ih _ _

theorem steady_readContextMap (size : Nat) : (readContextMap size).Steady := by
  unfold readContextMap
  steady
  all_goals first
    | exact steady_readCount
    | exact steady_readCode _
    | exact steady_readMapValues _ _ _ _ _

theorem steady_readModes (count : Nat) (read : Array Nat) : (readModes count read).Steady := by
  induction count generalizing read with
  | zero => exact steady_pure _
  | succ count ih => exact steady_bind (steady_number _) fun _ => ih _

theorem steady_readCodesOf (w : Window) (literalTypes commandTypes distanceTypes : Types) :
    (readCodesOf w literalTypes commandTypes distanceTypes).Steady := by
  unfold readCodesOf
  steady
  all_goals first
    | exact steady_readModes _ _
    | exact steady_readContextMap _
    | exact steady_readCodes _ _ _

theorem MetaBlock.steady_insert (m : MetaBlock) (literals length : Nat) (d : Option Nat) :
    (m.insert literals length d).Steady := by
  unfold insert
  steady

theorem steady_command (m : MetaBlock) : (command m).Steady := by
  unfold command
  steady
  all_goals first
    | exact MetaBlock.steady_insert _ _ _ _
    | exact Types.steady_next _ _
    | exact Full.steady_read _

theorem steady_literal (m : MetaBlock) (more length : Nat) (d : Option Nat) (out : ByteArray) :
    (literal m more length d out).Steady := by
  unfold literal
  steady
  all_goals first
    | exact Types.steady_next _ _
    | exact Full.steady_read _

theorem steady_distance (m : MetaBlock) (length : Nat) : (distance m length).Steady := by
  unfold distance
  steady
  all_goals first
    | exact Types.steady_next _ _
    | exact Full.steady_read _

theorem MetaBlock.steady_give (m : MetaBlock) (p : Piece) (isFree : Bool) : (m.give p isFree).Steady := by
  unfold give
  steady

theorem steady_copy (rules : Rules) (known : ByteArray) (m : MetaBlock) (length distance : Nat) (isLast isFree : Bool)
    (out : ByteArray) : (copy rules known m length distance isLast isFree out).Steady := by
  unfold copy
  steady
  all_goals exact MetaBlock.steady_give _ _ _

theorem steady_next (rules : Rules) (known : ByteArray) (most : Option Nat) (s : State) (out : ByteArray) :
    (next rules known most s out).Steady := by
  cases s <;> unfold next
  case command => exact steady_command _
  case literal => exact steady_literal _ _ _ _ _
  case distance => exact steady_distance _ _
  case copy => exact steady_copy _ _ _ _ _ _ _ _
  all_goals steady
  all_goals first
    | exact steady_readWindow _
    | exact steady_readKind
    | exact steady_readTypes
    | exact steady_readCodesOf _ _ _ _

/-! ## A stream comes to its end -/

theorem eager_readWindow (rules : Rules) : (readWindow rules).Eager :=
  eager_bind eager_flag fun _ => by steady

theorem eager_readKind : readKind.Eager :=
  eager_bind eager_flag fun _ => by
    steady
    all_goals exact steady_readLength _ _ _ _

theorem number_lt {ε : Type} {n : Nat} {data : ByteArray} {pos a pos' : Nat}
    (h : (number n : Reader ε Nat) data pos = .ok a pos') : a < 2 ^ n := by
  unfold number at h
  split at h <;> cases h
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos n)

theorem readLength_le {count bits least : Nat} {e : Error} {data : ByteArray} {pos n pos' : Nat}
    (h : readLength count bits least e data pos = .ok n pos') : n ≤ 2 ^ (count * bits) := by
  unfold readLength at h
  obtain ⟨n', mid, h1, h2⟩ := bind_ok h
  split at h2 <;> cases h2
  exact number_lt h1

/-- "Each meta-block decompresses to a sequence of 0 to 16,777,216 (16 MiB) uncompressed bytes" (§2). -/
theorem readKind_length {data : ByteArray} {pos pos' : Nat} {kind : Kind} (h : readKind data pos = .ok kind pos') :
    match kind with
    | .uncompressed length | .compressed _ length => length ≤ 2 ^ 24
    | _ => True := by
  unfold readKind at h
  obtain ⟨isLast, _, _, h⟩ := bind_ok h
  obtain ⟨isEmpty, _, _, h⟩ := bind_ok h
  split at h
  · obtain ⟨_, _, _, h⟩ := bind_ok h
    cases h
    trivial
  · obtain ⟨nibbles, _, hn, h⟩ := bind_ok h
    have hn := number_lt hn
    split at h
    · obtain ⟨_, _, _, h⟩ := bind_ok h
      split at h
      · cases h
      · obtain ⟨_, _, _, h⟩ := bind_ok h
        obtain ⟨_, _, _, h⟩ := bind_ok h
        obtain ⟨_, _, _, h⟩ := bind_ok h
        cases h
        trivial
    · next hthree =>
      obtain ⟨length, _, hl, h⟩ := bind_ok h
      have hl : length ≤ 2 ^ 24 := Nat.le_trans (readLength_le hl) (Nat.pow_le_pow_right (by decide) (by omega))
      obtain ⟨_, _, _, h⟩ := bind_ok h
      split at h
      · obtain ⟨_, _, _, h⟩ := bind_ok h
        cases h
        exact hl
      · cases h
        exact hl

/-! ### What an element does to the budget -/

theorem MetaBlock.inCommand_budget (m : MetaBlock) (literals length : Nat) (d : Option Nat) :
    (m.inCommand literals length d).left = m.left ∧ (m.inCommand literals length d).rank ≤ 2 := by
  cases literals
  · cases d <;> exact ⟨rfl, Nat.le_of_ble_eq_true rfl⟩
  · exact ⟨rfl, Nat.le_refl 2⟩

theorem MetaBlock.insert_budget {m : MetaBlock} {literals length : Nat} {d : Option Nat} {data : ByteArray} {pos pos' : Nat}
    {p : Piece} {s : State} (h : m.insert literals length d data pos = .ok (.more p s) pos') :
    s.left = m.left ∧ s.rank ≤ 2 := by
  unfold insert at h
  split at h <;> cases h
  exact m.inCommand_budget _ _ _

theorem command_budget {m : MetaBlock} {data : ByteArray} {pos pos' : Nat} {p : Piece} {s : State}
    (h : command m data pos = .ok (.more p s) pos') : s.left = m.left ∧ s.rank ≤ 2 := by
  unfold command at h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  dsimp only at h
  have := MetaBlock.insert_budget h
  exact this

/-- A meta-block ends with its last byte, and what is after it counts for nothing. -/
theorem MetaBlock.goOn_budget {m : MetaBlock} {s : State} {left rank : Nat} (hr : 0 < rank) (hs : s.left = m.left)
    (h : m.left ≠ 0 → 4 * m.left + s.rank < 4 * left + rank) :
    4 * (m.goOn s).left + (m.goOn s).rank < 4 * left + rank := by
  unfold goOn State.after
  split
  · split <;> (simp only [State.left, State.rank]; omega)
  · next hl => rw [hs]; exact h hl

theorem MetaBlock.goOn_inCommand {m : MetaBlock} {before more length : Nat} {d : Option Nat} (h : m.left = before - 1) :
    4 * (m.goOn (m.inCommand more length d)).left + (m.goOn (m.inCommand more length d)).rank < 4 * before + 2 := by
  have hc := m.inCommand_budget more length d
  exact goOn_budget (by decide) hc.1 fun hl => by omega

theorem literal_budget {m : MetaBlock} {more length : Nat} {d : Option Nat} {out data : ByteArray} {pos pos' : Nat} {p : Piece}
    {s : State} (h : literal m more length d out data pos = .ok (.more p s) pos') :
    4 * s.left + s.rank < 4 * m.left + 2 := by
  unfold literal at h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  cases h
  exact MetaBlock.goOn_inCommand rfl

theorem distance_budget {m : MetaBlock} {length : Nat} {data : ByteArray} {pos pos' : Nat} {p : Piece} {s : State}
    (h : distance m length data pos = .ok (.more p s) pos') :
    s.left = m.left ∧ (s.rank ≤ 1 ∨ s.rank ≤ 4 ∧ pos < pos') := by
  unfold distance at h
  obtain ⟨_, _, h1, h⟩ := bind_ok h
  obtain ⟨_, _, h2, h⟩ := bind_ok h
  have h1 := (Types.steady_next _ _).forward h1
  have h2 := (Full.steady_read _).forward h2
  dsimp only at h
  split at h
  · split at h <;> cases h
    exact ⟨rfl, .inl (Nat.le_refl 1)⟩
  · split at h
    · cases h
      exact ⟨rfl, .inl (Nat.le_refl 1)⟩
    · obtain ⟨_, _, h3, h⟩ := bind_ok h
      have h3 := eager_number (Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_add_right 1 _)) h3
      cases h
      exact ⟨rfl, .inr ⟨Nat.le_refl 4, by omega⟩⟩

theorem MetaBlock.give_budget {m : MetaBlock} {p : Piece} {isFree : Bool} {data : ByteArray} {pos pos' : Nat} {p' : Piece}
    {s : State} (h : m.give p isFree data pos = .ok (.more p' s) pos') :
    4 * s.left + s.rank < 4 * m.left + if isFree then 1 else 4 := by
  unfold give at h
  split at h
  · cases h
  · next hl =>
    split at h <;> cases h
    next hf =>
    refine goOn_budget (by split <;> decide) rfl fun _ => ?_
    show 4 * (m.left - p.size) + 3 < _
    cases isFree
    · simp only [Bool.false_eq_true, ite_false]
      omega
    · simp only [Bool.true_and, decide_eq_true_eq] at hf
      simp only [ite_true]
      omega

theorem copy_budget {rules : Rules} {known : ByteArray} {m : MetaBlock} {length distance : Nat} {isLast isFree : Bool}
    {out data : ByteArray} {pos pos' : Nat} {p : Piece} {s : State}
    (h : copy rules known m length distance isLast isFree out data pos = .ok (.more p s) pos') :
    4 * s.left + s.rank < 4 * m.left + if isFree then 1 else 4 := by
  have push : (m.push distance isLast).left = m.left := by unfold MetaBlock.push; split <;> rfl
  unfold copy at h
  split at h
  · exact push ▸ MetaBlock.give_budget h
  · dsimp only at h
    split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · exact push ▸ MetaBlock.give_budget h
    · split at h
      · cases h
      · generalize transform? _ _ = word at h
        cases word with
        | none => cases h
        | some bs => exact MetaBlock.give_budget h

theorem lawful (rules : Rules) (known : ByteArray) (window : Option Nat) : (format rules known window).Lawful where
  steady := steady_next rules known window
  budget {s out data pos p s' pos'} hp h := by
    have hf := (steady_next rules known window s out).forward h
    have hi := (steady_next rules known window s out).inside hp h
    show 2 ^ 27 * (8 * data.size - pos') + 4 * s'.left + s'.rank < 2 ^ 27 * (8 * data.size - pos) + 4 * s.left + s.rank
    have less : 2 ^ 27 * (8 * data.size - pos') ≤ 2 ^ 27 * (8 * data.size - pos) :=
      Nat.mul_le_mul_left _ (by omega)
    -- A bit counts for more than anything else.
    have bit (hb : pos < pos') (hs : 4 * s'.left + s'.rank < 2 ^ 27) :
        2 ^ 27 * (8 * data.size - pos') + 4 * s'.left + s'.rank < 2 ^ 27 * (8 * data.size - pos) + 4 * s.left + s.rank := by
      have : 2 ^ 27 * (8 * data.size - pos' + 1) ≤ 2 ^ 27 * (8 * data.size - pos) := Nat.mul_le_mul_left _ (by omega)
      omega
    replace h : next rules known window s out data pos = .ok (.more p s') pos' := h
    cases s with
    | start =>
      unfold next at h
      obtain ⟨_, _, h1, h⟩ := bind_ok h
      have h1 := eager_readWindow rules h1
      split at h <;> cases h
      exact bit h1 (by show 0 < 2 ^ 27; decide)
    | header window past =>
      unfold next at h
      obtain ⟨kind, _, h1, h⟩ := bind_ok h
      have hl := readKind_length h1
      have hb := eager_readKind h1
      cases kind with
      | none => cases h
      | metadata isLast length =>
        cases h
        exact bit hb (by simp only [State.left, State.rank]; omega)
      | uncompressed length =>
        cases h
        exact bit hb (by simp only [State.left, State.rank]; omega)
      | compressed isLast length =>
        dsimp only at h
        obtain ⟨_, _, h2, h⟩ := bind_ok h
        obtain ⟨_, _, h3, h⟩ := bind_ok h
        obtain ⟨_, _, h4, h⟩ := bind_ok h
        obtain ⟨_, _, h5, h⟩ := bind_ok h
        have h2 := steady_readTypes.forward h2
        have h3 := steady_readTypes.forward h3
        have h4 := steady_readTypes.forward h4
        have h5 := (steady_readCodesOf _ _ _ _).forward h5
        cases h
        exact bit (by omega) (by simp only [State.left, State.rank]; omega)
    | metadata window past isLast length =>
      unfold next at h
      obtain ⟨_, _, _, h⟩ := bind_ok h
      cases h
      unfold State.after
      split <;> (simp only [State.left, State.rank]; omega)
    | uncompressed window past more =>
      unfold next at h
      obtain ⟨_, _, h1, h⟩ := bind_ok h
      cases h
      cases more <;> (simp only [State.left, State.rank]; omega)
    | command m =>
      have := command_budget h
      simp only [State.rank, State.left] at this ⊢
      omega
    | literal m more length d =>
      have := literal_budget h
      simp only [State.rank, State.left] at this ⊢
      omega
    | distance m length =>
      have := distance_budget h
      simp only [State.rank, State.left] at this ⊢
      rcases this with ⟨hl, hr | ⟨hr, hb⟩⟩
      · omega
      · have : 2 ^ 27 * (8 * data.size - pos' + 1) ≤ 2 ^ 27 * (8 * data.size - pos) := Nat.mul_le_mul_left _ (by omega)
        omega
    | copy m length distance isLast isFree =>
      have := copy_budget h
      simp only [State.rank, State.left] at this ⊢
      omega
    | finish =>
      unfold next at h
      obtain ⟨_, _, _, h⟩ := bind_ok h
      cases h

/-- spec 062 FR2: limits change nothing unless they stop the run, the one of the window among them. -/
theorem brotli_unlimited {data dictionary : ByteArray} {limits : Limits} {rules : Rules}
    (h : ∀ l, (decode data limits rules dictionary).ended ≠ .limit l) :
    decode data {} rules dictionary = decode data limits rules dictionary := by
  have hw : (format rules dictionary none).decode data limits = decode data limits rules dictionary := by
    refine Format.decode_over (lawful rules dictionary limits.window) (lawful rules dictionary none) rfl rfl
      (fun s out data pos => ?_) h
    cases s with
    | start =>
      show Reader.bind (readWindow rules) _ data pos = Reader.bind (readWindow rules) _ data pos ∨
        ∃ l pos', Reader.bind (readWindow rules) _ data pos = _
      unfold Reader.bind
      cases readWindow rules data pos with
      | needsInput => exact .inl rfl
      | error e => exact .inl rfl
      | ok w pos' =>
        dsimp only
        split
        · exact .inr ⟨_, _, rfl⟩
        · exact .inl rfl
    | _ => exact .inl rfl
  have ho : (format rules dictionary none).decode data {} = (format rules dictionary none).decode data limits :=
    Format.decode_unlimited (lawful rules dictionary none) (by rw [hw]; exact h)
  exact ho.trans hw

/-- spec 062 FR4: the decoder uses exactly the bytes of the stream it decodes. Whatever follows them, the result is the same, and
with fewer it asks for more. -/
theorem brotli_consumes_its_stream {data dictionary : ByteArray} {limits : Limits} {rules : Rules}
    (hd : (decode data limits rules dictionary).ended = .done) :
    (∀ data', data'.extract 0 (decode data limits rules dictionary).used =
        data.extract 0 (decode data limits rules dictionary).used →
      decode data' limits rules dictionary = decode data limits rules dictionary) ∧
    ∀ n < (decode data limits rules dictionary).used,
      (decode (data.extract 0 n) limits rules dictionary).ended = .needsInput :=
  ⟨fun _ h => Format.decode_same (lawful rules dictionary limits.window) hd h,
    fun _ hn => Format.decode_needsInput (lawful rules dictionary limits.window) hd hn⟩

end Compression.Brotli
