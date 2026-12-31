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
  have := codeLengthLengths.steady_read (ε := Error)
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

theorem steady_readLengths (code : Code) (left again used previous : Nat) (r : Repeat) (read : List Nat) :
    (readLengths code left again used previous r read).Steady := by
  induction left generalizing again used previous r read with
  | zero => unfold readLengths; steady
  | succ left ih =>
    cases again with
    | succ again => exact ih _ _ _ _ _
    | zero =>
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
  unfold readWindow ofWindowBits
  have := windowBits.steady_read (ε := Error)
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
  have := countRows.steady_read (ε := Error)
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

theorem Types.steady_next (rules : Rules) (t : Types) (b : Block) : (t.next rules b).Steady := by
  unfold next switch
  steady
  all_goals first
    | exact Full.steady_read _
    | exact steady_readBlockCount _

theorem steady_readMapValues (code : Code) (runs left zeros : Nat) (read : List Nat) :
    (readMapValues code runs left zeros read).Steady := by
  induction left generalizing zeros read with
  | zero => exact steady_pure _
  | succ left ih =>
    cases zeros with
    | succ zeros => exact ih _ _
    | zero =>
      unfold readMapValues
      have := code.steady_read (ε := Error)
      steady
      all_goals exact ih _ _

theorem steady_readRuns : readRuns.Steady := by
  unfold readRuns
  steady

theorem steady_readContextMap (rules : Rules) (size : Nat) : (readContextMap rules size).Steady := by
  unfold readContextMap
  steady
  all_goals first
    | exact steady_readCount
    | exact steady_readRuns
    | exact steady_readCode _
    | exact steady_readMapValues _ _ _ _ _

theorem steady_readModes (count : Nat) (read : Array Nat) : (readModes count read).Steady := by
  induction count generalizing read with
  | zero => exact steady_pure _
  | succ count ih => exact steady_bind (steady_number _) fun _ => ih _

theorem steady_readCodesOf (rules : Rules) (w : Window) (literalTypes commandTypes distanceTypes : Types) :
    (readCodesOf rules w literalTypes commandTypes distanceTypes).Steady := by
  unfold readCodesOf
  steady
  all_goals first
    | exact steady_readModes _ _
    | exact steady_readContextMap _ _
    | exact steady_readCodes _ _ _

theorem MetaBlock.steady_insert (m : MetaBlock) (literals length : Nat) (d : Option Nat) :
    (m.insert literals length d).Steady := by
  unfold insert
  steady

theorem steady_command (rules : Rules) (m : MetaBlock) : (command rules m).Steady := by
  unfold command
  steady
  all_goals first
    | exact MetaBlock.steady_insert _ _ _ _
    | exact Types.steady_next _ _ _
    | exact Full.steady_read _

theorem steady_literal (rules : Rules) (m : MetaBlock) (more length : Nat) (d : Option Nat) (out : ByteArray) :
    (literal rules m more length d out).Steady := by
  unfold literal
  steady
  all_goals first
    | exact Types.steady_next _ _ _
    | exact Full.steady_read _

theorem steady_distance (rules : Rules) (m : MetaBlock) (length : Nat) : (distance rules m length).Steady := by
  unfold distance
  steady
  all_goals first
    | exact Types.steady_next _ _ _
    | exact Full.steady_read _

theorem MetaBlock.steady_give (m : MetaBlock) (p : Piece) : (m.give p).Steady := by
  unfold give
  steady

theorem steady_copy (rules : Rules) (shared : Shared) (m : MetaBlock) (length distance : Nat) (isLast : Bool)
    (out : ByteArray) : (copy rules shared m length distance isLast out).Steady := by
  unfold copy
  steady
  all_goals exact MetaBlock.steady_give _ _

theorem MetaBlock.steady_finish (rules : Rules) (m : MetaBlock) : (m.finish rules).Steady := by
  unfold finish
  steady

theorem steady_next (rules : Rules) (shared : Shared) (s : State) (out : ByteArray) : (next rules shared s out).Steady := by
  cases s <;> unfold next
  case command => exact steady_command _ _
  case literal => exact steady_literal _ _ _ _ _ _
  case distance => exact steady_distance _ _ _
  case whole => exact MetaBlock.steady_finish _ _
  case copy => exact steady_copy _ _ _ _ _ _ _
  all_goals steady
  all_goals first
    | exact steady_readWindow _
    | exact steady_readKind
    | exact steady_readTypes
    | exact steady_readCodesOf _ _ _ _ _

/-! ## A stream comes to its end -/

/-- What follows the code of WBITS. -/
theorem steady_ofWindowBits (rules : Rules) (bits : Option Nat) : (ofWindowBits rules bits).Steady := by
  unfold ofWindowBits
  steady

theorem eager_readWindow (rules : Rules) : (readWindow rules).Eager := by
  have takes : ∃ zero one, windowBits = .node zero one := ⟨_, _, rfl⟩
  obtain ⟨zero, one, h⟩ := takes
  unfold readWindow
  rw [h]
  intro data pos window pos' h
  obtain ⟨bits, mid, h1, h2⟩ := bind_ok h
  exact Nat.lt_of_lt_of_le (Tree.eager_read zero one h1) ((steady_ofWindowBits rules bits).forward h2)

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

theorem nibbles_le (pattern : Nat) : Gen.Brotli.nibbles[pattern]! ≤ 6 := by
  by_cases h : pattern < 4
  · have : ∀ i < 4, Gen.Brotli.nibbles[i]! ≤ 6 := by decide +kernel
    exact this pattern h
  · rw [getElem!_neg Gen.Brotli.nibbles pattern h]
    decide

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
  · obtain ⟨pattern, _, _, h⟩ := bind_ok h
    have hn : Gen.Brotli.nibbles[pattern]! ≤ 6 := nibbles_le pattern
    dsimp only at h
    generalize Gen.Brotli.nibbles[pattern]! = nibbles at h hn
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
      have hl : length ≤ 2 ^ 24 :=
        Nat.le_trans (readLength_le hl) (Nat.pow_le_pow_right (by decide) (by rw [show Gen.Brotli.MLEN.1 = 4 from rfl]; omega))
      obtain ⟨_, _, _, h⟩ := bind_ok h
      split at h
      · obtain ⟨_, _, _, h⟩ := bind_ok h
        cases h
        exact hl
      · cases h
        exact hl

/-! ### What an element does to the budget -/

/-- More than any block count is: 16625 and what 24 extra bits say. -/
def mostCount : Nat := 16625 + 2 ^ 24

/-- "The number of extra bits can be 0..24, and it is dependent on the block count code" (§6): each code has some. -/
theorem readBlockCount_takes {code : Code} {data : ByteArray} {pos n pos' : Nat} (h : readBlockCount code data pos = .ok n pos') :
    n < mostCount ∧ pos < pos' := by
  unfold readBlockCount at h
  obtain ⟨s, _, h1, h⟩ := bind_ok h
  have h1 := (Full.steady_read _).forward h1
  cases hr : Gen.Brotli.blockCounts[s]? with
  | none => rw [hr] at h; cases h
  | some row =>
    obtain ⟨first, extra⟩ := row
    rw [hr] at h
    obtain ⟨more, _, h2, h⟩ := bind_ok h
    cases h
    have all : ∀ i < Gen.Brotli.blockCounts.size, ∀ row, Gen.Brotli.blockCounts[i]? = some row →
        row.1 + 2 ^ row.2 ≤ mostCount ∧ 0 < row.2 := by decide +kernel
    have ⟨h3, h4⟩ := all s (Array.getElem?_eq_some_iff.1 hr).1 _ hr
    have h5 := number_lt h2
    have h6 := eager_number h4 h2
    exact ⟨by dsimp only at h3; omega, by omega⟩

/-- A block goes on, or a new one takes bits. -/
theorem Types.next_takes {rules : Rules} {t : Types} {b b' : Block} {data : ByteArray} {pos pos' : Nat}
    (h : t.next rules b data pos = .ok b' pos') : (b' = b ∧ 0 < b.left) ∨ (pos < pos' ∧ b'.left < mostCount) := by
  unfold Types.next at h
  split at h
  · unfold Types.switch at h
    cases hc : t.codes with
    | none => rw [hc] at h; cases h
    | some codes =>
      rw [hc] at h
      obtain ⟨symbol, _, h1, h⟩ := bind_ok h
      have h1 := (Full.steady_read _).forward h1
      dsimp only at h
      generalize t.typeOf b symbol = type at h
      by_cases hr : (rules.isHeldToUse && decide (type = b.type)) = true
      · rw [ite_eq_left hr] at h; cases h
      · rw [ite_eq_right hr] at h
        obtain ⟨_, _, h2, h⟩ := bind_ok h
        have := readBlockCount_takes h2
        cases h
        exact .inr ⟨by omega, this.1⟩
  · cases h
    exact .inl ⟨rfl, by omega⟩

theorem readTypes_left {data : ByteArray} {pos pos' : Nat} {t : Types} {b : Block} (h : readTypes data pos = .ok (t, b) pos') :
    b.left < mostCount := by
  unfold readTypes at h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  split at h
  · cases h
    show 16777216 < mostCount
    decide
  · obtain ⟨_, _, _, h⟩ := bind_ok h
    obtain ⟨_, _, _, h⟩ := bind_ok h
    obtain ⟨_, _, h2, h⟩ := bind_ok h
    cases h
    exact (readBlockCount_takes h2).1

theorem MetaBlock.inCommand_weight (m : MetaBlock) (literals length : Nat) (d : Option Nat) :
    (m.inCommand literals length d).weight ≤ 8 * m.commands.left + 4 * m.left + 7 := by
  cases literals
  · cases d
    · show 8 * m.commands.left + 4 * m.left + 6 ≤ _; omega
    · show 8 * m.commands.left + 4 * m.left + 5 ≤ _; omega
  · exact Nat.le_refl _

theorem command_budget {rules : Rules} {m : MetaBlock} {data : ByteArray} {pos pos' : Nat} {p : Piece} {s : State}
    (h : command rules m data pos = .ok (.more p s) pos') :
    s.weight < 8 * m.commands.left + 4 * m.left ∨ pos < pos' ∧ s.weight < 8 * mostCount + 4 * m.left := by
  unfold command at h
  obtain ⟨b, _, h1, h⟩ := bind_ok h
  obtain ⟨_, _, h2, h⟩ := bind_ok h
  obtain ⟨_, _, h3, h⟩ := bind_ok h
  obtain ⟨_, _, h4, h⟩ := bind_ok h
  have h1 := Types.next_takes h1
  have h2 := (Full.steady_read _).forward h2
  have h3 := (steady_number _).forward h3
  have h4 := (steady_number _).forward h4
  dsimp only at h
  unfold MetaBlock.insert at h
  split at h
  · cases h
  · cases h
    have weight (literals length : Nat) (d : Option Nat) :
        (({ m with commands := { b with left := b.left - 1 } } : MetaBlock).inCommand literals length d).weight ≤
          8 * (b.left - 1) + 4 * m.left + 7 := MetaBlock.inCommand_weight _ _ _ _
    rcases h1 with ⟨rfl, hb⟩ | ⟨hb, hc⟩
    · exact .inl (Nat.lt_of_le_of_lt (weight _ _ _) (by omega))
    · exact .inr ⟨by omega, Nat.lt_of_le_of_lt (weight _ _ _) (by omega)⟩

/-- A meta-block ends with its last byte. -/
theorem MetaBlock.goOn_weight {m : MetaBlock} {s : State} {most : Nat} (h1 : 1 < most) (h : m.left ≠ 0 → s.weight < most) :
    (m.goOn s).weight < most := by
  unfold goOn
  split
  · exact h1
  · next hl => exact h hl

theorem literal_budget {rules : Rules} {m : MetaBlock} {more length : Nat} {d : Option Nat} {out data : ByteArray}
    {pos pos' : Nat} {p : Piece} {s : State} (h : literal rules m more length d out data pos = .ok (.more p s) pos') :
    s.weight < 8 * m.commands.left + 4 * m.left + 7 := by
  unfold literal at h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  cases h
  refine MetaBlock.goOn_weight (by omega) fun hl => ?_
  refine Nat.lt_of_le_of_lt (MetaBlock.inCommand_weight _ _ _ _) ?_
  dsimp only at hl ⊢
  omega

theorem distance_budget {rules : Rules} {m : MetaBlock} {length : Nat} {data : ByteArray} {pos pos' : Nat} {p : Piece}
    {s : State} (h : distance rules m length data pos = .ok (.more p s) pos') :
    s.weight = 8 * m.commands.left + 4 * m.left + 5 := by
  unfold distance at h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  dsimp only at h
  split at h
  · split at h <;> cases h
    rfl
  · split at h
    · cases h
      rfl
    · obtain ⟨_, _, _, h⟩ := bind_ok h
      cases h
      rfl

theorem MetaBlock.give_budget {m : MetaBlock} {p : Piece} {data : ByteArray} {pos pos' : Nat} {p' : Piece} {s : State}
    (h : m.give p data pos = .ok (.more p' s) pos') : s.weight < 8 * m.commands.left + 4 * m.left + 5 := by
  unfold give at h
  split at h
  · cases h
  · cases h
    refine goOn_weight (by omega) fun _ => ?_
    show 8 * m.commands.left + 4 * (m.left - p.size) < _
    omega

theorem copy_budget {rules : Rules} {shared : Shared} {m : MetaBlock} {length distance : Nat} {isLast : Bool}
    {out data : ByteArray} {pos pos' : Nat} {p : Piece} {s : State}
    (h : copy rules shared m length distance isLast out data pos = .ok (.more p s) pos') :
    s.weight < 8 * m.commands.left + 4 * m.left + 5 := by
  have push : (m.push distance isLast).left = m.left ∧ (m.push distance isLast).commands = m.commands := by
    unfold MetaBlock.push; split <;> exact ⟨rfl, rfl⟩
  have pushed {q : Piece} (h : (m.push distance isLast).give q data pos = .ok (.more p s) pos') :
      s.weight < 8 * m.commands.left + 4 * m.left + 5 := by
    have := MetaBlock.give_budget h
    rwa [push.1, push.2] at this
  unfold copy at h
  split at h
  · exact pushed h
  · dsimp only at h
    split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · exact pushed h
    · generalize findWord _ _ _ = found at h
      cases found with
      | none => cases h
      | some bs =>
        dsimp only at h
        split at h
        · cases h
        · exact MetaBlock.give_budget h

theorem lawful (rules : Rules) (shared : Shared) : (format rules shared).Lawful where
  steady s out := (steady_next rules shared s out).settled
  budget {s out data pos p s' pos'} hp h := by
    have hf := (steady_next rules shared s out).forward h
    have hi := (steady_next rules shared s out).inside hp h
    show 2 ^ 28 * (8 * data.size - pos') + s'.weight < 2 ^ 28 * (8 * data.size - pos) + s.weight
    -- It is enough that the weight gets smaller, or that bits are taken, one of which counts for more than any weight.
    have less (hw : s'.weight < s.weight) : 2 ^ 28 * (8 * data.size - pos') + s'.weight < 2 ^ 28 * (8 * data.size - pos) + s.weight := by
      have : 2 ^ 28 * (8 * data.size - pos') ≤ 2 ^ 28 * (8 * data.size - pos) := Nat.mul_le_mul_left _ (by omega)
      omega
    have bit (hb : pos < pos') (hw : s'.weight < 2 ^ 28 + s.weight) :
        2 ^ 28 * (8 * data.size - pos') + s'.weight < 2 ^ 28 * (8 * data.size - pos) + s.weight := by
      have : 2 ^ 28 * (8 * data.size - pos' + 1) ≤ 2 ^ 28 * (8 * data.size - pos) := Nat.mul_le_mul_left _ (by omega)
      omega
    have hc : mostCount = 16793841 := by decide
    replace h : next rules shared s out data pos = .ok (.more p s') pos' := h
    cases s with
    | start =>
      unfold next at h
      obtain ⟨_, _, h1, h⟩ := bind_ok h
      have h1 := eager_readWindow rules h1
      cases h
      exact bit h1 (Nat.lt_of_lt_of_le (Nat.two_pow_pos 28) (Nat.le_add_right _ _))
    | header window past =>
      unfold next at h
      obtain ⟨kind, _, h1, h⟩ := bind_ok h
      have hl := readKind_length h1
      have hb := eager_readKind h1
      cases kind with
      | none => cases h
      | metadata isLast length =>
        cases h
        exact bit hb (by show 1 < _; omega)
      | uncompressed length =>
        cases h
        exact bit hb (by show 0 < _; omega)
      | compressed isLast length =>
        dsimp only at h
        obtain ⟨_, _, h2, h⟩ := bind_ok h
        obtain ⟨⟨_, commands⟩, _, h3, h⟩ := bind_ok h
        obtain ⟨_, _, h4, h⟩ := bind_ok h
        obtain ⟨_, _, h5, h⟩ := bind_ok h
        have hn := readTypes_left h3
        have h2 := steady_readTypes.forward h2
        have h3 := steady_readTypes.forward h3
        have h4 := steady_readTypes.forward h4
        have h5 := (steady_readCodesOf _ _ _ _ _).forward h5
        cases h
        exact bit (by omega) (by show 8 * commands.left + 4 * length < _; dsimp only at hl; omega)
    | metadata window past isLast length =>
      unfold next at h
      obtain ⟨_, _, _, h⟩ := bind_ok h
      cases h
      refine less ?_
      unfold State.after
      split <;> exact Nat.one_pos
    | uncompressed window past more =>
      unfold next at h
      obtain ⟨_, _, h1, h⟩ := bind_ok h
      have h1 := eager_number (by decide) h1
      cases h
      refine bit h1 ?_
      cases more <;> exact Nat.lt_of_lt_of_le (Nat.two_pow_pos 28) (Nat.le_add_right _ _)
    | command m =>
      rcases command_budget h with hw | ⟨hb, hw⟩
      · exact less hw
      · exact bit hb (by show _ < _ + (8 * m.commands.left + 4 * m.left); omega)
    | literal m more length d => exact less (literal_budget h)
    | distance m length => exact less (by rw [distance_budget h]; exact Nat.lt_succ_self _)
    | copy m length distance isLast => exact less (copy_budget h)
    | whole m =>
      unfold next MetaBlock.finish at h
      dsimp only at h
      split at h <;> cases h
      refine less ?_
      unfold State.after
      split <;> exact Nat.one_pos
    | finish =>
      unfold next at h
      obtain ⟨_, _, _, h⟩ := bind_ok h
      cases h

/-! ## The window -/

/-- A state that a decoder with this window can go on in: it is in the stream, and asks for no larger one. -/
def State.Inside (s : State) (w : Window) : Prop := s.window ≤ w.size ∧ s ≠ .start

theorem State.inside_after (isLast : Bool) (w : Window) (past : Past) : (State.after isLast w past).Inside w := by
  unfold State.after
  split
  · exact ⟨Nat.zero_le _, nofun⟩
  · exact ⟨Nat.le_refl _, nofun⟩

theorem MetaBlock.inside_goOn {m : MetaBlock} {s : State} (h : s.Inside m.header.window) : (m.goOn s).Inside m.header.window := by
  unfold goOn
  split
  · exact ⟨Nat.le_refl _, nofun⟩
  · exact h

theorem MetaBlock.inside_inCommand (m : MetaBlock) (literals length : Nat) (d : Option Nat) :
    (m.inCommand literals length d).Inside m.header.window := by
  cases literals
  · cases d <;> exact ⟨Nat.le_refl _, nofun⟩
  · exact ⟨Nat.le_refl _, nofun⟩

theorem inside_command {rules : Rules} {m : MetaBlock} {data : ByteArray} {pos pos' : Nat} {p : Piece} {s : State}
    (h : command rules m data pos = .ok (.more p s) pos') : s.Inside m.header.window := by
  unfold command at h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  dsimp only at h
  unfold MetaBlock.insert at h
  split at h <;> cases h
  exact MetaBlock.inside_inCommand _ _ _ _

theorem inside_literal {rules : Rules} {m : MetaBlock} {more length : Nat} {d : Option Nat} {out data : ByteArray}
    {pos pos' : Nat} {p : Piece} {s : State} (h : literal rules m more length d out data pos = .ok (.more p s) pos') :
    s.Inside m.header.window := by
  unfold literal at h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  cases h
  exact MetaBlock.inside_goOn (MetaBlock.inside_inCommand _ _ _ _)

theorem inside_distance {rules : Rules} {m : MetaBlock} {length : Nat} {data : ByteArray} {pos pos' : Nat} {p : Piece}
    {s : State} (h : distance rules m length data pos = .ok (.more p s) pos') : s.Inside m.header.window := by
  unfold distance at h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  dsimp only at h
  split at h
  · split at h <;> cases h
    exact ⟨Nat.le_refl _, nofun⟩
  · split at h
    · cases h
      exact ⟨Nat.le_refl _, nofun⟩
    · obtain ⟨_, _, _, h⟩ := bind_ok h
      cases h
      exact ⟨Nat.le_refl _, nofun⟩

theorem MetaBlock.inside_give {m : MetaBlock} {p : Piece} {data : ByteArray} {pos pos' : Nat} {p' : Piece}
    {s : State} (h : m.give p data pos = .ok (.more p' s) pos') : s.Inside m.header.window := by
  unfold give at h
  split at h
  · cases h
  · cases h
    exact MetaBlock.inside_goOn ⟨Nat.le_refl _, nofun⟩

theorem inside_copy {rules : Rules} {shared : Shared} {m : MetaBlock} {length distance : Nat} {isLast : Bool}
    {out data : ByteArray} {pos pos' : Nat} {p : Piece} {s : State}
    (h : copy rules shared m length distance isLast out data pos = .ok (.more p s) pos') : s.Inside m.header.window := by
  have push : (m.push distance isLast).header = m.header := by unfold MetaBlock.push; split <;> rfl
  unfold copy at h
  split at h
  · exact push ▸ MetaBlock.inside_give h
  · dsimp only at h
    split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · exact push ▸ MetaBlock.inside_give h
    · generalize findWord _ _ _ = found at h
      cases found with
      | none => cases h
      | some bs =>
        dsimp only at h
        split at h
        · cases h
        · exact MetaBlock.inside_give h

/-- What follows an element of a stream: the window of its header when that was read, and otherwise no larger one. -/
theorem next_window {rules : Rules} {shared : Shared} {s : State} {out data : ByteArray} {pos pos' : Nat} {p : Piece}
    {s' : State} (h : next rules shared s out data pos = .ok (.more p s') pos') :
    s' ≠ .start ∧ (s ≠ .start → s'.window ≤ s.window) := by
  cases s with
  | start =>
    unfold next at h
    obtain ⟨_, _, _, h⟩ := bind_ok h
    cases h
    exact ⟨nofun, fun h => absurd rfl h⟩
  | header window past =>
    unfold next at h
    obtain ⟨kind, _, _, h⟩ := bind_ok h
    cases kind with
    | none => cases h
    | metadata isLast length => cases h; exact ⟨nofun, fun _ => Nat.le_refl _⟩
    | uncompressed length => cases h; exact ⟨nofun, fun _ => Nat.le_refl _⟩
    | compressed isLast length =>
      dsimp only at h
      obtain ⟨_, _, _, h⟩ := bind_ok h
      obtain ⟨_, _, _, h⟩ := bind_ok h
      obtain ⟨_, _, _, h⟩ := bind_ok h
      obtain ⟨_, _, _, h⟩ := bind_ok h
      cases h
      exact ⟨nofun, fun _ => Nat.le_refl _⟩
  | metadata window past isLast length =>
    unfold next at h
    obtain ⟨_, _, _, h⟩ := bind_ok h
    cases h
    have := State.inside_after isLast window past
    exact ⟨this.2, fun _ => this.1⟩
  | uncompressed window past more =>
    unfold next at h
    obtain ⟨_, _, _, h⟩ := bind_ok h
    cases h
    cases more <;> exact ⟨nofun, fun _ => Nat.le_refl _⟩
  | command m => have := inside_command h; exact ⟨this.2, fun _ => this.1⟩
  | literal m more length d => have := inside_literal h; exact ⟨this.2, fun _ => this.1⟩
  | distance m length => have := inside_distance h; exact ⟨this.2, fun _ => this.1⟩
  | copy m length distance isLast => have := inside_copy h; exact ⟨this.2, fun _ => this.1⟩
  | whole m =>
    unfold next MetaBlock.finish at h
    dsimp only at h
    split at h <;> cases h
    have := State.inside_after m.header.isLast m.header.window m.past
    exact ⟨this.2, fun _ => this.1⟩
  | finish =>
    unfold next at h
    obtain ⟨_, _, _, h⟩ := bind_ok h
    cases h

/-- The first element says the window, and what follows does not change it. -/
theorem saysWindow (rules : Rules) (shared : Shared) : (format rules shared).SaysWindow where
  nothing {data p s' pos'} h := by
    obtain ⟨_, _, _, h⟩ := bind_ok h
    cases h
    exact ⟨rfl, rfl⟩
  later hs h := ⟨(next_window h).2 hs, rfl⟩
  once h := (next_window h).1

/-- spec 062 FR2: limits stop a stream when it says more, or asks for a larger window, and change nothing else. -/
theorem brotli_obeys (limits : Limits) (rules : Rules) (shared : Shared) :
    Format.Obeys limits (fun data n => n < (format rules shared).asked data)
      (decode · limits rules shared) (decode · {} rules shared) :=
  Format.obeys_asked (lawful rules shared) (saysWindow rules shared) limits

/-- spec 062 FR4: a stream is exactly the bytes that are used, whatever follows them; fewer ask for more; and an error stays. -/
theorem brotli_is_faithful (limits : Limits) (rules : Rules) (shared : Shared) :
    Faithful limits (decode · limits rules shared) :=
  Format.faithful (lawful rules shared) limits

end Compression.Brotli
