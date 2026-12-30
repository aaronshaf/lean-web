import Compression.Files
import Compression.Deflate.Inflate

/-!
# What holds of the DEFLATE decoder
-/

namespace Compression.Deflate

open Reader

theorem steady_readCodeLengthLengths (count : Nat) (order : List Nat) (lengths : Array Nat) :
    (readCodeLengthLengths count order lengths).Steady := by
  induction count generalizing order lengths with
  | zero => exact steady_pure _
  | succ count ih =>
    cases order with
    | nil => exact steady_pure _
    | cons s order => exact steady_bind (steady_number _) fun _ => ih _ _

theorem steady_codeLengthCode (lengths : List Nat) : (codeLengthCode lengths).Steady := by
  unfold codeLengthCode
  steady

theorem steady_readLengths (code : Code) (left again : Nat) (read : List Nat) : (readLengths code left again read).Steady := by
  induction left generalizing again read with
  | zero => exact steady_pure _
  | succ left ih =>
    cases again with
    | succ again => exact ih _ _
    | zero =>
      unfold readLengths
      have := code.steady_read (ε := Error)
      steady
      all_goals exact ih _ _

theorem steady_dynamicCodes (rules : Rules) : (dynamicCodes rules).Steady := by
  unfold dynamicCodes
  steady
  · exact steady_readCodeLengthLengths _ _ _
  · exact steady_codeLengthCode _
  · exact steady_readLengths _ _ _ _

theorem steady_header (rules : Rules) : (header rules).Steady := by
  unfold header
  have := steady_dynamicCodes rules
  steady

theorem steady_element (reaches : Nat → Nat → Bool) (codes : Codes) (last : Bool) (history : ByteArray) (start : Nat)
    (out : ByteArray) : (element reaches codes last history start out).Steady := by
  unfold element
  have := codes.literals.steady_read (ε := Error)
  have := codes.distances.steady_read (ε := Error)
  steady

theorem steady_nextWithin (reaches : Nat → Nat → Bool) (rules : Rules) (history : ByteArray) (start : Nat) (s : State)
    (out : ByteArray) : (nextWithin reaches rules history start s out).Steady := by
  cases s <;> unfold nextWithin
  · exact steady_header rules
  · steady
  · exact steady_element _ _ _ _ _ _

theorem steady_next (rules : Rules) (history : ByteArray) (start : Nat) (s : State) (out : ByteArray) :
    (next rules history start s out).Steady := steady_nextWithin _ rules history start s out

theorem eager_header (rules : Rules) : (header rules).Eager := by
  refine eager_bind (eager_number (by decide)) fun _ => ?_
  have := steady_dynamicCodes rules
  steady

theorem eager_element (reaches : Nat → Nat → Bool) (codes : Codes) (last : Bool) (history : ByteArray) (start : Nat)
    (out : ByteArray) : (element reaches codes last history start out).Eager := by
  refine eager_bind codes.literals.eager_read fun _ => ?_
  have := codes.distances.steady_read (ε := Error)
  steady

/-- Every element takes a bit at least. -/
theorem eager_nextWithin (reaches : Nat → Nat → Bool) (rules : Rules) (history : ByteArray) (start : Nat) (s : State)
    (out : ByteArray) : (nextWithin reaches rules history start s out).Eager := by
  cases s <;> unfold nextWithin
  · exact eager_header rules
  · exact eager_bind (eager_number (by decide)) fun _ => by steady
  · exact eager_element _ _ _ _ _ _

theorem eager_next (rules : Rules) (history : ByteArray) (start : Nat) (s : State) (out : ByteArray) :
    (next rules history start s out).Eager := eager_nextWithin _ rules history start s out

/-- An element is the same wherever its stream's output begins. -/
theorem next_moved (rules : Rules) (history before : ByteArray) (s : State) (out : ByteArray) :
    next rules history before.size s (before ++ out) = next rules history 0 s out := by
  cases s with
  | header | stored => rfl
  | coded codes last =>
    have copied := copyFrom_append history before out 0
    unfold next nextWithin element
    simp only [ByteArray.size_append, Nat.add_sub_cancel_left, Nat.sub_zero, ← copied, Nat.add_zero]

/-- What a stream copies is its own, or in what is known. -/
theorem nextWithin_within {reaches : Nat → Nat → Bool} {rules : Rules} {history : ByteArray} {s : State} {out data : ByteArray}
    {pos pos' start : Nat} {e : Next State} (h : nextWithin reaches rules history start s out data pos = .ok e pos') :
    e.piece.Within out := by
  have ends {last : Bool} {p : Piece} (hp : p.Within out) : (endOfBlock last p).piece.Within out := by cases last <;> exact hp
  cases s with
  | header =>
    unfold nextWithin header at h
    obtain ⟨bits, _, _, h⟩ := bind_ok h
    dsimp only at h
    generalize Gen.Deflate.BlockType.of _ = type at h
    match type with
    | .stored =>
      obtain ⟨_, _, _, h⟩ := bind_ok h
      obtain ⟨lengths, _, _, h⟩ := bind_ok h
      split at h
      · cases h
      generalize Gen.Deflate.LEN.of lengths = length at h
      cases length <;> cases h
      · exact ends trivial
      · trivial
    | .fixed => cases h; trivial
    | .dynamic => obtain ⟨_, _, _, h⟩ := bind_ok h; cases h; trivial
    | .reserved => cases h
  | stored more last =>
    unfold nextWithin at h
    obtain ⟨_, _, _, h⟩ := bind_ok h
    cases more <;> cases h
    · exact ends trivial
    · trivial
  | coded codes last =>
    unfold nextWithin element at h
    obtain ⟨value, _, _, h⟩ := bind_ok h
    cases value with
    | none => cases h
    | some value =>
      dsimp only at h
      split at h
      · cases h; trivial
      split at h
      · cases h; exact ends trivial
      generalize lengthOf value = found at h
      cases found with
      | none => cases h
      | some found =>
        obtain ⟨_, _, _, h⟩ := bind_ok h
        obtain ⟨code, _, _, h⟩ := bind_ok h
        cases code with
        | none => cases h
        | some code =>
          dsimp only at h
          generalize distanceOf code = found at h
          cases found with
          | none => cases h
          | some found =>
            obtain ⟨_, _, _, h⟩ := bind_ok h
            split at h
            · cases h
            split at h
            · next hd => cases h; exact Nat.le_trans hd (Nat.sub_le _ _)
            split at h <;> cases h
            trivial

theorem next_within {rules : Rules} {history : ByteArray} {s : State} {out data : ByteArray} {pos pos' : Nat} {e : Next State}
    (h : next rules history 0 s out data pos = .ok e pos') : e.piece.Within out := nextWithin_within h

theorem lawful (rules : Rules) (history : ByteArray) : (format rules history).Lawful where
  steady s out := (steady_next rules history 0 s out).settled
  budget {s out data pos p s' pos'} hp h := by
    have := eager_next rules history 0 s out h
    have := (steady_next rules history 0 s out).inside hp h
    show 8 * data.size - pos' < 8 * data.size - pos
    omega

/-- spec 062 FR4: a stream is exactly the bytes that are used, whatever follows them; fewer ask for more; and an error stays. -/
theorem inflate_is_faithful (limits : Limits) (rules : Rules) (history : ByteArray) :
    Faithful limits (decode · limits rules history) :=
  Format.faithful (lawful rules history) limits

/-- spec 062 FR2: limits stop a stream when it says more, and change nothing else. It does not say a window. -/
theorem inflate_obeys (limits : Limits) (rules : Rules) (history : ByteArray) :
    Format.Obeys limits (fun _ _ => False) (decode · limits rules history) (decode · {} rules history) :=
  Format.obeys (lawful rules history) (fun _ => rfl) limits

end Compression.Deflate
