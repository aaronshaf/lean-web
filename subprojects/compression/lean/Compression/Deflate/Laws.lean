import Compression.Decode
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

theorem steady_readLengths (code : Code) (fuel left : Nat) (read : List Nat) : (readLengths code fuel left read).Steady := by
  induction fuel generalizing left read with
  | zero => cases left <;> exact steady_pure _
  | succ fuel ih =>
    cases left with
    | zero => exact steady_pure _
    | succ left =>
      unfold readLengths
      have := code.steady_read (ε := Error)
      steady
      all_goals exact ih _ _

theorem readLengths_fuel (code : Code) : ∀ (fuel fuel' left : Nat) (read : List Nat), left ≤ fuel → left ≤ fuel' →
    readLengths code fuel left read = readLengths code fuel' left read
  | 0, 0, _, _, _, _ => rfl
  | 0, _ + 1, 0, _, _, _ | _ + 1, 0, 0, _, _, _ | _ + 1, _ + 1, 0, _, _, _ => rfl
  | 0, _, _ + 1, _, h, _ => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, 0, _ + 1, _, _, h => absurd h (Nat.not_succ_le_zero _)
  | fuel + 1, fuel' + 1, left + 1, read, h, h' => by
    unfold readLengths
    refine bind_congr fun s => ?_
    cases s with
    | none => rfl
    | some s =>
      dsimp only
      split
      · exact readLengths_fuel code fuel fuel' _ _ (by omega) (by omega)
      refine bind_congr fun more => ?_
      split
      · rfl
      have : 3 ≤ (if s = 18 then 11 else 3) + more := by split <;> omega
      generalize (if s = 18 then 11 else 3) + more = count at this ⊢
      split
      · rfl
      · exact readLengths_fuel code fuel fuel' _ _ (by omega) (by omega)

/-- spec 062 FR2: the code lengths of a block take no more steps than there are of them. -/
theorem lengths_have_steps (code : Code) (left : Nat) (read : List Nat) : Enough left (readLengths code · left read) :=
  fun _ h => readLengths_fuel code _ _ left read h (Nat.le_refl _)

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

theorem steady_element (codes : Codes) (last : Bool) (history : ByteArray) (start : Nat) (out : ByteArray) :
    (element codes last history start out).Steady := by
  unfold element
  have := codes.literals.steady_read (ε := Error)
  have := codes.distances.steady_read (ε := Error)
  steady

theorem steady_next (rules : Rules) (history : ByteArray) (start : Nat) (s : State) (out : ByteArray) :
    (next rules history start s out).Steady := by
  cases s <;> unfold next
  · exact steady_header rules
  · steady
  · exact steady_element _ _ _ _ _

theorem eager_header (rules : Rules) : (header rules).Eager := by
  refine eager_bind (eager_number (by decide)) fun _ => ?_
  have := steady_dynamicCodes rules
  steady

theorem eager_element (codes : Codes) (last : Bool) (history : ByteArray) (start : Nat) (out : ByteArray) :
    (element codes last history start out).Eager := by
  refine eager_bind codes.literals.eager_read fun _ => ?_
  have := codes.distances.steady_read (ε := Error)
  steady

/-- Every element takes a bit at least. -/
theorem eager_next (rules : Rules) (history : ByteArray) (start : Nat) (s : State) (out : ByteArray) :
    (next rules history start s out).Eager := by
  cases s <;> unfold next
  · exact eager_header rules
  · exact eager_bind (eager_number (by decide)) fun _ => by steady
  · exact eager_element _ _ _ _ _

theorem lawful (rules : Rules) (history : ByteArray) : (format rules history).Lawful where
  steady := steady_next rules history 0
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
    Format.Obeys limits (fun _ => 0) (decode · limits rules history) (decode · {} rules history) :=
  Format.obeys (lawful rules history) (fun _ => rfl) limits

end Compression.Deflate
