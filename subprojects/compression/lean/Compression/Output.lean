import Compression.Consumption

/-!
# Outputs only grow, and stay inside of their limits

What a run has carried out is never changed, so what a decoder gives for the beginning of an input is the beginning of what it
gives for all of it; and an output is held to its limits exactly (spec 062 FR2).
-/

namespace Compression

variable {σ ε : Type}

/-! ## Pieces -/

theorem size_copyBack (distance length : Nat) (out : ByteArray) :
    (copyBack distance length out).size = out.size + length := by
  induction length generalizing out with
  | zero => rfl
  | succ length ih => rw [copyBack, ih, ByteArray.size_push]; omega

namespace Piece

theorem size_add (p : Piece) (out : ByteArray) : (p.add out).size = out.size + p.size := by
  cases p with
  | nothing => rfl
  | byte b => exact ByteArray.size_push
  | copy length distance => exact size_copyBack _ _ _
  | bytes bs => exact ByteArray.size_append

end Piece

/-- A copy adds to the output and changes nothing in it. -/
theorem copyBack_grows (distance length : Nat) (out : ByteArray) : ∃ bs, copyBack distance length out = out ++ bs := by
  induction length generalizing out with
  | zero => exact ⟨.empty, ByteArray.append_empty.symm⟩
  | succ length ih =>
    obtain ⟨bs, h⟩ := ih (out.push out[out.size - distance]!)
    refine ⟨[out[out.size - distance]!].toByteArray ++ bs, ?_⟩
    rw [copyBack, h, ← ByteArray.append_toByteArray_singleton, ByteArray.append_assoc]

/-- A longer copy begins with the shorter one. -/
theorem copyBack_add (distance m n : Nat) (out : ByteArray) :
    copyBack distance (m + n) out = copyBack distance n (copyBack distance m out) := by
  induction m generalizing out with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [show m + 1 + n = (m + n) + 1 by omega, copyBack, ih]; rfl

namespace Piece

/-- A piece adds to the output and changes nothing in it. -/
theorem grows (p : Piece) (out : ByteArray) : ∃ bs, p.add out = out ++ bs := by
  cases p with
  | nothing => exact ⟨.empty, ByteArray.append_empty.symm⟩
  | byte b => exact ⟨[b].toByteArray, ByteArray.append_toByteArray_singleton.symm⟩
  | copy length distance => exact copyBack_grows _ _ _
  | bytes bs => exact ⟨bs, rfl⟩

/-- The first bytes of a piece are the first ones that it adds. -/
theorem take_grows (p : Piece) (n : Nat) (out : ByteArray) : ∃ bs, p.add out = (p.take n).add out ++ bs := by
  cases p with
  | nothing => exact ⟨.empty, ByteArray.append_empty.symm⟩
  | byte b =>
    cases n with
    | zero => exact ⟨[b].toByteArray, ByteArray.append_toByteArray_singleton.symm⟩
    | succ n => exact ⟨.empty, ByteArray.append_empty.symm⟩
  | copy length distance =>
    show ∃ bs, copyBack distance length out = copyBack distance (min n length) out ++ bs
    rw [show length = min n length + (length - min n length) by omega, copyBack_add]
    obtain ⟨bs, h⟩ := copyBack_grows distance (length - min n length) (copyBack distance (min n length) out)
    refine ⟨bs, ?_⟩
    rw [h, show min n (min n length + (length - min n length)) = min n length by omega]
  | bytes bs =>
    refine ⟨bs.extract n bs.size, ?_⟩
    show out ++ bs = out ++ bs.extract 0 n ++ bs.extract n bs.size
    rw [ByteArray.append_assoc, ByteArray.extract_append_extract, Nat.zero_min, ByteArray.extract_zero_max_size]

theorem size_take (p : Piece) (n : Nat) : (p.take n).size = min n p.size := by
  cases p with
  | nothing => exact (Nat.min_zero n).symm
  | byte b => cases n with
    | zero => rfl
    | succ n => show 1 = min (n + 1) 1; omega
  | copy length distance => rfl
  | bytes bs => show (bs.extract 0 n).size = min n bs.size; rw [ByteArray.size_extract]; omega

end Piece

/-! ## Limits -/

/-- An output of `size` bytes from `used` bytes of input is inside of the limits. -/
def Limits.Allows (l : Limits) (used size : Nat) : Prop :=
  (∀ n, l.output = some n → size ≤ n) ∧ (∀ r, l.ratio = some r → size ≤ r * used)

/-- spec 062 FR2: a limit stops a run exactly when the output would be over it. -/
theorem Limits.exceeded_none {l : Limits} {used size : Nat} : l.exceeded used size = none ↔ l.Allows used size := by
  obtain ⟨output, ratio⟩ := l
  unfold exceeded Allows
  cases output <;> cases ratio <;> simp only [reduceCtorEq, Option.some.injEq, false_implies, implies_true, true_and,
    forall_eq', and_true]
  all_goals (repeat' split) <;> simp_all <;> omega

/-- spec 062 FR2: what a limit allows is inside of all of them, and less than the output would have been. -/
theorem Limits.exceeded_some {l : Limits} {used size : Nat} {name : Limit} {n : Nat}
    (h : l.exceeded used size = some (name, n)) : l.Allows used n ∧ n < size := by
  obtain ⟨output, ratio⟩ := l
  unfold exceeded at h
  unfold Allows
  cases output <;> cases ratio <;> simp only [reduceCtorEq, Option.some.injEq, false_implies, implies_true, true_and,
    forall_eq', and_true] at h ⊢
  all_goals (repeat' split at h) <;> simp_all <;> omega

/-- That a limit has this name and allows this much. -/
def Limits.Has (l : Limits) (used : Nat) (n : Nat) : Limit → Prop
  | .output => l.output = some n
  | .ratio => ∃ r, l.ratio = some r ∧ n = r * used
  | .window => False

/-- Which limit an output is over, and what that allows. -/
theorem Limits.exceeded_name {l : Limits} {used size : Nat} {name : Limit} {n : Nat}
    (h : l.exceeded used size = some (name, n)) : l.Has used n name := by
  obtain ⟨output, ratio, _⟩ := l
  unfold exceeded at h
  -- Whichever limit it is, it was made from the one of that name.
  have byRatio {r : Nat} (h : (if size ≤ r * used then none else some (Limit.ratio, r * used)) = some (name, n)) :
      name = .ratio ∧ n = r * used := by
    split at h <;> cases h
    exact ⟨rfl, rfl⟩
  cases output with
  | none =>
    cases ratio with
    | none => cases h
    | some r => obtain ⟨rfl, hn⟩ := byRatio h; exact ⟨r, rfl, hn⟩
  | some m =>
    cases ratio with
    | none =>
      dsimp only at h
      split at h <;> cases h
      exact rfl
    | some r =>
      dsimp only at h
      split at h
      · obtain ⟨rfl, hn⟩ := byRatio h; exact ⟨r, rfl, hn⟩
      · by_cases hs : size ≤ r * used
        · rw [ite_eq_left hs] at h; cases h; exact rfl
        · rw [ite_eq_right hs] at h
          dsimp only at h
          split at h <;> cases h
          · exact rfl
          · exact ⟨r, rfl, rfl⟩

theorem Limits.Allows.mono {l : Limits} {used used' size size' : Nat} (h : l.Allows used size) (hu : used ≤ used')
    (hs : size' ≤ size) : l.Allows used' size' :=
  ⟨fun n hn => Nat.le_trans hs (h.1 n hn), fun r hr => Nat.le_trans hs (Nat.le_trans (h.2 r hr) (Nat.mul_le_mul_left r hu))⟩

/-- An output that is allowed is not larger than what a limit allows that a larger one is over. -/
theorem Limits.exceeded_most {l : Limits} {used size size' : Nat} {name : Limit} {n : Nat} (ha : l.Allows used size)
    (h : l.exceeded used size' = some (name, n)) : size ≤ n := by
  have := exceeded_name h
  cases name with
  | output => exact ha.1 n this
  | ratio => obtain ⟨r, hr, hn⟩ := this; exact hn ▸ ha.2 r hr
  | window => cases this

/-- A stream that does not say its window is refused by none. -/
theorem Limits.refuses_zero (l : Limits) : l.refuses 0 = false := by
  unfold refuses
  cases l.window <;> rfl

/-- A smaller window than one that is allowed is allowed too. -/
theorem Limits.refuses_mono {l : Limits} {size size' : Nat} (h : l.refuses size = false) (hs : size' ≤ size) :
    l.refuses size' = false := by
  unfold refuses at h ⊢
  cases hw : l.window with
  | none => rfl
  | some n => rw [hw, Option.any_some, decide_eq_false_iff_not] at h; rw [Option.any_some, decide_eq_false_iff_not]; omega

/-- A window is refused when it is larger than the limit. -/
theorem Limits.refuses_some {l : Limits} {size : Nat} (h : l.refuses size = true) : ∃ n, l.window = some n ∧ n < size := by
  unfold refuses at h
  cases hw : l.window with
  | none => rw [hw] at h; cases h
  | some n => rw [hw] at h; exact ⟨n, rfl, by simpa only [Option.any_some, decide_eq_true_eq] using h⟩

end Compression
