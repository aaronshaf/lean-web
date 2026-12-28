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

end Compression
