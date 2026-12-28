/-!
# The highest bit of a number

`Nat.log2` halves a number until nothing is left, and the kernel has no faster way for it. A finite Number is a multiple of
2^-1074, so making one takes the logarithm of a number with more than a thousand bits. `log2` finds the same exponent in
a few comparisons (spec 011 FR14), and compiled code uses `Nat.log2` for it.
-/

namespace Ecma

/-- `acc + Nat.log2 n`, for `n` below `2 ^ 2 ^ k`: whether `n` has bits beyond the lower `2 ^ (k - 1)` says which half of them
to look in. -/
def log2Within : (k n acc : Nat) → Nat
  | 0, _, acc => acc
  | k + 1, n, acc => match Nat.ble (Nat.pow 2 (Nat.pow 2 k)) n with
    | true => log2Within k (Nat.div n (Nat.pow 2 (Nat.pow 2 k))) (Nat.add acc (Nat.pow 2 k))
    | false => log2Within k n acc

/-- `Nat.log2 n`, for `n` that is not below `2 ^ 2 ^ (k - 1)`. After `rounds` steps it is left to `Nat.log2`. -/
def log2From : (rounds k n : Nat) → Nat
  | 0, _, n => Nat.log2 n
  | rounds + 1, k, n => match Nat.blt n (Nat.pow 2 (Nat.pow 2 k)) with
    | true => log2Within k n 0
    | false => log2From rounds (k + 1) n

/-- The position of the highest bit of `n`; 0 for 0. Fast up to `2 ^ 2 ^ 12`: a finite Number is below `2 ^ 2098` times
the smallest positive one. -/
def log2 (n : Nat) : Nat := log2From 13 0 n

/-- The upper part of a number has the same highest bit, that much lower. -/
theorem log2_div_two_pow {n j : Nat} (h : 2 ^ j ≤ n) : Nat.log2 n = j + Nat.log2 (n / 2 ^ j) := by
  have hj := Nat.two_pow_pos j
  have hn : n ≠ 0 := by omega
  have hq : n / 2 ^ j ≠ 0 := by
    have := (Nat.le_div_iff_mul_le hj (x := 1) (y := n)).2 (by omega)
    omega
  have h1 := Nat.log2_self_le hq
  have h2 := Nat.lt_log2_self (n := n / 2 ^ j)
  rw [Nat.log2_eq_iff hn]
  generalize Nat.log2 (n / 2 ^ j) = l at *
  rw [Nat.le_div_iff_mul_le hj, ← Nat.pow_add] at h1
  rw [Nat.div_lt_iff_lt_mul hj, ← Nat.pow_add] at h2
  exact ⟨by rw [Nat.add_comm]; exact h1, by rw [show j + l + 1 = l + 1 + j by omega]; exact h2⟩

theorem log2Within_eq : ∀ (k n acc : Nat), n < 2 ^ 2 ^ k → log2Within k n acc = acc + Nat.log2 n
  | 0, n, acc, h => by
    rw [log2Within, Nat.log2_def, ite_eq_right (by simpa using h)]
    rfl
  | k + 1, n, acc, h => by
    unfold log2Within
    split
    · next hb =>
      have hb : 2 ^ 2 ^ k ≤ n := by rw [Nat.ble_eq] at hb; exact hb
      show log2Within k (n / 2 ^ 2 ^ k) (acc + 2 ^ k) = _
      have hlt : n / 2 ^ 2 ^ k < 2 ^ 2 ^ k := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, ← Nat.two_mul, ← Nat.pow_succ']
        exact h
      rw [log2Within_eq k _ _ hlt, log2_div_two_pow hb, Nat.add_assoc]
    · next hb =>
      refine log2Within_eq k n acc (Nat.lt_of_not_le fun hle => ?_)
      exact Bool.false_ne_true (hb.symm.trans (Nat.ble_eq ▸ hle))

theorem log2From_eq : ∀ (rounds k n : Nat), log2From rounds k n = Nat.log2 n
  | 0, _, _ => rfl
  | rounds + 1, k, n => by
    unfold log2From
    split
    · next h => rw [log2Within_eq k n 0 (by rw [Nat.blt_eq] at h; exact h), Nat.zero_add]
    · exact log2From_eq rounds (k + 1) n

theorem log2_eq (n : Nat) : log2 n = Nat.log2 n := log2From_eq 13 0 n

/-- spec 001 FR1, spec 002 FR3: compiled code has a faster `Nat.log2`, and it is the same function. -/
@[csimp] theorem log2_eq_nat : @log2 = @Nat.log2 := funext log2_eq

set_option exponentiation.threshold 2100 in
/-- spec 011 FR14: the kernel finds the highest bit of the largest numbers that a Number is made from. -/
example : log2 (2 ^ 2097 + 12345) = 2097 ∧ log2 0 = 0 ∧ log2 1 = 0 ∧ log2 255 = 7 ∧ log2 256 = 8 := by decide +kernel

end Ecma
