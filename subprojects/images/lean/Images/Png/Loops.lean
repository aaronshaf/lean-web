/-!
# Loops that count

The code of the text has loops such as `row = starting_row[pass]; while (row < height) { …; row = row + row_increment[pass]; }` (PNG 3 §13.10).
What the variable of one is, one value after the other, is a list.
-/

namespace Images.Gen.Png

/-- The values of a variable that is `start` at first and gets `step` more each time, as long as it is below `stop`. -/
def countedFrom (start stop step : Nat) : List Nat := List.range' start ((stop - start + step - 1) / step) step

theorem mem_countedFrom {start stop step x : Nat} (h : 0 < step) :
    x ∈ countedFrom start stop step ↔ start ≤ x ∧ x < stop ∧ (x - start) % step = 0 := by
  rw [countedFrom, List.mem_range']
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [Nat.lt_div_iff_mul_lt h] at hi
    have hm : i * step = step * i := Nat.mul_comm ..
    refine ⟨Nat.le_add_right .., ?_, ?_⟩
    · omega
    · rw [Nat.add_sub_cancel_left, Nat.mul_mod_right]
  · rintro ⟨hs, hx, hm⟩
    refine ⟨(x - start) / step, ?_, ?_⟩
    · rw [Nat.lt_div_iff_mul_lt h, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm)]
      omega
    · rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm)]
      omega

end Images.Gen.Png
