import Wasm.Undefined

/-!
# What is too large for examples

Some functions only show what they do on values that no example can have: a page of a memory has 65,536 bytes, and a table can have
2^32 - 1 elements. And division needs `$truncz`, which the document defines in its prose. So these are said for all arguments, with
the numbers written out (spec 016 FR1).
-/

namespace Wasm.Test

/-- The most elements that a table can have, and the most pages of a memory, by the type of its addresses. -/
def mostElements : AddrType → Nat
  | .I32 => 4294967295
  | .I64 => 18446744073709551615
def mostPages : AddrType → Nat
  | .I32 => 65536
  | .I64 => 281474976710656

/-- spec 016 FR1: `$growtable` adds `n` elements where the table has room for them, by its own limit and by its addresses. -/
theorem growing_a_table (table : TableInst) (n : Nat) (r : Ref) : Spec.growtable table n r =
    if (∀ j ∈ table.TYPE.limits.u64?, table.REFS.length + n ≤ j.toNat) ∧ table.REFS.length + n ≤ mostElements table.TYPE.addrtype then
      some { TYPE := .mk table.TYPE.addrtype (.mk (BitVec.ofNat 64 (table.REFS.length + n)) table.TYPE.limits.u64?) table.TYPE.reftype
             REFS := table.REFS ++ List.replicate n r }
    else none := by
  obtain ⟨⟨addresses, ⟨least, most⟩, type⟩, refs⟩ := table
  unfold Spec.growtable
  by_cases small : refs.length + n < 2 ^ 64
  · have index : uN.mk? 64 (refs.length + n) = some (BitVec.ofNat 64 (refs.length + n)) := ite_eq_left small
    have value : (BitVec.ofNat 64 (refs.length + n)).toNat = refs.length + n := by simp; omega
    have room : ((refs.length + n : Nat) : Int) ≤ ((2 ^ Spec.size addresses.toNumType : Nat) : Int) - 1 ↔
        refs.length + n ≤ mostElements addresses := by cases addresses <;> simp [AddrType.toNumType, Spec.size, mostElements] <;> omega
    simp only [index, Option.bind_eq_bind, Option.bind_some, value, room]
  · have index : uN.mk? 64 (refs.length + n) = none := ite_eq_right small
    have most : ¬refs.length + n ≤ mostElements addresses := by cases addresses <;> simp only [mostElements] <;> omega
    simp only [index, Option.bind_eq_bind, Option.bind_none, most, and_false, ite_false]

/-- spec 016 FR1: a new memory has 65,536 zeros for each page. -/
theorem allocating_a_memory (s : Store) (addresses : AddrType) (least : U64) (most : Option U64) :
    Spec.allocmem s (.PAGE addresses (.mk least most)) =
      ({ s with MEMS := s.MEMS ++ [{ TYPE := .PAGE addresses (.mk least most), BYTES := List.replicate (least.toNat * 65536) 0 }] },
        s.MEMS.length) := rfl

theorem toNat_natCast (n : Nat) : Rat.toNat? (n : Rat) = some n := by simp [Rat.toNat?, Rat.toInt?, Int.toNat?]

theorem eq_of_toNat {q : Rat} {n : Nat} (h : Rat.toNat? q = some n) : q = (n : Rat) := by
  obtain ⟨i, hi, hn⟩ := Option.bind_eq_some_iff.mp h
  unfold Rat.toInt? at hi
  split at hi
  · obtain rfl := Option.some.inj hi
    have : q.num = (n : Int) := Int.mem_toNat?.mp hn
    exact Rat.ext (by simpa using this) (by simpa)
  · cases hi

/-- `l / 65536 + n` is a natural number exactly when `l` is a multiple of 65,536. -/
theorem toNat_pages (l n : Nat) : Rat.toNat? ((l : Rat) / ((65536 : Nat) : Rat) + (n : Rat)) =
    if 65536 ∣ l then some (l / 65536 + n) else none := by
  have nonzero : ((65536 : Nat) : Rat) ≠ 0 := by decide +kernel
  have times (q : Rat) : q / ((65536 : Nat) : Rat) * ((65536 : Nat) : Rat) = q := by
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ nonzero, Rat.mul_one]
  by_cases h : 65536 ∣ l
  · obtain ⟨p, rfl⟩ := h
    have : ((65536 * p : Nat) : Rat) / ((65536 : Nat) : Rat) + (n : Rat) = ((p + n : Nat) : Rat) := by
      rw [Rat.natCast_mul, Rat.mul_comm, Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ nonzero, Rat.mul_one, Rat.natCast_add]
    rw [this, ite_eq_left ⟨p, rfl⟩, Nat.mul_div_cancel_left p (by decide), toNat_natCast]
  · rw [ite_eq_right h, Option.eq_none_iff_forall_ne_some]
    intro k hk
    have whole : (l : Rat) / ((65536 : Nat) : Rat) + (n : Rat) = (k : Rat) := eq_of_toNat hk
    have : ((l + n * 65536 : Nat) : Rat) = ((k * 65536 : Nat) : Rat) := by
      rw [Rat.natCast_mul k, ← whole, Rat.add_mul, times, Rat.natCast_add, Rat.natCast_mul]
    exact h (by have := Rat.natCast_inj.mp this; omega)

/-- spec 016 FR1: `$growmem` adds `n` pages of zeros where the memory has room for them, by its own limit and by its addresses. A
memory whose bytes are no whole number of pages, which no module can make, does not grow. -/
theorem growing_a_memory (addresses : AddrType) (least : U64) (most : Option U64) (bytes : List Byte) (n : Nat) :
    Spec.growmem { TYPE := .PAGE addresses (.mk least most), BYTES := bytes } n =
      if 65536 ∣ bytes.length ∧ (∀ j ∈ most, bytes.length / 65536 + n ≤ j.toNat) ∧ bytes.length / 65536 + n ≤ mostPages addresses then
        some { TYPE := .PAGE addresses (.mk (BitVec.ofNat 64 (bytes.length / 65536 + n)) most)
               BYTES := bytes ++ List.replicate (n * 65536) 0 }
      else none := by
  have size : 64 * Spec.Ki = 65536 := rfl
  unfold Spec.growmem
  simp only [size, toNat_pages]
  by_cases whole : 65536 ∣ bytes.length
  · simp only [whole, ite_true, true_and]
    generalize bytes.length / 65536 + n = pages
    by_cases small : pages < 2 ^ 64
    · have index : uN.mk? 64 pages = some (BitVec.ofNat 64 pages) := ite_eq_left small
      have value : (BitVec.ofNat 64 pages).toNat = pages := by simp; omega
      have room : (16 ≤ Spec.size addresses.toNumType ∧ pages ≤ 2 ^ (Spec.size addresses.toNumType - 16)) ↔
          pages ≤ mostPages addresses := by cases addresses <;> simp [AddrType.toNumType, Spec.size, mostPages]
      simp [index, value, room]
    · have index : uN.mk? 64 pages = none := ite_eq_right small
      have most : ¬pages ≤ mostPages addresses := by cases addresses <;> simp only [mostPages] <;> omega
      simp [index, most]
  · simp [whole]

/-! ## Division, and swizzling -/

theorem signed_eq {N : Nat} (h : 1 ≤ N) (i : iN N) : Spec.signed_ N i.toNat = some i.toInt := by
  have double : 2 ^ N = 2 * 2 ^ (N - 1) := by rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel h]
  have small := i.isLt
  unfold Spec.signed_
  rw [BitVec.toInt]
  by_cases half : i.toNat < 2 ^ (N - 1)
  · rw [ite_eq_left ⟨h, half⟩, ite_eq_left (by omega)]
  · rw [ite_eq_right (fun both => half both.2), ite_eq_left ⟨h, by omega, small⟩, ite_eq_right (by omega)]

theorem quotient_eq {a b p : Int} (hb : b ≠ 0) : (a : Rat) / (b : Rat) = (p : Rat) ↔ a = p * b := by
  have hb' : (b : Rat) ≠ 0 := by simpa using hb
  constructor
  · intro h
    have : (a : Rat) = ((p * b : Int) : Rat) := by
      rw [Rat.intCast_mul, ← h, Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hb', Rat.mul_one]
    exact Rat.intCast_inj.mp this
  · rintro rfl
    rw [Rat.intCast_mul, Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ hb', Rat.mul_one]

/-- spec 016 FR1: a division has no result, which is a trap, exactly for the divisor 0, and for the signed division of the least number by
-1, whose quotient is no number of that width. -/
theorem division_has_no_result (N : Nat) (sx : Sx) (i_1 i_2 : iN N) :
    Spec.idiv_ N sx i_1 i_2 = some none ↔ i_2.toNat = 0 ∨ (sx = .S ∧ i_1.toInt = -2 ^ (N - 1) ∧ i_2.toInt = -1) := by
  by_cases zero : i_2.toNat = 0
  · cases sx <;> simp [Spec.idiv_, zero]
  have h : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · exact absurd (by have := i_2.isLt; omega) zero
    · exact h
  cases sx with
  | U =>
    simp only [Spec.idiv_, zero, ite_false, ne_eq, not_false_eq_true, ite_true, false_or, reduceCtorEq, false_and, iff_false]
    intro h
    obtain ⟨n, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c, _, h⟩ := Option.bind_eq_some_iff.mp h
    simp at h
  | S =>
    have nonzero : i_2.toInt ≠ 0 := by
      intro z
      have : i_2 = 0 := BitVec.toInt_inj.mp (by simpa using z)
      exact zero (by simp [this])
    have low : -(2 ^ (N - 1) : Int) ≤ i_1.toInt := BitVec.le_toInt i_1
    have high : i_1.toInt < (2 ^ (N - 1) : Int) := BitVec.toInt_lt
    have pos : (0 : Int) < 2 ^ (N - 1) := Int.pow_pos (by decide)
    have overflow : (∃ n ∈ Spec.signed_ N i_1.toNat, ∃ n_1 ∈ Spec.signed_ N i_2.toNat,
        n_1 ≠ 0 ∧ (1 ≤ N ∧ (n : Rat) / (n_1 : Rat) = ((2 ^ (N - 1) : Nat) : Rat))) ↔ i_1.toInt = -2 ^ (N - 1) ∧ i_2.toInt = -1 := by
      rw [signed_eq h, signed_eq h]
      simp only [Option.mem_def, Option.some.injEq, exists_eq_left', h, true_and, nonzero, ne_eq, not_false_eq_true]
      have cast : (((2 ^ (N - 1) : Nat)) : Rat) = (((2 ^ (N - 1) : Int)) : Rat) := by
        rw [← Rat.intCast_natCast]; congr 1
      rw [cast, quotient_eq nonzero]
      generalize (2 ^ (N - 1) : Int) = p at *
      constructor
      · intro same
        have minus : i_2.toInt = -1 := by
          rcases Int.lt_or_gt_of_ne nonzero with neg | big
          · rcases (by omega : i_2.toInt = -1 ∨ i_2.toInt ≤ -2) with one | two
            · exact one
            · have := Int.mul_le_mul_of_nonneg_left two (Int.le_of_lt pos); omega
          · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ i_2.toInt by omega) (Int.le_of_lt pos); omega
        rw [minus] at same
        exact ⟨by omega, minus⟩
      · rintro ⟨a, b⟩
        rw [a, b]; omega
    simp only [Spec.idiv_, zero, ite_false, false_or, true_and]
    by_cases over : i_1.toInt = -2 ^ (N - 1) ∧ i_2.toInt = -1
    · rw [ite_eq_left (overflow.mpr over)]; simp [over]
    · rw [ite_eq_right (fun some_ => over (overflow.mp some_))]
      simp only [over, iff_false]
      intro h
      obtain ⟨n, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨n_1, _, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · obtain ⟨n_2, _, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨c, _, h⟩ := Option.bind_eq_some_iff.mp h
        simp at h
      · simp at h

/-- spec 016 FR1: a lane of the relaxed swizzle: the one that the index names; 0 where the index is negative; and else 0 or the lane of
the index modulo their number, as the profile chooses. -/
theorem relaxed_swizzle_lane (P : Choices) {N : Nat} (cs : List (iN N)) (i : iN N) : Spec.irelaxed_swizzle_lane_ P N cs i =
    if i.toNat < cs.length then cs[i.toNat]?
    else if i.toInt < 0 then some 0
    else if cs = [] then none
    else (cs[i.toNat % cs.length]?).bind fun c => Spec.relaxed2 P P.R_swizzle 0 c := by
  have zero : uN.mk? N 0 = some 0 := ite_eq_left (Nat.two_pow_pos N)
  have negative : (∃ n ∈ Spec.signed_ N i.toNat, n < (0 : Int)) ↔ i.toInt < 0 := by
    by_cases h : 1 ≤ N
    · rw [signed_eq h]; simp
    · obtain rfl : N = 0 := by omega
      obtain rfl : i = 0#0 := BitVec.of_length_zero
      rw [signed_none h]; simp
  unfold Spec.irelaxed_swizzle_lane_
  rw [zero]
  simp only [negative, Option.bind_eq_bind, Option.bind_some, ne_eq, List.length_eq_zero_iff, ite_not]

end Wasm.Test
