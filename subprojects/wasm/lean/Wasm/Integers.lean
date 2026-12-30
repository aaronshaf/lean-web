import Wasm.Numbers

/-!
# The operations on integers, as operations of Lean's bit vectors

The document's formulas take a number apart into its sequence of bits, or compute in the integers or in the rational numbers. The words beside
them say what comes out: “the bitwise conjunction”, “the result of shifting i_1 left by k bits”. Lean's bit vectors have those operations, so each
theorem here is the words, held to the formula for every width and every number (spec 016 FR1, FR10).
-/

namespace Wasm.Integers

open Numbers

variable {N : Nat}

/-! ## Signs, and which numbers fit -/

theorem signed_eq {N : Nat} (h : 1 ≤ N) (i : iN N) : Spec.signed_ N i.toNat = some i.toInt := by
  have double : 2 ^ N = 2 * 2 ^ (N - 1) := by rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel h]
  have small := i.isLt
  unfold Spec.signed_
  rw [BitVec.toInt]
  by_cases half : i.toNat < 2 ^ (N - 1)
  · rw [ite_eq_left ⟨h, half⟩, ite_eq_left (by omega)]
  · rw [ite_eq_right (fun both => half both.2), ite_eq_left ⟨h, by omega, small⟩, ite_eq_right (by omega)]

/-- Every number with a sign that N bits can have is one without. -/
theorem inv_signed_fits {N : Nat} (h : 1 ≤ N) {i : Int} (low : -((2 ^ (N - 1) : Nat) : Int) ≤ i) (high : i < ((2 ^ (N - 1) : Nat) : Int)) :
    ∃ n, Spec.inv_signed_ N i = some n ∧ n < 2 ^ N := by
  have whole : 2 ^ N = 2 ^ (N - 1) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
  unfold Spec.inv_signed_
  by_cases s : 0 ≤ i
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le s
    exact ⟨m, by rw [ite_eq_left ⟨s, h, high⟩]; rfl, by omega⟩
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i + ((2 ^ N : Nat) : Int))
    exact ⟨m, by rw [ite_eq_right (by omega), ite_eq_left ⟨h, low, by omega⟩, hm]; rfl, by omega⟩

/-- spec 016 FR1: where a natural number is asked to be equal to a number of a larger type, that is to be one: the official form, which
converts it, is undefined where the equation does not hold, and leads to the next clause just so. -/
theorem equal_to_a_natural_number (n : Nat) : (∀ i : Int, Int.toNat? i = some n ↔ i = n) ∧ ∀ q : Rat, Rat.toNat? q = some n ↔ q = n := by
  have int (i : Int) : Int.toNat? i = some n ↔ i = n := by
    cases i with
    | ofNat m => simp only [Int.toNat?, Option.some.injEq]; exact ⟨fun h => by rw [h]; rfl, fun h => Int.ofNat.inj h⟩
    | negSucc m => simp only [Int.toNat?]; exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  refine ⟨int, fun q => ?_⟩
  unfold Rat.toNat? Rat.toInt?
  constructor
  · intro h
    split at h
    · next whole => exact Rat.ext (by rw [(int _).mp h, Rat.num_natCast]) (by rw [whole, Rat.den_natCast])
    · simp at h
  · rintro rfl
    rw [Rat.den_natCast, Rat.num_natCast, ite_eq_left rfl]
    rfl

/-- spec 016 FR1: "This function is bijective, and hence invertible": every number of N bits has a signed interpretation, every integer from
-2^{N-1} to 2^{N-1}-1 is one, and `$inv_signed_` is the inverse. -/
theorem signed_is_bijective (h : 1 ≤ N) : (∀ i < 2 ^ N, ∃ j, Spec.signed_ N i = some j) ∧
    (∀ j : Int, -((2 ^ (N - 1) : Nat) : Int) ≤ j → j < ((2 ^ (N - 1) : Nat) : Int) → ∃ i < 2 ^ N, Spec.signed_ N i = some j) ∧
    ∀ i j, Spec.signed_ N i = some j ↔ Spec.inv_signed_ N j = some i := by
  have whole : 2 ^ N = 2 * 2 ^ (N - 1) := by rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel h]
  have inverse (i : Nat) (j : Int) : Spec.signed_ N i = some j ↔ Spec.inv_signed_ N j = some i := by
    unfold Spec.signed_ Spec.inv_signed_
    have nat (k : Int) : Int.toNat? k = some i ↔ k = i := (equal_to_a_natural_number i).1 k
    simp only [h, true_and]
    split
    · next a =>
      simp only [Option.some.injEq]
      constructor
      · rintro rfl; rw [ite_eq_left ⟨by omega, by omega⟩]; exact (nat _).mpr rfl
      · intro e
        split at e
        · exact ((nat _).mp e).symm
        · split at e
          · have := (nat _).mp e; omega
          · cases e
    · split
      · next a b =>
        simp only [Option.some.injEq]
        constructor
        · rintro rfl; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; exact (nat _).mpr (by omega)
        · intro e
          split at e
          · have := (nat _).mp e; omega
          · split at e
            · have := (nat _).mp e; omega
            · cases e
      · constructor
        · exact fun e => nomatch e
        · intro e
          split at e
          · have := (nat _).mp e; omega
          · split at e
            · have := (nat _).mp e; omega
            · cases e
  refine ⟨fun i hi => ?_, fun j low high => ?_, inverse⟩
  · by_cases a : i < 2 ^ (N - 1)
    · exact ⟨_, ite_eq_left ⟨h, a⟩⟩
    · exact ⟨_, (ite_eq_right (by simp [a])).trans (ite_eq_left ⟨h, by omega, hi⟩)⟩
  · obtain ⟨i, e, small⟩ := inv_signed_fits h low high
    exact ⟨i, small, (inverse i j).mpr e⟩

/-- What is cut off at both ends is a number of that width. -/
theorem sat_u_fits (N : Nat) (i : Int) : ∃ n, Spec.sat_u_ N i = some n ∧ n < 2 ^ N := by
  have pos : 1 ≤ 2 ^ N := Nat.two_pow_pos N
  unfold Spec.sat_u_
  by_cases a : i < 0
  · exact ⟨0, ite_eq_left a, pos⟩
  · by_cases b : i > ((2 ^ N : Nat) : Int) - 1
    · exact ⟨2 ^ N - 1, by rw [ite_eq_right a, ite_eq_left b, ite_eq_left pos], by omega⟩
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i)
      exact ⟨m, by rw [ite_eq_right a, ite_eq_right b]; rfl, by omega⟩

theorem sat_s_fits {N : Nat} (h : 1 ≤ N) (i : Int) : ∃ n, Spec.inv_signed_ N (Spec.sat_s_ N i) = some n ∧ n < 2 ^ N := by
  have pos := Nat.two_pow_pos (N - 1)
  refine inv_signed_fits h ?_ ?_ <;> unfold Spec.sat_s_ <;> (repeat' split) <;> omega

/-- spec 016 FR1: "Unsigned saturation clamps i to between 0 and 2^N-1", and "signed saturation clamps i to between -2^{N-1} and 2^{N-1}-1".
-/
theorem saturation_clamps (i : Int) : Spec.sat_u_ N i = some (max 0 (min i (2 ^ N - 1))).toNat ∧
    (1 ≤ N → Spec.sat_s_ N i = max (-2 ^ (N - 1)) (min i (2 ^ (N - 1) - 1))) := by
  have p := Nat.two_pow_pos N
  have p' := Nat.two_pow_pos (N - 1)
  have e : ((2 ^ N : Nat) : Int) = 2 ^ N := Int.natCast_pow 2 N
  have e' : ((2 ^ (N - 1) : Nat) : Int) = 2 ^ (N - 1) := Int.natCast_pow 2 (N - 1)
  constructor
  · unfold Spec.sat_u_
    rw [← e]
    split
    · next h => rw [show max 0 (min i (((2 ^ N : Nat) : Int) - 1)) = 0 by omega]; rfl
    · split
      · next h => rw [ite_eq_left (show 1 ≤ 2 ^ N from p), show max 0 (min i (((2 ^ N : Nat) : Int) - 1)) = ((2 ^ N - 1 : Nat) : Int) by omega]; rfl
      · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i)
        rw [show max 0 (min (n : Int) (((2 ^ N : Nat) : Int) - 1)) = (n : Int) by omega]; rfl
  · intro h
    unfold Spec.sat_s_
    rw [← e']
    simp only [h, true_and]
    split
    · omega
    · split <;> omega

/-- spec 016 FR1: `$irem_` without a sign, in the official form, asks for `$truncz(i_1 / i_2)` as a natural number, and for the difference
as one. Both are, for all numbers that are not divided by 0, and the remainder is Lean's own. -/
theorem remainders_agree {a b : Nat} (h : b ≠ 0) :
    ∃ q : Nat, Spec.truncz ((a : Rat) / (b : Rat)) = q ∧ (a : Int) - (b : Int) * Spec.truncz ((a : Rat) / (b : Rat)) = ((a - b * q : Nat) : Int) ∧
      b * q ≤ a ∧ a - b * q = a % b := by
  have positive : (0 : Rat) < (b : Rat) := by exact_mod_cast Nat.pos_of_ne_zero h
  have whole : 0 ≤ (a : Rat) / (b : Rat) := by
    rw [Rat.div_def]; exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr positive))
  have e : Spec.truncz ((a : Rat) / (b : Rat)) = ((a / b : Nat) : Int) := by
    refine (truncz_iff whole).mpr ⟨Int.natCast_nonneg _, ?_, ?_⟩
    · have next : a < b * (a / b + 1) := Nat.lt_mul_div_succ a (Nat.pos_of_ne_zero h)
      have : (a : Rat) < (b : Rat) * (((a / b : Nat) : Rat) + 1) := by exact_mod_cast next
      have : (a : Rat) / (b : Rat) < ((a / b : Nat) : Rat) + 1 := by rw [Rat.div_lt_iff positive, Rat.mul_comm]; exact this
      rw [Rat.intCast_natCast]; grind
    · have low : a / b * b ≤ a := Nat.div_mul_le_self a b
      rw [Rat.intCast_natCast]
      have : ¬(a : Rat) / (b : Rat) < ((a / b : Nat) : Rat) := by rw [Rat.div_lt_iff positive]; exact Rat.not_lt.mpr (by exact_mod_cast low)
      exact Rat.not_lt.mp this
  have low : b * (a / b) ≤ a := Nat.mul_div_le a b
  refine ⟨a / b, e, ?_, low, ?_⟩
  · rw [e, Int.ofNat_sub low, Int.natCast_mul]
  · have := Nat.div_add_mod a b; omega

/-! ## Bits -/

theorem bit_toNat (b : Bool) : (Spec.bit b).toNat = b.toNat := by cases b <;> rfl

theorem digit_eq (n j : Nat) : digit n j = Spec.bit (n.testBit j) := by
  refine bit_ext ?_
  rw [digit_toNat, bit_toNat, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ j) with h | h <;> rw [h] <;> rfl

/-- The bits of a number stand from the highest to the lowest. -/
theorem highbits_getElem? (N n j : Nat) : (Spec.highbits N n)[j]? = if j < N then some (Spec.bit (n.testBit (N - 1 - j))) else none := by
  induction N generalizing j with
  | zero => rw [highbits_zero]; simp
  | succ N ih =>
    rw [highbits_succ]
    cases j with
    | zero => simp [digit_eq]
    | succ j => rw [List.getElem?_cons_succ, ih, show N + 1 - 1 - (j + 1) = N - 1 - j by omega]; simp

theorem ibits_getElem? (i : iN N) (j : Nat) : (Spec.ibits_ N i)[j]? = if j < N then some (Spec.bit (i.getLsbD (N - 1 - j))) else none :=
  highbits_getElem? N i.toNat j

theorem ibits_length (i : iN N) : (Spec.ibits_ N i).length = N := highbits_length ..

/-- A sequence of N bits is that of a number, if each is the bit of the number that has its place. -/
theorem of_bits {bs : List Bit} {i : iN N} (length : bs.length = N) (h : ∀ j, j < N → bs[j]? = some (Spec.bit (i.getLsbD (N - 1 - j)))) :
    Spec.inv_ibits_ N bs = some i := by
  refine inv_ibits_iff.mpr (List.ext_getElem? fun j => ?_)
  rw [ibits_getElem?]
  split
  · next lt => rw [h j lt]
  · next ge => rw [List.getElem?_eq_none (by omega)]

theorem pointwise {f : Bit → Bit → Bit} {g : Bool → Bool → Bool} (h : ∀ a b, f (Spec.bit a) (Spec.bit b) = Spec.bit (g a b)) {i_1 i_2 i : iN N}
    (e : ∀ k, k < N → i.getLsbD k = g (i_1.getLsbD k) (i_2.getLsbD k)) :
    (if (Spec.ibits_ N i_1).length = (Spec.ibits_ N i_2).length then
      Spec.inv_ibits_ N ((List.zip (Spec.ibits_ N i_1) (Spec.ibits_ N i_2)).map fun (bit_1, bit_2) => f bit_1 bit_2) else none) = some i := by
  rw [ite_eq_left (by rw [ibits_length, ibits_length])]
  refine of_bits (by simp [ibits_length]) fun j lt => ?_
  have both : (List.zip (Spec.ibits_ N i_1) (Spec.ibits_ N i_2))[j]? = some (Spec.bit (i_1.getLsbD (N - 1 - j)), Spec.bit (i_2.getLsbD (N - 1 - j))) :=
    List.getElem?_zip_eq_some.mpr ⟨by rw [ibits_getElem?, ite_eq_left lt], by rw [ibits_getElem?, ite_eq_left lt]⟩
  rw [List.getElem?_map, both, Option.map_some, e (N - 1 - j) (by omega)]
  exact congrArg some (h _ _)

/-- spec 016 FR1, FR10: "Return the bitwise conjunction of i_1 and i_2." -/
theorem iand_ (i_1 i_2 : iN N) : Spec.iand_ N i_1 i_2 = some (i_1 &&& i_2) :=
  pointwise (g := (· && ·)) (by decide) fun k _ => BitVec.getLsbD_and

/-- spec 016 FR1: "Return the bitwise disjunction of i_1 and i_2." -/
theorem ior_ (i_1 i_2 : iN N) : Spec.ior_ N i_1 i_2 = some (i_1 ||| i_2) :=
  pointwise (g := (· || ·)) (by decide) fun k _ => BitVec.getLsbD_or

/-- spec 016 FR1: "Return the bitwise exclusive disjunction of i_1 and i_2." -/
theorem ixor_ (i_1 i_2 : iN N) : Spec.ixor_ N i_1 i_2 = some (i_1 ^^^ i_2) :=
  pointwise (g := Bool.xor) (by decide) fun k _ => BitVec.getLsbD_xor

/-- spec 016 FR1: "Return the bitwise negation of i." -/
theorem inot_ (i : iN N) : Spec.inot_ N i = some (~~~i) := by
  have ones : uN.mk? N (2 ^ N - 1) = some (BitVec.allOnes N) := uN.mk?_eq_some.mpr (by simp)
  unfold Spec.inot_
  rw [ite_eq_left (show 1 ≤ 2 ^ N from Nat.two_pow_pos N), ones]
  exact pointwise (g := Bool.xor) (by decide) fun k lt => by simp [lt]

/-- spec 016 FR1: "Return the bitwise conjunction of i_1 and the bitwise negation of i_2." -/
theorem iandnot_ (i_1 i_2 : iN N) : Spec.iandnot_ N i_1 i_2 = some (i_1 &&& ~~~i_2) := by
  unfold Spec.iandnot_; rw [inot_]; exact iand_ i_1 (~~~i_2)

/-- spec 016 FR1: "Return the bitwise disjunction of j_1 and j_2", the bits of i_1 where the mask has ones, and those of i_2 where it has
zeroes. -/
theorem ibitselect_ (i_1 i_2 i_3 : iN N) : Spec.ibitselect_ N i_1 i_2 i_3 = some (i_1 &&& i_3 ||| i_2 &&& ~~~i_3) := by
  unfold Spec.ibitselect_
  simp only [inot_, iand_, Option.bind_eq_bind, Option.bind_some, ior_]

theorem mapM_some {α β : Type} {f : α → Option β} {g : α → β} : ∀ {xs : List α}, (∀ x ∈ xs, f x = some (g x)) → xs.mapM f = some (xs.map g)
  | [], _ => rfl
  | x :: xs, h => by rw [List.mapM_cons, h x (by simp), mapM_some fun y hy => h y (by simp [hy])]; rfl

/-- spec 016 FR1: "Return the bitwise reversal of i." -/
theorem irev_ (i : iN N) : Spec.irev_ N i = some i.reverse := by
  have all : ((List.range N).mapM fun (j : Nat) => (Int.toNat? (((N : Int) - (1 : Int)) - (j : Int))).bind fun n => (Spec.ibits_ N i)[n]?) =
      some ((List.range N).map fun j => Spec.bit (i.getLsbD j)) := by
    refine mapM_some fun j hj => ?_
    have lt := List.mem_range.mp hj
    rw [show ((N : Int) - 1) - (j : Int) = ((N - 1 - j : Nat) : Int) by omega]
    simp only [Int.toNat?, Option.bind_some]
    rw [ibits_getElem?, ite_eq_left (by omega), show N - 1 - (N - 1 - j) = j by omega]
  unfold Spec.irev_
  rw [ite_eq_left (ibits_length i)]
  simp only [Option.bind_eq_bind, all, Option.bind_some]
  refine of_bits (by simp) fun j lt => ?_
  rw [List.getElem?_map, List.getElem?_range lt, Option.map_some, BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD]
  simp [show N - 1 - j < N by omega, show N - 1 - (N - 1 - j) = j by omega]

/-- The bits of a number up to a place, and after it. -/
theorem bits_apart (i : iN N) {k : Nat} (h : k ≤ N) : ((Spec.ibits_ N i).take k).length = k ∧ ((Spec.ibits_ N i).drop k).length = N - k := by
  simp [ibits_length, Nat.min_eq_left h]

section
variable {i_1 i_2 : iN N}

theorem left_or_right {bs cs : List Bit} {j : Nat} : (bs ++ cs)[j]? = if j < bs.length then bs[j]? else cs[j - bs.length]? := by
  split
  · next h => exact List.getElem?_append_left h
  · next h => exact List.getElem?_append_right (by omega)

/-- spec 016 FR1: "Return the result of shifting i_1 left by k bits, modulo 2^N", with k the rest of i_2 by N. -/
theorem ishl_ (h : N ≠ 0) (i_1 i_2 : iN N) : Spec.ishl_ N i_1 i_2 = some (i_1 <<< (i_2.toNat % N)) := by
  have k : i_2.toNat % N < N := Nat.mod_lt _ (by omega)
  obtain ⟨l, r⟩ := bits_apart i_1 (Nat.le_of_lt k)
  unfold Spec.ishl_
  rw [ite_eq_left h]
  simp only []
  rw [ite_eq_left ⟨l, by rw [r]; omega⟩, ite_eq_left ⟨by omega, r⟩]
  refine of_bits (by simp [r]; omega) fun j lt => ?_
  rw [left_or_right, r]
  split
  · rw [List.getElem?_drop, ibits_getElem?, ite_eq_left (by omega), BitVec.getLsbD_shiftLeft]
    simp [show N - 1 - j < N by omega, show ¬N - 1 - j < i_2.toNat % N by omega, show N - 1 - j - i_2.toNat % N = N - 1 - (i_2.toNat % N + j) by omega]
  · rw [List.getElem?_replicate, ite_eq_left (by omega), BitVec.getLsbD_shiftLeft]
    simp [show N - 1 - j < i_2.toNat % N by omega, Spec.bit]

/-- spec 016 FR1: "Return the result of shifting i_1 right by k bits, extended with 0 bits." -/
theorem ishr_u (h : N ≠ 0) (i_1 i_2 : iN N) : Spec.ishr_ N .U i_1 i_2 = some (i_1 >>> (i_2.toNat % N)) := by
  have k : i_2.toNat % N < N := Nat.mod_lt _ (by omega)
  obtain ⟨l, r⟩ := bits_apart i_1 (Nat.sub_le N (i_2.toNat % N))
  simp only [Spec.ishr_]
  rw [ite_eq_left ⟨h, by omega⟩, ite_eq_left ⟨by rw [l]; omega, by rw [r]; omega⟩, ite_eq_left l]
  refine of_bits (by simp [l]; omega) fun j lt => ?_
  rw [left_or_right, List.length_replicate]
  split
  · rw [List.getElem?_replicate, ite_eq_left (by omega), BitVec.getLsbD_ushiftRight, BitVec.getLsbD_of_ge _ _ (by omega)]; rfl
  · rw [List.getElem?_take, ite_eq_left (by omega), ibits_getElem?, ite_eq_left (by omega), BitVec.getLsbD_ushiftRight]
    congr 3; omega

/-- spec 016 FR1: "Return the result of shifting i_1 right by k bits, extended with the most significant bit of the original value." -/
theorem ishr_s (h : N ≠ 0) (i_1 i_2 : iN N) : Spec.ishr_ N .S i_1 i_2 = some (i_1.sshiftRight (i_2.toNat % N)) := by
  have k : i_2.toNat % N < N := Nat.mod_lt _ (by omega)
  obtain ⟨l, r⟩ := bits_apart i_1 (Nat.sub_le N (i_2.toNat % N))
  have highest : (Spec.ibits_ N i_1)[0]? = some (Spec.bit i_1.msb) := by
    rw [ibits_getElem?, ite_eq_left (by omega), BitVec.msb_eq_getLsbD_last]; rfl
  obtain ⟨bs, e⟩ : ∃ bs, (Spec.ibits_ N i_1).take (N - i_2.toNat % N) = Spec.bit i_1.msb :: bs := by
    match e : (Spec.ibits_ N i_1).take (N - i_2.toNat % N) with
    | [] => rw [e] at l; simp at l; omega
    | b :: bs =>
      have : ((Spec.ibits_ N i_1).take (N - i_2.toNat % N))[0]? = some b := by rw [e]; rfl
      rw [List.getElem?_take, ite_eq_left (by omega), highest] at this
      exact ⟨bs, by rw [Option.some.inj this]⟩
  have l' : bs.length = N - i_2.toNat % N - 1 := by rw [e] at l; simp at l; omega
  have n : (1 : Int) + (((N : Int) - ((i_2.toNat % N : Nat) : Int)) - (1 : Int)) = ((N - i_2.toNat % N : Nat) : Int) := by omega
  have n' : ((N : Int) - ((i_2.toNat % N : Nat) : Int)) - (1 : Int) = ((N - i_2.toNat % N - 1 : Nat) : Int) := by omega
  have t : Int.toNat? ((N - i_2.toNat % N : Nat) : Int) = some (N - i_2.toNat % N) := rfl
  have t' : Int.toNat? ((N - i_2.toNat % N - 1 : Nat) : Int) = some (N - i_2.toNat % N - 1) := rfl
  simp only [Spec.ishr_]
  rw [ite_eq_left h, n, t, Option.bind_eq_bind, Option.bind_some]
  simp only [e, n', t', Option.bind_some]
  rw [ite_eq_left ⟨by rw [l'], by rw [r]; omega⟩, ite_eq_left l']
  refine of_bits (by simp [l']; omega) fun j lt => ?_
  rw [left_or_right, List.length_replicate, BitVec.getLsbD_sshiftRight]
  split
  · rw [List.getElem?_replicate, ite_eq_left (by omega)]
    by_cases first : j = i_2.toNat % N
    · subst first
      simp [show ¬N ≤ N - 1 - i_2.toNat % N by omega, show i_2.toNat % N + (N - 1 - i_2.toNat % N) = N - 1 by omega, BitVec.msb_eq_getLsbD_last]
    · simp [show ¬N ≤ N - 1 - j by omega, show ¬i_2.toNat % N + (N - 1 - j) < N by omega]
  · have at_ : bs[j - (i_2.toNat % N + 1)]? = ((Spec.ibits_ N i_1).take (N - i_2.toNat % N))[j - i_2.toNat % N]? := by
      rw [e, show j - i_2.toNat % N = (j - (i_2.toNat % N + 1)) + 1 by omega, List.getElem?_cons_succ]
    rw [at_, List.getElem?_take, ite_eq_left (by omega), ibits_getElem?, ite_eq_left (by omega)]
    simp [show ¬N ≤ N - 1 - j by omega, show i_2.toNat % N + (N - 1 - j) = N - 1 - (j - i_2.toNat % N) by omega,
      show N - 1 - (j - i_2.toNat % N) < N by omega]

/-- spec 016 FR1: "Return the result of rotating i_1 left by k bits." -/
theorem irotl_ (h : N ≠ 0) (i_1 i_2 : iN N) : Spec.irotl_ N i_1 i_2 = some (i_1.rotateLeft i_2.toNat) := by
  have k : i_2.toNat % N < N := Nat.mod_lt _ (by omega)
  obtain ⟨l, r⟩ := bits_apart i_1 (Nat.le_of_lt k)
  unfold Spec.irotl_
  rw [ite_eq_left h]
  simp only []
  rw [ite_eq_left ⟨l, by rw [r]; omega⟩, ite_eq_left ⟨by omega, r⟩]
  refine of_bits (by rw [List.length_append, l, r]; omega) fun j lt => ?_
  rw [left_or_right, r, BitVec.getLsbD_rotateLeft]
  split
  · rw [List.getElem?_drop, ibits_getElem?, ite_eq_left (by omega), ite_eq_right (by omega)]
    simp [show N - 1 - j < N by omega, show N - 1 - j - i_2.toNat % N = N - 1 - (i_2.toNat % N + j) by omega]
  · rw [List.getElem?_take, ite_eq_left (by omega), ibits_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)]
    congr 3; omega

/-- spec 016 FR1: "Return the result of rotating i_1 right by k bits." -/
theorem irotr_ (h : N ≠ 0) (i_1 i_2 : iN N) : Spec.irotr_ N i_1 i_2 = some (i_1.rotateRight i_2.toNat) := by
  have k : i_2.toNat % N < N := Nat.mod_lt _ (by omega)
  obtain ⟨l, r⟩ := bits_apart i_1 (Nat.sub_le N (i_2.toNat % N))
  unfold Spec.irotr_
  simp only []
  rw [ite_eq_left ⟨h, by omega⟩, ite_eq_left ⟨by rw [l]; omega, by rw [r]; omega⟩, ite_eq_left l]
  refine of_bits (by rw [List.length_append, l, r]; omega) fun j lt => ?_
  rw [left_or_right, r, BitVec.getLsbD_rotateRight]
  split
  · rw [List.getElem?_drop, ibits_getElem?, ite_eq_left (by omega), ite_eq_right (by omega)]
    simp [show N - 1 - j < N by omega, show N - 1 - j - (N - i_2.toNat % N) = N - 1 - (N - i_2.toNat % N + j) by omega]
  · rw [List.getElem?_take, ite_eq_left (by omega), ibits_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)]
    congr 3; omega

end

/-- The number that has a value as its signed interpretation, where it fits. -/
theorem inv_signed {n : Int} {c : iN N} (h : 1 ≤ N) (e : c.toInt = n) : Spec.inv_signed_ N n = some c.toNat := by
  subst e
  have whole : 2 ^ N = 2 * 2 ^ (N - 1) := by rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel h]
  have lt := c.isLt
  unfold Spec.inv_signed_
  rw [BitVec.toInt]
  by_cases small : 2 * c.toNat < 2 ^ N
  · rw [ite_eq_left small, ite_eq_left ⟨by omega, h, by omega⟩]; rfl
  · rw [ite_eq_right small, ite_eq_right (by omega), ite_eq_left ⟨h, by omega, by omega⟩, show (c.toNat : Int) - ((2 ^ N : Nat) : Int) + ((2 ^ N : Nat) : Int) = (c.toNat : Int) by omega]
    rfl

/-- spec 016 FR1: "Return i", and "return the two's complement of j relative to size N", with j the signed interpretation of i of size M. -/
theorem extend__ {N' : Nat} (h : 1 ≤ N) (longer : N ≤ N') (i : iN N) :
    Spec.extend__ N N' .U i = some (i.setWidth N') ∧ Spec.extend__ N N' .S i = some (i.signExtend N') := by
  have more := Nat.pow_le_pow_right (n := 2) (by decide) longer
  constructor
  · exact uN.mk?_eq_some.mpr (by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := i.isLt; omega)])
  · simp only [Spec.extend__, signed_eq h, Option.bind_eq_bind, Option.bind_some]
    rw [inv_signed (c := i.signExtend N') (by omega) (BitVec.toInt_signExtend_of_le longer)]
    exact uN.mk?_eq_some.mpr rfl

/-- spec 016 FR1: "Return i modulo 2^N." -/
theorem wrap__ {N' : Nat} (i : iN N) : Spec.wrap__ N N' i = i.setWidth N' := by
  refine BitVec.eq_of_toNat_eq ?_
  simp [Spec.wrap__]

/-- spec 016 FR1: "Return the value whose signed interpretation is sats_N(j)", and "return satu_N(j)", with j the signed interpretation of i
of size M. -/
theorem narrow__ {N' : Nat} (h : 1 ≤ N) (h' : 1 ≤ N') (i : iN N) :
    (∃ c, Spec.narrow__ N N' .S i = some c ∧ c.toInt = max (-2 ^ (N' - 1)) (min i.toInt (2 ^ (N' - 1) - 1))) ∧
      ∃ c, Spec.narrow__ N N' .U i = some c ∧ (c.toNat : Int) = max 0 (min i.toInt (2 ^ N' - 1)) := by
  have p := Nat.two_pow_pos N'
  have e : ((2 ^ N' : Nat) : Int) = 2 ^ N' := Int.natCast_pow 2 N'
  constructor
  · obtain ⟨n, hn, small⟩ := sat_s_fits h' i.toInt
    have fits : uN.mk? N' n = some (BitVec.ofNat N' n) := uN.mk?_eq_some.mpr (by simpa using Nat.mod_eq_of_lt small)
    refine ⟨BitVec.ofNat N' n, by simp only [Spec.narrow__, signed_eq h, hn, fits, Option.bind_eq_bind, Option.bind_some], ?_⟩
    have v := ((signed_is_bijective h').2.2 _ _).mpr hn
    rw [← uN.mk?_eq_some.mp fits, signed_eq h', (saturation_clamps (N := N') i.toInt).2 h'] at v
    exact Option.some.inj v
  · obtain ⟨n, hn, small⟩ := sat_u_fits N' i.toInt
    have fits : uN.mk? N' n = some (BitVec.ofNat N' n) := uN.mk?_eq_some.mpr (by simpa using Nat.mod_eq_of_lt small)
    refine ⟨BitVec.ofNat N' n, by simp only [Spec.narrow__, signed_eq h, hn, fits, Option.bind_eq_bind, Option.bind_some], ?_⟩
    rw [(saturation_clamps (N := N') i.toInt).1] at hn
    rw [uN.mk?_eq_some.mp fits, ← Option.some.inj hn]
    omega

/-- spec 016 FR1: "Return the result of dividing j by 2, truncated toward zero", with j the sum of i_1, i_2 and 1. -/
theorem iavgr_ (i_1 i_2 : iN N) (h : 1 ≤ N) : ∃ c, Spec.iavgr_ N .U i_1 i_2 = some c ∧ c.toNat = (i_1.toNat + i_2.toNat + 1) / 2 := by
  have whole : 2 ^ N = 2 * 2 ^ (N - 1) := by rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel h]
  have lt_1 := i_1.isLt
  have lt_2 := i_2.isLt
  have small : (i_1.toNat + i_2.toNat + 1) / 2 < 2 ^ N := by omega
  have e : Spec.truncz (((i_1.toNat + i_2.toNat + 1 : Nat) : Rat) / (2 : Rat)) = (((i_1.toNat + i_2.toNat + 1) / 2 : Nat) : Int) := by
    have two : ((2 : Nat) : Rat) = 2 := rfl
    have := (remainders_agree (a := i_1.toNat + i_2.toNat + 1) (b := 2) (by decide))
    obtain ⟨q, hq, _, le, rest⟩ := this
    rw [← two, hq]
    omega
  have fits : uN.mk? N ((i_1.toNat + i_2.toNat + 1) / 2) = some (BitVec.ofNat N ((i_1.toNat + i_2.toNat + 1) / 2)) :=
    uN.mk?_eq_some.mpr (by simpa using Nat.mod_eq_of_lt small)
  exact ⟨_, by simp only [Spec.iavgr_, e, Int.toNat?, Option.bind_eq_bind, Option.bind_some]; exact fits, uN.mk?_eq_some.mp fits⟩

/-- The number with a sign that the bits of a shifted number are: what it is divided by 2^k, rounded down. -/
theorem ishr_value (h : N ≠ 0) (i_1 i_2 : iN N) : ∃ c, Spec.ishr_ N .S i_1 i_2 = some c ∧ c.toInt = i_1.toInt / 2 ^ (i_2.toNat % N) :=
  ⟨_, ishr_s h i_1 i_2, by rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]; norm_cast⟩

/-- The number that has a value with a sign, in numbers of N bits. -/
theorem from_signed (h : 1 ≤ N) {i : Int} (low : -((2 ^ (N - 1) : Nat) : Int) ≤ i) (high : i < ((2 ^ (N - 1) : Nat) : Int)) :
    ∃ n c, Spec.inv_signed_ N i = some n ∧ uN.mk? N n = some c ∧ c.toInt = i := by
  obtain ⟨n, hn, small⟩ := inv_signed_fits h low high
  have fits : uN.mk? N n = some (BitVec.ofNat N n) := uN.mk?_eq_some.mpr (by simpa using Nat.mod_eq_of_lt small)
  have e := ((signed_is_bijective h).2.2 _ _).mpr hn
  rw [← uN.mk?_eq_some.mp fits, signed_eq h] at e
  exact ⟨n, _, hn, fits, Option.some.inj e⟩

/-- spec 016 FR1: "Return the [value] whose signed interpretation is the result of sats_N(ishrs_N(i_1 · i_2 + 2^14, 15))", with the product
of the two numbers with their signs (`wasm-q15-product`), wherever it fits into twice as many bits: in lanes of 16 bits, the only ones that
have the operation, it always does (`q15_fits`). -/
theorem iq15mulr_sat_ (h : 1 ≤ N) (i_1 i_2 : iN N) (low : -((2 ^ (2 * N - 1) : Nat) : Int) ≤ i_1.toInt * i_2.toInt + ((2 ^ 14 : Nat) : Int))
    (high : i_1.toInt * i_2.toInt + ((2 ^ 14 : Nat) : Int) < ((2 ^ (2 * N - 1) : Nat) : Int)) (places : 15 < 2 * N) :
    ∃ c, Spec.iq15mulr_sat_ N .S i_1 i_2 = some c ∧
      c.toInt = max (-2 ^ (N - 1)) (min ((i_1.toInt * i_2.toInt + ((2 ^ 14 : Nat) : Int)) / 2 ^ 15) (2 ^ (N - 1) - 1)) := by
  obtain ⟨n, d, hn, hd, v⟩ := from_signed (N := 2 * N) (by omega) low high
  have fifteen : uN.mk? (2 * N) 15 = some (BitVec.ofNat (2 * N) 15) := by
    have := Nat.lt_two_pow_self (n := 2 * N)
    exact uN.mk?_eq_some.mpr (by simpa using Nat.mod_eq_of_lt (by omega))
  obtain ⟨s, hs, vs⟩ := ishr_value (N := 2 * N) (by omega) d (BitVec.ofNat (2 * N) 15)
  rw [uN.mk?_eq_some.mp fifteen, Nat.mod_eq_of_lt places, v] at vs
  obtain ⟨m, hm, small⟩ := sat_s_fits (N := N) h s.toInt
  have fits : uN.mk? N m = some (BitVec.ofNat N m) := uN.mk?_eq_some.mpr (by simpa using Nat.mod_eq_of_lt small)
  refine ⟨BitVec.ofNat N m, ?_, ?_⟩
  · simp only [Spec.iq15mulr_sat_, signed_eq h, signed_eq (show 1 ≤ 2 * N by omega), Option.bind_eq_bind, Option.bind_some, hn, hd, fifteen, hs, hm, fits]
  · have e := ((signed_is_bijective h).2.2 _ _).mpr hm
    rw [← uN.mk?_eq_some.mp fits, signed_eq h, (saturation_clamps (N := N) s.toInt).2 h, vs] at e
    exact Option.some.inj e

theorem q15_fits (i_1 i_2 : iN 16) : -((2 ^ (2 * 16 - 1) : Nat) : Int) ≤ i_1.toInt * i_2.toInt + ((2 ^ 14 : Nat) : Int) ∧
    i_1.toInt * i_2.toInt + ((2 ^ 14 : Nat) : Int) < ((2 ^ (2 * 16 - 1) : Nat) : Int) := by
  have a : i_1.toInt.natAbs ≤ 32768 := by have := BitVec.le_toInt i_1; have := BitVec.toInt_lt (x := i_1); omega
  have b : i_2.toInt.natAbs ≤ 32768 := by have := BitVec.le_toInt i_2; have := BitVec.toInt_lt (x := i_2); omega
  have : (i_1.toInt * i_2.toInt).natAbs ≤ 32768 * 32768 := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul a b
  omega

/-- The bits that stand in a sequence are those of the number. -/
theorem bit_of {i : iN N} {j : Nat} {b : Bool} (h : (Spec.ibits_ N i)[j]? = some (Spec.bit b)) : j < N ∧ i.getLsbD (N - 1 - j) = b := by
  rw [ibits_getElem?] at h
  split at h
  · next lt =>
    refine ⟨lt, ?_⟩
    have := Option.some.inj h
    revert this
    cases i.getLsbD (N - 1 - j) <;> cases b <;> decide
  · cases h

/-- spec 016 FR1: "Return the count of leading zero bits in i; all bits are considered leading zeros if i is 0": that many bits from the
highest one are 0, and the next one, if there is any, is 1. -/
theorem iclz_ {i c : iN N} (h : Spec.iclz_ N i = some c) : (i = 0 → c.toNat = N) ∧ (∀ j, j < c.toNat → i.getLsbD (N - 1 - j) = false) ∧
    (i ≠ 0 → c.toNat < N ∧ i.getLsbD (N - 1 - c.toNat) = true) := by
  obtain ⟨rest, e, r⟩ := iclz_iff.mp h
  have length := ibits_length i
  rw [e, List.length_append, List.length_replicate] at length
  have zeroes (j : Nat) (lt : j < c.toNat) : i.getLsbD (N - 1 - j) = false :=
    (bit_of (j := j) (b := false) (by rw [e, List.getElem?_append_left (by simpa using lt), List.getElem?_replicate, ite_eq_left lt]; rfl)).2
  rcases r with rfl | ⟨ds, rfl⟩
  · have all : c.toNat = N := by simpa using length
    refine ⟨fun _ => all, zeroes, fun n => absurd (BitVec.eq_of_getLsbD_eq fun k lt => ?_) n⟩
    have := zeroes (N - 1 - k) (by omega)
    rw [show N - 1 - (N - 1 - k) = k by omega] at this
    simpa using this
  · have one := bit_of (i := i) (j := c.toNat) (b := true) (by rw [e, List.getElem?_append_right (by simp)]; simp [Spec.bit])
    refine ⟨fun zero => ?_, zeroes, fun _ => one⟩
    subst zero; simp at one

/-- spec 016 FR1: "Return the count of trailing zero bits in i; all bits are considered trailing zeros if i is 0": that many bits from the
lowest one are 0, and the next one, if there is any, is 1. -/
theorem ictz_ {i c : iN N} (h : Spec.ictz_ N i = some c) : (i = 0 → c.toNat = N) ∧ (∀ j, j < c.toNat → i.getLsbD j = false) ∧
    (i ≠ 0 → c.toNat < N ∧ i.getLsbD c.toNat = true) := by
  obtain ⟨rest, e, r⟩ := ictz_iff.mp h
  have length := ibits_length i
  rw [e, List.length_append, List.length_replicate] at length
  have zeroes (j : Nat) (lt : j < c.toNat) : i.getLsbD j = false := by
    have := (bit_of (i := i) (j := N - 1 - j) (b := false) (by
      rw [e, List.getElem?_append_right (by omega), List.getElem?_replicate, ite_eq_left (by omega)]; rfl)).2
    rwa [show N - 1 - (N - 1 - j) = j by omega] at this
  rcases r with rfl | ⟨ds, rfl⟩
  · have all : c.toNat = N := by simpa using length
    refine ⟨fun _ => all, zeroes, fun n => absurd (BitVec.eq_of_getLsbD_eq fun k lt => ?_) n⟩
    simpa using zeroes k (by omega)
  · simp only [List.length_append, List.length_singleton] at length
    have one := bit_of (i := i) (j := ds.length) (b := true) (by rw [e, List.getElem?_append_left (by simp)]; simp [Spec.bit])
    rw [show N - 1 - ds.length = c.toNat by omega] at one
    refine ⟨fun zero => ?_, zeroes, fun _ => ⟨by omega, one.2⟩⟩
    subst zero; simp at one

/-! ## Division -/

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

theorem width_of_divisor {i : iN N} (h : i ≠ 0) : 1 ≤ N ∧ i.toNat ≠ 0 := by
  constructor
  · rcases Nat.eq_zero_or_pos N with rfl | h'
    · exact absurd (BitVec.of_length_zero (x := i)) h
    · exact h'
  · exact fun e => h (BitVec.eq_of_toNat_eq (by simpa using e))

/-- spec 016 FR1: "Return the result of dividing i_1 by i_2, truncated toward zero", and "return the remainder of dividing i_1 by i_2":
Lean's own, and both are undefined where i_2 is 0. -/
theorem idiv_u (i_1 i_2 : iN N) : Spec.idiv_ N .U i_1 i_2 = some (if i_2 = 0 then none else some (i_1 / i_2)) ∧
    Spec.irem_ N .U i_1 i_2 = some (if i_2 = 0 then none else some (i_1 % i_2)) := by
  by_cases zero : i_2 = 0
  · subst zero; simp [Spec.idiv_, Spec.irem_]
  obtain ⟨_, n⟩ := width_of_divisor zero
  obtain ⟨q, hq, hr, le, rest⟩ := remainders_agree (a := i_1.toNat) n
  have quotient : q = i_1.toNat / i_2.toNat := by
    have := Nat.div_add_mod i_1.toNat i_2.toNat
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero n) (by omega)
  have t (n : Nat) : Int.toNat? (n : Int) = some n := rfl
  constructor
  · simp only [Spec.idiv_, n, zero, ite_false, ne_eq, not_false_eq_true, ite_true, hq, t, Option.bind_eq_bind, Option.bind_some]
    rw [show uN.mk? N q = some (i_1 / i_2) from uN.mk?_eq_some.mpr (by rw [quotient]; exact BitVec.toNat_udiv)]; rfl
  · simp only [Spec.irem_, n, zero, ite_false, ne_eq, not_false_eq_true, ite_true, hr, t, Option.bind_eq_bind, Option.bind_some]
    rw [show uN.mk? N (i_1.toNat - i_2.toNat * q) = some (i_1 % i_2) from uN.mk?_eq_some.mpr (by rw [rest]; exact BitVec.toNat_umod)]; rfl

/-- What `$truncz` makes of a quotient of two integers is the quotient that is rounded toward zero. -/
theorem truncz_quotient (a b : Int) (h : b ≠ 0) : Spec.truncz ((a : Rat) / (b : Rat)) = a.tdiv b := by
  -- Of two numbers without signs, and each sign moves outside.
  have nat (a b : Nat) (h : b ≠ 0) : Spec.truncz (((a : Int) : Rat) / ((b : Int) : Rat)) = (a : Int).tdiv (b : Int) := by
    obtain ⟨q, hq, _, le, rest⟩ := remainders_agree (a := a) h
    have := Nat.div_add_mod a b
    have e : q = a / b := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h) (by omega)
    rw [Rat.intCast_natCast, Rat.intCast_natCast, hq, e]; rfl
  have left (x y : Rat) : -x / y = -(x / y) := by rw [Rat.div_def, Rat.div_def, Rat.neg_mul]
  have right (x y : Rat) : x / -y = -(x / y) := by grind
  rcases Int.natAbs_eq a with ea | ea <;> rcases Int.natAbs_eq b with eb | eb <;> rw [ea, eb]
  · exact nat _ _ (by omega)
  · rw [Rat.intCast_neg, right, truncz_neg, nat _ _ (by omega), Int.tdiv_neg]
  · rw [Rat.intCast_neg, left, truncz_neg, nat _ _ (by omega), Int.neg_tdiv]
  · rw [Rat.intCast_neg, Rat.intCast_neg, left, right, Rat.neg_neg, nat _ _ (by omega), Int.neg_tdiv, Int.tdiv_neg, Int.neg_neg]

/-- The number with a sign that a result is, where it fits. -/
theorem result_of {i : Int} {c : iN N} (h : 1 ≤ N) (e : c.toInt = i) : (Spec.inv_signed_ N i).bind (fun n => (uN.mk? N n).bind fun c => some (some c)) = some (some c) := by
  rw [inv_signed h e, Option.bind_some, uN.mk?_eq_some.mpr (rfl : c.toNat = c.toNat)]; rfl

/-- spec 016 FR1: "Return the remainder of dividing j_1 by j_2, with the sign of the dividend j_1", undefined where i_2 is 0. -/
theorem irem_s (i_1 i_2 : iN N) : Spec.irem_ N .S i_1 i_2 = some (if i_2 = 0 then none else some (i_1.srem i_2)) := by
  by_cases zero : i_2 = 0
  · subst zero; simp [Spec.irem_]
  obtain ⟨h, n⟩ := width_of_divisor zero
  have n' : i_2.toInt ≠ 0 := fun e => zero (BitVec.toInt_inj.mp (by simpa using e))
  simp only [Spec.irem_, n, zero, ite_false, signed_eq h, Option.bind_eq_bind, Option.bind_some, ne_eq, n', not_false_eq_true, ite_true]
  refine result_of h ?_
  rw [BitVec.toInt_srem, truncz_quotient _ _ n']
  have := Int.mul_tdiv_add_tmod i_1.toInt i_2.toInt
  omega

/-- spec 016 FR1, FR10: "Return the result of dividing j_1 by j_2, truncated toward zero", undefined where j_2 is 0 or the quotient is
2^{N-1}, which is that of the smallest number by -1. -/
theorem idiv_s (i_1 i_2 : iN N) :
    Spec.idiv_ N .S i_1 i_2 = some (if i_2 = 0 ∨ i_1.toInt = -2 ^ (N - 1) ∧ i_2.toInt = -1 then none else some (i_1.sdiv i_2)) := by
  by_cases no : i_2 = 0 ∨ i_1.toInt = -2 ^ (N - 1) ∧ i_2.toInt = -1
  · rw [ite_eq_left no]
    refine (division_has_no_result N .S i_1 i_2).mpr ?_
    rcases no with rfl | no
    · exact .inl (by simp)
    · exact .inr ⟨rfl, no⟩
  rw [ite_eq_right no]
  have zero : i_2 ≠ 0 := fun e => no (.inl e)
  obtain ⟨h, n⟩ := width_of_divisor zero
  have n' : i_2.toInt ≠ 0 := fun e => zero (BitVec.toInt_inj.mp (by simpa using e))
  have defined : Spec.idiv_ N .S i_1 i_2 ≠ some none := fun e => by
    rcases (division_has_no_result N .S i_1 i_2).mp e with e | ⟨_, e⟩
    · exact n e
    · exact no (.inr e)
  simp only [Spec.idiv_, n, ite_false, signed_eq h, Option.bind_eq_bind, Option.bind_some, ne_eq, n', not_false_eq_true, ite_true] at defined ⊢
  split at defined
  · exact absurd rfl defined
  · next other =>
    rw [ite_eq_right other]
    refine result_of h ?_
    rw [truncz_quotient _ _ n']
    refine BitVec.toInt_sdiv_of_ne_or_ne _ _ ?_
    by_cases a : i_1 = BitVec.intMin N
    · refine .inr fun b => no (.inr ⟨?_, ?_⟩)
      · have := Nat.two_pow_pos (N - 1)
        have whole : 2 ^ N = 2 * 2 ^ (N - 1) := by rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel h]
        rw [a, BitVec.toInt_intMin, Nat.mod_eq_of_lt (by omega)]; exact congrArg Neg.neg (Int.natCast_pow 2 (N - 1))
      · rw [b, BitVec.neg_one_eq_allOnes, BitVec.toInt_allOnes, ite_eq_left (by omega)]
    · exact .inl a

end Wasm.Integers
