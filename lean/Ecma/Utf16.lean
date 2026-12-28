import Ecma.Log2
import Ecma.Notation.Utf16

/-!
# The code units of a packed sequence

What `Ecma.Utf16` holds, as a list, and the operations on packed sequences (§6.1.4). They are a few
operations on natural numbers each.
-/

namespace Ecma.Utf16

/-- The first `n` units of a packed number, the first first. -/
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, bits => Nat.mod bits 65536 :: unpack n (Nat.div bits 65536)

theorem shift_eq (bits k : Nat) : Nat.shiftRight bits k = bits / 2 ^ k := Nat.shiftRight_eq_div_pow bits k

theorem mask_eq (bits k : Nat) : Nat.land bits (2 ^ k - 1) = bits % 2 ^ k := Nat.and_two_pow_sub_one_eq_mod bits k

/-- `unpack n bits`, in front of `rest`. A long sequence is unpacked in two halves, because taking units off the
front of a long number one by one takes time and memory that grow with the square of its length: a program's source text
is one of these sequences. `fuel` bounds how often it is halved. -/
def unpackOnto : (fuel n bits : Nat) → (rest : List Nat) → List Nat
  | 0, n, bits, rest => unpack n bits ++ rest
  | fuel + 1, n, bits, rest => match Nat.ble n 16 with
    | true => unpack n bits ++ rest
    | false =>
      let half := Nat.div n 2
      unpackOnto fuel half (Nat.land bits (2 ^ (16 * half) - 1))
        (unpackOnto fuel (n - half) (Nat.shiftRight bits (16 * half)) rest)

/-- The code units, in order. -/
def units (s : Utf16) : List Nat := unpackOnto (log2 s.length) s.length s.bits []

theorem unpack_succ (n bits : Nat) :
    unpack (n + 1) bits = bits % 65536 :: unpack n (bits / 65536) := rfl

theorem length_unpack : ∀ n bits, (unpack n bits).length = n
  | 0, _ => rfl
  | n + 1, bits => by simp [unpack, length_unpack n]

theorem div_div_unit (bits i : Nat) : bits / 65536 / 2 ^ (16 * i) = bits / 2 ^ (16 * (i + 1)) := by
  rw [Nat.div_div_eq_div_mul, Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2 ^ (16 * i))]

/-- A sequence is its first half, then its second. -/
theorem unpack_halves : ∀ (h m bits : Nat),
    unpack h (bits % 2 ^ (16 * h)) ++ unpack m (bits / 2 ^ (16 * h)) = unpack (h + m) bits
  | 0, m, bits => by simp [unpack]
  | h + 1, m, bits => by
    have hp : 2 ^ (16 * (h + 1)) = 65536 * 2 ^ (16 * h) := by
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
    rw [show h + 1 + m = h + m + 1 by omega, unpack_succ, unpack_succ, hp, Nat.mod_mul_right_mod,
      Nat.mod_mul_right_div_self, List.cons_append, ← Nat.div_div_eq_div_mul, unpack_halves h m]

theorem unpackOnto_eq : ∀ (fuel n bits : Nat) (rest : List Nat),
    unpackOnto fuel n bits rest = unpack n bits ++ rest
  | 0, _, _, _ => rfl
  | fuel + 1, n, bits, rest => by
    unfold unpackOnto
    split
    · rfl
    · have h : n / 2 + (n - n / 2) = n := by omega
      simp only [show Nat.div n 2 = n / 2 from rfl]
      rw [unpackOnto_eq fuel, unpackOnto_eq fuel, mask_eq, shift_eq, ← List.append_assoc, unpack_halves, h]

theorem units_eq (s : Utf16) : s.units = unpack s.length s.bits := by
  unfold units
  rw [unpackOnto_eq, List.append_nil]

theorem length_units (s : Utf16) : s.units.length = s.length := by rw [units_eq]; exact length_unpack ..

theorem unpack_lt : ∀ n bits, ∀ u ∈ unpack n bits, u < 65536
  | 0, _, _, h => by simp [unpack] at h
  | n + 1, bits, u, h => by
    simp only [unpack, List.mem_cons] at h
    rcases h with rfl | h
    · exact Nat.mod_lt _ (by decide)
    · exact unpack_lt n _ u h

theorem units_lt (s : Utf16) : ∀ u ∈ s.units, u < 65536 := by rw [units_eq]; exact unpack_lt s.length s.bits

theorem unpack_packBits : ∀ us : List Nat, (∀ u ∈ us, u < 65536) →
    unpack us.length (packBits us) = us
  | [], _ => rfl
  | u :: us, h => by
    have hu : u < 65536 := h u (by simp)
    have ih := unpack_packBits us fun v hv => h v (by simp [hv])
    have h1 : (u % 65536 + 65536 * packBits us) % 65536 = u := by omega
    have h2 : (u % 65536 + 65536 * packBits us) / 65536 = packBits us := by omega
    show Nat.mod _ _ :: unpack us.length (Nat.div _ _) = u :: us
    simp only [packBits]
    rw [show Nat.mod (u % 65536 + 65536 * packBits us) 65536 = u from h1,
      show Nat.div (u % 65536 + 65536 * packBits us) 65536 = packBits us from h2, ih]

theorem units_ofUnits (us : List Nat) (h : ∀ u ∈ us, u < 65536) : (ofUnits us).units = us := by
  rw [units_eq]; exact unpack_packBits us h

theorem packBits_unpack : ∀ n bits, bits < 2 ^ (16 * n) → packBits (unpack n bits) = bits
  | 0, bits, h => by simp at h; simp [unpack, packBits, h]
  | n + 1, bits, h => by
    have hd : bits / 65536 < 2 ^ (16 * n) := by
      rw [Nat.mul_succ, Nat.pow_add] at h
      exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at h)
    show (bits % 65536) % 65536 + 65536 * packBits (unpack n (bits / 65536)) = bits
    rw [packBits_unpack n _ hd]
    omega

/-- Equal units make equal sequences: the packed form has one representation per sequence. -/
theorem ext_units {s t : Utf16} (h : s.units = t.units) : s = t := by
  have hl : s.length = t.length := by rw [← length_units s, h, length_units]
  rw [units_eq, units_eq] at h
  have hs := packBits_unpack s.length s.bits (by simpa [Nat.blt_eq] using s.valid)
  have ht := packBits_unpack t.length t.bits (by simpa [Nat.blt_eq] using t.valid)
  have hb : s.bits = t.bits := by
    rw [← hs, ← ht]; exact congrArg packBits h
  cases s; cases t; simp_all

theorem units_inj {s t : Utf16} : s.units = t.units ↔ s = t := ⟨ext_units, congrArg _⟩

/-! ## Packing a long sequence

`packBits` puts one unit at a time in front of a number, which is again quadratic. `packOnto` packs halves, and
compiled code uses it for `ofUnits`: `ofUnits_eq` proves that it gives the same sequence. -/

theorem packBits_append : ∀ xs ys : List Nat,
    packBits (xs ++ ys) = packBits xs + packBits ys * 2 ^ (16 * xs.length)
  | [], ys => by simp [packBits]
  | x :: xs, ys => by
    have hp : 2 ^ (16 * (x :: xs).length) = 65536 * 2 ^ (16 * xs.length) := by
      rw [List.length_cons, Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
    simp only [List.cons_append, packBits]
    rw [packBits_append xs ys, hp, Nat.mul_add, Nat.mul_left_comm, Nat.add_assoc]

/-- The packed form of the first `n` units, and the other units. `fuel` bounds how often `n` is halved. -/
def packOnto : (fuel n : Nat) → List Nat → Nat × List Nat
  | 0, n, us => (packBits (us.take n), us.drop n)
  | fuel + 1, n, us => match Nat.ble n 16 with
    | true => (packBits (us.take n), us.drop n)
    | false =>
      let half := Nat.div n 2
      let (low, us) := packOnto fuel half us
      let (high, us) := packOnto fuel (n - half) us
      (low + Nat.shiftLeft high (16 * half), us)

theorem packOnto_eq : ∀ (fuel n : Nat) (us : List Nat), n ≤ us.length →
    packOnto fuel n us = (packBits (us.take n), us.drop n)
  | 0, _, _, _ => rfl
  | fuel + 1, n, us, h => by
    unfold packOnto
    split
    · rfl
    · simp only [show Nat.div n 2 = n / 2 from rfl]
      rw [packOnto_eq fuel (n / 2) us (by omega)]
      simp only
      rw [packOnto_eq fuel (n - n / 2) _ (by rw [List.length_drop]; omega)]
      have hn : n / 2 + (n - n / 2) = n := by omega
      simp only [List.drop_drop, hn, Prod.mk.injEq, and_true]
      have hs : us.take n = us.take (n / 2) ++ (us.drop (n / 2)).take (n - n / 2) := by
        rw [← List.take_add, hn]
      rw [hs, packBits_append, List.length_take, Nat.min_eq_left (by omega)]
      congr 1
      exact Nat.shiftLeft_eq ..

/-- `ofUnits`, by halves. -/
def ofUnitsByHalves (us : List Nat) : Utf16 where
  length := us.length
  bits   := (packOnto (log2 us.length) us.length us).1
  valid  := by rw [packOnto_eq _ _ _ (Nat.le_refl _), List.take_length]; exact (ofUnits us).valid

@[csimp] theorem ofUnits_eq : @ofUnits = @ofUnitsByHalves := by
  funext us
  unfold ofUnits ofUnitsByHalves
  simp only [packOnto_eq _ _ _ (Nat.le_refl us.length), List.take_length]

/-! ## Operations

They move and mask bits. Dividing by a power of two gives the same numbers, but its time grows faster than the
length. -/

/-- The code unit at an index; `none` at or beyond the length. -/
def unit? (s : Utf16) (i : Nat) : Option Nat :=
  match Nat.blt i s.length with
  | true => some (Nat.land (Nat.shiftRight s.bits (16 * i)) 65535)
  | false => none

theorem append_valid (s t : Utf16) :
    Nat.blt (s.bits + t.bits * 2 ^ (16 * s.length)) (2 ^ (16 * (s.length + t.length))) = true := by
  have hs : s.bits < 2 ^ (16 * s.length) := by simpa [Nat.blt_eq] using s.valid
  have ht : t.bits < 2 ^ (16 * t.length) := by simpa [Nat.blt_eq] using t.valid
  rw [Nat.blt_eq, Nat.mul_add, Nat.pow_add]
  calc s.bits + t.bits * 2 ^ (16 * s.length)
      < 2 ^ (16 * s.length) + t.bits * 2 ^ (16 * s.length) := Nat.add_lt_add_right hs _
    _ = (t.bits + 1) * 2 ^ (16 * s.length) := by
      rw [Nat.succ_mul t.bits (2 ^ (16 * s.length)), Nat.add_comm]
    _ ≤ 2 ^ (16 * t.length) * 2 ^ (16 * s.length) := Nat.mul_le_mul_right _ ht
    _ = 2 ^ (16 * s.length) * 2 ^ (16 * t.length) := Nat.mul_comm ..

/-- The units of `s`, then those of `t`: "the string-concatenation of" two Strings (§6.1.4). -/
def append (s t : Utf16) : Utf16 :=
  ⟨s.length + t.length, s.bits + Nat.shiftLeft t.bits (16 * s.length), by
    rw [show Nat.shiftLeft t.bits (16 * s.length) = _ from Nat.shiftLeft_eq ..]; exact append_valid s t⟩

/-- The first `n` units from a packed number. -/
def cut (n bits : Nat) : Utf16 :=
  ⟨n, Nat.land bits (2 ^ (16 * n) - 1), by
    rw [Nat.blt_eq, mask_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- The units from the index `a` to before the index `b`: "the substring of _S_ from _inclusiveStart_ to
_exclusiveEnd_" (§6.1.4). -/
def sub (s : Utf16) (a b : Nat) : Utf16 :=
  match Nat.ble s.length b with
  | true => cut (s.length - a) (Nat.shiftRight s.bits (16 * a))
  | false => cut (b - a) (Nat.shiftRight s.bits (16 * a))

theorem unpack_append : ∀ (n m x y : Nat), x < 2 ^ (16 * n) →
    unpack (n + m) (x + y * 2 ^ (16 * n)) = unpack n x ++ unpack m y
  | 0, m, x, y, h => by
    have : x = 0 := by simpa using h
    simp [this, unpack]
  | n + 1, m, x, y, h => by
    have hp : 2 ^ (16 * (n + 1)) = 65536 * 2 ^ (16 * n) := by
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
    have hx : x / 65536 < 2 ^ (16 * n) := by rw [hp] at h; exact Nat.div_lt_of_lt_mul h
    have h1 : (x + y * 2 ^ (16 * (n + 1))) % 65536 = x % 65536 := by
      rw [hp, Nat.mul_left_comm, Nat.add_mul_mod_self_left]
    have h2 : (x + y * 2 ^ (16 * (n + 1))) / 65536 = x / 65536 + y * 2 ^ (16 * n) := by
      rw [hp, Nat.mul_left_comm, Nat.add_mul_div_left _ _ (by decide)]
    rw [show n + 1 + m = n + m + 1 by omega, unpack_succ, unpack_succ, h1, h2,
      unpack_append n m _ y hx, List.cons_append]

theorem units_append (s t : Utf16) : (append s t).units = s.units ++ t.units := by
  rw [units_eq, units_eq, units_eq]
  show unpack _ (s.bits + Nat.shiftLeft t.bits (16 * s.length)) = _
  rw [show Nat.shiftLeft t.bits (16 * s.length) = _ from Nat.shiftLeft_eq ..]
  exact unpack_append _ _ _ _ (by simpa [Nat.blt_eq] using s.valid)

theorem drop_unpack : ∀ (a n bits : Nat),
    (unpack n bits).drop a = unpack (n - a) (bits / 2 ^ (16 * a))
  | 0, n, bits => by simp
  | a + 1, 0, bits => by simp [unpack]
  | a + 1, n + 1, bits => by
    rw [show n + 1 - (a + 1) = n - a by omega, ← div_div_unit]
    exact drop_unpack a n (bits / 65536)

theorem take_unpack : ∀ (k n bits : Nat), k ≤ n → (unpack n bits).take k = unpack k bits
  | 0, n, bits, _ => by simp [unpack]
  | k + 1, 0, bits, h => by omega
  | k + 1, n + 1, bits, h => by
    simp only [unpack, List.take_succ_cons]
    rw [take_unpack k n _ (by omega)]

theorem unpack_mod : ∀ (n bits : Nat), unpack n (bits % 2 ^ (16 * n)) = unpack n bits
  | 0, _ => rfl
  | n + 1, bits => by
    have hp : 2 ^ (16 * (n + 1)) = 65536 * 2 ^ (16 * n) := by
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
    rw [unpack_succ, unpack_succ, hp, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, unpack_mod n]

theorem units_cut (n bits : Nat) : (cut n bits).units = unpack n bits := by
  rw [units_eq]
  show unpack n (Nat.land bits (2 ^ (16 * n) - 1)) = _
  rw [mask_eq, unpack_mod]

theorem units_sub (s : Utf16) (a b : Nat) : (sub s a b).units = (s.units.take b).drop a := by
  unfold sub
  split
  · next h =>
    have h : s.length ≤ b := by simpa using h
    rw [units_cut, shift_eq, List.take_of_length_le (by rw [length_units]; exact h), units_eq]
    exact (drop_unpack ..).symm
  · next h =>
    have h : b < s.length := by
      have : ¬ s.length ≤ b := fun h' => by
        rw [← Nat.ble_eq] at h'; rw [h'] at h; cases h
      omega
    rw [units_cut, shift_eq, units_eq]
    rw [take_unpack b _ _ (Nat.le_of_lt h)]
    exact (drop_unpack ..).symm

theorem getElem?_unpack : ∀ (i n bits : Nat),
    (unpack n bits)[i]? = if i < n then some (bits / 2 ^ (16 * i) % 65536) else none
  | i, 0, bits => by simp [unpack]
  | 0, n + 1, bits => by simp [unpack]; rfl
  | i + 1, n + 1, bits => by
    rw [unpack_succ, List.getElem?_cons_succ, getElem?_unpack i n, div_div_unit]
    simp

theorem unit?_eq (s : Utf16) (i : Nat) : s.unit? i = s.units[i]? := by
  unfold unit?
  rw [units_eq, getElem?_unpack, shift_eq, show (65535 : Nat) = 2 ^ 16 - 1 from rfl, mask_eq]
  by_cases h : i < s.length
  · rw [show Nat.blt i s.length = true by rw [Nat.blt_eq]; exact h]; simp [h]
  · rw [show Nat.blt i s.length = false by rw [← Bool.not_eq_true, Nat.blt_eq]; exact h]; simp [h]

/-- spec 012 FR5: a sequence long enough to be halved, packed and unpacked. -/
example : (ofUnitsByHalves (List.range 100)).units = List.range 100 ∧
    ofUnitsByHalves (List.range 100) = ofUnits (List.range 100) := by decide +kernel

example : append u%"foo" u%"bar" = u%"foobar" := by decide
example : sub u%"foobar" 2 5 = u%"oba" := by decide
example : unit? u%"foobar" 3 = some 0x62 := by decide

end Ecma.Utf16
