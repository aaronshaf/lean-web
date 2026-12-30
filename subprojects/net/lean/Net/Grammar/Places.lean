import Net.Grammar.Abnf

/-!
# Sets of positions as the bits of a number

Where an element of a grammar can end is a set of positions in some bytes. Such a set is a number here, whose bit `i` is set
when position `i` is in it: the bytes of a set are one step further with one shift. What is repeated gives a position after any
number of steps.
-/

namespace Net.Abnf

variable {bytes : Bytes}

/-- As many steps of a relation from one position to another one. -/
def Steps (R : Nat → Nat → Prop) : Nat → Nat → Nat → Prop
  | 0, i, k => i = k
  | n + 1, i, k => ∃ j, R i j ∧ Steps R n j k

theorem Steps.add {R : Nat → Nat → Prop} {m n i k : Nat} : Steps R (m + n) i k ↔ ∃ j, Steps R m i j ∧ Steps R n j k := by
  induction m generalizing i with
  | zero => simp [Steps]
  | succ m ih =>
    rw [Nat.succ_add]
    constructor
    · rintro ⟨j, one, rest⟩
      obtain ⟨l, some', last⟩ := ih.mp rest
      exact ⟨l, ⟨j, one, some'⟩, last⟩
    · rintro ⟨l, ⟨j, one, some'⟩, last⟩
      exact ⟨j, one, ih.mpr ⟨l, some', last⟩⟩

theorem Steps.back {R : Nat → Nat → Prop} {n i k : Nat} : Steps R n i k ↔ Steps (fun a b => R b a) n k i := by
  induction n generalizing i k with
  | zero => exact eq_comm
  | succ n ih =>
    constructor
    · intro h
      obtain ⟨j, one, rest⟩ := h
      exact Steps.add.mpr ⟨j, ih.mp rest, i, one, rfl⟩
    · intro h
      obtain ⟨j, rest, _, one, same⟩ := Steps.add.mp h
      cases same
      exact ⟨j, one, ih.mpr rest⟩

/-- A function on sets of positions gives all those that a relation leads to from one of them. -/
def Leads (f : Nat → Nat) (R : Nat → Nat → Prop) : Prop :=
  ∀ s k, (f s).testBit k = true ↔ ∃ i, s.testBit i = true ∧ R i k

/-- A function as many times. -/
def iterate (f : Nat → Nat) : Nat → Nat → Nat
  | 0, s => s
  | n + 1, s => iterate f n (f s)

theorem Leads.iterate {f R} (h : Leads f R) (n : Nat) : Leads (iterate f n) (Steps R n) := by
  induction n with
  | zero => simp [Leads, Abnf.iterate, Steps]
  | succ n ih =>
    intro s k
    rw [Abnf.iterate, ih]
    constructor
    · rintro ⟨j, hj, rest⟩
      obtain ⟨i, hi, one⟩ := (h s j).mp hj
      exact ⟨i, hi, j, one, rest⟩
    · rintro ⟨i, hi, j, one, rest⟩
      exact ⟨j, (h s j).mpr ⟨i, hi, one⟩, rest⟩

/-- What is reached in at most so many steps: `all` is what was reached before, and `new` what of it came last. -/
def reach (f : Nat → Nat) : (steps all new : Nat) → Nat
  | 0, all, _ => all
  | n + 1, all, new => if new = 0 then all else
    let next := f new
    reach f n (all ||| next) (next ^^^ (next &&& all))

theorem reach_iff {f R} (h : Leads f R) (n : Nat) {all new : Nat} (old : ∀ i, new.testBit i = true → all.testBit i = true)
    (closed : ∀ i k, all.testBit i = true → new.testBit i = false → R i k → all.testBit k = true) (k : Nat) :
    (reach f n all new).testBit k = true ↔ ∃ i t, t ≤ n ∧ all.testBit i = true ∧ Steps R t i k := by
  induction n generalizing all new with
  | zero =>
    rw [reach]
    constructor
    · exact fun h => ⟨k, 0, Nat.le_refl _, h, rfl⟩
    · rintro ⟨i, t, ht, hi, steps⟩
      cases Nat.le_zero.mp ht
      cases steps
      exact hi
  | succ n ih =>
    rw [reach]
    split
    · rename_i none
      constructor
      · exact fun h => ⟨k, 0, Nat.zero_le _, h, rfl⟩
      · rintro ⟨i, t, _, hi, steps⟩
        clear old ih
        induction t generalizing i with
        | zero => cases steps; exact hi
        | succ t it =>
          obtain ⟨j, one, rest⟩ := steps
          exact it j (by omega) (closed i j hi (by simp [none]) one) rest
    · rw [ih]
      · constructor
        · rintro ⟨i, t, ht, hi, steps⟩
          rw [Nat.testBit_or, Bool.or_eq_true] at hi
          rcases hi with hi | hi
          · exact ⟨i, t, by omega, hi, steps⟩
          · obtain ⟨j, hj, one⟩ := (h new i).mp hi
            exact ⟨j, t + 1, by omega, old j hj, i, one, steps⟩
        · rintro ⟨i, t, ht, hi, steps⟩
          cases t with
          | zero => exact ⟨i, 0, Nat.zero_le _, by rw [Nat.testBit_or, hi]; rfl, steps⟩
          | succ t =>
            obtain ⟨j, one, rest⟩ := steps
            refine ⟨j, t, by omega, ?_, rest⟩
            rw [Nat.testBit_or, Bool.or_eq_true]
            cases hn : new.testBit i with
            | true => exact .inr ((h new j).mpr ⟨i, hn, one⟩)
            | false => exact .inl (closed i j hi hn one)
      · intro i hi
        rw [Nat.testBit_xor, Nat.testBit_and] at hi
        rw [Nat.testBit_or]
        revert hi
        cases (f new).testBit i <;> cases all.testBit i <;> simp
      · intro i k hi hn one
        rw [Nat.testBit_xor, Nat.testBit_and] at hn
        rw [Nat.testBit_or] at hi ⊢
        rw [Bool.or_eq_true]
        have here : all.testBit i = true := by
          revert hi hn
          cases (f new).testBit i <;> cases all.testBit i <;> simp
        cases hn' : new.testBit i with
        | true => exact .inr ((h new k).mpr ⟨i, hn', one⟩)
        | false => exact .inl (closed i k here hn' one)

theorem Leads.reach {f R} (h : Leads f R) (n : Nat) :
    Leads (fun s => Abnf.reach f n s s) (fun i k => ∃ t, t ≤ n ∧ Steps R t i k) := by
  intro s k
  rw [reach_iff h n (fun _ h => h) (fun i k hi hn => by rw [hi] at hn; cases hn)]
  exact ⟨fun ⟨i, t, ht, hi, steps⟩ => ⟨i, hi, t, ht, steps⟩, fun ⟨i, hi, t, ht, steps⟩ => ⟨i, t, ht, hi, steps⟩⟩

/-- The positions from `i` on, `2 ^ log` of them, that have one of these bytes. Bit 0 is position `i`. -/
def maskFrom (bytes : Bytes) (allowed : Nat) : (log i : Nat) → Nat
  | 0, i => if h : i < bytes.size then (allowed.testBit bytes[i].toNat).toNat else 0
  | log + 1, i => if bytes.size ≤ i then 0 else
    maskFrom bytes allowed log i ||| maskFrom bytes allowed log (i + 2 ^ log) <<< 2 ^ log

theorem maskFrom_iff {allowed : Nat} (log i k : Nat) : (maskFrom bytes allowed log i).testBit k = true ↔
    k < 2 ^ log ∧ ∃ h : i + k < bytes.size, allowed.testBit bytes[i + k].toNat = true := by
  induction log generalizing i k with
  | zero =>
    rw [maskFrom]
    split
    · rename_i h
      cases k with
      | zero => cases ha : allowed.testBit bytes[i].toNat <;> simp [h, ha]
      | succ k => cases allowed.testBit bytes[i].toNat <;> simp [Nat.testBit_succ]
    · simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff, not_and, not_exists]
      omega
  | succ log ih =>
    rw [maskFrom]
    split
    · simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff, not_and, not_exists]
      omega
    · rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_shiftLeft, Bool.and_eq_true, ih]
      have : 2 ^ (log + 1) = 2 ^ log + 2 ^ log := by rw [Nat.pow_succ]; omega
      constructor
      · rintro (⟨lt, h, is⟩ | ⟨ge, lt, h, is⟩)
        · exact ⟨by omega, h, is⟩
        · have ge : 2 ^ log ≤ k := of_decide_eq_true ge
          have same : i + 2 ^ log + (k - 2 ^ log) = i + k := by omega
          simp only [same] at h is
          exact ⟨by omega, h, is⟩
      · rintro ⟨lt, h, is⟩
        by_cases small : k < 2 ^ log
        · exact .inl ⟨small, h, is⟩
        · have same : i + 2 ^ log + (k - 2 ^ log) = i + k := by omega
          refine .inr ⟨decide_eq_true (by omega), by omega, ?_⟩
          simp only [same]
          exact ⟨h, is⟩

/-- All positions that have one of these bytes. -/
def mask (bytes : Bytes) (allowed : Nat) : Nat :=
  maskFrom bytes allowed (bytes.size.log2 + 1) 0

theorem mask_iff {allowed k : Nat} :
    (mask bytes allowed).testBit k = true ↔ ∃ h : k < bytes.size, allowed.testBit bytes[k].toNat = true := by
  rw [mask, maskFrom_iff]
  simp only [Nat.zero_add]
  exact ⟨And.right, fun h => ⟨Nat.lt_trans h.1 Nat.lt_log2_self, h⟩⟩

/-- A set of bytes in four words of a machine. -/
structure Words where
  first : UInt64
  second : UInt64
  third : UInt64
  fourth : UInt64

def Words.of (allowed : Nat) : Words :=
  ⟨(allowed >>> 0).toUInt64, (allowed >>> 64).toUInt64, (allowed >>> 128).toUInt64, (allowed >>> 192).toUInt64⟩

/-- Whether a byte is in the set. -/
@[inline] def Words.has (own : Words) (byte : UInt8) : Bool :=
  let word := if byte < 128 then if byte < 64 then own.first else own.second else if byte < 192 then own.third else own.fourth
  (word >>> (byte.toUInt64 % 64)) &&& 1 != 0

theorem has_word (allowed : Nat) (from' : Nat) (byte : UInt8) (h : from' ≤ byte.toNat) (h' : byte.toNat < from' + 64)
    (h'' : from' % 64 = 0) :
    (((allowed >>> from').toUInt64 >>> (byte.toUInt64 % 64)) &&& 1 != 0) = allowed.testBit byte.toNat := by
  have small : byte.toNat % 64 = byte.toNat - from' := by omega
  have same : (((allowed >>> from').toUInt64 >>> (byte.toUInt64 % 64)) &&& 1).toNat = (allowed.testBit byte.toNat).toNat := by
    simp only [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_mod, UInt8.toNat_toUInt64, Nat.toUInt64,
      UInt64.toNat_ofNat', UInt64.reduceToNat]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow]
    cases i with
    | zero =>
      rw [show byte.toNat % 64 % 64 + 0 = byte.toNat - from' by omega, show from' + (byte.toNat - from') = byte.toNat by omega,
        decide_eq_true (by omega : byte.toNat - from' < 64)]
      cases allowed.testBit byte.toNat <;> rfl
    | succ i => cases allowed.testBit byte.toNat <;> simp [Nat.testBit_succ]
  cases h : allowed.testBit byte.toNat with
  | true =>
    rw [h] at same
    exact bne_iff_ne.mpr fun zero => by rw [zero] at same; cases same
  | false =>
    rw [h] at same
    exact bne_eq_false_iff_eq.mpr (UInt64.toNat_inj.mp same)

theorem Words.has_of (allowed : Nat) (byte : UInt8) : (Words.of allowed).has byte = allowed.testBit byte.toNat := by
  have small := byte.toNat_lt
  simp only [Words.has, Words.of, UInt8.lt_iff_toNat_lt, UInt8.reduceToNat]
  split
  · split
    · exact has_word allowed 0 byte (by omega) (by omega) rfl
    · exact has_word allowed 64 byte (by omega) (by omega) rfl
  · split
    · exact has_word allowed 128 byte (by omega) (by omega) rfl
    · exact has_word allowed 192 byte (by omega) (by omega) rfl

/-- `maskFrom` for a set in words. -/
def maskOf (bytes : Bytes) (own : Words) : (log i : Nat) → Nat
  | 0, i => if h : i < bytes.size then (own.has bytes[i]).toNat else 0
  | log + 1, i => if bytes.size ≤ i then 0 else maskOf bytes own log i ||| maskOf bytes own log (i + 2 ^ log) <<< 2 ^ log

theorem maskOf_eq (bytes : Bytes) (allowed log i : Nat) : maskOf bytes (.of allowed) log i = maskFrom bytes allowed log i := by
  induction log generalizing i with
  | zero => simp only [maskOf, maskFrom, Words.has_of]
  | succ log ih => simp only [maskOf, maskFrom, ih]

/-- What runs in the place of `mask`. -/
def maskByWords (bytes : Bytes) (allowed : Nat) : Nat :=
  maskOf bytes (.of allowed) (bytes.size.log2 + 1) 0

@[csimp] theorem mask_eq_maskByWords : @mask = @maskByWords := by
  funext bytes allowed
  exact (maskOf_eq ..).symm

end Net.Abnf
