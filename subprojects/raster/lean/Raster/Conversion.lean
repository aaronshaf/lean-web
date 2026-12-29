import Init

/-!
# Conversions of binary floating point

What C++ does when it makes a `float` of a `double` or the other way round. Lean's own functions for that are calls of C that
nothing is known about, so these are defined by Lean's model of floating point: a mantissa, an exponent, and a rounding.

That model computes with integers of any size, which takes a hundred times as long as the conversion itself. Most numbers are zeros
or normal ones of both formats, and for those a few operations on the bits do the same. `widen_eq` and `narrow_eq` prove it, and
compiled code uses them (`@[csimp]`).
-/

namespace Raster

/-- A number in another format: the nearest one that it has. -/
def toFormat (format : Float.Model.Format) : Float.Model.UnpackedFloat → Float.Model.UnpackedFloat
  | .finite sign mantissa exponent _ => .round format sign mantissa exponent
  | x => x

/-- The conversion of C++ from `float` to `double`, which is exact. -/
def widen (x : Float32) : Float := .ofModel (.pack (toFormat .binary64 x.toModel.unpack))

/-- The conversion of C++ from `double` to `float`, which rounds to the nearest one. -/
def narrow (x : Float) : Float32 := .ofModel (.pack (toFormat .binary32 x.toModel.unpack))

/-! ## What the model does with normal numbers -/

namespace Conversion

open Float.Model Float.Model.UnpackedFloat

/-- The highest bit of a number between two powers of 2. -/
theorem log2_eq {n k : Nat} (h₁ : 2 ^ k ≤ n) (h₂ : n < 2 ^ (k + 1)) : n.log2 = k := by
  have : n ≠ 0 := by have := Nat.two_pow_pos k; omega
  exact (Nat.log2_eq_iff this).2 ⟨h₁, h₂⟩

/-- A mantissa that is shifted to the right by some bits, one after the other: the first of those is kept, and whether any other
one is not 0. -/
theorem repeat_shiftRightOne (m : Nat) : ∀ k, Nat.repeat ExtendedMantissa.shiftRightOne (k + 1) ⟨m, false, false⟩ =
    ⟨m / 2 ^ (k + 1), m / 2 ^ k % 2 != 0, m % 2 ^ k != 0⟩
  | 0 => by simp [Nat.repeat, ExtendedMantissa.shiftRightOne, Nat.mod_one]
  | k + 1 => by
    rw [Nat.repeat, repeat_shiftRightOne m k]
    simp only [ExtendedMantissa.shiftRightOne]
    congr 1
    · rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    · rw [Bool.eq_iff_iff]
      have h : m % 2 ^ (k + 1) = m % 2 ^ k + 2 ^ k * (m / 2 ^ k % 2) := Nat.mod_pow_succ
      have := Nat.two_pow_pos k
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, h]
      constructor
      · intro h; intro h'; rcases h with h | h
        · have : 2 ^ k * (m / 2 ^ k % 2) = 0 := by omega
          rcases Nat.mul_eq_zero.1 this with h | h <;> omega
        · omega
      · intro h
        by_cases h1 : m / 2 ^ k % 2 = 0
        · right; rw [h1] at h; simpa using h
        · left; exact h1

/-- The 24 bits of a mantissa of 53, rounded to the nearest. -/
theorem rounded (m : Nat) : (Nat.repeat ExtendedMantissa.shiftRightOne 29 ⟨m, false, false⟩).roundedMantissa =
    (m + 268435455 + m / 536870912 % 2) / 536870912 := by
  rw [repeat_shiftRightOne m 28]
  have e₁ : (2 : Nat) ^ (28 + 1) = 536870912 := rfl
  have e₂ : (2 : Nat) ^ 28 = 268435456 := rfl
  simp only [ExtendedMantissa.roundedMantissa, e₁, e₂]
  cases h₁ : (m / 268435456 % 2 != 0) <;> cases h₂ : (m % 268435456 != 0) <;>
    simp only [bne_iff_ne, bne_eq_false_iff_eq, ne_eq] at h₁ h₂ <;>
    simp only [ExtendedMantissa.accuracy, Accuracy.roundToNearestEven] <;> omega

/-- A normal number by its parts. -/
theorem unpack_normal {spec : Format} {b : BitVec spec.numBits} {E M : Nat} (hE : (unpackExponent b).toNat = E)
    (hM : (unpackMantissa b).toNat = M) (h₀ : 0 < E) (h₁ : E + 1 < 2 ^ spec.exponentBits)
    (hm : 0 < 2 ^ spec.mantissaBitsWithoutImplicit + M) :
    UnpackedFloat.unpack spec b = .finite (Sign.ofBitVec (unpackSign b)) (2 ^ spec.mantissaBitsWithoutImplicit + M)
      ((E : Int) - (spec.exponentBias + spec.mantissaBitsWithoutImplicit)) hm := by
  have a : unpackExponent b ≠ -1#_ := by
    intro h; rw [h] at hE
    simp only [BitVec.neg_one_eq_allOnes, BitVec.toNat_allOnes] at hE
    omega
  have z : unpackExponent b ≠ 0#_ := by
    intro h; rw [h] at hE; simp at hE; omega
  have hlt : M < 2 ^ spec.mantissaBitsWithoutImplicit := by rw [← hM]; exact (unpackMantissa b).isLt
  have hm' : (1#1 ++ unpackMantissa b).toNat = 2 ^ spec.mantissaBitsWithoutImplicit + M := by
    rw [BitVec.toNat_append, hM, ← Nat.shiftLeft_add_eq_or_of_lt hlt]
    simp [Nat.shiftLeft_eq]
  simp only [UnpackedFloat.unpack]
  rw [ite_eq_right a, ite_eq_right z]
  simp only [hE, hm']

/-- Zero by its parts. -/
theorem unpack_zero {spec : Format} {b : BitVec spec.numBits} (hE : (unpackExponent b).toNat = 0)
    (hM : (unpackMantissa b).toNat = 0) : UnpackedFloat.unpack spec b = .zero (Sign.ofBitVec (unpackSign b)) := by
  have z : unpackExponent b = 0#_ := by apply BitVec.eq_of_toNat_eq; simpa using hE
  have m : unpackMantissa b = 0#_ := by apply BitVec.eq_of_toNat_eq; simpa using hM
  have a : (0#spec.exponentBits) ≠ -1#_ := by
    intro h; have := congrArg BitVec.toNat h
    simp only [BitVec.neg_one_eq_allOnes, BitVec.toNat_allOnes, BitVec.toNat_ofNat, Nat.zero_mod] at this
    have := Nat.pow_le_pow_right (n := 2) (by omega) spec.he
    omega
  simp only [UnpackedFloat.unpack, z, m]
  rw [ite_eq_right a]
  simp

/-- A normal binary32 number is one of binary64, too. -/
theorem round_wide (s : Sign) {m : Nat} {e : Int} (h₁ : 2 ^ 23 ≤ m) (h₂ : m < 2 ^ 24) (he : -149 ≤ e) (hm : 0 < m * 2 ^ 29) :
    round .binary64 s m e = .finite s (m * 2 ^ 29) (e - 29) hm := by
  have t (t : Int) : Format.binary64.targetExponent t = max (t - 53) (-1074) := rfl
  have l : m.log2 = 23 := log2_eq h₁ h₂
  have l' : (m * 2 ^ 29).log2 = 52 := log2_eq (by omega) (by omega)
  have a : ((-1074 : Int) ≤ 23 + 1 + e - 53) := by omega
  have d : decreaseExponent m e (Format.binary64.targetExponent (totalExponent m e)) = (m * 2 ^ 29, e - 29) := by
    have : (e - max (((23 : Nat) : Int) + 1 + e - 53) (-1074)).toNat = 29 := by omega
    simp only [decreaseExponent, t, totalExponent, l, this, Nat.shiftLeft_eq]
    rfl
  have k : (max (((52 : Nat) : Int) + 1 + (e - 29) - 53) (-1074) - (e - 29)).toNat = 0 := by omega
  have r : shiftToTargetExponent .binary64 (m * 2 ^ 29) (e - 29) .exact = (⟨m * 2 ^ 29, false, false⟩, e - 29) := by
    simp only [shiftToTargetExponent, shiftToExponent, t, totalExponent, l', k]
    simp only [ExtendedMantissa.ofMantissaAndAccuracy, HShiftRight.hShiftRight, Nat.repeat]
    simp
  have g : (⟨m * 2 ^ 29, false, false⟩ : ExtendedMantissa).roundedMantissa = m * 2 ^ 29 := rfl
  simp only [round, d, roundWithAccuracy, r, g]
  rw [dite_eq_right (by omega)]

/-- Of a binary64 number in the range of binary32's normal ones, the 24 bits that round it to the nearest. -/
theorem round_narrow (s : Sign) {m r : Nat} {e : Int} (h₁ : 2 ^ 52 ≤ m) (h₂ : m < 2 ^ 53) (he : -178 ≤ e)
    (hr : (m + 268435455 + m / 536870912 % 2) / 536870912 = r) (hr₀ : 0 < r) :
    round .binary32 s m e = if r < 2 ^ 24 then .finite s r (e + 29) hr₀ else .finite s (2 ^ 23) (e + 30) (by decide) := by
  have t (t : Int) : Format.binary32.targetExponent t = max (t - 24) (-149) := rfl
  have l : m.log2 = 52 := log2_eq h₁ h₂
  have d : decreaseExponent m e (Format.binary32.targetExponent (totalExponent m e)) = (m, e) := by
    have : (e - max (((52 : Nat) : Int) + 1 + e - 24) (-149)).toNat = 0 := by omega
    simp only [decreaseExponent, t, totalExponent, l, this, Nat.shiftLeft_zero]
    simp
  have k : (max (((52 : Nat) : Int) + 1 + e - 24) (-149) - e).toNat = 29 := by omega
  have f : shiftToTargetExponent .binary32 m e .exact =
      (Nat.repeat ExtendedMantissa.shiftRightOne 29 ⟨m, false, false⟩, e + 29) := by
    simp only [shiftToTargetExponent, shiftToExponent, t, totalExponent, l, k]
    rfl
  have g := rounded m
  rw [hr] at g
  simp only [round, d, roundWithAccuracy, f, g]
  have r₁ : 2 ^ 23 ≤ r := by omega
  have r₂ : r ≤ 2 ^ 24 := by omega
  by_cases h : r < 2 ^ 24
  · have l : r.log2 = 23 := log2_eq r₁ h
    have k : (max (((23 : Nat) : Int) + 1 + (e + 29) - 24) (-149) - (e + 29)).toNat = 0 := by omega
    have f : shiftToTargetExponent .binary32 r (e + 29) .exact = (⟨r, false, false⟩, e + 29) := by
      simp only [shiftToTargetExponent, shiftToExponent, t, totalExponent, l, k]
      simp only [ExtendedMantissa.ofMantissaAndAccuracy, HShiftRight.hShiftRight, Nat.repeat]
      simp
    simp only [f]
    rw [dite_eq_right (by omega), ite_eq_left h]
  · have r₃ : r = 2 ^ 24 := by omega
    subst r₃
    have l : (2 ^ 24).log2 = 24 := Nat.log2_two_pow
    have k : (max (((24 : Nat) : Int) + 1 + (e + 29) - 24) (-149) - (e + 29)).toNat = 1 := by omega
    have f : shiftToTargetExponent .binary32 (2 ^ 24) (e + 29) .exact = (⟨2 ^ 23, false, false⟩, e + 30) := by
      simp only [shiftToTargetExponent, shiftToExponent, t, totalExponent, l, k]
      simp only [ExtendedMantissa.ofMantissaAndAccuracy, HShiftRight.hShiftRight, Nat.repeat, ExtendedMantissa.shiftRightOne]
      simp
      omega
    simp only [f]
    rw [dite_eq_right (by decide), ite_eq_right h]

/-- What a binary32 number has in its bits. -/
theorem parts32 (b : UInt32) :
    (unpackExponent (spec := .binary32) b.toBitVec).toNat = b.toNat / 2 ^ 23 % 2 ^ 8 ∧
    (unpackMantissa (spec := .binary32) b.toBitVec).toNat = b.toNat % 2 ^ 23 ∧
    (unpackSign (spec := .binary32) b.toBitVec).toNat = b.toNat / 2 ^ 31 % 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [unpackExponent, unpackMantissa, unpackSign, BitVec.extractLsb'_toNat, UInt32.toNat_toBitVec, Nat.shiftRight_eq_div_pow,
      Nat.pow_zero, Nat.div_one] <;> rfl

/-- What a binary64 number has in its bits. -/
theorem parts64 (b : UInt64) :
    (unpackExponent (spec := .binary64) b.toBitVec).toNat = b.toNat / 2 ^ 52 % 2 ^ 11 ∧
    (unpackMantissa (spec := .binary64) b.toBitVec).toNat = b.toNat % 2 ^ 52 ∧
    (unpackSign (spec := .binary64) b.toBitVec).toNat = b.toNat / 2 ^ 63 % 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [unpackExponent, unpackMantissa, unpackSign, BitVec.extractLsb'_toNat, UInt64.toNat_toBitVec, Nat.shiftRight_eq_div_pow,
      Nat.pow_zero, Nat.div_one] <;> rfl

/-- The sign that a bit stands for. -/
def signOf (n : Nat) : Sign := Sign.ofBitVec (BitVec.ofNat 1 n)

/-- A sign by its bit as a number. -/
theorem sign_of {b : BitVec 1} {n : Nat} (h : b.toNat = n) : Sign.ofBitVec b = signOf n := by
  rw [signOf]; congr 1; apply BitVec.eq_of_toNat_eq; subst h; simp

/-- Two finite numbers with the same parts. -/
theorem finite_eq {s s' : Sign} {m m' : Nat} {e e' : Int} (hs : s = s') (hm : m = m') (he : e = e') {h : 0 < m} {h' : 0 < m'} :
    UnpackedFloat.finite s m e h = .finite s' m' e' h' := by subst hs hm he; rfl

/-- A normal binary32 number by its bits. -/
theorem normal32 {b : UInt32} (h₁ : 2 ^ 23 ≤ b.toNat % 2 ^ 31) (h₂ : b.toNat % 2 ^ 31 < 255 * 2 ^ 23) :
    UnpackedFloat.unpack .binary32 b.toBitVec = .finite (signOf (b.toNat / 2 ^ 31 % 2)) (2 ^ 23 + b.toNat % 2 ^ 23)
      ((b.toNat / 2 ^ 23 % 2 ^ 8 : Nat) - 150) (by omega) := by
  obtain ⟨pE, pM, pS⟩ := parts32 b
  have a : b.toNat / 2 ^ 23 % 2 ^ 8 + 1 < 2 ^ 8 := by omega
  rw [unpack_normal (spec := .binary32) pE pM (by omega) a (Nat.lt_of_lt_of_le (Nat.two_pow_pos 23) (Nat.le_add_right _ _))]
  have c : (Format.binary32.exponentBias : Int) = 127 := rfl
  exact finite_eq (sign_of pS) rfl (by rw [c]; show _ - ((127 : Int) + (23 : Nat)) = _; omega)

/-- A normal binary64 number by its bits. -/
theorem normal64 {b : UInt64} (h₁ : 2 ^ 52 ≤ b.toNat % 2 ^ 63) (h₂ : b.toNat % 2 ^ 63 < 2047 * 2 ^ 52) :
    UnpackedFloat.unpack .binary64 b.toBitVec = .finite (signOf (b.toNat / 2 ^ 63 % 2)) (2 ^ 52 + b.toNat % 2 ^ 52)
      ((b.toNat / 2 ^ 52 % 2 ^ 11 : Nat) - 1075) (by omega) := by
  obtain ⟨pE, pM, pS⟩ := parts64 b
  have a : b.toNat / 2 ^ 52 % 2 ^ 11 + 1 < 2 ^ 11 := by omega
  rw [unpack_normal (spec := .binary64) pE pM (by omega) a (Nat.lt_of_lt_of_le (Nat.two_pow_pos 52) (Nat.le_add_right _ _))]
  have c : (Format.binary64.exponentBias : Int) = 1023 := rfl
  exact finite_eq (sign_of pS) rfl (by rw [c]; show _ - ((1023 : Int) + (52 : Nat)) = _; omega)

/-- A binary32 zero by its bits. -/
theorem zero32 {b : UInt32} (h : b.toNat % 2 ^ 31 = 0) :
    UnpackedFloat.unpack .binary32 b.toBitVec = .zero (signOf (b.toNat / 2 ^ 31 % 2)) := by
  obtain ⟨pE, pM, pS⟩ := parts32 b
  rw [unpack_zero (spec := .binary32) (by omega) (by omega), sign_of pS]

/-- A binary64 zero by its bits. -/
theorem zero64 {b : UInt64} (h : b.toNat % 2 ^ 63 = 0) :
    UnpackedFloat.unpack .binary64 b.toBitVec = .zero (signOf (b.toNat / 2 ^ 63 % 2)) := by
  obtain ⟨pE, pM, pS⟩ := parts64 b
  rw [unpack_zero (spec := .binary64) (by omega) (by omega), sign_of pS]

end Conversion

/-! ## The same by the bits -/

open Float.Model Float.Model.UnpackedFloat Conversion

/-- `widen` on the bits, for normal numbers and zeros. -/
def widenQuickly (x : Float32) : Float :=
  let b := x.toBits.toUInt64
  let (sign, rest) := (b / 0x80000000, b % 0x80000000)
  if 0x800000 ≤ rest ∧ rest < 0x7F800000 then .ofBits (sign * 0x8000000000000000 + (rest * 0x20000000 + 0x3800000000000000))
  else if rest = 0 then .ofBits (sign * 0x8000000000000000)
  else .ofModel (.pack (toFormat .binary64 x.toModel.unpack))

/-- `narrow` on the bits, for zeros and for numbers that are between the normal ones of binary32. -/
def narrowQuickly (x : Float) : Float32 :=
  let b := x.toBits
  let (sign, rest) := (b / 0x8000000000000000, b % 0x8000000000000000)
  if 0x3810000000000000 ≤ rest ∧ rest < 0x47E0000000000000 then
    .ofBits (sign * 0x80000000 + ((rest + 0xFFFFFFF + rest / 0x20000000 % 2) / 0x20000000 - 0x1C0000000)).toUInt32
  else if rest = 0 then .ofBits (sign * 0x80000000).toUInt32
  else .ofModel (.pack (toFormat .binary32 x.toModel.unpack))

/-- spec 065 FR12: compiled code converts by the bits what the definition does, for every number. -/
@[csimp] theorem widen_eq : @widen = @widenQuickly := by
  funext x
  unfold widenQuickly
  have hb : x.toBits = x.toModel.toBits := rfl
  have u : x.toModel.unpack = UnpackedFloat.unpack .binary32 x.toModel.toBits.toBitVec := rfl
  generalize x.toModel.toBits = b at hb u
  have hlt : b.toNat < 2 ^ 32 := b.toNat_lt
  have e₁ : (0x80000000 : UInt64).toNat = 2 ^ 31 := rfl
  have e₂ : (0x8000000000000000 : UInt64).toNat = 2 ^ 63 := rfl
  have e₃ : (0x20000000 : UInt64).toNat = 2 ^ 29 := rfl
  have e₄ : (0x3800000000000000 : UInt64).toNat = 896 * 2 ^ 52 := rfl
  have e₅ : (0x800000 : UInt64).toNat = 2 ^ 23 := rfl
  have e₆ : (0x7F800000 : UInt64).toNat = 255 * 2 ^ 23 := rfl
  have done {B : UInt64} (h : toFormat .binary64 (UnpackedFloat.unpack .binary32 b.toBitVec) =
      UnpackedFloat.unpack .binary64 B.toBitVec) : widen x = .ofBits B := by unfold widen; rw [u, h]; rfl
  simp only [hb]
  split
  · next h =>
    obtain ⟨h₁, h₂⟩ := h
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_mod, UInt32.toNat_toUInt64, e₁, e₅] at h₁
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_mod, UInt32.toNat_toUInt64, e₁, e₆] at h₂
    generalize hN : b.toUInt64 / 0x80000000 * 0x8000000000000000 + (b.toUInt64 % 0x80000000 * 0x20000000 + 0x3800000000000000) = B
    have hB : B.toNat = b.toNat / 2 ^ 31 * 2 ^ 63 + (b.toNat % 2 ^ 31 * 2 ^ 29 + 896 * 2 ^ 52) := by
      rw [← hN]
      simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mod, UInt64.toNat_div, UInt32.toNat_toUInt64, e₁, e₂, e₃, e₄]
      omega
    apply done
    rw [normal32 h₁ h₂, normal64 (b := B) (by omega) (by omega)]
    refine (round_wide _ (m := 2 ^ 23 + b.toNat % 2 ^ 23) (by omega) (by omega) (by omega) (by omega)).trans ?_
    exact finite_eq (congrArg signOf (by omega)) (by omega) (by omega)
  · split
    · next h =>
      have h := congrArg UInt64.toNat h
      rw [UInt64.toNat_mod, UInt32.toNat_toUInt64, e₁] at h
      have h : b.toNat % 2 ^ 31 = 0 := h
      generalize hN : b.toUInt64 / 0x80000000 * 0x8000000000000000 = B
      have hB : B.toNat = b.toNat / 2 ^ 31 * 2 ^ 63 := by
        rw [← hN]
        simp only [UInt64.toNat_mul, UInt64.toNat_div, UInt32.toNat_toUInt64, e₁, e₂]
        omega
      apply done
      rw [zero32 h, zero64 (b := B) (by omega)]
      exact congrArg _ (congrArg signOf (by omega))
    · rfl

/-- spec 065 FR12: the same for the other way, with the same rounding. -/
@[csimp] theorem narrow_eq : @narrow = @narrowQuickly := by
  funext x
  unfold narrowQuickly
  have hb : x.toBits = x.toModel.toBits := rfl
  have u : x.toModel.unpack = UnpackedFloat.unpack .binary64 x.toModel.toBits.toBitVec := rfl
  generalize x.toModel.toBits = b at hb u
  have hlt : b.toNat < 2 ^ 64 := b.toNat_lt
  have e₁ : (0x80000000 : UInt64).toNat = 2 ^ 31 := rfl
  have e₂ : (0x8000000000000000 : UInt64).toNat = 2 ^ 63 := rfl
  have e₃ : (0x20000000 : UInt64).toNat = 2 ^ 29 := rfl
  have e₄ : (0x3810000000000000 : UInt64).toNat = 897 * 2 ^ 52 := rfl
  have e₅ : (0x47E0000000000000 : UInt64).toNat = 1150 * 2 ^ 52 := rfl
  have e₆ : (0xFFFFFFF : UInt64).toNat = 268435455 := rfl
  have e₇ : (0x1C0000000 : UInt64).toNat = 896 * 2 ^ 23 := rfl
  have e₈ : (2 : UInt64).toNat = 2 := rfl
  have done {B : UInt32} (h : toFormat .binary32 (UnpackedFloat.unpack .binary64 b.toBitVec) =
      UnpackedFloat.unpack .binary32 B.toBitVec) : narrow x = .ofBits B := by unfold narrow; rw [u, h]; rfl
  simp only [hb]
  split
  · next h =>
    obtain ⟨h₁, h₂⟩ := h
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_mod, e₂, e₄] at h₁
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_mod, e₂, e₅] at h₂
    generalize hN : (b / 0x8000000000000000 * 0x80000000 +
      ((b % 0x8000000000000000 + 0xFFFFFFF + b % 0x8000000000000000 / 0x20000000 % 2) / 0x20000000 - 0x1C0000000)).toUInt32 = B
    -- the bits of the rounded number, without its sign
    let n := (b.toNat % 2 ^ 63 + 268435455 + b.toNat % 2 ^ 63 / 2 ^ 29 % 2) / 2 ^ 29 - 896 * 2 ^ 23
    have hB : B.toNat = b.toNat / 2 ^ 63 * 2 ^ 31 + n := by
      have k : ((b % 0x8000000000000000 + 0xFFFFFFF + b % 0x8000000000000000 / 0x20000000 % 2) / 0x20000000).toNat =
          (b.toNat % 2 ^ 63 + 268435455 + b.toNat % 2 ^ 63 / 2 ^ 29 % 2) / 2 ^ 29 := by
        simp only [UInt64.toNat_add, UInt64.toNat_mod, UInt64.toNat_div, e₂, e₃, e₆, e₈]
        omega
      rw [← hN]
      simp only [UInt64.toNat_toUInt32, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, e₁, e₂]
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, k, e₇]; omega), k, e₇]
      show _ = _ + ((b.toNat % 2 ^ 63 + 268435455 + b.toNat % 2 ^ 63 / 2 ^ 29 % 2) / 2 ^ 29 - 896 * 2 ^ 23)
      omega
    apply done
    rw [normal64 (by omega) (by omega)]
    generalize hr : ((2 ^ 52 + b.toNat % 2 ^ 52) + 268435455 + (2 ^ 52 + b.toNat % 2 ^ 52) / 536870912 % 2) / 536870912 = r
    -- the exponent E, the bits M after the first one, and what they become
    have ⟨E, hE⟩ : ∃ E, b.toNat / 2 ^ 52 % 2 ^ 11 = E := ⟨_, rfl⟩
    have ⟨M, hM⟩ : ∃ M, b.toNat % 2 ^ 52 = M := ⟨_, rfl⟩
    have ⟨t, ht⟩ : ∃ t, (M + 268435455 + M / 536870912 % 2) / 536870912 = t := ⟨_, rfl⟩
    have w : b.toNat % 2 ^ 63 = E * 2 ^ 52 + M := by omega
    have q : (E * 2 ^ 52 + M) / 2 ^ 29 = E * 2 ^ 23 + M / 536870912 := by omega
    have q' : (2 ^ 52 + M) / 536870912 = 2 ^ 23 + M / 536870912 := by omega
    have hr : r = 2 ^ 23 + t := by rw [← hr, hM, q', ← ht]; omega
    have ht₀ : t ≤ 2 ^ 23 := by omega
    have hn : n = E * 2 ^ 23 + t - 896 * 2 ^ 23 := by
      show (b.toNat % 2 ^ 63 + 268435455 + b.toNat % 2 ^ 63 / 2 ^ 29 % 2) / 2 ^ 29 - 896 * 2 ^ 23 = _
      rw [w, q, ← ht]
      omega
    clear_value n
    rw [w] at h₁ h₂
    have E₀ : 897 ≤ E ∧ E < 1150 := by omega
    have hs : B.toNat / 2 ^ 31 = b.toNat / 2 ^ 63 := by omega
    have hn₂ : B.toNat % 2 ^ 31 = n := by omega
    have fits := round_narrow (signOf (b.toNat / 2 ^ 63 % 2)) (m := 2 ^ 52 + b.toNat % 2 ^ 52)
      (e := ((b.toNat / 2 ^ 52 % 2 ^ 11 : Nat) : Int) - 1075) (by omega) (by omega) (by rw [hE]; omega) ‹_› (by omega)
    refine fits.trans ?_
    rw [normal32 (b := B) (by omega) (by omega)]
    have k₁ : B.toNat / 2 ^ 23 % 2 ^ 8 = n / 2 ^ 23 := by omega
    have k₂ : B.toNat % 2 ^ 23 = n % 2 ^ 23 := by omega
    split
    · exact finite_eq (congrArg signOf (by rw [hs])) (by rw [k₂]; omega) (by rw [k₁, hE]; omega)
    · exact finite_eq (congrArg signOf (by rw [hs])) (by rw [k₂]; omega) (by rw [k₁, hE]; omega)
  · split
    · next h =>
      have h := congrArg UInt64.toNat h
      rw [UInt64.toNat_mod, e₂] at h
      have h : b.toNat % 2 ^ 63 = 0 := h
      generalize hN : (b / 0x8000000000000000 * 0x80000000).toUInt32 = B
      have hB : B.toNat = b.toNat / 2 ^ 63 * 2 ^ 31 := by
        rw [← hN]
        simp only [UInt64.toNat_toUInt32, UInt64.toNat_mul, UInt64.toNat_div, e₁, e₂]
        omega
      apply done
      rw [zero64 h, zero32 (b := B) (by omega)]
      exact congrArg _ (congrArg signOf (by omega))
    · rfl

end Raster
