import Compression.Gen.Brotli.Code
import Compression.Gen.Deflate.Codes
import Compression.Loops
import Compression.PrefixCode

/-!
# The codes are those that the texts compute

RFC 1951 §3.2.2 and RFC 7932 §3.2 give an algorithm in C. "The following algorithm generates the codes as integers, intended to be
read from most- to least-significant bit. The code lengths are initially in tree[I].Len; the codes are produced in tree[I].Code"
(RFC 1951 §3.2.2) `codesOf`, which the decoders use, is a recursion that the kernel can run fast, and its codes are the integers
that the code of the texts gives (`codesOf_eq`), whatever the lengths are. -/

namespace Compression

/-- Step 1, for the lengths up to MAX_BITS: "1) Count the number of codes for each code length. Let bl_count[N] be the number of
codes of length N, N >= 1" (RFC 1951 §3.2.2) -/
def blCount (most : Nat) (lengths : List Nat) : Array Nat := ((List.range (most + 1)).map lengths.count).toArray

/-- The codes "as integers" by the three steps of the text. The arrays that they fill have zeros before. -/
def codesByText (most : Nat) (lengths : List Nat) : Array Nat :=
  let next_code := (Gen.Deflate.step2 (blCount most lengths) (.replicate (most + 1) 0) most).2
  (Gen.Deflate.step3 lengths.toArray (.replicate lengths.length 0) next_code (lengths.length - 1)).1

/-- Both texts have the same code. -/
theorem steps_are_the_same : Gen.Brotli.step2 = Gen.Deflate.step2 ∧ Gen.Brotli.step3 = Gen.Deflate.step3 := ⟨rfl, rfl⟩

/-- The integer that some bits are, when they are read "from most- to least-significant bit". -/
def valueOf (bits : List Bool) : Nat := bits.foldl (fun value bit => 2 * value + bit.toNat) 0

/-- Codes as the text has them: each symbol with how many bits its code has, and with the integer. -/
def asIntegers (codes : List (Nat × List Bool)) : List (Nat × Nat × Nat) :=
  codes.map fun (s, code) => (s, code.length, valueOf code)

/-- The symbols from `first` on that have a code, with its length and the integer that the text gives: "Codes that are never used
(which have a bit length of zero) must not be assigned a value". A code is as long as its length says, so of an integer that is
larger, which only lengths of too many codes have, it is the lowest bits. -/
def withLengths (first : Nat) (lengths codes : List Nat) : List (Nat × Nat × Nat) :=
  ((lengths.zip codes).zipIdx first).filterMap fun ((length, code), s) =>
    if length = 0 then none else some (s, length, code % 2 ^ length)

/-! ## Bits -/

theorem length_codeBits (length code : Nat) : (codeBits length code).length = length := by
  induction length with
  | zero => rfl
  | succ length ih => rw [codeBits, List.length_cons, ih]

theorem valueOf_codeBits (length code : Nat) : valueOf (codeBits length code) = code % 2 ^ length := by
  have go (length value : Nat) :
      (codeBits length code).foldl (fun value bit => 2 * value + bit.toNat) value = value * 2 ^ length + code % 2 ^ length := by
    induction length generalizing value with
    | zero => simp [codeBits, Nat.mod_one]
    | succ length ih =>
      rw [codeBits, List.foldl_cons, ih, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq, Nat.pow_succ]
      have : code / 2 ^ length % 2 < 2 := Nat.mod_lt _ (by decide)
      have bit : (decide (code / 2 ^ length % 2 = 1)).toNat = code / 2 ^ length % 2 := by
        rcases (by omega : code / 2 ^ length % 2 = 0 ∨ code / 2 ^ length % 2 = 1) with h | h <;> rw [h] <;> rfl
      rw [bit, Nat.add_mul, Nat.mul_comm 2 value, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ length),
        Nat.mul_comm (code / 2 ^ length % 2)]
      omega
  exact (go length 0).trans (by rw [Nat.zero_mul, Nat.zero_add])

/-! ## Step 2 -/

/-- What the loop of step 2 does for one length. -/
def round2 (bl_count : Array Nat) (bits : Nat) (s : Array Nat × Nat) : Array Nat × Nat :=
  let code := (s.2 + bl_count[minus bits 1]!) <<< 1
  (s.1.set! bits code, code)

theorem step2_eq (bl_count next_code : Array Nat) (most : Nat) :
    (Gen.Deflate.step2 bl_count next_code most).2 = (count (round2 (bl_count.set! 0 0)) most 1 (next_code, 0)).1 := by
  unfold Gen.Deflate.step2
  exact congrArg Prod.fst (forIn_range 1 (most + 1) (next_code, 0) (round2 (bl_count.set! 0 0)))

theorem getElem!_blCount (most : Nat) (lengths : List Nat) {l : Nat} (h : l < most + 1) :
    ((blCount most lengths).set! 0 0)[l]! = if l = 0 then 0 else lengths.count l := by
  have own : (blCount most lengths)[l]? = some (lengths.count l) := by simp [blCount, h]
  have room : 0 < (blCount most lengths).size := by simp [blCount]
  rw [getElem!_def, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, own, ite_eq_left room]
  by_cases h0 : l = 0
  · rw [ite_eq_left h0, ite_eq_left h0.symm]
  · rw [ite_eq_right h0, ite_eq_right (Ne.symm h0)]

theorem count_round2 (most : Nat) (lengths : List Nat) (left l : Nat) (next : Array Nat) (code : Nat) (hl : 0 < l)
    (hn : next.size = most + 1) (h : l + left = most + 1) :
    (count (round2 ((blCount most lengths).set! 0 0)) left l (next, code)).1.toList =
      next.toList.take l ++ smallestCodes lengths left l code := by
  induction left generalizing l next code with
  | zero =>
    show next.toList = _
    rw [List.take_of_length_le (by rw [Array.length_toList]; omega)]
    exact (List.append_nil _).symm
  | succ left ih =>
    have value : (code + ((blCount most lengths).set! 0 0)[minus l 1]!) <<< 1 =
        (code + if l = 1 then 0 else lengths.count (l - 1)) * 2 := by
      rw [minus_eq (by omega), getElem!_blCount most lengths (by omega), Nat.shiftLeft_eq, Nat.pow_one]
      by_cases h1 : l = 1
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
      · rw [ite_eq_right h1, ite_eq_right (by omega)]
    show (count _ left (l + 1) (next.set! l _, _)).1.toList = _
    rw [value, ih (l + 1) _ _ (by omega) (by rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hn]) (by omega),
      smallestCodes]
    have : l < next.toList.length := by rw [Array.length_toList]; omega
    rw [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, List.take_add_one, List.take_set_of_le (Nat.le_refl _),
      List.getElem?_set_self this, Option.toList_some, List.append_assoc]
    rfl

theorem step2_codes (most : Nat) (lengths : List Nat) :
    (Gen.Deflate.step2 (blCount most lengths) (.replicate (most + 1) 0) most).2 =
      (0 :: smallestCodes lengths most 1 0).toArray := by
  apply Array.toList_inj.mp
  rw [step2_eq, count_round2 most lengths most 1 _ 0 (by omega) (by rw [Array.size_replicate]) (by omega)]
  simp [List.replicate_succ]

/-! ## Step 3 -/

/-- What the loop of step 3 does for one symbol. -/
def round3 (lens : Array Nat) (n : Nat) (s : Array Nat × Array Nat × Nat) : Array Nat × Array Nat × Nat :=
  let len := lens[n]!
  if len ≠ 0 then (s.1.set! n s.2.1[len]!, s.2.1.set! len (s.2.1[len]! + 1), len) else (s.1, s.2.1, len)

theorem step3_eq (lens codes next : Array Nat) (last : Nat) :
    (Gen.Deflate.step3 lens codes next last).1 = (count (round3 lens) (last + 1) 0 (codes, next, 0)).1 := by
  have rounds : (fun n (s : Array Nat × Array Nat × Nat) =>
      (if lens[n]! ≠ 0 then
        pure (ForInStep.yield (s.1.set! n s.2.1[lens[n]!]!, s.2.1.set! lens[n]! (s.2.1[lens[n]!]! + 1), lens[n]!))
      else pure (ForInStep.yield (s.1, s.2.1, lens[n]!)) : Id (ForInStep (Array Nat × Array Nat × Nat)))) =
      fun n s => pure (ForInStep.yield (round3 lens n s)) := by
    funext n s
    unfold round3
    by_cases h : lens[n]! ≠ 0
    · rw [ite_eq_left h]; dsimp only; rw [ite_eq_left h]
    · rw [ite_eq_right h]; dsimp only; rw [ite_eq_right h]
  unfold Gen.Deflate.step3
  exact congrArg Prod.fst ((congrArg (fun f => forIn (m := Id) [0:last + 1] (codes, next, 0) f) rounds).trans
    (forIn_range 0 (last + 1) (codes, next, 0) (round3 lens)))

/-- The codes of some symbols "as integers", from the smallest ones: 0 for a symbol without a code. -/
def numbersOf (next : Array Nat) : (lengths : List Nat) → List Nat
  | [] => []
  | 0 :: lengths => 0 :: numbersOf next lengths
  | length :: lengths => next[length]! :: numbersOf (next.set! length (next[length]! + 1)) lengths

/-- `assignCodes` gives those codes. -/
theorem assignCodes_eq (next : Array Nat) (s : Nat) (lengths : List Nat) :
    asIntegers (assignCodes next s lengths) = withLengths s lengths (numbersOf next lengths) := by
  induction lengths generalizing next s with
  | nil => rfl
  | cons l lengths ih =>
    cases l with
    | zero => rw [assignCodes, ih]; rfl
    | succ l =>
      have first : (s, (codeBits (l + 1) next[l + 1]!).length, valueOf (codeBits (l + 1) next[l + 1]!)) =
          (s, l + 1, next[l + 1]! % 2 ^ (l + 1)) := by
        rw [length_codeBits, valueOf_codeBits]
      rw [assignCodes]
      · exact (congrArg (· :: _) first).trans (congrArg (_ :: ·) (ih _ _))
      · exact Nat.succ_ne_zero l

theorem count_round3 (lens : List Nat) (done lengths : List Nat) (hl : lens = done ++ lengths)
    (codes next : Array Nat) (len : Nat)
    (hs : codes.toList.drop done.length = List.replicate lengths.length 0) (hc : codes.size = lens.length) (more : Nat) :
    (count (round3 lens.toArray) (lengths.length + more) done.length (codes, next, len)).1.toList =
      codes.toList.take done.length ++ numbersOf next lengths := by
  induction lengths generalizing done codes next len with
  | nil =>
    have after (left i : Nat) (hi : lens.length ≤ i) (s : Array Nat × Array Nat × Nat) :
        (count (round3 lens.toArray) left i s).1 = s.1 := by
      induction left generalizing i s with
      | zero => rfl
      | succ left ih =>
        rw [count, ih (i + 1) (by omega)]
        unfold round3
        rw [getElem!_neg _ _ (by simpa using hi)]
        rfl
    rw [after _ _ (by rw [hl]; simp), numbersOf, List.append_nil, List.take_of_length_le]
    rw [Array.length_toList, hc, hl]
    simp
  | cons l lengths ih =>
    have here : lens.toArray[done.length]! = l := by
      rw [getElem!_pos _ _ (by rw [hl]; simp)]
      simp [hl]
    have room : done.length < codes.toList.length := by
      rw [show codes.toList.length = codes.size from rfl, hc, hl]
      simp
    have own : codes.toList[done.length]? = some 0 := by
      have := congrArg (·[0]?) hs
      simpa [List.getElem?_drop, List.replicate_succ] using this
    have next_drop : codes.toList.drop (done.length + 1) = List.replicate lengths.length 0 := by
      have := congrArg (List.drop 1) hs
      simpa [List.drop_drop, List.replicate_succ] using this
    rw [List.length_cons, show lengths.length + 1 + more = (lengths.length + more) + 1 by omega, count]
    unfold round3
    rw [here]
    cases l with
    | zero =>
      rw [ite_eq_right (by simp)]
      have := ih (done ++ [0]) (by rw [hl]; simp) codes next 0 (by simpa using next_drop) hc
      rw [List.length_append, List.length_singleton] at this
      show (count (round3 lens.toArray) _ _ _).1.toList = _
      rw [this, List.take_add_one, own, numbersOf]
      simp
    | succ l =>
      rw [ite_eq_left (by simp)]
      have := ih (done ++ [l + 1]) (by rw [hl]; simp) (codes.set! done.length next[l + 1]!)
        (next.set! (l + 1) (next[l + 1]! + 1)) (l + 1)
        (by
          rw [List.length_append, List.length_singleton, Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds,
            List.drop_set_of_lt (Nat.lt_succ_self _)]
          exact next_drop)
        (by rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hc])
      rw [List.length_append, List.length_singleton] at this
      show (count (round3 lens.toArray) _ _ _).1.toList = _
      rw [this, Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, List.take_add_one, List.take_set_of_le (Nat.le_refl _),
        List.getElem?_set_self room, numbersOf]
      · simp
      · simp

/-- spec 062 FR1, FR10: the codes of the decoders are the integers that the C code of RFC 1951 §3.2.2 and RFC 7932 §3.2 computes,
"read from most- to least-significant bit", for all lengths of codes, in any number. -/
theorem codesOf_eq (most : Nat) (lengths : List Nat) :
    asIntegers (codesOf most lengths) = withLengths 0 lengths (codesByText most lengths).toList := by
  unfold codesOf codesByText
  dsimp only
  rw [assignCodes_eq, step2_codes, step3_eq]
  congr 1
  symm
  cases lengths with
  | nil =>
    exact count_round3 [] [] [] rfl _ _ 0 rfl rfl 1
  | cons l lengths =>
    exact count_round3 (l :: lengths) [] (l :: lengths) rfl _ _ 0 (by simp) (by simp) 0

end Compression
