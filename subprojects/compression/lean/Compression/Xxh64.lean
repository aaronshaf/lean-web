import Compression.Bytes

/-!
# XXH64 with a seed of 0

"The content checksum is the result of the XXH64() hash function [XXHASH] digesting the original (decoded) data as input, and a
seed of zero" (RFC 8878 §3.1.1). The function is that of the xxHash digest algorithm's description, version 0.2.0, whose steps
have their names here. "All operations are performed modulo 2^64."
-/

namespace Compression.Xxh64

def prime1 : UInt64 := 0x9E3779B185EBCA87
def prime2 : UInt64 := 0xC2B2AE3D27D4EB4F
def prime3 : UInt64 := 0x165667B19E3779F9
def prime4 : UInt64 := 0x85EBCA77C2B2AE63
def prime5 : UInt64 := 0x27D4EB2F165667C5

/-- "`X <<< s`: denotes the value obtained by circularly shifting (rotating) `X` left by `s` bit positions." -/
def rotate (x : UInt64) (s : UInt64) : UInt64 := x <<< s ||| x >>> (64 - s)

/-- "For each {lane, accumulator}, the update process is called a _round_":

    round(accN,laneN):
      accN = accN + (laneN * PRIME64_2);
      accN = accN <<< 31;
      return accN * PRIME64_1; -/
def round (acc lane : UInt64) : UInt64 := rotate (acc + lane * prime2) 31 * prime1

/-- "Each lane read its associated 64-bit value using __little-endian__ convention": the `count` bytes from `i` on. -/
def lane (data : ByteArray) (i : Nat) : (count : Nat) → UInt64
  | 0 => 0
  | count + 1 => data[i]!.toUInt64 ||| lane data (i + 1) count <<< 8

/-- The four accumulators. -/
structure Accumulators where
  acc1 : UInt64 := prime1 + prime2
  acc2 : UInt64 := prime2
  acc3 : UInt64 := 0
  acc4 : UInt64 := 0 - prime1
deriving Repr, DecidableEq

/-- Step 2: "Input is consumed one full stripe at a time." `count` stripes of 32 bytes, from the byte `i` on. -/
def stripes (data : ByteArray) : (count i : Nat) → Accumulators → Accumulators
  | 0, _, a => a
  | count + 1, i, ⟨acc1, acc2, acc3, acc4⟩ =>
    stripes data count (i + 32) ⟨round acc1 (lane data i 8), round acc2 (lane data (i + 8) 8), round acc3 (lane data (i + 16) 8),
      round acc4 (lane data (i + 24) 8)⟩

/-- mergeAccumulator:

    acc  = acc xor round(0, accN);
    acc  = acc * PRIME64_1;
    return acc + PRIME64_4; -/
def merge (acc accN : UInt64) : UInt64 := (acc ^^^ round 0 accN) * prime1 + prime4

/-- Step 3: "All 4 lane accumulators from previous steps are merged to produce a single remaining accumulator." -/
def converge (a : Accumulators) : UInt64 :=
  let acc := rotate a.acc1 1 + rotate a.acc2 7 + rotate a.acc3 12 + rotate a.acc4 18
  merge (merge (merge (merge acc a.acc1) a.acc2) a.acc3) a.acc4

/-- Step 5, `while (remainingLength >= 8)`: `count` times 8 bytes. -/
def eights (data : ByteArray) : (count i : Nat) → (acc : UInt64) → UInt64
  | 0, _, acc => acc
  | count + 1, i, acc => eights data count (i + 8) (rotate (acc ^^^ round 0 (lane data i 8)) 27 * prime1 + prime4)

/-- Step 5, `while (remainingLength >= 1)`. -/
def ones (data : ByteArray) : (count i : Nat) → (acc : UInt64) → UInt64
  | 0, _, acc => acc
  | count + 1, i, acc => ones data count (i + 1) (rotate (acc ^^^ data[i]!.toUInt64 * prime5) 11 * prime1)

/-- Step 5: "There may be up to 31 bytes remaining to consume from the input." -/
def remaining (rest : ByteArray) (acc : UInt64) : UInt64 :=
  let i := rest.size / 8 * 8
  let acc := eights rest (rest.size / 8) 0 acc
  if rest.size % 8 ≥ 4 then ones rest (rest.size % 8 - 4) (i + 4) (rotate (acc ^^^ lane rest i 4 * prime1) 23 * prime2 + prime3)
  else ones rest (rest.size % 8) i acc

/-- Step 6: "The final mix ensures that all input bits have a chance to impact any bit in the output digest." -/
def avalanche (acc : UInt64) : UInt64 :=
  let acc := (acc ^^^ acc >>> 33) * prime2
  let acc := (acc ^^^ acc >>> 29) * prime3
  acc ^^^ acc >>> 32

/-- What is known of some data when there may be more of it. -/
structure State where
  accumulators : Accumulators := {}
  /-- What comes after the last whole stripe. -/
  rest : ByteArray := .empty
  /-- How many bytes there are in all. -/
  size : Nat := 0

/-- The state after more data. -/
def State.update (s : State) (data : ByteArray) : State :=
  let left := s.rest ++ data
  let count := left.size / 32
  { accumulators := stripes left count 0 s.accumulators
    rest := left.extract (32 * count) left.size
    size := s.size + data.size }

/-- The digest of all the data. "When the input is too small (< 32 bytes), the algorithm will not process any stripes", and there
is a single accumulator, which is `seed + PRIME64_5`. Step 4 "is just about adding the length to accumulator, so that it
participates to final mixing". -/
def State.digest (s : State) : UInt64 :=
  avalanche (remaining s.rest ((if s.size < 32 then prime5 else converge s.accumulators) + s.size.toUInt64))

/-- The digest of some data. -/
def of (data : ByteArray) : UInt64 := (State.update {} data).digest

/-! ## Data in pieces -/

theorem lane_same {data data' : ByteArray} : (count i i' : Nat) → (∀ j, j < count → data[i + j]! = data'[i' + j]!) →
    lane data i count = lane data' i' count
  | 0, _, _, _ => rfl
  | count + 1, i, i', h => by
    rw [lane, lane, show data[i]! = data'[i']! from h 0 (Nat.succ_pos _)]
    rw [lane_same count (i + 1) (i' + 1) fun j hj => by
      rw [Nat.add_assoc, Nat.add_assoc, Nat.add_comm 1]
      exact h (j + 1) (Nat.succ_lt_succ hj)]

theorem stripes_same {data data' : ByteArray} : (count i i' : Nat) → (a : Accumulators) →
    (∀ j, j < 32 * count → data[i + j]! = data'[i' + j]!) → stripes data count i a = stripes data' count i' a
  | 0, _, _, _, _ => rfl
  | count + 1, i, i', a, h => by
    have same (k : Nat) (hk : k ≤ 24) : lane data (i + k) 8 = lane data' (i' + k) 8 :=
      lane_same 8 _ _ fun j hj => by
        rw [Nat.add_assoc, Nat.add_assoc]
        exact h (k + j) (by omega)
    rw [stripes, stripes, show lane data i 8 = lane data' i' 8 from same 0 (by omega), same 8 (by omega), same 16 (by omega),
      same 24 (by omega)]
    refine stripes_same count (i + 32) (i' + 32) _ fun j hj => ?_
    rw [Nat.add_assoc, Nat.add_assoc]
    exact h (32 + j) (by omega)

theorem stripes_add {data : ByteArray} : (count more i : Nat) → (a : Accumulators) →
    stripes data (count + more) i a = stripes data more (i + 32 * count) (stripes data count i a)
  | 0, more, i, a => by rw [Nat.zero_add]; rfl
  | count + 1, more, i, a => by
    rw [Nat.succ_add, stripes, stripes, stripes_add count more (i + 32)]
    congr 1
    omega

theorem State.update_append (s : State) (a b : ByteArray) : s.update (a ++ b) = (s.update a).update b := by
  have assoc : s.rest ++ (a ++ b) = s.rest ++ a ++ b := ByteArray.append_assoc.symm
  unfold State.update
  rw [assoc]
  generalize s.rest ++ a = left
  have hrest : (left.extract (32 * (left.size / 32)) left.size).size = left.size % 32 := by
    rw [ByteArray.size_extract]; omega
  have hcount : (left ++ b).size / 32 = left.size / 32 + (left.size % 32 + b.size) / 32 := by
    rw [ByteArray.size_append]; omega
  have hcount' : (left.extract (32 * (left.size / 32)) left.size ++ b).size / 32 = (left.size % 32 + b.size) / 32 := by
    rw [ByteArray.size_append, hrest]
  dsimp only
  rw [hcount, hcount', stripes_add]
  congr 1
  · rw [stripes_same (data := left ++ b) (data' := left) (left.size / 32) 0 0 _ fun j hj => by
      rw [Nat.zero_add]; exact getElem!_append_left b (by omega)]
    refine stripes_same _ _ _ _ fun j hj => ?_
    by_cases h : j < left.size % 32
    · rw [getElem!_append_left b (by omega), Nat.zero_add, Nat.zero_add, getElem!_append_left b (by omega),
        getElem!_extract _ (by omega) (Nat.le_refl _)]
    · rw [show 0 + 32 * (left.size / 32) + j = left.size + (j - left.size % 32) by omega,
        getElem!_append_right left (by omega), Nat.zero_add]
      have := getElem!_append_right (left.extract (32 * (left.size / 32)) left.size) (b := b) (i := j - left.size % 32) (by omega)
      rw [← this, hrest]
      congr 1
      omega
  · have clamp (i : Nat) : left.extract i (left.size + b.size) = left.extract i left.size :=
      ByteArray.ext_getElem (by rw [ByteArray.size_extract, ByteArray.size_extract]; omega) fun _ _ _ => by
        rw [ByteArray.getElem_extract, ByteArray.getElem_extract]
    rw [ByteArray.extract_append, ByteArray.extract_append, ByteArray.size_append, ByteArray.size_append, hrest,
      ByteArray.extract_extract, clamp,
      show min (32 * (left.size / 32) + (left.size % 32 + b.size)) left.size = left.size by omega]
    congr 2 <;> omega
  · rw [ByteArray.size_append]; omega

/-- spec 062 FR18: the digest of two byte strings, one after the other, is that of the first one's state updated with the
second. -/
theorem of_append (a b : ByteArray) : of (a ++ b) = ((State.update {} a).update b).digest := by
  rw [of, State.update_append]

end Compression.Xxh64
