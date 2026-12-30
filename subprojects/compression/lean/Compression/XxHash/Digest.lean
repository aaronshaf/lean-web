import Compression.Gen.XxHash.Xxh3
import Compression.Gen.XxHash.Xxh32
import Compression.Gen.XxHash.Xxh64

/-!
# The xxHash digest algorithms ([XXHASH])

XXH32, XXH64, XXH3-64 and XXH3-128, by the description of them, version 0.2.0, which gives its sections no numbers. They have those of
their order here: the introduction is §1, XXH32 is §2, XXH64 is §3, and XXH3 is §4 to §7. All of the code there is generated
(`Compression.Gen.XxHash`), and here is what the text says in words: how the pieces go together, and which input goes which way.

"The algorithm takes an input a message of arbitrary length and an optional seed value, then produces an output of 32 or 64-bit as
"fingerprint" or "digest"" (§1). "Both variants produce different output" (§1). "xxHash is primarily designed for speed. It is labeled non-cryptographic, and is not meant to avoid
intentional collisions (same digest for 2 different messages), or to prevent producing a message with a predefined digest" (§1).
"However, a given variant shall produce exactly the same output, irrespective of the cpu / os used" (§1). Zstandard has XXH64 as its
checksum.
-/

namespace Compression.XxHash

open Gen.XxHash

/-! ## XXH32 and XXH64 (§2, §3) -/

/-- What one of the two is made of. "XXH64's algorithm structure is very similar to XXH32 one. The major difference is that XXH64 uses
64-bit arithmetic, speeding up memory transfer for 64-bit compliant systems, but also relying on cpu capability to efficiently perform
64-bit operations" (§3.1). -/
structure Algorithm (α : Type) where
  /-- How many bytes a lane has. "A stripe is a contiguous segment of 16 bytes. It is evenly divided into 4 lanes, of 4 bytes each"
  (§2.3), and "A stripe is a contiguous segment of 32 bytes. It is evenly divided into 4 lanes, of 8 bytes each" (§3.3). -/
  width : Nat
  /-- "Each lane read its associated 32-bit value using little-endian convention" (§2.3), and "Each lane read its associated 64-bit value
  using little-endian convention" (§3.3). -/
  lane : ByteArray → Nat → α
  /-- The four accumulators at the start, or the one for an input that has no stripe. -/
  step1 : (seed : α) → α × α × α × α
  step1Small : (seed : α) → α
  round : (acc lane : α) → α
  converge : (acc1 acc2 acc3 acc4 : α) → α
  addLength : Nat → α → α
  consume : ByteArray → α → α
  avalanche : α → α
  width_pos : 0 < width
  lane_same : ∀ {data data' : ByteArray} {i i' : Nat}, (∀ j, j < width → data[i + j]! = data'[i' + j]!) → lane data i = lane data' i'

/-- "XXH32 is designed to be fast on 32-bit machines" (§1). -/
def xxh32 : Algorithm UInt32 where
  width := 4
  lane data i := (word data i 4).toUInt32
  step1 := Xxh32.step1
  step1Small := Xxh32.step1Small
  round := Xxh32.round
  converge := Xxh32.converge
  addLength := Xxh32.addLength
  consume := Xxh32.consume
  avalanche := Xxh32.avalanche
  width_pos := by decide
  lane_same h := congrArg _ (word_same 4 _ _ h)

/-- "XXH64 is designed to be fast on 64-bit machines" (§1). -/
def xxh64 : Algorithm UInt64 where
  width := 8
  lane data i := word data i 8
  step1 := Xxh64.step1
  step1Small := Xxh64.step1Small
  round := Xxh64.round
  converge := Xxh64.converge
  addLength := Xxh64.addLength
  consume := Xxh64.consume
  avalanche := Xxh64.avalanche
  width_pos := by decide
  lane_same h := word_same 8 _ _ h

namespace Algorithm

variable {α : Type} (A : Algorithm α)

/-- "The algorithm collect and transform input in stripes of 16 bytes. The transforms are stored inside 4 "accumulators", each one storing
an unsigned 32-bit value" (§2.1), and "The algorithm collects and transforms input in stripes of 32 bytes. The transforms are stored inside
4 "accumulators", each one storing an unsigned 64-bit value" (§3.1): of 4 lanes. -/
def stripe : Nat := 4 * A.width

/-- `count` stripes from the byte `i` on. "The first lane is used to update accumulator 1, the second lane is used to update accumulator 2,
and so on" (§2.3, §3.3). "Input is consumed one full stripe at a time. Step 2 is looped as many times as necessary to consume the whole
input, except for the last remaining bytes which cannot form a stripe (< 16 bytes)" (§2.3), and with twice as many: "Input is consumed one
full stripe at a time. Step 2 is looped as many times as necessary to consume the whole input, except for the last remaining bytes which
cannot form a stripe (< 32 bytes)" (§3.3). -/
@[specialize A] def stripes (data : ByteArray) : (count i : Nat) → (acc : α × α × α × α) → α × α × α × α
  | 0, _, acc => acc
  | count + 1, i, (acc1, acc2, acc3, acc4) =>
    stripes data count (i + A.stripe) (A.round acc1 (A.lane data i), A.round acc2 (A.lane data (i + A.width)),
      A.round acc3 (A.lane data (i + 2 * A.width)), A.round acc4 (A.lane data (i + 3 * A.width)))

/-- What is known of some input when there may be more of it. "The algorithm allows input to be streamed and processed in multiple steps.
In such case, an internal buffer is needed to ensure data is presented to the algorithm in full stripes" (§8): `rest`. -/
structure State (α : Type) where
  seed : α
  accumulators : α × α × α × α
  /-- What comes after the last whole stripe. -/
  rest : ByteArray := .empty
  /-- How many bytes there are in all. -/
  size : Nat := 0

/-- The state before all input. -/
def start (seed : α) : State α := { seed, accumulators := A.step1 seed }

/-- The state after more input. -/
@[specialize A] def update (s : State α) (data : ByteArray) : State α :=
  let left := s.rest ++ data
  let count := left.size / A.stripe
  { s with
    accumulators := A.stripes left count 0 s.accumulators
    rest := left.extract (A.stripe * count) left.size
    size := s.size + data.size }

/-- The digest of all input: "When that happens, move to step 3" (§2.3, §3.3). For an input that is smaller than a stripe, "The algorithm
then proceeds directly to step 4" (§2.2.1, §3.2.1). "The XXH32() function produces an unsigned 32-bit value as output" (§2.8), and "The
XXH64() function produces an unsigned 64-bit value as output" (§3.8). -/
@[specialize A] def digest (s : State α) : α :=
  let acc := if s.size < A.stripe then A.step1Small s.seed
    else A.converge s.accumulators.1 s.accumulators.2.1 s.accumulators.2.2.1 s.accumulators.2.2.2
  A.avalanche (A.consume s.rest (A.addLength s.size acc))

/-- The digest of some input. "We begin by supposing that we have a message of any length L as input, and that we wish to find its digest.
Here L is an arbitrary nonnegative integer; L may be zero. The following steps are performed to compute the digest of the message" (§2.1). -/
@[specialize A] def of (data : ByteArray) (seed : α) : α := A.digest (A.update (A.start seed) data)

/-! ### Input in pieces -/

theorem stripe_pos : 0 < A.stripe := Nat.mul_pos (by decide) A.width_pos

variable {A}

theorem stripes_same {data data' : ByteArray} : (count i i' : Nat) → (acc : α × α × α × α) →
    (∀ j, j < A.stripe * count → data[i + j]! = data'[i' + j]!) → A.stripes data count i acc = A.stripes data' count i' acc
  | 0, _, _, _, _ => rfl
  | count + 1, i, i', (acc1, acc2, acc3, acc4), h => by
    have hs : A.stripe * (count + 1) = A.stripe * count + 4 * A.width := Nat.mul_succ ..
    have same (k : Nat) (hk : k ≤ 3) : A.lane data (i + k * A.width) = A.lane data' (i' + k * A.width) :=
      A.lane_same fun j hj => by
        have : k * A.width ≤ 3 * A.width := Nat.mul_le_mul_right _ hk
        rw [Nat.add_assoc, Nat.add_assoc]
        exact h (k * A.width + j) (by omega)
    have first : A.lane data i = A.lane data' i' := by have := same 0 (by decide); rwa [Nat.zero_mul] at this
    have second : A.lane data (i + A.width) = A.lane data' (i' + A.width) := by
      have := same 1 (by decide); rwa [Nat.one_mul] at this
    rw [stripes, stripes, first, second, same 2 (by decide), same 3 (by decide)]
    refine stripes_same count (i + A.stripe) (i' + A.stripe) _ fun j hj => ?_
    rw [Nat.add_assoc, Nat.add_assoc]
    exact h (A.stripe + j) (by rw [Nat.mul_succ]; omega)

theorem stripes_add {data : ByteArray} : (count more i : Nat) → (acc : α × α × α × α) →
    A.stripes data (count + more) i acc = A.stripes data more (i + A.stripe * count) (A.stripes data count i acc)
  | 0, more, i, acc => by rw [Nat.zero_add]; rfl
  | count + 1, more, i, (acc1, acc2, acc3, acc4) => by
    rw [Nat.succ_add, stripes, stripes, stripes_add count more (i + A.stripe), Nat.mul_succ]
    congr 1
    omega

theorem update_append (s : State α) (a b : ByteArray) : A.update s (a ++ b) = A.update (A.update s a) b := by
  have assoc : s.rest ++ (a ++ b) = s.rest ++ a ++ b := ByteArray.append_assoc.symm
  have hp := A.stripe_pos
  unfold update
  rw [assoc]
  generalize s.rest ++ a = left
  dsimp only
  have hd : A.stripe * (left.size / A.stripe) + left.size % A.stripe = left.size := Nat.div_add_mod ..
  have hrest : (left.extract (A.stripe * (left.size / A.stripe)) left.size).size = left.size % A.stripe := by
    rw [ByteArray.size_extract]; omega
  have hcount : (left ++ b).size / A.stripe = left.size / A.stripe + (left.size % A.stripe + b.size) / A.stripe := by
    rw [ByteArray.size_append, show left.size + b.size = left.size % A.stripe + b.size + A.stripe * (left.size / A.stripe) by omega,
      Nat.add_mul_div_left _ _ hp, Nat.add_comm]
  have hcount' : (left.extract (A.stripe * (left.size / A.stripe)) left.size ++ b).size / A.stripe =
      (left.size % A.stripe + b.size) / A.stripe := by
    rw [ByteArray.size_append, hrest]
  have hmore := Nat.div_add_mod (left.size % A.stripe + b.size) A.stripe
  rw [hcount, hcount', stripes_add, Nat.zero_add]
  have first : A.stripes (left ++ b) (left.size / A.stripe) 0 s.accumulators = A.stripes left (left.size / A.stripe) 0 s.accumulators :=
    stripes_same _ _ _ _ fun j hj => by rw [Nat.zero_add]; exact getElem!_append_left b (by omega)
  have second (acc : α × α × α × α) :
      A.stripes (left ++ b) ((left.size % A.stripe + b.size) / A.stripe) (A.stripe * (left.size / A.stripe)) acc =
        A.stripes (left.extract (A.stripe * (left.size / A.stripe)) left.size ++ b) ((left.size % A.stripe + b.size) / A.stripe) 0 acc :=
    stripes_same _ _ _ _ fun j hj => by
      rw [Nat.zero_add]
      by_cases h : j < left.size % A.stripe
      · rw [getElem!_append_left b (by omega), getElem!_append_left b (by omega), getElem!_extract _ (by omega) (Nat.le_refl _)]
      · rw [show A.stripe * (left.size / A.stripe) + j = left.size + (j - left.size % A.stripe) by omega,
          getElem!_append_right left (by omega)]
        have := getElem!_append_right (left.extract (A.stripe * (left.size / A.stripe)) left.size) (b := b)
          (i := j - left.size % A.stripe) (by omega)
        rw [← this, hrest]
        congr 1
        omega
  rw [first, second]
  congr 1
  · have clamp (i : Nat) : left.extract i (left.size + b.size) = left.extract i left.size :=
      ByteArray.ext_getElem (by rw [ByteArray.size_extract, ByteArray.size_extract]; omega) fun _ _ _ => by
        rw [ByteArray.getElem_extract, ByteArray.getElem_extract]
    have hmul : A.stripe * (left.size / A.stripe + (left.size % A.stripe + b.size) / A.stripe) =
      A.stripe * (left.size / A.stripe) + A.stripe * ((left.size % A.stripe + b.size) / A.stripe) := Nat.mul_add ..
    rw [hmul, ByteArray.extract_append, ByteArray.extract_append, ByteArray.size_append, ByteArray.size_append, hrest,
      ByteArray.extract_extract, clamp,
      show min (A.stripe * (left.size / A.stripe) + (left.size % A.stripe + b.size)) left.size = left.size by omega]
    congr 2 <;> omega
  · rw [ByteArray.size_append]; omega

/-- spec 062 FR18: the digest of two byte strings, one after the other, is that of the first one's state updated with the second. -/
theorem of_append (seed : α) (a b : ByteArray) :
    A.of (a ++ b) seed = A.digest (A.update (A.update (A.start seed) a) b) := by
  rw [of, update_append]

end Algorithm

/-- XXH32 of some input. -/
def digest32 (data : ByteArray) (seed : UInt32 := 0) : UInt32 := xxh32.of data seed

/-- XXH64 of some input. -/
def digest64 (data : ByteArray) (seed : UInt64 := 0) : UInt64 := xxh64.of data seed

/-! ## XXH3 (§4 to §7) -/

open Xxh3 in
/-- What XXH3 takes besides its input. "XXH3 provides seeded hashing by introducing two configurable constants used in the hashing process:
the seed and the secret. The seed is an unsigned 64-bit value, and the secret is an array of bytes that is at least 136 bytes in size"
(§4.1). "The seed and the secret can be optionally specified using the *_withSecret and *_withSeed versions of the hash function" (§4.1). -/
inductive Key where
  | seed (seed : UInt64)
  /-- `*_withSecret`. -/
  | secret (secret : ByteArray) (isLong : 136 ≤ secret.size)
  /-- "The seed and the secret cannot be specified simultaneously (*_withSecretAndSeed is actually *_withSeed for short and medium inputs <=
  240 bytes, and *_withSecret for large inputs)" (§4.1). -/
  | both (secret : ByteArray) (isLong : 136 ≤ secret.size) (seed : UInt64)

/-- The words of a secret as its bytes, "convert to u8[192] (little-endian)" (§4.1). -/
def bytesOf (words : Array UInt64) : ByteArray :=
  (words.toList.flatMap fun w => (List.range 8).map fun i => (w.toNat >>> (8 * i)).toUInt8).toByteArray

/-- The seed and the secret for an input. "When one is specified, the other one uses the default value" (§4.1), and for a large input with a
seed the secret is another one. -/
def Key.parts (k : Key) (size : Nat) : UInt64 × ByteArray :=
  let isLarge := 240 < size
  match k with
  | .seed s => (s, if isLarge then bytesOf (Xxh3.deriveSecret s) else Xxh3.defaultSecret)
  | .secret own _ => (0, own)
  | .both own _ s => if isLarge then (0, own) else (s, Xxh3.defaultSecret)

/-- The rounds over the whole blocks: "Step 2 is looped to consume the input until there are less than or equal to blockSize bytes of input
left. Note that we leave the last block to the next step even if it is a full block" (§7.2.2). -/
def Xxh3.blocks (secret input : ByteArray) (perBlock size : Nat) : (count i : Nat) → (acc : Array UInt64) → Array UInt64
  | 0, _, acc => acc
  | count + 1, i, acc =>
    blocks secret input perBlock size count (i + size)
      (Gen.XxHash.Xxh3.round secret acc perBlock secret.size (slice input i (i + size)))

/-- The accumulators of a large input. "For the default 192-byte secret, there are 16 stripes in a block, and thus the block size is 1024
bytes" (§7.2). "This algorithm is used for inputs larger than 240 bytes. The internal hash state is stored inside 8
"accumulators", each one storing an unsigned 64-bit value" (§7). "The process of processing a full block is called a round. It consists of
the following two sub-steps:" (§7.2) `Gen.XxHash.Xxh3.round`. -/
def Xxh3.large (secret input : ByteArray) : Array UInt64 :=
  let perBlock := Gen.XxHash.Xxh3.stripesPerBlock secret.size
  let size := Gen.XxHash.Xxh3.blockSize perBlock
  let count := (input.size - 1) / size
  let acc := blocks secret input perBlock size count 0 Gen.XxHash.Xxh3.initialize_large
  Gen.XxHash.Xxh3.lastRound secret acc secret.size (input.extract (size * count) input.size) (input.size - size * count)
    (words (slice input (input.size - 64) input.size) 8)

open Gen.XxHash.Xxh3 in
/-- XXH3-64. "XXH3 comes in two different versions: XXH3-64 and XXH3-128 (or XXH128), producing 64 and 128 bits of output, respectively. XXH3
uses different algorithms for small (0-16 bytes), medium (17-240 bytes), and large (241+ bytes) inputs. The algorithms for small and medium
inputs are optimized for performance" (§4). "The algorithm for small inputs (0-16 bytes of input) is further divided into 4 cases: empty,
1-3 bytes, 4-8 bytes, and 9-16 bytes of input" (§5). "This step is further divided into two cases: one for 17-128 bytes of input, and one for
129-240 bytes of input" (§6.2). "This algorithm is used for medium inputs (17-240 bytes of input). Its internal hash state is stored inside 1
(XXH3-64) or 2 (XXH3-128) "accumulators", each storing an unsigned 64-bit value" (§6). "The input is split into several 16-byte chunks and
mixed, and the result is added to the accumulator(s)" (§6.2.1). "The XXH3_64bits() function produces an unsigned 64-bit value" (§4). -/
def digest3 (data : ByteArray) (key : Key := .seed 0) : UInt64 :=
  let n := data.size
  let (seed, secret) := key.parts n
  if n = 0 then XXH3_64_empty seed secret
  else if n ≤ 3 then XXH3_64_1to3 data seed secret n
  else if n ≤ 8 then XXH3_64_4to8 data seed secret n
  else if n ≤ 16 then XXH3_64_9to16 data seed secret n
  else if n ≤ 128 then XXH3_64_17to240 (processInput_XXH3_64_17to128 data seed secret n (initialize_64 n))
  else if n ≤ 240 then XXH3_64_17to240 (processInput_XXH3_64_129to240 data seed secret n (initialize_64 n))
  else XXH3_64_large secret n (Xxh3.large secret data)

open Gen.XxHash.Xxh3 in
/-- XXH3-128. "The XXH3_128bits() function produces a XXH128_hash_t struct containing low64 and high64 - the lower and higher 64-bit half
values of the result, respectively" (§4). -/
def digest128 (data : ByteArray) (key : Key := .seed 0) : UInt64 × UInt64 :=
  let n := data.size
  let (seed, secret) := key.parts n
  if n = 0 then XXH3_128_empty seed secret
  else if n ≤ 3 then XXH3_128_1to3 data seed secret n
  else if n ≤ 8 then XXH3_128_4to8 data seed secret n
  else if n ≤ 16 then XXH3_128_9to16 data seed secret n
  else if n ≤ 128 then XXH3_128_17to240 seed n (processInput_XXH3_128_17to128 data seed secret n (initialize_128 n))
  else if n ≤ 240 then XXH3_128_17to240 seed n (processInput_XXH3_128_129to240 data seed secret n (initialize_128 n))
  else XXH3_128_large secret n (Xxh3.large secret data) secret.size

theorem words32_get {data : ByteArray} {count i : Nat} (h : i < count) :
    (words32 data count)[i]! = (word data (4 * i) 4).toUInt32 := by
  unfold words32
  rw [getElem!_pos _ i (by rw [Array.size_map, Array.size_range]; exact h), Array.getElem_map, Array.getElem_range]

/-- A word in a longer slice from the same place. -/
theorem word_slice {data : ByteArray} {last last' i count : Nat} (h : i + count ≤ last) (hl : last ≤ last') (hs : last' ≤ data.size) :
    word (slice data 0 last) i count = word (slice data 0 last') i count := by
  refine word_same count _ _ fun j hj => ?_
  unfold slice cut
  rw [ite_eq_left (by omega), ite_eq_left (by omega), getElem!_extract _ (by omega) (by omega), getElem!_extract _ (by omega) (by omega)]

/-- spec 062 FR18: "Note that the XXH3-64 result is the lower half of XXH3-128 result" (§5.2), for an input of 1 to 3 bytes. -/
theorem digest3_of_three_bytes (input : ByteArray) (seed : UInt64) (secret : ByteArray) (n : Nat) (hs : 16 ≤ secret.size) :
    Gen.XxHash.Xxh3.XXH3_64_1to3 input seed secret n = (Gen.XxHash.Xxh3.XXH3_128_1to3 input seed secret n).1 := by
  have first : (words32 (slice secret 0 8) 2)[0]! = (words32 (slice secret 0 16) 4)[0]! := by
    rw [words32_get (by decide), words32_get (by decide), word_slice (by decide) (by decide) hs]
  have second : (words32 (slice secret 0 8) 2)[1]! = (words32 (slice secret 0 16) 4)[1]! := by
    rw [words32_get (by decide), words32_get (by decide), word_slice (by decide) (by decide) hs]
  unfold Gen.XxHash.Xxh3.XXH3_64_1to3 Gen.XxHash.Xxh3.XXH3_128_1to3
  show Gen.XxHash.Xxh3.avalanche_XXH64 _ = Gen.XxHash.Xxh3.avalanche_XXH64 _
  rw [first, second]

/-- spec 062 FR18: "The XXH3-64 result is just the lower half of the XXH3-128 result" (§7.4), for an input of more than 240 bytes. -/
theorem digest3_of_large_input (secret : ByteArray) (n : Nat) (acc : Array UInt64) :
    Gen.XxHash.Xxh3.XXH3_64_large secret n acc = (Gen.XxHash.Xxh3.XXH3_128_large secret n acc secret.size).1 := rfl

end Compression.XxHash
