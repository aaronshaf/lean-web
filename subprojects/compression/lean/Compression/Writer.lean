import Compression.Decode
import Compression.PrefixCode

/-!
# Writing bits

What a compressor writes is a series of bits, the first one the lowest of the first byte (`Compression.Reader`). Which series it
writes is its own choice, so there is no writer here that a compressor would have to be: `Reader.Finds` says of a series of bits
that a reader finds an element in it, whatever stands before and after, and `Format.Goes` that a decoder goes through a series of
them. What each format lets a compressor write is made of these, and that it decodes to what was meant is proved from them once
for every choice (spec 062 FR3, FR4).
-/

namespace Compression

variable {ε α β σ : Type}

/-! ## Bits in bytes -/

/-- The number whose bit `i` is `f i`, for `n` bits. -/
def ofBits (f : Nat → Bool) : (n : Nat) → Nat
  | 0 => 0
  | n + 1 => ofBits f n + if f n then 2 ^ n else 0

theorem ofBits_lt (f : Nat → Bool) (n : Nat) : ofBits f n < 2 ^ n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih =>
    rw [ofBits, Nat.pow_succ]
    split <;> omega

theorem testBit_ofBits (f : Nat → Bool) (n i : Nat) : (ofBits f n).testBit i = (decide (i < n) && f i) := by
  induction n with
  | zero => simp [ofBits]
  | succ n ih =>
    have hlt := ofBits_lt f n
    rw [ofBits]
    by_cases hf : f n = true
    · rw [ite_eq_left hf, Nat.add_comm, ← Nat.mul_one (2 ^ n), Nat.testBit_two_pow_mul_add _ hlt]
      by_cases hi : i < n
      · rw [ite_eq_left hi, ih]; simp [hi, Nat.lt_succ_of_lt hi]
      · rw [ite_eq_right hi]
        by_cases he : i = n
        · subst he; simp [hf]
        · obtain ⟨k, hk⟩ : ∃ k, i - n = k + 1 := ⟨i - n - 1, by omega⟩
          rw [hk, Nat.testBit_succ]
          simp [show ¬ i < n + 1 by omega]
    · rw [ite_eq_right hf, Nat.add_zero, ih]
      by_cases he : i = n
      · subst he; simp [Bool.eq_false_iff.mpr hf]
      · simp [show i < n + 1 ↔ i < n by omega]

/-- The bytes that hold these bits, "starting with the least-significant bit of the byte" (RFC 1951 §3.1.1). The bits of the last
byte that nothing is written to are 0. -/
def pack (bits : List Bool) : ByteArray :=
  let bits := bits.toArray
  ⟨Array.ofFn (n := (bits.size + 7) / 8) fun i => (ofBits (fun j => bits.getD (8 * i + j) false) 8).toUInt8⟩

theorem pack_size (bits : List Bool) : (pack bits).size = (bits.length + 7) / 8 := by
  show (Array.ofFn _).size = _
  rw [Array.size_ofFn, List.size_toArray]

theorem bit_pack (bits : List Bool) (i : Nat) : bit (pack bits) i = bits.getD i false := by
  rw [bit_eq]
  by_cases h : i / 8 < (pack bits).size
  · rw [getElem!_pos (pack bits) _ h]
    have value : (pack bits)[i / 8] = (ofBits (fun j => bits.toArray.getD (8 * (i / 8) + j) false) 8).toUInt8 :=
      Array.getElem_ofFn (n := (bits.toArray.size + 7) / 8) (i := i / 8) h
    rw [value, Nat.toUInt8, UInt8.toNat_ofNat_of_lt' (ofBits_lt _ 8), testBit_ofBits, decide_eq_true (Nat.mod_lt _ (by decide)),
      Bool.true_and, Nat.div_add_mod]
    simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  · rw [getElem!_neg (pack bits) _ h]
    rw [pack_size] at h
    show Nat.testBit 0 _ = _
    rw [Nat.zero_testBit, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl

/-- The input has these bits from a position on. -/
structure HasBits (data : ByteArray) (pos : Nat) (bits : List Bool) : Prop where
  inside : pos + bits.length ≤ 8 * data.size
  same : ∀ i, i < bits.length → bit data (pos + i) = bits.getD i false

theorem hasBits_append {data : ByteArray} {pos : Nat} {a b : List Bool} :
    HasBits data pos (a ++ b) ↔ HasBits data pos a ∧ HasBits data (pos + a.length) b := by
  have left (i : Nat) (h : i < a.length) : (a ++ b).getD i false = a.getD i false := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  have right (i : Nat) : (a ++ b).getD (a.length + i) false = b.getD i false := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right ..)]
  constructor
  · intro ⟨h, hs⟩
    rw [List.length_append] at h hs
    refine ⟨⟨by omega, fun i hi => ?_⟩, ⟨by omega, fun i hi => ?_⟩⟩
    · rw [hs i (by omega), left i hi]
    · rw [Nat.add_assoc, hs _ (by omega), right]
  · intro ⟨ha, hb⟩
    refine ⟨by rw [List.length_append]; have := hb.inside; omega, fun i hi => ?_⟩
    rw [List.length_append] at hi
    by_cases h : i < a.length
    · rw [ha.same i h, left i h]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
      rw [← Nat.add_assoc, hb.same j (by omega), right]

/-- The bits that were packed are there. -/
theorem hasBits_pack (bits : List Bool) : HasBits (pack bits) 0 bits :=
  ⟨by rw [pack_size]; omega, fun i _ => by rw [Nat.zero_add, bit_pack]⟩

/-- Bytes are the same when their bits are. -/
theorem ext_bits {a b : ByteArray} (hs : a.size = b.size) (h : ∀ i, i < 8 * a.size → bit a i = bit b i) : a = b := by
  refine ByteArray.ext_getElem hs fun i hi hi' => ?_
  rw [← UInt8.toNat_inj]
  refine Nat.eq_of_testBit_eq fun j => ?_
  by_cases hj : j < 8
  · have := h (8 * i + j) (by omega)
    rw [bit_eq, bit_eq, show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega, getElem!_pos a i hi,
      getElem!_pos b i hi'] at this
    exact this
  · have high (x : UInt8) : x.toNat.testBit j = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [high, high]

/-- Bits of 0 at the end change nothing when the last byte has them already. -/
theorem pack_zeros (bits : List Bool) (n : Nat) (h : bits.length + n = 8 * ((bits.length + 7) / 8)) :
    pack (bits ++ List.replicate n false) = pack bits := by
  refine ext_bits (by rw [pack_size, pack_size, List.length_append, List.length_replicate]; omega) fun i _ => ?_
  rw [bit_pack, bit_pack, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  by_cases hi : i < bits.length
  · rw [List.getElem?_append_left hi]
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hi), List.getElem?_eq_none (Nat.le_of_not_lt hi), List.getElem?_replicate]
    split <;> rfl

/-- Bits that end where a byte does are packed by themselves. -/
theorem pack_append {a : List Bool} (h : a.length % 8 = 0) (b : List Bool) : pack (a ++ b) = pack a ++ pack b := by
  have hs : (pack a).size = a.length / 8 := by rw [pack_size]; omega
  refine ext_bits (by rw [pack_size, ByteArray.size_append, hs, pack_size, List.length_append]; omega) fun i _ => ?_
  rw [bit_pack]
  by_cases hi : i < a.length
  · have : bit (pack a ++ pack b) i = bit (pack a) i := by
      rw [bit_eq, bit_eq, getElem!_append_left _ (by omega)]
    rw [this, bit_pack, List.getD_eq_getElem?_getD, List.getElem?_append_left hi, List.getD_eq_getElem?_getD]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hi)
    rw [show a.length + j = 8 * (pack a).size + j by omega, bit_append, bit_pack, show 8 * (pack a).size = a.length by omega,
      List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left,
      List.getD_eq_getElem?_getD]

/-! ## What the readers find -/

namespace Reader

/-- The reader finds this element at a position where these bits are, and goes to their end. -/
def Finds (r : Reader ε α) (pos : Nat) (bits : List Bool) (a : α) : Prop :=
  ∀ data, HasBits data pos bits → r data pos = .ok a (pos + bits.length)

theorem finds_pure (a : α) (pos : Nat) : Finds (pure a : Reader ε α) pos [] a := fun _ _ => rfl

theorem finds_bind {r : Reader ε α} {f : α → Reader ε β} {pos : Nat} {bits bits' : List Bool} {a : α} {b : β}
    (hr : Finds r pos bits a) (hf : Finds (f a) (pos + bits.length) bits' b) : Finds (r >>= f) pos (bits ++ bits') b := by
  intro data h
  have ⟨h1, h2⟩ := hasBits_append.1 h
  show Reader.bind r f data pos = _
  unfold Reader.bind
  rw [hr data h1, List.length_append, ← Nat.add_assoc]
  exact hf data h2

/-- When nothing is left to read, the element is what was made of the one before. -/
theorem finds_map {r : Reader ε α} {f : α → Reader ε β} {pos : Nat} {bits : List Bool} {a : α} {b : β} (hr : Finds r pos bits a)
    (hf : Finds (f a) (pos + bits.length) [] b) : Finds (r >>= f) pos bits b := by
  have := finds_bind hr hf
  rwa [List.append_nil] at this

end Reader

/-- A number in `n` bits: "Data elements other than Huffman codes are packed starting with the least-significant bit of the data
element" (RFC 1951 §3.1.1). -/
def numberBits (n value : Nat) : List Bool := (List.range n).map value.testBit

theorem numberBits_length (n value : Nat) : (numberBits n value).length = n := by simp [numberBits]

theorem numberBits_getD {n value i : Nat} (h : i < n) : (numberBits n value).getD i false = value.testBit i := by
  simp [numberBits, List.getD_eq_getElem?_getD, h]

/-- A number is two numbers, one after the other. -/
theorem numberBits_add (m n a b : Nat) (h : a < 2 ^ m) : numberBits (m + n) (a + 2 ^ m * b) = numberBits m a ++ numberBits n b := by
  apply List.ext_getElem
  · rw [List.length_append, numberBits_length, numberBits_length, numberBits_length]
  · intro i h1 h2
    rw [numberBits_length] at h1
    have get (n v i : Nat) (hi : i < (numberBits n v).length) : (numberBits n v)[i] = v.testBit i := by
      simp [numberBits]
    rw [get, Nat.add_comm a, Nat.testBit_two_pow_mul_add _ h]
    split
    · next hi => rw [List.getElem_append_left (by rw [numberBits_length]; exact hi), get]
    · next hi => rw [List.getElem_append_right (by rw [numberBits_length]; omega), get, numberBits_length]

/-- The bits of some bytes. -/
def bytesBits (bytes : ByteArray) : List Bool := bytes.data.toList.flatMap fun b => numberBits 8 b.toNat

theorem push_append (kept : ByteArray) (b : UInt8) (bytes : List UInt8) :
    kept.push b ++ bytes.toByteArray = kept ++ (b :: bytes).toByteArray := by
  rw [← ByteArray.append_toByteArray_singleton, ByteArray.append_assoc, ← List.toByteArray_append]
  rfl

theorem bytesBits_empty : bytesBits .empty = [] := rfl

theorem bytesBits_append (a b : ByteArray) : bytesBits (a ++ b) = bytesBits a ++ bytesBits b := by
  unfold bytesBits
  rw [ByteArray.data_append, Array.toList_append, List.flatMap_append]

theorem bytesBits_push (a : ByteArray) (b : UInt8) : bytesBits (a.push b) = bytesBits a ++ numberBits 8 b.toNat := by
  unfold bytesBits
  rw [ByteArray.data_push, Array.toList_push, List.flatMap_append, List.flatMap_singleton]

theorem bytesBits_length (bytes : ByteArray) : (bytesBits bytes).length = 8 * bytes.size := by
  have all : ∀ l : List UInt8, (l.flatMap fun b => numberBits 8 b.toNat).length = 8 * l.length := fun l => by
    induction l with
    | nil => rfl
    | cons c l ih => rw [List.flatMap_cons, List.length_append, ih, numberBits_length, List.length_cons]; omega
  unfold bytesBits
  rw [all, Array.length_toList]
  rfl

/-- The bytes that some bytes' bits are packed into are these bytes. -/
theorem pack_bytesBits (bytes : ByteArray) : pack (bytesBits bytes) = bytes := by
  have get : ∀ (l : List UInt8) (i j : Nat), j < 8 → i < l.length →
      (l.flatMap fun b => numberBits 8 b.toNat).getD (8 * i + j) false = l[i]!.toNat.testBit j := by
    intro l
    induction l with
    | nil => intro i j _ h; cases h
    | cons b l ih =>
      intro i j hj hi
      rw [List.flatMap_cons, List.getD_eq_getElem?_getD]
      cases i with
      | zero =>
        rw [List.getElem?_append_left (by rw [numberBits_length]; omega), ← List.getD_eq_getElem?_getD,
          show 8 * 0 + j = j by omega, numberBits_getD hj]
        rfl
      | succ i =>
        rw [List.getElem?_append_right (by rw [numberBits_length]; omega), numberBits_length,
          show 8 * (i + 1) + j - 8 = 8 * i + j by omega, ← List.getD_eq_getElem?_getD,
          ih i j hj (by rw [List.length_cons] at hi; omega)]
        rfl
  refine ext_bits (by rw [pack_size, bytesBits_length]; omega) fun i hi => ?_
  rw [pack_size, bytesBits_length] at hi
  have hb : i / 8 < bytes.size := by omega
  rw [bit_pack, bit_eq]
  have := get bytes.data.toList (i / 8) (i % 8) (Nat.mod_lt _ (by decide)) (by rw [Array.length_toList]; exact hb)
  rw [show 8 * (i / 8) + i % 8 = i by omega] at this
  unfold bytesBits
  rw [this, getElem!_pos bytes _ hb, getElem!_pos bytes.data.toList _ (by rw [Array.length_toList]; exact hb),
    Array.getElem_toList]
  rfl

/-- One byte more behind whole bytes. -/
theorem pack_push {bits : List Bool} (h : bits.length % 8 = 0) (b : UInt8) :
    (pack bits).push b = pack (bits ++ numberBits 8 b.toNat) := by
  have byte : pack (numberBits 8 b.toNat) = [b].toByteArray := by
    have := pack_bytesBits [b].toByteArray
    simpa [bytesBits, List.data_toByteArray] using this
  rw [pack_append h, byte, ByteArray.append_toByteArray_singleton]

namespace Reader

theorem finds_number {n value : Nat} (h : value < 2 ^ n) (pos : Nat) :
    Finds (number n : Reader ε Nat) pos (numberBits n value) value := by
  intro data ⟨hi, hs⟩
  rw [numberBits_length] at hi hs ⊢
  unfold number
  rw [ite_eq_left hi]
  congr 1
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [testBit_number]
  by_cases hn : i < n
  · rw [hs i hn, numberBits_getD hn, decide_eq_true hn, Bool.true_and]
  · rw [decide_eq_false hn, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))).symm

theorem finds_flag (b : Bool) (pos : Nat) : Finds (flag : Reader ε Bool) pos [b] b := by
  intro data ⟨hi, hs⟩
  have := hs 0 Nat.one_pos
  unfold flag
  rw [ite_eq_left (show pos < 8 * data.size from hi)]
  exact congrArg (Read.ok · _) this

theorem finds_branch {zero one : Reader ε α} {b : Bool} {pos : Nat} {bits : List Bool} {a : α}
    (h : Finds (if b then one else zero) (pos + 1) bits a) : Finds (branch zero one) pos (b :: bits) a := by
  intro data hd
  have ⟨h1, h2⟩ := hasBits_append (a := [b]).1 hd
  have hb : bit data pos = b := h1.same 0 Nat.one_pos
  have hi : pos < 8 * data.size := h1.inside
  have := h data h2
  unfold branch
  rw [ite_eq_left hi, hb]
  rw [List.length_cons, show pos + (bits.length + 1) = pos + 1 + bits.length by omega]
  cases b <;> exact this

/-- The bits up to the next byte, whatever they are. -/
theorem finds_align {bits : List Bool} {pos : Nat} (h : pos + bits.length = 8 * ((pos + 7) / 8)) :
    Finds (align : Reader ε Unit) pos bits () := by
  intro data _
  rw [h]
  rfl

/-- "0..7 bits: fill bits until the next byte boundary, must be all zeros" (RFC 7932 §9.2). -/
theorem finds_zeros (e : ε) (pos : Nat) :
    Finds (zeros e) pos (List.replicate (8 * ((pos + 7) / 8) - pos) false) () := by
  have same (n : Nat) : List.replicate n false = numberBits n 0 := by
    refine (List.eq_replicate_iff.2 ⟨numberBits_length n 0, fun b hb => ?_⟩).symm
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hb
    exact Nat.zero_testBit _
  intro data h
  rw [same] at h ⊢
  have := finds_number (ε := ε) (Nat.two_pow_pos _) pos data h
  unfold zeros
  rw [this]
  exact ite_eq_left rfl

/-- The bits of a number in some bytes, the "MOST-significant byte first" (RFC 1950 §2.1). -/
def _root_.Compression.bigEndianBits : (count value : Nat) → List Bool
  | 0, _ => []
  | count + 1, value => numberBits 8 (value / 256 ^ count % 256) ++ bigEndianBits count value

theorem finds_bigEndian : (count value before pos : Nat) → value < 256 ^ count →
    Finds (bigEndian count before : Reader ε Nat) pos (bigEndianBits count value) (before * 256 ^ count + value)
  | 0, value, before, pos, h => by
    have : value = 0 := by rw [Nat.pow_zero] at h; omega
    subst this
    rw [Nat.pow_zero, Nat.mul_one, Nat.add_zero]
    exact finds_pure _ _
  | count + 1, value, before, pos, h => by
    refine finds_bind (finds_number (Nat.mod_lt _ (by decide)) pos) ?_
    have hp : 0 < 256 ^ count := Nat.pow_pos (by decide)
    have small : value / 256 ^ count < 256 := by
      rw [Nat.div_lt_iff_lt_mul hp, Nat.mul_comm, ← Nat.pow_succ]; exact h
    rw [Nat.mod_eq_of_lt small]
    -- The bytes that are left are those of the rest.
    have rest : ∀ (count' a b : Nat), a % 256 ^ count' = b % 256 ^ count' → bigEndianBits count' a = bigEndianBits count' b := by
      intro count'
      induction count' with
      | zero => intro a b _; rfl
      | succ n ih =>
        intro a b hab
        have hn : 0 < 256 ^ n := Nat.pow_pos (by decide)
        have digit (x : Nat) : x / 256 ^ n % 256 = x % 256 ^ (n + 1) / 256 ^ n := by
          rw [Nat.pow_succ, Nat.mod_mul_right_div_self]
        have low (x : Nat) : x % 256 ^ n = x % 256 ^ (n + 1) % 256 ^ n := by
          rw [Nat.pow_succ, Nat.mod_mul_right_mod]
        rw [bigEndianBits, bigEndianBits, digit, digit b, hab, ih a b (by rw [low, low b, hab])]
    have := finds_bigEndian count (value % 256 ^ count) (256 * before + value / 256 ^ count)
      (pos + (numberBits 8 (value / 256 ^ count)).length) (Nat.mod_lt _ hp)
    rw [rest count (value % 256 ^ count) value (Nat.mod_mod _ _)] at this
    have sum : (256 * before + value / 256 ^ count) * 256 ^ count + value % 256 ^ count = before * 256 ^ (count + 1) + value := by
      rw [Nat.add_mul, Nat.add_assoc, Nat.mul_comm (value / _), Nat.div_add_mod, Nat.pow_succ, Nat.mul_comm 256 before,
        Nat.mul_assoc, Nat.mul_comm 256]
    rw [← sum]
    exact this

theorem finds_within {ε' : Type} (f : ε → ε') {r : Reader ε α} {pos : Nat} {bits : List Bool} {a : α} (h : Finds r pos bits a) :
    Finds (r.within f) pos bits a := by
  intro data hd
  unfold within
  rw [h data hd]

end Reader

/-! ## Codes -/

/-- The code of a symbol: "the sequence of 0's and 1's on the edges leading from the root to the leaf labeled with that symbol"
(RFC 1951 §3.2.1). -/
def Tree.Leads : Tree → (code : List Bool) → (s : Nat) → Prop
  | symbol t, [], s => t = s
  | node l _, false :: bs, s => l.Leads bs s
  | node _ r, true :: bs, s => r.Leads bs s
  | _, _, _ => False

theorem Tree.finds_read : {t : Tree} → {code : List Bool} → {s : Nat} → t.Leads code s → (pos : Nat) →
    Reader.Finds (t.read : Reader ε (Option Nat)) pos code (some s)
  | symbol _, [], _, h, pos => by cases h; exact Reader.finds_pure _ pos
  | node l _, false :: _, _, h, pos => Reader.finds_branch (b := false) (finds_read (t := l) h (pos + 1))
  | node _ r, true :: _, _, h, pos => Reader.finds_branch (b := true) (finds_read (t := r) h (pos + 1))
  | unused, _, _, h, _ => by cases h
  | symbol _, _ :: _, _, h, _ => by cases h
  | node _ _, [], _, h, _ => by cases h

/-- A code that is put into a tree leads to its symbol, -/
theorem Tree.leads_insert {s : Nat} : (code : List Bool) → (t : Tree) → {t' : Tree} → t.insert s code = some t' → t'.Leads code s
  | [], unused, _, h => by cases h; rfl
  | [], symbol _, _, h | [], node _ _, _, h | _ :: _, symbol _, _, h => by cases h
  | b :: bs, unused, _, h => by
    rw [insert.eq_def] at h
    dsimp only at h
    split at h
    · next hi => cases h; exact leads_insert bs unused hi
    · next hi => cases h; exact leads_insert bs unused hi
    · cases h
  | false :: bs, node l r, _, h => by
    rw [insert.eq_def] at h
    dsimp only at h
    split at h
    · next hi => cases h; exact leads_insert bs l hi
    · cases h
  | true :: bs, node l r, _, h => by
    rw [insert.eq_def] at h
    dsimp only at h
    split at h
    · next hi => cases h; exact leads_insert bs r hi
    · cases h

/-- and the ones that are there lead to theirs. -/
theorem Tree.leads_keep {s : Nat} : (code : List Bool) → (t : Tree) → {t' : Tree} → t.insert s code = some t' →
    ∀ {code' : List Bool} {s' : Nat}, t.Leads code' s' → t'.Leads code' s'
  | _, unused, _, _, _, _, h => by cases h
  | [], symbol _, _, h, _, _, _ | [], node _ _, _, h, _, _, _ | _ :: _, symbol _, _, h, _, _, _ => by cases h
  | false :: bs, node l r, _, h, code', _, hl => by
    rw [insert.eq_def] at h
    dsimp only at h
    split at h
    · next hi =>
      cases h
      match code' with
      | [] => cases hl
      | false :: _ => exact leads_keep bs l hi hl
      | true :: _ => exact hl
    · cases h
  | true :: bs, node l r, _, h, code', _, hl => by
    rw [insert.eq_def] at h
    dsimp only at h
    split at h
    · next hi =>
      cases h
      match code' with
      | [] => cases hl
      | false :: _ => exact hl
      | true :: _ => exact leads_keep bs r hi hl
    · cases h

theorem Tree.leads_insertAll : (codes : List (Nat × List Bool)) → (t : Tree) → {t' : Tree} → insertAll codes t = some t' →
    (∀ c ∈ codes, t'.Leads c.2 c.1) ∧ ∀ {code : List Bool} {s : Nat}, t.Leads code s → t'.Leads code s
  | [], t, _, h => by
    cases h
    exact ⟨fun _ h => absurd h List.not_mem_nil, fun h => h⟩
  | (s, code) :: codes, t, t', h => by
    rw [insertAll] at h
    cases hi : t.insert s code with
    | none => rw [hi] at h; cases h
    | some t₁ =>
      rw [hi] at h
      have ⟨h1, h2⟩ := leads_insertAll codes t₁ h
      refine ⟨fun c hc => ?_, fun hl => h2 (leads_keep code t hi hl)⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · exact h2 (leads_insert code t hi)
      · exact h1 c hc

/-- The bits for a symbol are its code. -/
def Code.Leads (c : Code) (code : List Bool) (s : Nat) : Prop := (Tree.node c.zero c.one).Leads code s

theorem Code.finds_read {c : Code} {code : List Bool} {s : Nat} (h : c.Leads code s) (pos : Nat) :
    Reader.Finds (c.read : Reader ε (Option Nat)) pos code (some s) := Tree.finds_read h pos

/-- Each symbol has the code that its length gives it. -/
theorem Code.leads_ofLengths {most : Nat} {lengths : List Nat} {c : Code} (h : Code.ofLengths most lengths = some c) :
    ∀ e ∈ codesOf most lengths, c.Leads e.2 e.1 := by
  unfold Code.ofLengths at h
  split at h
  · next hi => cases h; exact (Tree.leads_insertAll _ _ hi).1
  · cases h

/-! ## Streams -/

namespace Format

variable {F : Format σ ε}

/-- The decoder goes from one state to another through these bits, and its output becomes `out'`. -/
inductive Goes (F : Format σ ε) : (pos : Nat) → (out : ByteArray) → σ → (bits : List Bool) → (out' : ByteArray) → σ → Prop where
  | here {pos out s} : Goes F pos out s [] out s
  | step {pos out s bits p s₁ bits' out' s'} : Reader.Finds (F.next s out) pos bits (.more p s₁) →
      Goes F (pos + bits.length) (p.add out) (F.settle s₁) bits' out' s' → Goes F pos out s (bits ++ bits') out' s'

theorem Goes.one {pos : Nat} {out : ByteArray} {s s₁ : σ} {bits : List Bool} {p : Piece}
    (h : Reader.Finds (F.next s out) pos bits (.more p s₁)) : Goes F pos out s bits (p.add out) (F.settle s₁) := by
  have := Goes.step h .here
  rwa [List.append_nil] at this

theorem Goes.trans {pos : Nat} {out out₁ out' : ByteArray} {s s₁ s' : σ} {bits bits' : List Bool}
    (h : Goes F pos out s bits out₁ s₁) (h' : Goes F (pos + bits.length) out₁ s₁ bits' out' s') :
    Goes F pos out s (bits ++ bits') out' s' := by
  induction h with
  | here => exact h'
  | step hn _ ih =>
    rw [List.append_assoc]
    refine .step hn (ih ?_)
    rwa [List.length_append, ← Nat.add_assoc] at h'

/-- A run goes the same way. -/
theorem Goes.run (hF : F.Lawful) {pos : Nat} {out out' : ByteArray} {s s' : σ} {bits : List Bool} (h : Goes F pos out s bits out' s')
    {data : ByteArray} (hd : HasBits data pos bits) :
    F.runFrom {} data pos out s = F.runFrom {} data (pos + bits.length) out' s' := by
  induction h with
  | here => rfl
  | @step pos out s bits p s₁ bits' out' s' hn _ ih =>
    have ⟨h1, h2⟩ := hasBits_append.1 hd
    have hp : pos ≤ 8 * data.size := Nat.le_trans (Nat.le_add_right ..) h1.inside
    rw [runFrom_step hF hp (hn data h1) (exceeded_unlimited _ _) (refuses_unlimited _), ih h2, List.length_append, Nat.add_assoc]

/-- spec 062 FR4: a stream that a decoder goes through up to its last element decodes to the output that it goes to, and uses all
of its bytes. -/
theorem decode_of_goes (hF : F.Lawful) {out : ByteArray} {s : σ} {bits last : List Bool} {p : Piece}
    (h : Goes F 0 .empty F.start bits out s) (hl : Reader.Finds (F.next s out) bits.length last (.last p)) :
    F.decode (pack (bits ++ last)) = ⟨p.add out, (pack (bits ++ last)).size, .done⟩ := by
  have ⟨h1, h2⟩ := hasBits_append.1 (hasBits_pack (bits ++ last))
  rw [Nat.zero_add] at h2
  have := h.run hF h1
  rw [Nat.zero_add, runFrom_last (hl _ h2) (exceeded_unlimited _ _)] at this
  unfold decode
  rw [this, pack_size, List.length_append]

/-- A file that a decoder goes through up to where another stream would begin is whole. -/
theorem decodeAll_of_goes (hF : F.Lawful) {isBetween : σ → Bool} {out : ByteArray} {s : σ} {bits : List Bool}
    (h : Goes F 0 .empty F.start bits out s) (hb : isBetween s = true) (h0 : 0 < bits.length) (h8 : bits.length % 8 = 0)
    (hw : F.next s out (pack bits) (8 * (pack bits).size) = .needsInput) :
    F.decodeAll isBetween (pack bits) = ⟨out, (pack bits).size, .done⟩ := by
  have hs : 8 * (pack bits).size = bits.length := by rw [pack_size]; omega
  have := h.run hF (hasBits_pack bits)
  rw [Nat.zero_add, ← hs, runFrom_needsInput hw] at this
  unfold decodeAll
  rw [this]
  dsimp only
  rw [hb, decide_eq_true (by omega : 0 < 8 * (pack bits).size), decide_eq_true rfl]
  congr 1
  omega

/-- A stream inside of another one is gone through as by itself, when each of its elements is read as an element of the other. -/
theorem Goes.inside {τ ε' : Type} {G : Format τ ε'} {outer : σ → τ}
    (h : ∀ {s out pos bits p s'}, Reader.Finds (F.next s out) pos bits (.more p s') →
      Reader.Finds (G.next (outer s) out) pos bits (.more p (outer s')))
    (hs : ∀ s, G.settle (outer s) = outer (F.settle s)) {pos : Nat} {out out' : ByteArray} {s s' : σ} {bits : List Bool}
    (hg : Goes F pos out s bits out' s') : Goes G pos out (outer s) bits out' (outer s') := by
  induction hg with
  | here => exact .here
  | step hn _ ih => refine .step (h hn) ?_; rw [hs]; exact ih

/-- A decoder that goes through a stream up to its last element, which may begin anywhere, when the bits after it are known. -/
theorem decode_goes_last (hF : F.Lawful) {out : ByteArray} {s : σ} {bits last all : List Bool} {p : Piece}
    (h : Goes F 0 .empty F.start bits out s) (hl : Reader.Finds (F.next s out) bits.length last (.last p)) (he : all = bits ++ last) :
    F.decode (pack all) = ⟨p.add out, (pack all).size, .done⟩ := he ▸ decode_of_goes hF h hl

end Format

end Compression
