import Compression.Bytes
import Compression.Reader

/-!
# What a reader depends on

What a reader finds follows from the bits that it passes and from no others, wherever these are, and an error that it finds
stays one when more input follows (`Reader.Steady`). Everything that reads is made of the few readers of `Compression.Reader`,
which are steady, in ways that keep them so. From that it follows for every format that a decoder uses exactly the bytes of its
stream (`Compression.Consumption`).
-/

namespace Compression

/-- Two inputs that have the same bits up to a position. -/
structure Agree (data data' : ByteArray) (pos : Nat) : Prop where
  left : pos ≤ 8 * data.size
  right : pos ≤ 8 * data'.size
  same : ∀ i < pos, bit data i = bit data' i

theorem Agree.mono {data data' : ByteArray} {pos pos' : Nat} (h : Agree data data' pos) (hp : pos' ≤ pos) :
    Agree data data' pos' :=
  ⟨Nat.le_trans hp h.left, Nat.le_trans hp h.right, fun i hi => h.same i (Nat.lt_of_lt_of_le hi hp)⟩

theorem Agree.symm {data data' : ByteArray} {pos : Nat} (h : Agree data data' pos) : Agree data' data pos :=
  ⟨h.right, h.left, fun i hi => (h.same i hi).symm⟩

/-- Two inputs that have the same bits from a position up to another one, which are all there in the second one. -/
structure Same (data data' : ByteArray) (pos pos' : Nat) : Prop where
  inside : pos' ≤ 8 * data'.size
  same : ∀ i, pos ≤ i → i < pos' → bit data i = bit data' i

theorem Same.mono {data data' : ByteArray} {pos pos' start stop : Nat} (h : Same data data' pos pos') (hs : pos ≤ start)
    (hp : stop ≤ pos') : Same data data' start stop :=
  ⟨Nat.le_trans hp h.inside, fun i h1 h2 => h.same i (Nat.le_trans hs h1) (Nat.lt_of_lt_of_le h2 hp)⟩

theorem Agree.sameFrom {data data' : ByteArray} {pos' : Nat} (h : Agree data data' pos') (pos : Nat) : Same data data' pos pos' :=
  ⟨h.right, fun i _ hi => h.same i hi⟩

/-- What is found when there are so many bytes more before the position. -/
def Read.moved {ε α : Type} (bytes : Nat) : Read ε α → Read ε α
  | .ok a pos => .ok a (8 * bytes + pos)
  | .needsInput => .needsInput
  | .error e => .error e

/-! ## The bits of numbers -/

theorem shiftRight_and_one (b : UInt8) {k : Nat} (hk : k < 8) :
    ((b >>> k.toUInt8) &&& 1 == 1) = b.toNat.testBit k := by
  have hk' : k.toUInt8.toNat % 8 = k := by
    simp only [Nat.toUInt8, UInt8.toNat_ofNat']; omega
  rw [Bool.eq_iff_iff, beq_iff_eq, ← UInt8.toNat_inj, UInt8.toNat_and, UInt8.toNat_shiftRight, hk',
    Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  show (b.toNat >>> k) &&& 1 = 1 ↔ _
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]

/-- A bit is the one of the value of its byte. -/
theorem bit_eq (data : ByteArray) (pos : Nat) : bit data pos = data[pos / 8]!.toNat.testBit (pos % 8) := by
  unfold bit
  split
  · next h => rw [getElem!_pos data (pos / 8) h, shiftRight_and_one _ (Nat.mod_lt _ (by decide))]
  · next h =>
    rw [getElem!_neg data (pos / 8) h]
    exact (Nat.zero_testBit _).symm

/-- The bits of a number of several bytes are theirs. -/
theorem testBit_bytesFrom (data : ByteArray) (i count j : Nat) :
    (bytesFrom data i count).testBit j = (decide (j < 8 * count) && bit data (8 * i + j)) := by
  induction count generalizing i j with
  | zero => simp [bytesFrom]
  | succ count ih =>
    have hb : data[i]!.toNat < 2 ^ 8 := data[i]!.toNat_lt
    unfold bytesFrom
    rw [Nat.add_comm, show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_two_pow_mul_add _ hb]
    split
    · next h =>
      rw [bit_eq, show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega,
        decide_eq_true (by omega : j < 8 * (count + 1)), Bool.true_and]
    · next h =>
      rw [ih, show 8 * (i + 1) + (j - 8) = 8 * i + j by omega]
      congr 1
      rw [decide_eq_decide]
      omega

/-- The bits of a number that is read are those of the input. -/
theorem testBit_number (data : ByteArray) (pos n i : Nat) :
    ((bytesFrom data (pos / 8) ((pos % 8 + n + 7) / 8) >>> (pos % 8)) &&& (1 <<< n - 1)).testBit i =
      (decide (i < n) && bit data (pos + i)) := by
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, testBit_bytesFrom,
    show 8 * (pos / 8) + (pos % 8 + i) = pos + i by omega]
  by_cases h : i < n
  · rw [decide_eq_true h, decide_eq_true (by omega : pos % 8 + i < 8 * ((pos % 8 + n + 7) / 8))]
    rfl
  · rw [decide_eq_false h]
    rfl

/-! ## The same bytes in another place -/

theorem bit_append (before data : ByteArray) (pos : Nat) : bit (before ++ data) (8 * before.size + pos) = bit data pos := by
  rw [bit_eq, bit_eq, show (8 * before.size + pos) / 8 = before.size + pos / 8 by omega,
    show (8 * before.size + pos) % 8 = pos % 8 by omega, getElem!_append_add]

theorem bytesFrom_append (before data : ByteArray) (i count : Nat) :
    bytesFrom (before ++ data) (before.size + i) count = bytesFrom data i count := by
  induction count generalizing i with
  | zero => rfl
  | succ count ih => rw [bytesFrom, bytesFrom, getElem!_append_add, Nat.add_assoc, ih]

namespace Reader

variable {ε α β : Type}

/-! ## Steady readers -/

/-- What every reader keeps to. -/
structure Steady (r : Reader ε α) : Prop where
  /-- It goes forward. -/
  forward : ∀ {data pos a pos'}, r data pos = .ok a pos' → pos ≤ pos'
  /-- It stays inside of the input. -/
  inside : ∀ {data pos a pos'}, pos ≤ 8 * data.size → r data pos = .ok a pos' → pos' ≤ 8 * data.size
  /-- What it finds follows from the bits that it passes. -/
  passes : ∀ {data data' pos a pos'}, r data pos = .ok a pos' → Same data data' pos pos' → r data' pos = .ok a pos'
  /-- An error stays one when more input follows. -/
  error : ∀ {data data' pos e}, pos ≤ 8 * data.size → r data pos = .error e → Agree data data' (8 * data.size) →
    r data' pos = .error e
  /-- It finds the same wherever its bytes are: whole bytes that come before them make no difference. -/
  moved : ∀ before data pos, r (before ++ data) (8 * before.size + pos) = (r data pos).moved before.size

/-- What a format needs of the reader of its elements. A steady one has it, and so has one that looks at the other bits of the
last byte, as two browsers' LZW decoders do. -/
structure Settled (r : Reader ε α) : Prop where
  forward : ∀ {data pos a pos'}, r data pos = .ok a pos' → pos ≤ pos'
  inside : ∀ {data pos a pos'}, pos ≤ 8 * data.size → r data pos = .ok a pos' → pos' ≤ 8 * data.size
  /-- What it finds follows from the bytes before the position it gets to, the one that the position is in among them. -/
  same : ∀ {data data' pos a pos'}, r data pos = .ok a pos' → Agree data data' (8 * ((pos' + 7) / 8)) →
    r data' pos = .ok a pos'
  error : ∀ {data data' pos e}, pos ≤ 8 * data.size → r data pos = .error e → Agree data data' (8 * data.size) →
    r data' pos = .error e
  moved : ∀ before data pos, r (before ++ data) (8 * before.size + pos) = (r data pos).moved before.size

theorem Steady.settled {r : Reader ε α} (hr : Steady r) : Settled r where
  forward := hr.forward
  inside := hr.inside
  same h hd := hr.passes h ((hd.mono (by omega)).sameFrom _)
  error := hr.error
  moved := hr.moved

theorem steady_pure (a : α) : Steady (pure a : Reader ε α) where
  moved _ _ _ := rfl
  forward h := by cases h; exact Nat.le_refl _
  inside hp h := by cases h; exact hp
  passes h _ := by cases h; rfl
  error _ h := by cases h

theorem steady_fail (e : ε) : Steady (Reader.fail e : Reader ε α) where
  moved _ _ _ := rfl
  forward h := by cases h
  inside _ h := by cases h
  passes h := by cases h
  error _ h _ := by cases h; rfl

/-- What two readers do one after the other, when the first one finds something. -/
theorem bind_ok {r : Reader ε α} {f : α → Reader ε β} {data : ByteArray} {pos : Nat} {b : β} {pos' : Nat}
    (h : (r >>= f) data pos = .ok b pos') :
    ∃ a mid, r data pos = .ok a mid ∧ f a data mid = .ok b pos' := by
  replace h : Reader.bind r f data pos = .ok b pos' := h
  unfold Reader.bind at h
  split at h
  · next a mid hr => exact ⟨a, mid, hr, h⟩
  · cases h
  · cases h

theorem steady_bind {r : Reader ε α} {f : α → Reader ε β} (hr : Steady r) (hf : ∀ a, Steady (f a)) :
    Steady (r >>= f) where
  moved before data pos := by
    show Reader.bind r f _ _ = (Reader.bind r f data pos).moved _
    unfold Reader.bind
    rw [hr.moved]
    cases r data pos with
    | ok a mid => exact (hf a).moved before data mid
    | needsInput => rfl
    | error e => rfl
  forward h := by
    obtain ⟨a, mid, h1, h2⟩ := bind_ok h
    exact Nat.le_trans (hr.forward h1) ((hf a).forward h2)
  inside hp h := by
    obtain ⟨a, mid, h1, h2⟩ := bind_ok h
    exact (hf a).inside (hr.inside hp h1) h2
  passes h hd := by
    obtain ⟨a, mid, h1, h2⟩ := bind_ok h
    show Reader.bind r f _ _ = _
    unfold Reader.bind
    rw [hr.passes h1 (hd.mono (Nat.le_refl _) ((hf a).forward h2))]
    exact (hf a).passes h2 (hd.mono (hr.forward h1) (Nat.le_refl _))
  error {data data' pos e} hp h hd := by
    replace h : Reader.bind r f data pos = .error e := h
    show Reader.bind r f data' pos = .error e
    unfold Reader.bind at h ⊢
    split at h
    · next a mid h1 =>
      have hm := hr.inside hp h1
      rw [hr.settled.same h1 (hd.mono (by omega))]
      exact (hf a).error hm h hd
    · cases h
    · next e' h1 =>
      cases h
      rw [hr.error hp h1 hd]

theorem settled_bind {r : Reader ε α} {f : α → Reader ε β} (hr : Settled r) (hf : ∀ a, Settled (f a)) : Settled (r >>= f) where
  moved before data pos := by
    show Reader.bind r f _ _ = (Reader.bind r f data pos).moved _
    unfold Reader.bind
    rw [hr.moved]
    cases r data pos with
    | ok a mid => exact (hf a).moved before data mid
    | needsInput => rfl
    | error e => rfl
  forward h := by
    obtain ⟨a, mid, h1, h2⟩ := bind_ok h
    exact Nat.le_trans (hr.forward h1) ((hf a).forward h2)
  inside hp h := by
    obtain ⟨a, mid, h1, h2⟩ := bind_ok h
    exact (hf a).inside (hr.inside hp h1) h2
  same h hd := by
    obtain ⟨a, mid, h1, h2⟩ := bind_ok h
    show Reader.bind r f _ _ = _
    unfold Reader.bind
    have := (hf a).forward h2
    rw [hr.same h1 (hd.mono (by omega))]
    exact (hf a).same h2 hd
  error {data data' pos e} hp h hd := by
    replace h : Reader.bind r f data pos = .error e := h
    show Reader.bind r f data' pos = .error e
    unfold Reader.bind at h ⊢
    split at h
    · next a mid h1 =>
      have hm := hr.inside hp h1
      rw [hr.same h1 (hd.mono (by omega))]
      exact (hf a).error hm h hd
    · cases h
    · next e' h1 =>
      cases h
      rw [hr.error hp h1 hd]

theorem number_ne_error (n : Nat) (data : ByteArray) (pos : Nat) (e : ε) : number n data pos ≠ .error e := by
  unfold number
  split <;> nofun

theorem steady_number (n : Nat) : Steady (number n : Reader ε Nat) where
  moved before data pos := by
    unfold number
    rw [ByteArray.size_append, show (8 * before.size + pos) / 8 = before.size + pos / 8 by omega,
      show (8 * before.size + pos) % 8 = pos % 8 by omega, bytesFrom_append]
    by_cases h : pos + n ≤ 8 * data.size
    · rw [ite_eq_left h, ite_eq_left (by omega), Nat.add_assoc (8 * before.size) pos n]; rfl
    · rw [ite_eq_right h, ite_eq_right (by omega)]; rfl
  forward h := by
    unfold number at h
    split at h <;> cases h
    omega
  inside _ h := by
    unfold number at h
    split at h <;> cases h
    assumption
  passes {data data' pos a pos'} h hd := by
    unfold number at h ⊢
    split at h
    · cases h
      rw [ite_eq_left hd.inside]
      congr 1
      refine Nat.eq_of_testBit_eq fun i => ?_
      rw [testBit_number, testBit_number]
      by_cases hi : i < n
      · rw [hd.same (pos + i) (by omega) (by omega)]
      · rw [decide_eq_false hi]; rfl
    · cases h
  error _ h := by
    unfold number at h
    split at h <;> cases h

/-- A number is less than there are numbers of its bits. -/
theorem number_lt {n : Nat} {data : ByteArray} {pos value pos' : Nat}
    (h : (number n : Reader ε Nat) data pos = .ok value pos') : value < 2 ^ n := by
  unfold number at h
  split at h <;> cases h
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos)

/-- A number takes as many bits as it has. -/
theorem number_ok {n : Nat} {data : ByteArray} {pos a pos' : Nat} (h : (number n : Reader ε Nat) data pos = .ok a pos') :
    pos' = pos + n := by
  unfold number at h
  split at h <;> cases h
  rfl

theorem steady_flag : Steady (flag : Reader ε Bool) where
  moved before data pos := by
    unfold flag
    rw [ByteArray.size_append, bit_append]
    by_cases h : pos < 8 * data.size
    · rw [ite_eq_left h, ite_eq_left (by omega)]; rfl
    · rw [ite_eq_right h, ite_eq_right (by omega)]; rfl
  forward h := by
    unfold flag at h
    split at h <;> cases h
    omega
  inside _ h := by
    unfold flag at h
    split at h <;> cases h
    omega
  passes h hd := by
    unfold flag at h ⊢
    split at h
    · cases h
      rw [ite_eq_left (Nat.lt_of_succ_le hd.inside), hd.same _ (Nat.le_refl _) (Nat.lt_succ_self _)]
    · cases h
  error _ h := by
    unfold flag at h
    split at h <;> cases h

theorem steady_branch {zero one : Reader ε α} (hz : Steady zero) (ho : Steady one) : Steady (branch zero one) where
  moved before data pos := by
    unfold branch
    rw [ByteArray.size_append, bit_append]
    by_cases h : pos < 8 * data.size
    · rw [ite_eq_left h, ite_eq_left (by omega)]
      cases bit data pos with
      | false => exact hz.moved before data (pos + 1)
      | true => exact ho.moved before data (pos + 1)
    · rw [ite_eq_right h, ite_eq_right (by omega)]; rfl
  forward h := by
    unfold branch at h
    split at h
    · split at h
      · have := hz.forward h; omega
      · have := ho.forward h; omega
    · cases h
  inside hp h := by
    unfold branch at h
    split at h
    · split at h
      · exact hz.inside (by omega) h
      · exact ho.inside (by omega) h
    · cases h
  passes {data data' pos a pos'} h hd := by
    unfold branch at h ⊢
    have := hd.inside
    split at h
    · split at h
      · next hb =>
        have := hz.forward h
        rw [ite_eq_left (by omega), ← hd.same pos (Nat.le_refl _) (by omega), hb]
        exact hz.passes h (hd.mono (Nat.le_succ _) (Nat.le_refl _))
      · next hb =>
        have := ho.forward h
        rw [ite_eq_left (by omega), ← hd.same pos (Nat.le_refl _) (by omega), hb]
        exact ho.passes h (hd.mono (Nat.le_succ _) (Nat.le_refl _))
    · cases h
  error {data data' pos e} hp h hd := by
    unfold branch at h ⊢
    split at h
    · have := hd.right
      rw [ite_eq_left (by omega), ← hd.same pos (by omega)]
      split at h
      · exact hz.error (by omega) h hd
      · exact ho.error (by omega) h hd
    · cases h

theorem steady_align : Steady (align : Reader ε Unit) where
  moved before data pos := by
    show Read.ok () (8 * ((8 * before.size + pos + 7) / 8)) = Read.ok () (8 * before.size + 8 * ((pos + 7) / 8))
    congr 1
    omega
  forward h := by cases h; omega
  inside _ h := by cases h; omega
  passes h _ := by cases h; rfl
  error _ h := by cases h

theorem zeros_ok {e : ε} {data : ByteArray} {pos : Nat} {a : Unit} {pos' : Nat} :
    zeros e data pos = .ok a pos' ↔ (number (8 * ((pos + 7) / 8) - pos) data pos : Read ε Nat) = .ok 0 pos' := by
  unfold zeros
  split
  · next hn =>
    rw [hn]
    split
    · next h => subst h; exact ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩
    · next h => exact ⟨nofun, fun h' => by cases h'; exact absurd rfl h⟩
  · next hn => rw [hn]; exact ⟨nofun, nofun⟩
  · next hn => rw [hn]; exact ⟨nofun, nofun⟩

theorem steady_zeros (e : ε) : Steady (zeros e : Reader ε Unit) where
  moved before data pos := by
    unfold zeros
    rw [show 8 * ((8 * before.size + pos + 7) / 8) - (8 * before.size + pos) = 8 * ((pos + 7) / 8) - pos by omega,
      (steady_number _).moved]
    cases (number (8 * ((pos + 7) / 8) - pos) data pos : Read ε Nat) with
    | ok bits mid =>
      show (if bits = 0 then _ else _) = (if bits = 0 then _ else _ : Read ε Unit).moved _
      split <;> rfl
    | needsInput => rfl
    | error e => rfl
  forward h := (steady_number _).forward (zeros_ok.1 h)
  inside hp h := (steady_number _).inside hp (zeros_ok.1 h)
  passes h hd := zeros_ok.2 ((steady_number _).passes (zeros_ok.1 h) hd)
  error {data data' pos e'} hp h hd := by
    unfold zeros at h ⊢
    split at h
    · next n mid hn =>
      have := (steady_number _).inside hp hn
      rw [(steady_number _).settled.same hn (hd.mono (by omega))]
      split at h
      · cases h
      · next hz => cases h; simp only [ite_eq_right hz]
    · cases h
    · next hn => exact absurd hn (number_ne_error _ _ _ _)

theorem steady_skip (n : Nat) : Steady (skip n : Reader ε Unit) where
  moved before data pos := by
    unfold skip
    rw [ByteArray.size_append]
    by_cases h : pos + n ≤ 8 * data.size
    · rw [ite_eq_left h, ite_eq_left (by omega), Nat.add_assoc (8 * before.size) pos n]; rfl
    · rw [ite_eq_right h, ite_eq_right (by omega)]; rfl
  forward h := by
    unfold skip at h
    split at h <;> cases h
    omega
  inside _ h := by
    unfold skip at h
    split at h <;> cases h
    assumption
  passes h hd := by
    unfold skip at h ⊢
    split at h <;> cases h
    rw [ite_eq_left hd.inside]
  error _ h := by
    unfold skip at h
    split at h <;> cases h

theorem steady_bytes (count : Nat) : Steady (bytes count : Reader ε ByteArray) where
  moved before data pos := by
    unfold bytes
    dsimp only
    rw [ByteArray.size_append, show (8 * before.size + pos + 7) / 8 = before.size + (pos + 7) / 8 by omega]
    by_cases h : (pos + 7) / 8 + count ≤ data.size
    · rw [ite_eq_left h, ite_eq_left (by omega), ByteArray.extract_append, ByteArray.extract_eq_empty_iff.2 (by omega),
        ByteArray.empty_append, Nat.add_sub_cancel_left, Nat.add_assoc before.size, Nat.add_sub_cancel_left, Nat.mul_add]
      rfl
    · rw [ite_eq_right h, ite_eq_right (by omega)]; rfl
  forward h := by
    unfold bytes at h
    dsimp only at h
    split at h <;> cases h
    omega
  inside _ h := by
    unfold bytes at h
    dsimp only at h
    split at h <;> cases h
    omega
  passes {data data' pos a pos'} h hd := by
    unfold bytes at h ⊢
    dsimp only at h ⊢
    split at h
    · next hs =>
      cases h
      have := hd.inside
      rw [ite_eq_left (by omega)]
      congr 1
      refine ByteArray.ext_getElem ?_ fun i hi hi' => ?_
      · rw [ByteArray.size_extract, ByteArray.size_extract]
        omega
      · rw [ByteArray.size_extract] at hi hi'
        rw [ByteArray.getElem_extract, ByteArray.getElem_extract, ← UInt8.toNat_inj]
        refine Nat.eq_of_testBit_eq fun j => ?_
        rw [← getElem!_pos data' ((pos + 7) / 8 + i) (by omega), ← getElem!_pos data ((pos + 7) / 8 + i) (by omega)]
        by_cases hj : j < 8
        · have := hd.same (8 * ((pos + 7) / 8 + i) + j) (by omega) (by omega)
          rw [bit_eq, bit_eq, show (8 * ((pos + 7) / 8 + i) + j) / 8 = (pos + 7) / 8 + i by omega,
            show (8 * ((pos + 7) / 8 + i) + j) % 8 = j by omega] at this
          exact this.symm
        · have high (b : UInt8) : b.toNat.testBit j = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega)))
          rw [high, high]
    · cases h
  error _ h := by
    unfold bytes at h
    dsimp only at h
    split at h <;> cases h

theorem steady_bigEndian (count value : Nat) : Steady (bigEndian count value : Reader ε Nat) := by
  induction count generalizing value with
  | zero => exact steady_pure _
  | succ count ih => exact steady_bind (steady_number _) fun _ => ih _

theorem within_ok {ε' : Type} {f : ε → ε'} {r : Reader ε α} {data : ByteArray} {pos pos' : Nat} {a : α} :
    within f r data pos = .ok a pos' ↔ r data pos = .ok a pos' := by
  unfold within
  split <;> simp_all

theorem steady_within {ε' : Type} {f : ε → ε'} {r : Reader ε α} (hr : Steady r) : Steady (within f r) where
  moved before data pos := by
    unfold within
    rw [hr.moved]
    cases r data pos <;> rfl
  forward h := hr.forward (within_ok.1 h)
  inside hp h := hr.inside hp (within_ok.1 h)
  passes h hd := within_ok.2 (hr.passes (within_ok.1 h) hd)
  error {data data' pos e} hp h hd := by
    unfold within at h ⊢
    split at h
    · cases h
    · cases h
    · next e' he => cases h; rw [hr.error hp he hd]

/-! ## Readers that take a bit at least -/

/-- A reader that gets forward whenever it finds something. -/
def Eager (r : Reader ε α) : Prop := ∀ {data pos a pos'}, r data pos = .ok a pos' → pos < pos'

theorem eager_fail (e : ε) : Eager (Reader.fail e : Reader ε α) := fun h => by cases h

theorem eager_bind {r : Reader ε α} {f : α → Reader ε β} (hr : Eager r) (hf : ∀ a, Steady (f a)) :
    Eager (r >>= f) := fun h => by
  obtain ⟨a, mid, h1, h2⟩ := bind_ok h
  exact Nat.lt_of_lt_of_le (hr h1) ((hf a).forward h2)

theorem eager_number {n : Nat} (hn : 0 < n) : Eager (number n : Reader ε Nat) := fun h => by
  unfold number at h
  split at h <;> cases h
  omega

theorem eager_flag : Eager (flag : Reader ε Bool) := fun h => by
  unfold flag at h
  split at h <;> cases h
  omega

theorem eager_bytes {count : Nat} (hn : 0 < count) : Eager (bytes count : Reader ε ByteArray) := fun h => by
  unfold bytes at h
  dsimp only at h
  split at h <;> cases h
  omega

theorem eager_skip {n : Nat} (hn : 0 < n) : Eager (skip n : Reader ε Unit) := fun h => by
  unfold skip at h
  split at h <;> cases h
  omega

theorem eager_branch {zero one : Reader ε α} (hz : Steady zero) (ho : Steady one) : Eager (branch zero one) := fun h => by
  unfold branch at h
  split at h
  · split at h
    · have := hz.forward h; omega
    · have := ho.forward h; omega
  · cases h

theorem eager_within {ε' : Type} {f : ε → ε'} {r : Reader ε α} (hr : Eager r) : Eager (within f r) :=
  fun h => hr (within_ok.1 h)

end Reader

/-! ## Whole bytes -/

namespace Reader

variable {ε α β : Type}

/-- A reader that takes whole bytes, where one begins. -/
def Whole (r : Reader ε α) : Prop := ∀ data pos a pos', r data pos = .ok a pos' → pos % 8 = 0 → pos' % 8 = 0

theorem whole_pure (a : α) : Whole (pure a : Reader ε α) := fun _ _ _ _ h h8 => by cases h; exact h8

theorem whole_fail (e : ε) : Whole (Reader.fail e : Reader ε α) := fun _ _ _ _ h => by cases h

theorem whole_bind {r : Reader ε α} {f : α → Reader ε β} (hr : Whole r) (hf : ∀ a, Whole (f a)) : Whole (r >>= f) := by
  intro data pos b pos' h h8
  obtain ⟨a, mid, h1, h2⟩ := bind_ok h
  exact hf a _ _ _ _ h2 (hr _ _ _ _ h1 h8)

theorem whole_number {n : Nat} (hn : n % 8 = 0) : Whole (number n : Reader ε Nat) := fun _ _ _ _ h h8 => by
  unfold number at h
  split at h <;> cases h
  omega

theorem whole_skip {n : Nat} (hn : n % 8 = 0) : Whole (skip n : Reader ε Unit) := fun _ _ _ _ h h8 => by
  unfold skip at h
  split at h <;> cases h
  omega

theorem whole_bytes (count : Nat) : Whole (bytes count : Reader ε ByteArray) := fun _ _ _ _ h _ => by
  unfold bytes at h
  dsimp only at h
  split at h <;> cases h
  omega

end Reader

/-- Shows that a reader takes whole bytes when it is made of readers that do. -/
macro "whole" : tactic => `(tactic| repeat' first
  | with_reducible assumption
  | with_reducible exact Reader.whole_pure _
  | with_reducible exact Reader.whole_fail _
  | with_reducible exact Reader.whole_number (by omega)
  | with_reducible exact Reader.whole_skip (by omega)
  | with_reducible exact Reader.whole_bytes _
  | with_reducible refine Reader.whole_bind ?_ fun _ => ?_
  | split
  | dsimp only)

/-- Shows that a reader is steady when it is made of steady ones. -/
macro "steady" : tactic => `(tactic| repeat' first
  | with_reducible assumption
  | with_reducible exact Reader.steady_pure _
  | with_reducible exact Reader.steady_fail _
  | with_reducible exact Reader.steady_number _
  | with_reducible exact Reader.steady_flag
  | with_reducible exact Reader.steady_align
  | with_reducible exact Reader.steady_zeros _
  | with_reducible exact Reader.steady_skip _
  | with_reducible exact Reader.steady_bytes _
  | with_reducible exact Reader.steady_bigEndian _ _
  | with_reducible refine Reader.steady_bind ?_ fun _ => ?_
  | split
  | dsimp only)

end Compression
