import Crypto.Basic.Lemmas
import Crypto.Rsa.Schemes

/-!
# What RSA's signatures are

For the keys that `ofPrimes` makes of two primes, every hash function and every message (RFC 8017, 8): signing gives a signature
exactly when the modulus has room for it (`pkcs1Sign_isSome`, `pssSign_isSome`), and verification accepts exactly the signatures
that signing gives, for PSS with some salt of the length that it is told (`pkcs1Verify_iff`, `pssVerify_iff`).
-/

namespace Crypto.Rsa

/-- The key that `ofPrimes` makes has the modulus of the public key. -/
theorem modulus_ofPrimes {p q e d : Nat} {k : PublicKey} {key : PrivateKey} (h : ofPrimes p q e = some (k, d, key)) :
    key.modulus = k.n := by
  obtain ⟨_, _, _, rfl, _, _, _, _, _, rfl⟩ := ofPrimes_spec h
  rfl

theorem lt_of_dp {key : PrivateKey} {c m : Nat} (h : dp key c = some m) : c < key.modulus := by
  unfold dp at h
  split at h
  · assumption
  · simp at h

/-- A string that I2OSP gives has the length that was asked for, and stands for the number (4.1, 4.2). -/
theorem i2osp_spec {x length : Nat} {bytes : ByteArray} (h : i2osp x length = some bytes) :
    bytes.size = length ∧ os2ip bytes = x := by
  unfold i2osp at h
  split at h
  · next lt => simp only [Option.some.injEq] at h; subst h; exact ⟨size_ofNatBE _ _, toNatBE_ofNatBE lt⟩
  · simp at h

/-- I2OSP gives the bytes back that OS2IP read. -/
theorem i2osp_os2ip (bytes : ByteArray) : i2osp (os2ip bytes) bytes.size = some bytes := by
  unfold i2osp os2ip
  rw [ite_eq_left (toNatBE_lt bytes), ofNatBE_toNatBE]

/-- What is signed is what the signature opens to: for an encoded message `em` below n, the signature of k bytes that the private
key gives, opened with the public key and written with as many bytes as `em` has, is `em`. -/
theorem opens {p q e d : Nat} {k : PublicKey} {key : PrivateKey} (hp : Prime p) (hq : Prime q) (h : ofPrimes p q e = some (k, d, key))
    {em signature : ByteArray} {length : Nat} (signed : (dp key (os2ip em)).bind (fun s => i2osp s length) = some signature) :
    signature.size = length ∧ (ep k (os2ip signature)).bind (fun m => i2osp m em.size) = some em := by
  obtain ⟨s, hs, hi⟩ := Option.bind_eq_some_iff.mp signed
  obtain ⟨size, number⟩ := i2osp_spec hi
  have back := ep_dp hp hq h (modulus_ofPrimes h ▸ lt_of_dp hs)
  rw [hs, Option.bind_some] at back
  rw [number, back, Option.bind_some, i2osp_os2ip]
  exact ⟨size, rfl⟩

theorem size_pkcs1Encode {algorithm : DigestAlgorithm} {message em : ByteArray} {emLen : Nat}
    (h : pkcs1Encode algorithm message emLen = some em) : em.size = emLen := by
  unfold pkcs1Encode at h
  dsimp only at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    simp only [ByteArray.append_eq, ByteArray.size_append, ByteArray.size_push, size_tabulate, ByteArray.size_empty]
    omega
  · simp at h

/-- **A signature of RSASSA-PKCS1-v1_5 that signing gives is one that verification accepts**, for the keys that `ofPrimes` makes
of two primes, every hash function and every message (8.2). -/
theorem pkcs1Verify_sign {p q e d : Nat} {k : PublicKey} {key : PrivateKey} (hp : Prime p) (hq : Prime q)
    (h : ofPrimes p q e = some (k, d, key)) {algorithm : DigestAlgorithm} {message signature : ByteArray}
    (signed : pkcs1Sign key algorithm message = some signature) : pkcs1Verify k algorithm message signature = true := by
  unfold pkcs1Sign at signed
  rw [modulus_ofPrimes h] at signed
  obtain ⟨em, encoded, signed⟩ := Option.bind_eq_some_iff.mp signed
  obtain ⟨size, opened⟩ := opens hp hq h signed
  rw [size_pkcs1Encode encoded] at opened
  obtain ⟨m, hm, hem⟩ := Option.bind_eq_some_iff.mp opened
  unfold pkcs1Verify
  simp [size, hm, hem, encoded]

/-! ## Masks -/

@[simp] theorem size_clearLeft (bytes : ByteArray) (bits : Nat) : (clearLeft bytes bits).size = bytes.size := size_tabulate _ _

theorem get!_clearLeft {bytes : ByteArray} {i : Nat} (bits : Nat) (h : i < bytes.size) :
    (clearLeft bytes bits).get! i = if i = 0 then bytes.get! 0 &&& (0xff >>> bits.toUInt8) else bytes.get! i := get!_tabulate _ h

/-- Bits that are cleared stay so. -/
theorem clearLeft_clearLeft (bytes : ByteArray) (bits : Nat) : clearLeft (clearLeft bytes bits) bits = clearLeft bytes bits := by
  refine ext_get! (by simp) fun i hi => ?_
  simp only [size_clearLeft] at hi
  rw [get!_clearLeft bits (by simpa using hi)]
  split
  · next zero => subst zero; rw [get!_clearLeft bits hi, ite_eq_left rfl, UInt8.and_assoc, UInt8.and_self]
  · rfl

/-- What a mask covered, the mask uncovers, but for the bits that are cleared. -/
theorem clearLeft_unmask {db mask : ByteArray} (bits : Nat) (h : db.size ≤ mask.size) :
    clearLeft (xor (clearLeft (xor db mask) bits) mask) bits = clearLeft db bits := by
  have size : (xor db mask).size = db.size := by rw [size_xor, Nat.min_eq_left h]
  refine ext_get! (by simp [Nat.min_eq_left h]) fun i hi => ?_
  simp only [size_clearLeft, size_xor, Nat.min_eq_left h] at hi
  rw [get!_clearLeft bits (by simp [Nat.min_eq_left h, hi]), get!_clearLeft bits hi]
  split
  · next zero =>
    subst zero
    rw [get!_xor (by simp [Nat.min_eq_left h, hi]), get!_clearLeft bits (by omega), ite_eq_left rfl, get!_xor (by omega)]
    generalize db.get! 0 = d; generalize mask.get! 0 = m; generalize (0xff : UInt8) >>> bits.toUInt8 = keep
    apply UInt8.toBitVec_inj.mp; ext i hi; simp; grind
  · next other =>
    rw [get!_xor (by simp [Nat.min_eq_left h, hi]), get!_clearLeft bits (by omega), ite_eq_right other, get!_xor (by omega),
      UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero]

/-- Clearing fewer than 8 bits changes nothing when the first byte is 0 or 1. -/
theorem clearLeft_of_first {bytes : ByteArray} {bits : Nat} (hb : bits < 8) (first : bytes.get! 0 = 0 ∨ bytes.get! 0 = 1) :
    clearLeft bytes bits = bytes := by
  refine ext_get! (by simp) fun i hi => ?_
  simp only [size_clearLeft] at hi
  rw [get!_clearLeft bits hi]
  split
  · next zero =>
    subst zero
    have all : ∀ b < 8, (0 : UInt8) &&& ((0xff : UInt8) >>> b.toUInt8) = 0 ∧ (1 : UInt8) &&& ((0xff : UInt8) >>> b.toUInt8) = 1 := by decide
    rcases first with e | e <;> rw [e]
    · exact (all bits hb).1
    · exact (all bits hb).2
  · rfl

/-! ## The sizes of masks -/

theorem size_mgf1 {hash : Hash} {seed mask : ByteArray} {length : Nat} (h : mgf1 hash seed length = some mask) :
    mask.size = length := by
  unfold mgf1 at h
  split at h
  · next small =>
    simp only [Option.some.injEq] at h
    subst h
    have fold (l : List Nat) (t : ByteArray) :
        (l.foldl (fun t counter => t ++ hash.digest (seed ++ ofNatBE 4 counter)) t).size = t.size + l.length * hash.outputSize := by
      induction l generalizing t with
      | nil => simp
      | cons c l ih => rw [List.foldl_cons, ih, ByteArray.size_append, hash.size_digest, List.length_cons, Nat.succ_mul]; omega
    rw [ByteArray.size_extract, fold, ByteArray.size_empty, List.length_range]
    rcases Nat.eq_zero_or_pos hash.outputSize with zero | pos
    · rw [zero, Nat.mul_zero] at small; omega
    · have whole := Nat.div_add_mod (length + hash.outputSize - 1) hash.outputSize
      have rest := Nat.mod_lt (length + hash.outputSize - 1) pos
      rw [Nat.mul_comm] at whole
      omega
  · simp at h

theorem Mgf.size_mask {mgf : Mgf} {seed mask : ByteArray} {length : Nat} (h : mgf.mask seed length = some mask) :
    mask.size = length := by
  cases mgf with
  | mgf1 hash => exact size_mgf1 h
  | shake128 =>
    simp only [Mgf.mask, Option.some.injEq] at h; subst h
    rw [Sha3.shake128, Sha3.size_keccak (by decide) (by decide)]; omega
  | shake256 =>
    simp only [Mgf.mask, Option.some.injEq] at h; subst h
    rw [Sha3.shake256, Sha3.size_keccak (by decide) (by decide)]; omega

/-! ## PSS opens what it encodes -/

/-- DB is zeros, the byte 1 and the salt (9.1.1, step 8). -/
theorem db_spec (z : Nat) (salt : ByteArray) :
    (zeros z ++ ByteArray.empty.push 1 ++ salt).size = z + 1 + salt.size ∧
      (∀ i < z, (zeros z ++ ByteArray.empty.push 1 ++ salt).get! i = 0) ∧
      (zeros z ++ ByteArray.empty.push 1 ++ salt).get! z = 1 ∧
      (zeros z ++ ByteArray.empty.push 1 ++ salt).extract (z + 1) (z + 1 + salt.size) = salt := by
  have front : (zeros z ++ ByteArray.empty.push 1).size = z + 1 := by simp
  refine ⟨by simp, fun i hi => ?_, ?_, ?_⟩
  · rw [get!_append_left (by omega), get!_append_left (by simpa using hi), zeros, get!_tabulate _ hi]
  · rw [get!_append_left (by omega)]
    have := get!_append_right (a := zeros z) (b := ByteArray.empty.push 1) (i := 0) (by simp)
    rw [size_zeros, Nat.add_zero] at this
    rw [this]; rfl
  · exact ByteArray.extract_append_eq_right front.symm (by rw [front])

/-- What EMSA-PSS-ENCODE makes with a salt, EMSA-PSS-VERIFY opens to that salt and the digest H (9.1). -/
theorem pssOpen_encode {hash : Hash} {mgf : Mgf} {message salt em : ByteArray} {emBits : Nat}
    (h : pssEncode hash mgf message emBits salt = some em) :
    em.size = (emBits + 7) / 8 ∧ pssOpen mgf hash.outputSize salt.size em emBits =
      some (salt, hash.digest (zeros 8 ++ hash.digest message ++ salt)) := by
  unfold pssEncode at h
  dsimp only at h
  split at h
  · next room =>
    obtain ⟨mask, hmask, made⟩ := Option.bind_eq_some_iff.mp h
    clear h
    simp only [Option.some.injEq] at made
    have maskSize := Mgf.size_mask hmask
    generalize hH : hash.digest (zeros 8 ++ hash.digest message ++ salt) = H at made hmask ⊢
    have sizeH : H.size = hash.outputSize := by rw [← hH, hash.size_digest]
    generalize hz : (emBits + 7) / 8 - salt.size - hash.outputSize - 2 = z at made
    obtain ⟨dbSize, dbZeros, dbOne, dbSalt⟩ := db_spec z salt
    generalize zeros z ++ ByteArray.empty.push 1 ++ salt = db at made dbSize dbZeros dbOne dbSalt
    generalize hl : 8 * ((emBits + 7) / 8) - emBits = left at made
    generalize hmL : (emBits + 7) / 8 = emLen at *
    have dbLen : db.size = emLen - hash.outputSize - 1 := by omega
    have leftSmall : left < 8 := by omega
    have first : db.get! 0 = 0 ∨ db.get! 0 = 1 := by
      rcases Nat.eq_zero_or_pos z with zero | pos
      · right; rw [← zero]; exact dbOne
      · left; exact dbZeros 0 pos
    -- The masked DB, H and 0xbc are read back from EM.
    generalize hM : clearLeft (xor db mask) left = masked at made
    have maskedSize : masked.size = emLen - hash.outputSize - 1 := by
      rw [← hM, size_clearLeft, size_xor, maskSize, dbLen, Nat.min_self]
    have emSize : em.size = emLen := by rw [← made, ByteArray.size_push, ByteArray.size_append, maskedSize, sizeH]; omega
    have last : em.get! (emLen - 1) = 0xbc := by
      have := get!_push_self (masked ++ H) 0xbc
      rw [ByteArray.size_append, maskedSize, sizeH, made] at this
      rwa [show emLen - 1 = emLen - hash.outputSize - 1 + hash.outputSize by omega]
    have split : em = masked ++ (H ++ ByteArray.empty.push 0xbc) := by rw [← made, push_eq_append, ByteArray.append_assoc]
    have readMasked : em.extract 0 (emLen - hash.outputSize - 1) = masked := by
      rw [split]; exact ByteArray.extract_append_eq_left maskedSize.symm
    have readH : em.extract (emLen - hash.outputSize - 1) (emLen - 1) = H := by
      rw [split, show emLen - hash.outputSize - 1 = masked.size + 0 by omega, show emLen - 1 = masked.size + H.size by omega,
        ByteArray.extract_append_size_add]
      exact ByteArray.extract_append_eq_left rfl
    have cleared : clearLeft masked left = masked := by rw [← hM, clearLeft_clearLeft]
    have opened : clearLeft (xor masked mask) left = db := by
      rw [← hM, clearLeft_unmask left (by rw [maskSize, dbLen]; exact Nat.le_refl _), clearLeft_of_first leftSmall first]
    refine ⟨emSize, ?_⟩
    unfold pssOpen
    dsimp only
    rw [hmL, hl, readMasked, readH, ite_eq_left ⟨emSize, by omega, last, cleared⟩, hmask, Option.bind_some, opened,
      show emLen - hash.outputSize - 1 - salt.size - 1 = z by omega, ite_eq_left ⟨dbZeros, dbOne⟩,
      show emLen - hash.outputSize - 1 - salt.size = z + 1 by omega, show emLen - hash.outputSize - 1 = z + 1 + salt.size by omega, dbSalt]
  · simp at h

/-- **A signature of RSASSA-PSS that signing gives is one that verification accepts**, for the keys that `ofPrimes` makes of two
primes, every hash function, mask generation function, message and salt (8.1). -/
theorem pssVerify_sign {p q e d : Nat} {k : PublicKey} {key : PrivateKey} (hp : Prime p) (hq : Prime q)
    (h : ofPrimes p q e = some (k, d, key)) {hash : Hash} {mgf : Mgf} {message salt signature : ByteArray}
    (signed : pssSign key hash mgf message salt = some signature) :
    pssVerify k hash mgf message signature salt.size = true := by
  unfold pssSign at signed
  rw [modulus_ofPrimes h] at signed
  obtain ⟨em, encoded, signed⟩ := Option.bind_eq_some_iff.mp signed
  obtain ⟨size, opened⟩ := opens hp hq h signed
  obtain ⟨emSize, found⟩ := pssOpen_encode encoded
  rw [emSize] at opened
  obtain ⟨m, hm, hem⟩ := Option.bind_eq_some_iff.mp opened
  unfold pssVerify pssVerifyEncoding
  simp [size, hm, hem, found]
/-- A modulus of k bytes is at least 256^(k - 1) and below 256^k. -/
theorem byteLength_spec {n : Nat} (h : 0 < n) : 256 ^ (byteLength n - 1) ≤ n ∧ n < 256 ^ byteLength n := by
  have low := Nat.log2_self_le (Nat.pos_iff_ne_zero.mp h)
  have high := Nat.lt_log2_self (n := n)
  have pow (i : Nat) : 256 ^ i = 2 ^ (8 * i) := by rw [Nat.pow_mul]
  unfold byteLength
  rw [pow, pow]
  exact ⟨Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) low, Nat.lt_of_lt_of_le high (Nat.pow_le_pow_right (by decide) (by omega))⟩

/-- A number whose first byte is `b` is below (b + 1) 256^m, with m bytes after it. -/
theorem os2ip_lt {bytes : ByteArray} {m : Nat} (h : bytes.size = m + 1) : os2ip bytes < ((bytes.get! 0).toNat + 1) * 256 ^ m := by
  unfold os2ip toNatBE
  rw [h, toNatBE.go]
  obtain ⟨e, small⟩ := toNatBE_go_eq bytes m (0 + 1) (0 * 256 + (bytes.get! 0).toNat)
  rw [e, Nat.zero_mul, Nat.zero_add, Nat.add_mul, Nat.one_mul]
  omega

/-- The private key of two primes gives a number below n for every number below n, and nothing else. -/
theorem dp_isSome {p q e d : Nat} {k : PublicKey} {key : PrivateKey} (hp : Prime p) (hq : Prime q) (h : ofPrimes p q e = some (k, d, key))
    (c : Nat) : c < k.n ↔ ∃ s, s < k.n ∧ dp key c = some s := by
  rw [dp_ofPrimes hp hq h]
  obtain ⟨_, _, _, rfl, _⟩ := ofPrimes_spec h
  constructor
  · intro lt
    refine ⟨Nat.powMod c d (p * q), ?_, ?_⟩
    · rw [Nat.powMod_def]; exact Nat.mod_lt _ (Nat.mul_pos hp.pos hq.pos)
    · simp only [dp, PrivateKey.modulus]; exact ite_eq_left lt
  · intro ⟨s, _, hs⟩
    exact lt_of_dp hs

theorem pos_of_ofPrimes {p q e d : Nat} {k : PublicKey} {key : PrivateKey} (hp : Prime p) (hq : Prime q)
    (h : ofPrimes p q e = some (k, d, key)) : 0 < k.n := by
  obtain ⟨_, _, _, rfl, _⟩ := ofPrimes_spec h
  exact Nat.mul_pos hp.pos hq.pos

/-- An encoded message that stands for a number below n is signed, and the signature has the length of the modulus. -/
theorem signs {p q e d : Nat} {k : PublicKey} {key : PrivateKey} (hp : Prime p) (hq : Prime q) (h : ofPrimes p q e = some (k, d, key))
    {em : ByteArray} (lt : os2ip em < k.n) : ((dp key (os2ip em)).bind fun s => i2osp s (byteLength k.n)).isSome := by
  obtain ⟨s, small, hs⟩ := (dp_isSome hp hq h _).mp lt
  rw [hs, Option.bind_some, i2osp, ite_eq_left (Nat.lt_trans small (byteLength_spec (pos_of_ofPrimes hp hq h)).2)]
  rfl

/-- What a signature opens to is the bytes of its power e modulo n (5.2.2, 4.1). -/
theorem opened_eq {p q e d length : Nat} {k : PublicKey} {key : PrivateKey} (h : ofPrimes p q e = some (k, d, key))
    {em signature : ByteArray} (opened : (ep k (os2ip signature)).bind (fun m => i2osp m length) = some em) :
    em = ofNatBE length (os2ip signature ^ e % k.n) := by
  obtain ⟨_, _, _, rfl, _⟩ := ofPrimes_spec h
  obtain ⟨m, hm, hi⟩ := Option.bind_eq_some_iff.mp opened
  unfold ep at hm
  split at hm
  · simp only [Option.some.injEq] at hm
    unfold i2osp at hi
    split at hi
    · simp only [Option.some.injEq] at hi; rw [← hi, ← hm, Nat.powMod_def]
    · simp at hi
  · simp at hm

/-- What opens to an encoded message is its signature: there is no other. -/
theorem opens_unique {p q e d : Nat} {k : PublicKey} {key : PrivateKey} (hp : Prime p) (hq : Prime q)
    (h : ofPrimes p q e = some (k, d, key)) {em signature : ByteArray} {length : Nat} (size : signature.size = byteLength k.n)
    (opened : (ep k (os2ip signature)).bind (fun m => i2osp m length) = some em) :
    (dp key (os2ip em)).bind (fun s => i2osp s (byteLength k.n)) = some signature := by
  obtain ⟨m, hm, hi⟩ := Option.bind_eq_some_iff.mp opened
  obtain ⟨_, number⟩ := i2osp_spec hi
  have lt : os2ip signature < k.n := by
    unfold ep at hm; split at hm
    · assumption
    · simp at hm
  have back := dp_ep hp hq h lt
  rw [hm, Option.bind_some] at back
  rw [number, back, Option.bind_some, ← size, i2osp_os2ip]

theorem eq_some_of_getD {x : Option Bool} (h : x.getD false = true) : x = some true := by
  cases x with
  | none => simp at h
  | some b => rw [Option.getD_some] at h; rw [h]

/-! ## RSASSA-PKCS1-v1_5, exactly -/

/-- **RSASSA-PKCS1-v1_5 signs every message for which the modulus has room**, 11 bytes more than DigestInfo has (9.2, step 3),
with the keys that `ofPrimes` makes of two primes (spec 063 FR5). -/
theorem pkcs1Sign_isSome {p q e d : Nat} {k : PublicKey} {key : PrivateKey} (hp : Prime p) (hq : Prime q)
    (h : ofPrimes p q e = some (k, d, key)) (algorithm : DigestAlgorithm) (message : ByteArray) :
    (pkcs1Sign key algorithm message).isSome ↔ (digestInfo algorithm message).size + 11 ≤ byteLength k.n := by
  unfold pkcs1Sign
  rw [modulus_ofPrimes h]
  constructor
  · intro signed
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp signed
    obtain ⟨em, encoded, _⟩ := Option.bind_eq_some_iff.mp hs
    unfold pkcs1Encode at encoded
    dsimp only at encoded
    split at encoded
    · assumption
    · simp at encoded
  · intro room
    have some' : ∃ em, pkcs1Encode algorithm message (byteLength k.n) = some em ∧ em.get! 0 = 0 := by
      unfold pkcs1Encode
      dsimp only
      rw [ite_eq_left room]
      refine ⟨_, rfl, ?_⟩
      simp only [ByteArray.append_eq]
      rw [get!_append_left (by simp), get!_push_of_lt _ (by simp; omega), get!_append_left (by simp)]
      rfl
    obtain ⟨em, encoded, first⟩ := some'
    have size := size_pkcs1Encode encoded
    have lt : os2ip em < k.n := by
      have := os2ip_lt (bytes := em) (m := byteLength k.n - 1) (by omega)
      rw [first] at this
      have low := (byteLength_spec (pos_of_ofPrimes hp hq h)).1
      simp at this
      omega
    show ((pkcs1Encode algorithm message (byteLength k.n)).bind _).isSome
    rw [encoded, Option.bind_some]
    exact signs hp hq h lt

/-- **Verification of RSASSA-PKCS1-v1_5 accepts exactly the signature that signing gives**, for the same keys: none other, and
none where signing gives none (8.2; spec 063 FR5). -/
theorem pkcs1Verify_iff {p q e d : Nat} {k : PublicKey} {key : PrivateKey} (hp : Prime p) (hq : Prime q)
    (h : ofPrimes p q e = some (k, d, key)) (algorithm : DigestAlgorithm) (message signature : ByteArray) :
    pkcs1Verify k algorithm message signature = true ↔ pkcs1Sign key algorithm message = some signature := by
  refine ⟨fun accepted => ?_, pkcs1Verify_sign hp hq h⟩
  unfold pkcs1Verify at accepted
  simp only [Bool.and_eq_true, decide_eq_true_eq] at accepted
  obtain ⟨size, accepted⟩ := accepted
  obtain ⟨m, hm, accepted⟩ := Option.bind_eq_some_iff.mp (eq_some_of_getD accepted)
  obtain ⟨em, hem, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨expected, encoded, same⟩ := Option.bind_eq_some_iff.mp accepted
  have same : em = expected := by simpa using same
  subst same
  unfold pkcs1Sign
  rw [modulus_ofPrimes h]
  show (pkcs1Encode algorithm message (byteLength k.n)).bind _ = _
  rw [encoded, Option.bind_some]
  exact opens_unique hp hq h size (by rw [hm, Option.bind_some]; exact hem)

/-! ## RSASSA-PSS, exactly -/

/-- Whether a mask generation function gives a mask of so many bytes: MGF1 gives at most 2^32 digests (B.2.1, step 1). -/
def Mgf.Reaches : Mgf → (length : Nat) → Prop
  | .mgf1 hash, length => length ≤ 2 ^ 32 * hash.outputSize
  | .shake128, _ => True
  | .shake256, _ => True

theorem Mgf.mask_isSome {mgf : Mgf} {seed : ByteArray} {length : Nat} : (mgf.mask seed length).isSome ↔ mgf.Reaches length := by
  cases mgf with
  | mgf1 hash => simp only [Mgf.mask, Rsa.mgf1, Mgf.Reaches]; split <;> simp_all
  | shake128 => simp [Mgf.mask, Mgf.Reaches]
  | shake256 => simp [Mgf.mask, Mgf.Reaches]

/-- An encoded message of PSS stands for a number below 2^emBits (9.1.1: its leftmost bits are 0). -/
theorem os2ip_pssEncode_lt {hash : Hash} {mgf : Mgf} {message salt em : ByteArray} {emBits : Nat}
    (h : pssEncode hash mgf message emBits salt = some em) : os2ip em < 2 ^ emBits := by
  have emSize := (pssOpen_encode h).1
  unfold pssEncode at h
  dsimp only at h
  split at h
  · next room =>
    obtain ⟨mask, hmask, made⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.some.injEq] at made
    have maskSize := Mgf.size_mask hmask
    generalize hl : 8 * ((emBits + 7) / 8) - emBits = left at made
    have leftSmall : left < 8 := by omega
    have dbSize := (db_spec ((emBits + 7) / 8 - salt.size - hash.outputSize - 2) salt).1
    generalize zeros ((emBits + 7) / 8 - salt.size - hash.outputSize - 2) ++ ByteArray.empty.push 1 ++ salt = db at made dbSize
    have xorSize : (xor db mask).size = (emBits + 7) / 8 - hash.outputSize - 1 := by rw [size_xor, maskSize]; omega
    -- The first byte has only the bits that were kept.
    have first : (em.get! 0).toNat + 1 ≤ 2 ^ (8 - left) := by
      have kept : ∀ l < 8, ((0xff : UInt8) >>> l.toUInt8).toNat + 1 = 2 ^ (8 - l) := by decide
      rw [← made, get!_push_of_lt _ (by rw [ByteArray.size_append, size_clearLeft]; omega),
        get!_append_left (by rw [size_clearLeft]; omega), get!_clearLeft left (by omega), ite_eq_left rfl, UInt8.toNat_and, ← kept left leftSmall]
      exact Nat.succ_le_succ Nat.and_le_right
    have lt := os2ip_lt (bytes := em) (m := (emBits + 7) / 8 - 1) (by omega)
    have bound := Nat.mul_le_mul_right (256 ^ ((emBits + 7) / 8 - 1)) first
    have whole : 2 ^ (8 - left) * 256 ^ ((emBits + 7) / 8 - 1) = 2 ^ emBits := by
      rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul, ← Nat.pow_add]; congr 1; omega
    omega
  · simp at h

/-- **RSASSA-PSS signs every message for which the modulus has room** for the digest, the salt and two bytes (9.1.1, step 3), and
for which the mask generation function reaches, with the keys that `ofPrimes` makes of two primes (spec 063 FR5). -/
theorem pssSign_isSome {p q e d : Nat} {k : PublicKey} {key : PrivateKey} (hp : Prime p) (hq : Prime q)
    (h : ofPrimes p q e = some (k, d, key)) (hash : Hash) (mgf : Mgf) (message salt : ByteArray) :
    (pssSign key hash mgf message salt).isSome ↔ hash.outputSize + salt.size + 2 ≤ (modBits k.n - 1 + 7) / 8 ∧
      mgf.Reaches ((modBits k.n - 1 + 7) / 8 - hash.outputSize - 1) := by
  unfold pssSign
  rw [modulus_ofPrimes h]
  constructor
  · intro signed
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp signed
    obtain ⟨em, encoded, _⟩ := Option.bind_eq_some_iff.mp hs
    unfold pssEncode at encoded
    dsimp only at encoded
    split at encoded
    · next room =>
      obtain ⟨mask, hmask, _⟩ := Option.bind_eq_some_iff.mp encoded
      exact ⟨room, Mgf.mask_isSome.mp (Option.isSome_iff_exists.mpr ⟨mask, hmask⟩)⟩
    · simp at encoded
  · intro ⟨room, reaches⟩
    have some' : ∃ em, pssEncode hash mgf message (modBits k.n - 1) salt = some em := by
      unfold pssEncode
      dsimp only
      rw [ite_eq_left room]
      obtain ⟨mask, hmask⟩ := Option.isSome_iff_exists.mp
        ((Mgf.mask_isSome (seed := hash.digest (zeros 8 ++ hash.digest message ++ salt))).mpr reaches)
      exact ⟨_, by show (mgf.mask _ _).bind _ = _; rw [hmask, Option.bind_some]⟩
    obtain ⟨em, encoded⟩ := some'
    have pos := pos_of_ofPrimes hp hq h
    have lt : os2ip em < k.n := Nat.lt_of_lt_of_le (os2ip_pssEncode_lt encoded)
      (by rw [modBits, Nat.add_sub_cancel]; exact Nat.log2_self_le (Nat.pos_iff_ne_zero.mp pos))
    show ((pssEncode hash mgf message (modBits k.n - 1) salt).bind _).isSome
    rw [encoded, Option.bind_some]
    exact signs hp hq h lt

/-- DB, whose first bytes are 0 and then 1, is zeros, the byte 1 and what comes after it. -/
theorem db_eq {db : ByteArray} {z : Nat} (room : z < db.size) (zero : ∀ i < z, db.get! i = 0) (one : db.get! z = 1) :
    zeros z ++ ByteArray.empty.push 1 ++ db.extract (z + 1) db.size = db := by
  obtain ⟨size, zeros', one', rest⟩ := db_spec z (db.extract (z + 1) db.size)
  have salt : (db.extract (z + 1) db.size).size = db.size - (z + 1) := by rw [ByteArray.size_extract]; omega
  rw [salt] at size
  refine ext_get! (by omega) fun i hi => ?_
  rcases Nat.lt_trichotomy i z with lt | eq | gt
  · rw [zeros' i lt, zero i lt]
  · rw [eq, one', one]
  · have front : (zeros z ++ ByteArray.empty.push 1).size = z + 1 := by simp
    have := get!_append_right (a := zeros z ++ ByteArray.empty.push 1) (b := db.extract (z + 1) db.size) (i := i - (z + 1)) (by omega)
    rw [front, show z + 1 + (i - (z + 1)) = i by omega] at this
    rw [this, get!_extract (by omega), show z + 1 + (i - (z + 1)) = i by omega]

/-- An encoded message that ends with 0xbc is its three parts (9.1.1, step 12). -/
theorem em_parts {em : ByteArray} {dbLen hLen : Nat} (size : em.size = dbLen + hLen + 1) (last : em.get! (dbLen + hLen) = 0xbc) :
    (em.extract 0 dbLen ++ em.extract dbLen (dbLen + hLen)).push 0xbc = em := by
  rw [ByteArray.extract_append_extract, Nat.min_eq_left (Nat.zero_le _), Nat.max_eq_right (Nat.le_add_right _ _)]
  have front : (em.extract 0 (dbLen + hLen)).size = dbLen + hLen := by rw [ByteArray.size_extract]; omega
  refine ext_get! (by rw [ByteArray.size_push]; omega) fun i hi => ?_
  rw [ByteArray.size_push, front] at hi
  rcases Nat.lt_or_ge i (dbLen + hLen) with lt | ge
  · rw [get!_push_of_lt _ (by omega), get!_extract (by omega), Nat.zero_add]
  · have := get!_push_self (em.extract 0 (dbLen + hLen)) 0xbc
    rw [front] at this
    rw [show i = dbLen + hLen by omega, this, last]

/-- What encoding makes, from a masked DB that opens to zeros, the byte 1 and the salt. -/
theorem pssEncode_of {hash : Hash} {mgf : Mgf} {message salt masked mask : ByteArray} {emBits : Nat}
    (room : hash.outputSize + salt.size + 2 ≤ (emBits + 7) / 8)
    (hmask : mgf.mask (hash.digest (zeros 8 ++ hash.digest message ++ salt)) ((emBits + 7) / 8 - hash.outputSize - 1) = some mask)
    (size : masked.size ≤ mask.size) (cleared : clearLeft masked (8 * ((emBits + 7) / 8) - emBits) = masked)
    (whole : zeros ((emBits + 7) / 8 - salt.size - hash.outputSize - 2) ++ ByteArray.empty.push 1 ++ salt =
      clearLeft (xor masked mask) (8 * ((emBits + 7) / 8) - emBits)) :
    pssEncode hash mgf message emBits salt = some ((masked ++ hash.digest (zeros 8 ++ hash.digest message ++ salt)).push 0xbc) := by
  unfold pssEncode
  dsimp only
  rw [ite_eq_left room]
  show (mgf.mask _ _).bind _ = _
  rw [hmask, Option.bind_some, whole, clearLeft_unmask _ size, cleared]

/-- What EMSA-PSS-VERIFY finds consistent is what EMSA-PSS-ENCODE makes with the salt that it finds (9.1). -/
theorem pssEncode_open {hash : Hash} {mgf : Mgf} {message salt digest em : ByteArray} {emBits sLen : Nat}
    (h : pssOpen mgf hash.outputSize sLen em emBits = some (salt, digest))
    (consistent : digest = hash.digest (zeros 8 ++ hash.digest message ++ salt)) :
    salt.size = sLen ∧ pssEncode hash mgf message emBits salt = some em := by
  unfold pssOpen at h
  dsimp only at h
  split at h
  · next ok =>
    obtain ⟨emSize, room, last, cleared⟩ := ok
    obtain ⟨mask, hmask, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · next front =>
      obtain ⟨zero, one⟩ := front
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hsalt, hdigest⟩ := h
      have maskSize := Mgf.size_mask hmask
      have maskedSize : (em.extract 0 ((emBits + 7) / 8 - hash.outputSize - 1)).size = (emBits + 7) / 8 - hash.outputSize - 1 := by
        rw [ByteArray.size_extract]; omega
      have dbSize : (clearLeft (xor (em.extract 0 ((emBits + 7) / 8 - hash.outputSize - 1)) mask) (8 * ((emBits + 7) / 8) - emBits)).size =
          (emBits + 7) / 8 - hash.outputSize - 1 := by rw [size_clearLeft, size_xor, maskedSize, maskSize, Nat.min_self]
      have saltSize : salt.size = sLen := by rw [← hsalt, ByteArray.size_extract]; omega
      refine ⟨saltSize, ?_⟩
      have parts := em_parts (em := em) (dbLen := (emBits + 7) / 8 - hash.outputSize - 1) (hLen := hash.outputSize) (by omega)
        (by rw [show (emBits + 7) / 8 - hash.outputSize - 1 + hash.outputSize = (emBits + 7) / 8 - 1 by omega]; exact last)
      rw [show (emBits + 7) / 8 - hash.outputSize - 1 + hash.outputSize = (emBits + 7) / 8 - 1 by omega, hdigest, consistent] at parts
      rw [hdigest, consistent] at hmask
      rw [← parts]
      refine pssEncode_of (by omega) hmask (by omega) cleared ?_
      have := db_eq (z := (emBits + 7) / 8 - hash.outputSize - 1 - sLen - 1) (by omega) zero one
      rw [dbSize, show (emBits + 7) / 8 - hash.outputSize - 1 - sLen - 1 + 1 = (emBits + 7) / 8 - hash.outputSize - 1 - sLen by omega, hsalt] at this
      rw [saltSize, show (emBits + 7) / 8 - sLen - hash.outputSize - 2 = (emBits + 7) / 8 - hash.outputSize - 1 - sLen - 1 by omega]
      exact this
    · simp at h
  · simp at h

/-- **Verification of RSASSA-PSS accepts exactly the signatures that signing gives with some salt** of the length that it is
given, for the keys that `ofPrimes` makes of two primes (8.1; spec 063 FR5, FR14). -/
theorem pssVerify_iff {p q e d : Nat} {k : PublicKey} {key : PrivateKey} (hp : Prime p) (hq : Prime q)
    (h : ofPrimes p q e = some (k, d, key)) (hash : Hash) (mgf : Mgf) (message signature : ByteArray) (sLen : Nat) :
    pssVerify k hash mgf message signature sLen = true ↔
      ∃ salt : ByteArray, salt.size = sLen ∧ pssSign key hash mgf message salt = some signature := by
  constructor
  · intro accepted
    unfold pssVerify at accepted
    simp only [Bool.and_eq_true, decide_eq_true_eq] at accepted
    obtain ⟨size, accepted⟩ := accepted
    obtain ⟨m, hm, accepted⟩ := Option.bind_eq_some_iff.mp (eq_some_of_getD accepted)
    obtain ⟨em, hem, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    have consistent : pssVerifyEncoding hash mgf message em (modBits k.n - 1) sLen = true := by simpa using accepted
    unfold pssVerifyEncoding at consistent
    split at consistent
    · next salt digest found =>
      have same : digest = hash.digest (zeros 8 ++ hash.digest message ++ salt) := by simpa using consistent
      obtain ⟨saltSize, encoded⟩ := pssEncode_open found same
      refine ⟨salt, saltSize, ?_⟩
      unfold pssSign
      rw [modulus_ofPrimes h]
      show (pssEncode hash mgf message (modBits k.n - 1) salt).bind _ = _
      rw [encoded, Option.bind_some]
      exact opens_unique hp hq h size (by rw [hm, Option.bind_some]; exact hem)
    · simp at consistent
  · intro ⟨salt, size, signed⟩
    rw [← size]
    exact pssVerify_sign hp hq h signed
end Crypto.Rsa
