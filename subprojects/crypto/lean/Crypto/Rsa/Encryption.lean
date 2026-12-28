import Crypto.Rsa.Signing

/-!
# What RSA's encryptions are

For the keys that `ofPrimes` makes of two primes and every message (RFC 8017, 7): RSAES-OAEP and RSAES-PKCS1-v1_5 give a
ciphertext exactly when the modulus has room (`oaepEncrypt_isSome`, `pkcs1Encrypt_isSome`), and decryption gives a message exactly
for the ciphertexts that encryption gives for it, with some seed or some padding (`oaepDecrypt_iff`, `pkcs1Decrypt_iff`).
-/

namespace Crypto.Rsa

/-! ## The RSA operation around an encoding -/

/-- What was encrypted is what the ciphertext opens to. -/
theorem opens_private {p q e d length : Nat} {k : PublicKey} {key : PrivateKey} (hp : Prime p) (hq : Prime q)
    (h : ofPrimes p q e = some (k, d, key)) {em ciphertext : ByteArray}
    (encrypted : (ep k (os2ip em)).bind (fun c => i2osp c length) = some ciphertext) :
    ciphertext.size = length ∧ (dp key (os2ip ciphertext)).bind (fun m => i2osp m em.size) = some em := by
  obtain ⟨c, hc, hi⟩ := Option.bind_eq_some_iff.mp encrypted
  obtain ⟨size, number⟩ := i2osp_spec hi
  have lt : os2ip em < k.n := by
    unfold ep at hc; split at hc
    · assumption
    · simp at hc
  have back := dp_ep hp hq h lt
  rw [hc, Option.bind_some] at back
  rw [number, back, Option.bind_some, i2osp_os2ip]
  exact ⟨size, rfl⟩

/-- What a ciphertext opens to encrypts to it again. -/
theorem opens_private_unique {p q e d length : Nat} {k : PublicKey} {key : PrivateKey} (hp : Prime p) (hq : Prime q)
    (h : ofPrimes p q e = some (k, d, key)) {em ciphertext : ByteArray} (size : ciphertext.size = byteLength k.n)
    (opened : (dp key (os2ip ciphertext)).bind (fun m => i2osp m length) = some em) :
    (ep k (os2ip em)).bind (fun c => i2osp c (byteLength k.n)) = some ciphertext := by
  obtain ⟨m, hm, hi⟩ := Option.bind_eq_some_iff.mp opened
  obtain ⟨_, number⟩ := i2osp_spec hi
  have back := ep_dp hp hq h (modulus_ofPrimes h ▸ lt_of_dp hm)
  rw [hm, Option.bind_some] at back
  rw [number, back, Option.bind_some, ← size, i2osp_os2ip]

/-- An encoding of k bytes whose first is 0 is encrypted. -/
theorem encrypts {p q e d : Nat} {k : PublicKey} {key : PrivateKey} (hp : Prime p) (hq : Prime q) (h : ofPrimes p q e = some (k, d, key))
    {em : ByteArray} (size : em.size = byteLength k.n) (pos : 0 < em.size) (first : em.get! 0 = 0) :
    ((ep k (os2ip em)).bind fun c => i2osp c (byteLength k.n)).isSome := by
  have npos := pos_of_ofPrimes hp hq h
  have ⟨low, high⟩ := byteLength_spec npos
  have lt : os2ip em < k.n := by
    have := os2ip_lt (bytes := em) (m := byteLength k.n - 1) (by omega)
    rw [first] at this
    simp at this
    omega
  have small : Nat.powMod (os2ip em) k.e k.n < 256 ^ byteLength k.n := by
    rw [Nat.powMod_def]; exact Nat.lt_trans (Nat.mod_lt _ npos) high
  rw [ep, ite_eq_left lt, Option.bind_some, i2osp, ite_eq_left small]
  rfl

/-! ## EME-OAEP -/

theorem afterOne_go (x : ByteArray) (n i : Nat) (m : ByteArray) (h : i + n = x.size) :
    afterOne.go x n i = some m ↔
      ∃ z, i ≤ z ∧ z < x.size ∧ (∀ j, i ≤ j → j < z → x.get! j = 0) ∧ x.get! z = 1 ∧ x.extract (z + 1) x.size = m := by
  induction n generalizing i with
  | zero =>
    simp only [afterOne.go]
    exact ⟨fun h => by simp at h, fun ⟨z, le, lt, _⟩ => by omega⟩
  | succ n ih =>
    rw [afterOne.go]
    split
    · next zero =>
      rw [ih (i + 1) (by omega)]
      constructor
      · intro ⟨z, le, lt, zeros, one, rest⟩
        refine ⟨z, by omega, lt, fun j a b => ?_, one, rest⟩
        rcases Nat.eq_or_lt_of_le a with eq | gt
        · rw [← eq, zero]
        · exact zeros j gt b
      · intro ⟨z, le, lt, zeros, one, rest⟩
        rcases Nat.eq_or_lt_of_le le with eq | gt
        · rw [← eq, zero] at one; exact absurd one (by decide)
        · exact ⟨z, gt, lt, fun j a b => zeros j (by omega) b, one, rest⟩
    · next other =>
      split
      · next one' =>
        constructor
        · intro same
          simp only [Option.some.injEq] at same
          exact ⟨i, Nat.le_refl _, by omega, fun j a b => by omega, one', same⟩
        · intro ⟨z, le, lt, zeros, one, rest⟩
          rcases Nat.eq_or_lt_of_le le with eq | gt
          · rw [eq, rest]
          · exact absurd (zeros i (Nat.le_refl _) gt) other
      · next neither =>
        refine ⟨fun h => by simp at h, fun ⟨z, le, lt, zeros, one, rest⟩ => ?_⟩
        rcases Nat.eq_or_lt_of_le le with eq | gt
        · rw [← eq] at one; exact absurd one neither
        · exact absurd (zeros i (Nat.le_refl _) gt) other

/-- `afterOne` reads exactly the strings of some zeros, a byte 1 and the rest. -/
theorem afterOne_iff {x m : ByteArray} : afterOne x = some m ↔ ∃ z, x = zeros z ++ ByteArray.empty.push 1 ++ m := by
  rw [afterOne, afterOne_go x x.size 0 m (by omega)]
  constructor
  · intro ⟨z, _, lt, zero, one, rest⟩
    exact ⟨z, by rw [← rest]; exact (db_eq lt (fun i hi => zero i (Nat.zero_le _) hi) one).symm⟩
  · intro ⟨z, hx⟩
    obtain ⟨size, zero, one, rest⟩ := db_spec z m
    rw [← hx] at size zero one rest
    exact ⟨z, Nat.zero_le _, by omega, fun j _ hj => zero j hj, one, by rw [size]; exact rest⟩

/-- Three parts of a string, by their sizes. -/
theorem three_parts {a b c : ByteArray} {i j : Nat} (ha : a.size = i) (hb : b.size = j) :
    (a ++ b ++ c).extract i (i + j) = b ∧ (a ++ b ++ c).extract (i + j) (a ++ b ++ c).size = c := by
  subst ha hb
  constructor
  · have := ByteArray.extract_append_size_add (a := a) (b := b ++ c) (i := 0) (j := b.size)
    rw [Nat.add_zero] at this
    rw [ByteArray.append_assoc, this]
    exact ByteArray.extract_append_eq_left rfl
  · exact ByteArray.extract_append_eq_right (by rw [ByteArray.size_append]) (by rw [ByteArray.size_append])

/-- **EME-OAEP decodes exactly what it encodes**: a string decodes to a message exactly when it is the message's encoding with
some seed. -/
theorem oaepDecode_iff {hash : Hash} {mgf : Mgf} {em label message : ByteArray} :
    oaepDecode hash mgf em label = some message ↔ ∃ seed, oaepEncode hash mgf message label seed em.size = some em := by
  constructor
  · intro decoded
    unfold oaepDecode at decoded
    dsimp only at decoded
    split at decoded
    · next room =>
      obtain ⟨seedMask, hseedMask, decoded⟩ := Option.bind_eq_some_iff.mp decoded
      obtain ⟨dbMask, hdbMask, decoded⟩ := Option.bind_eq_some_iff.mp decoded
      split at decoded
      · next ok =>
        obtain ⟨first, digest⟩ := ok
        obtain ⟨z, hz⟩ := afterOne_iff.mp decoded
        have s1 := Mgf.size_mask hseedMask
        have s2 := Mgf.size_mask hdbMask
        have sizeSeed : (em.extract 1 (hash.outputSize + 1)).size = hash.outputSize := by rw [ByteArray.size_extract]; omega
        have sizeDb : (em.extract (hash.outputSize + 1) em.size).size = em.size - hash.outputSize - 1 := by rw [ByteArray.size_extract]; omega
        generalize hs : em.extract 1 (hash.outputSize + 1) = maskedSeed at *
        generalize hd : em.extract (hash.outputSize + 1) em.size = maskedDb at *
        have dbSize : (xor maskedDb dbMask).size = em.size - hash.outputSize - 1 := by rw [size_xor, sizeDb, s2, Nat.min_self]
        have restSize : ((xor maskedDb dbMask).extract hash.outputSize (xor maskedDb dbMask).size).size = em.size - 2 * hash.outputSize - 1 := by
          rw [ByteArray.size_extract, dbSize]; omega
        rw [hz, (db_spec z message).1] at restSize
        -- DB is the digest, the zeros, 0x01 and the message again.
        have db : hash.digest label ++ (zeros (em.size - message.size - 2 * hash.outputSize - 2) ++ ByteArray.empty.push 1 ++ message) =
            xor maskedDb dbMask := by
          rw [show em.size - message.size - 2 * hash.outputSize - 2 = z by omega, ← hz, ← digest, ByteArray.extract_append_extract,
            Nat.min_eq_left (Nat.zero_le _), Nat.max_eq_right (by omega), ByteArray.extract_zero_size]
        refine ⟨xor maskedSeed seedMask, ?_⟩
        unfold oaepEncode
        dsimp only
        rw [ite_eq_left ⟨by omega, by rw [size_xor, sizeSeed, s1, Nat.min_self]⟩, hdbMask, Option.bind_some, db,
          xor_xor_self (by omega), hseedMask, Option.bind_some, xor_xor_self (by omega), Option.some.injEq]
        -- The three parts are EM.
        have front : ByteArray.empty.push 0 = em.extract 0 1 := by
          refine ext_get! (by rw [ByteArray.size_push, ByteArray.size_empty, ByteArray.size_extract]; omega) fun i hi => ?_
          have : i = 0 := by simpa using hi
          subst this
          rw [get!_extract (by rw [ByteArray.size_extract]; omega), first]; rfl
        rw [front, ← hs, ← hd, ByteArray.extract_append_extract, Nat.min_eq_left (Nat.zero_le _), Nat.max_eq_right (by omega),
          ByteArray.extract_append_extract, Nat.min_eq_left (Nat.zero_le _), Nat.max_eq_right (by omega), ByteArray.extract_zero_size]
      · simp at decoded
    · simp at decoded
  · intro ⟨seed, encoded⟩
    unfold oaepEncode at encoded
    dsimp only at encoded
    split at encoded
    · next room =>
      obtain ⟨room, seedSize⟩ := room
      obtain ⟨dbMask, hdbMask, encoded⟩ := Option.bind_eq_some_iff.mp encoded
      obtain ⟨seedMask, hseedMask, encoded⟩ := Option.bind_eq_some_iff.mp encoded
      rw [Option.some.injEq] at encoded
      have s1 := Mgf.size_mask hseedMask
      have s2 := Mgf.size_mask hdbMask
      have restSize := (db_spec (em.size - message.size - 2 * hash.outputSize - 2) message).1
      generalize hrest : zeros (em.size - message.size - 2 * hash.outputSize - 2) ++ ByteArray.empty.push 1 ++ message = rest at *
      have dbSize : (hash.digest label ++ rest).size = em.size - hash.outputSize - 1 := by
        rw [ByteArray.size_append, hash.size_digest]; omega
      have parts := three_parts (a := ByteArray.empty.push 0) (b := xor seed seedMask) (c := xor (hash.digest label ++ rest) dbMask)
        (i := 1) (j := hash.outputSize) rfl (by rw [size_xor, seedSize, s1, Nat.min_self])
      rw [encoded, Nat.add_comm 1] at parts
      have first : em.get! 0 = 0 := by
        rw [← encoded, get!_append_left (by simp; omega), get!_append_left (by simp)]; rfl
      unfold oaepDecode
      dsimp only
      rw [ite_eq_left (by omega), parts.1, parts.2, hseedMask, Option.bind_some, xor_xor_self (by omega), hdbMask, Option.bind_some,
        xor_xor_self (by omega), ite_eq_left ⟨first, ByteArray.extract_append_eq_left (hash.size_digest label).symm⟩,
        ByteArray.extract_append_eq_right (hash.size_digest label).symm (by rw [ByteArray.size_append])]
      exact afterOne_iff.mpr ⟨_, hrest.symm⟩
    · simp at encoded

theorem size_oaepEncode {hash : Hash} {mgf : Mgf} {message label seed em : ByteArray} {k : Nat}
    (h : oaepEncode hash mgf message label seed k = some em) : em.size = k ∧ em.get! 0 = 0 ∧ 0 < em.size := by
  unfold oaepEncode at h
  dsimp only at h
  split at h
  · next room =>
    obtain ⟨dbMask, hdbMask, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨seedMask, hseedMask, h⟩ := Option.bind_eq_some_iff.mp h
    rw [Option.some.injEq] at h
    have s1 := Mgf.size_mask hseedMask
    have s2 := Mgf.size_mask hdbMask
    have size : em.size = k := by
      rw [← h]
      simp only [ByteArray.size_append, ByteArray.size_push, ByteArray.size_empty, size_xor, hash.size_digest, size_zeros]
      omega
    refine ⟨size, ?_, by omega⟩
    rw [← h, get!_append_left (by simp; omega), get!_append_left (by simp)]; rfl
  · simp at h

/-- **RSAES-OAEP encrypts every message for which the modulus has room** (7.1.1, step 1.b), with a seed as long as a digest, where
the mask generation function reaches, for the keys that `ofPrimes` makes of two primes (spec 063 FR14). -/
theorem oaepEncrypt_isSome {p q e d : Nat} {k : PublicKey} {key : PrivateKey} (hp : Prime p) (hq : Prime q)
    (h : ofPrimes p q e = some (k, d, key)) (hash : Hash) (mgf : Mgf) (message label seed : ByteArray) :
    (oaepEncrypt k hash mgf message label seed).isSome ↔
      (message.size + 2 * hash.outputSize + 2 ≤ byteLength k.n ∧ seed.size = hash.outputSize) ∧
        mgf.Reaches (byteLength k.n - hash.outputSize - 1) ∧ mgf.Reaches hash.outputSize := by
  unfold oaepEncrypt
  constructor
  · intro encrypted
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp encrypted
    obtain ⟨em, encoded, _⟩ := Option.bind_eq_some_iff.mp hc
    unfold oaepEncode at encoded
    dsimp only at encoded
    split at encoded
    · next room =>
      obtain ⟨dbMask, hdbMask, encoded⟩ := Option.bind_eq_some_iff.mp encoded
      obtain ⟨seedMask, hseedMask, _⟩ := Option.bind_eq_some_iff.mp encoded
      exact ⟨room, Mgf.mask_isSome.mp (Option.isSome_iff_exists.mpr ⟨_, hdbMask⟩), Mgf.mask_isSome.mp (Option.isSome_iff_exists.mpr ⟨_, hseedMask⟩)⟩
    · simp at encoded
  · intro ⟨room, r1, r2⟩
    have some' : ∃ em, oaepEncode hash mgf message label seed (byteLength k.n) = some em := by
      unfold oaepEncode
      dsimp only
      rw [ite_eq_left room]
      obtain ⟨dbMask, hdbMask⟩ := Option.isSome_iff_exists.mp ((Mgf.mask_isSome (seed := seed)).mpr r1)
      rw [hdbMask, Option.bind_some]
      obtain ⟨seedMask, hseedMask⟩ := Option.isSome_iff_exists.mp ((Mgf.mask_isSome (mgf := mgf) (seed := xor (hash.digest label ++
        (zeros (byteLength k.n - message.size - 2 * hash.outputSize - 2) ++ ByteArray.empty.push 1 ++ message)) dbMask)).mpr r2)
      rw [hseedMask, Option.bind_some]
      exact ⟨_, rfl⟩
    obtain ⟨em, encoded⟩ := some'
    obtain ⟨size, first, pos⟩ := size_oaepEncode encoded
    rw [encoded, Option.bind_some]
    exact encrypts hp hq h size pos first

/-- **RSAES-OAEP decrypts exactly what it encrypts**: a ciphertext decrypts to a message exactly when encryption gives it for that
message with some seed, for the same keys (7.1; spec 063 FR14). -/
theorem oaepDecrypt_iff {p q e d : Nat} {k : PublicKey} {key : PrivateKey} (hp : Prime p) (hq : Prime q)
    (h : ofPrimes p q e = some (k, d, key)) (hash : Hash) (mgf : Mgf) (ciphertext label message : ByteArray) :
    oaepDecrypt key hash mgf ciphertext label = some message ↔
      ∃ seed, oaepEncrypt k hash mgf message label seed = some ciphertext := by
  unfold oaepDecrypt oaepEncrypt
  rw [modulus_ofPrimes h]
  constructor
  · intro decrypted
    split at decrypted
    · next size =>
      obtain ⟨m, hm, decrypted⟩ := Option.bind_eq_some_iff.mp decrypted
      obtain ⟨em, hem, decoded⟩ := Option.bind_eq_some_iff.mp decrypted
      obtain ⟨seed, encoded⟩ := oaepDecode_iff.mp decoded
      rw [(i2osp_spec hem).1] at encoded
      refine ⟨seed, ?_⟩
      rw [encoded, Option.bind_some]
      exact opens_private_unique hp hq h size (by rw [hm, Option.bind_some]; exact hem)
    · simp at decrypted
  · intro ⟨seed, encrypted⟩
    obtain ⟨em, encoded, encrypted⟩ := Option.bind_eq_some_iff.mp encrypted
    obtain ⟨size, opened⟩ := opens_private hp hq h encrypted
    have emSize := (size_oaepEncode encoded).1
    rw [emSize] at opened
    obtain ⟨m, hm, hem⟩ := Option.bind_eq_some_iff.mp opened
    rw [ite_eq_left size, hm, Option.bind_some, hem, Option.bind_some]
    exact oaepDecode_iff.mpr ⟨seed, by rw [emSize]; exact encoded⟩

/-! ## EME-PKCS1-v1_5 -/

theorem atZero_go (x : ByteArray) (n i : Nat) (ps m : ByteArray) (h : i + n = x.size) :
    atZero.go x n i = some (ps, m) ↔
      ∃ z, i ≤ z ∧ z < x.size ∧ (∀ j, i ≤ j → j < z → x.get! j ≠ 0) ∧ x.get! z = 0 ∧ x.extract 0 z = ps ∧ x.extract (z + 1) x.size = m := by
  induction n generalizing i with
  | zero =>
    simp only [atZero.go]
    exact ⟨fun h => by simp at h, fun ⟨z, le, lt, _⟩ => by omega⟩
  | succ n ih =>
    rw [atZero.go]
    split
    · next zero =>
      constructor
      · intro same
        simp only [Option.some.injEq, Prod.mk.injEq] at same
        exact ⟨i, Nat.le_refl _, by omega, fun j a b => by omega, zero, same.1, same.2⟩
      · intro ⟨z, le, lt, other, _, front, rest⟩
        rcases Nat.eq_or_lt_of_le le with eq | gt
        · rw [eq, front, rest]
        · exact absurd zero (other i (Nat.le_refl _) gt)
    · next nonzero =>
      rw [ih (i + 1) (by omega)]
      constructor
      · intro ⟨z, le, lt, other, zero, front, rest⟩
        refine ⟨z, by omega, lt, fun j a b => ?_, zero, front, rest⟩
        rcases Nat.eq_or_lt_of_le a with eq | gt
        · rw [← eq]; exact nonzero
        · exact other j gt b
      · intro ⟨z, le, lt, other, zero, front, rest⟩
        rcases Nat.eq_or_lt_of_le le with eq | gt
        · rw [← eq] at zero; exact absurd zero nonzero
        · exact ⟨z, gt, lt, fun j a b => other j (by omega) b, zero, front, rest⟩

/-- `atZero` reads exactly the strings of some bytes that are not 0, a byte 0 and the rest. -/
theorem atZero_iff {x ps m : ByteArray} :
    atZero x = some (ps, m) ↔ x = ps ++ ByteArray.empty.push 0 ++ m ∧ ∀ i < ps.size, ps.get! i ≠ 0 := by
  rw [atZero, atZero_go x x.size 0 ps m (by omega)]
  constructor
  · intro ⟨z, _, lt, other, zero, front, rest⟩
    have size : ps.size = z := by rw [← front, ByteArray.size_extract]; omega
    have middle : x.extract z (z + 1) = ByteArray.empty.push 0 := by
      refine ext_get! (by rw [ByteArray.size_push, ByteArray.size_empty, ByteArray.size_extract]; omega) fun i hi => ?_
      rw [ByteArray.size_extract] at hi
      have : i = 0 := by omega
      subst this
      rw [get!_extract (by rw [ByteArray.size_extract]; omega), Nat.add_zero, zero]; rfl
    refine ⟨?_, fun i hi => ?_⟩
    · rw [← front, ← rest, ← middle, ByteArray.extract_append_extract, Nat.min_eq_left (Nat.zero_le _), Nat.max_eq_right (by omega),
        ByteArray.extract_append_extract, Nat.min_eq_left (Nat.zero_le _), Nat.max_eq_right (by omega), ByteArray.extract_zero_size]
    · rw [← front, get!_extract (by rw [ByteArray.size_extract]; omega), Nat.zero_add]
      exact other i (Nat.zero_le _) (by omega)
  · intro ⟨hx, other⟩
    have parts := three_parts (a := ps) (b := ByteArray.empty.push 0) (c := m) (i := ps.size) (j := 1) rfl rfl
    have size : x.size = ps.size + 1 + m.size := by rw [hx]; simp
    rw [← hx] at parts
    refine ⟨ps.size, Nat.zero_le _, by omega, fun j _ hj => ?_, ?_, ?_, parts.2⟩
    · rw [hx, get!_append_left (by simp; omega), get!_append_left hj]; exact other j hj
    · have := get!_append_right (a := ps) (b := ByteArray.empty.push 0) (i := 0) (by simp)
      rw [Nat.add_zero] at this
      rw [hx, get!_append_left (by simp), this]; rfl
    · rw [hx, ByteArray.append_assoc]; exact ByteArray.extract_append_eq_left rfl

/-- **EME-PKCS1-v1_5 decodes exactly what it encodes**: a string decodes to a message exactly when it is the message's encoding
with some padding. -/
theorem pkcs1Unpad_iff {em message : ByteArray} : pkcs1Unpad em = some message ↔ ∃ ps, pkcs1Pad message ps em.size = some em := by
  constructor
  · intro decoded
    obtain ⟨⟨ps, m⟩, found, decoded⟩ := Option.bind_eq_some_iff.mp decoded
    dsimp only at decoded
    split at decoded
    · next ok =>
      obtain ⟨zero, two, eight⟩ := ok
      simp only [Option.some.injEq] at decoded
      subst decoded
      obtain ⟨hx, other⟩ := atZero_iff.mp found
      have size : (em.extract 2 em.size).size = ps.size + 1 + m.size := by rw [hx]; simp
      rw [ByteArray.size_extract] at size
      refine ⟨ps, ?_⟩
      unfold pkcs1Pad
      rw [ite_eq_left ⟨by omega, by omega, other⟩, ← hx, Option.some.injEq]
      have front : (ByteArray.empty.push 0).push 2 = em.extract 0 2 := by
        refine ext_get! (by simp only [ByteArray.size_push, ByteArray.size_empty, ByteArray.size_extract]; omega) fun i hi => ?_
        simp only [ByteArray.size_push, ByteArray.size_empty] at hi
        rw [get!_extract (by rw [ByteArray.size_extract]; omega), Nat.zero_add]
        rcases (by omega : i = 0 ∨ i = 1) with eq | eq <;> subst eq
        · rw [zero]; rfl
        · rw [two]; rfl
      rw [front, ByteArray.extract_append_extract, Nat.min_eq_left (Nat.zero_le _), Nat.max_eq_right (by omega), ByteArray.extract_zero_size]
    · simp at decoded
  · intro ⟨ps, encoded⟩
    unfold pkcs1Pad at encoded
    split at encoded
    · next room =>
      obtain ⟨room, size, other⟩ := room
      rw [Option.some.injEq] at encoded
      have rest : em.extract 2 em.size = ps ++ ByteArray.empty.push 0 ++ message := by
        rw [← encoded]; exact ByteArray.extract_append_eq_right rfl (by rw [ByteArray.size_append])
      unfold pkcs1Unpad
      rw [rest, atZero_iff.mpr ⟨rfl, other⟩, Option.bind_some]
      dsimp only
      refine ite_eq_left ⟨?_, ?_, by omega⟩
      · rw [← encoded, get!_append_left (by simp)]; rfl
      · rw [← encoded, get!_append_left (by simp)]; rfl
    · simp at encoded

theorem size_pkcs1Pad {message ps em : ByteArray} {k : Nat} (h : pkcs1Pad message ps k = some em) :
    em.size = k ∧ em.get! 0 = 0 ∧ 11 ≤ em.size := by
  unfold pkcs1Pad at h
  split at h
  · next room =>
    rw [Option.some.injEq] at h
    have size : em.size = k := by
      rw [← h]; simp only [ByteArray.size_append, ByteArray.size_push, ByteArray.size_empty]; omega
    refine ⟨size, ?_, by omega⟩
    rw [← h, get!_append_left (by simp)]; rfl
  · simp at h

/-- **RSAES-PKCS1-v1_5 encrypts every message for which the modulus has room** (7.2.1, step 1), with a padding of the length that
is left and without a byte 0, for the keys that `ofPrimes` makes of two primes (spec 063 FR14). -/
theorem pkcs1Encrypt_isSome {p q e d : Nat} {k : PublicKey} {key : PrivateKey} (hp : Prime p) (hq : Prime q)
    (h : ofPrimes p q e = some (k, d, key)) (message ps : ByteArray) :
    (pkcs1Encrypt k message ps).isSome ↔
      message.size + 11 ≤ byteLength k.n ∧ ps.size = byteLength k.n - message.size - 3 ∧ ∀ i < ps.size, ps.get! i ≠ 0 := by
  unfold pkcs1Encrypt
  constructor
  · intro encrypted
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp encrypted
    obtain ⟨em, encoded, _⟩ := Option.bind_eq_some_iff.mp hc
    unfold pkcs1Pad at encoded
    split at encoded
    · assumption
    · simp at encoded
  · intro room
    have some' : ∃ em, pkcs1Pad message ps (byteLength k.n) = some em := ⟨_, ite_eq_left room⟩
    obtain ⟨em, encoded⟩ := some'
    obtain ⟨size, first, eleven⟩ := size_pkcs1Pad encoded
    rw [encoded, Option.bind_some]
    exact encrypts hp hq h size (by omega) first

/-- **RSAES-PKCS1-v1_5 decrypts exactly what it encrypts**: a ciphertext decrypts to a message exactly when encryption gives it
for that message with some padding, for the same keys (7.2; spec 063 FR14). -/
theorem pkcs1Decrypt_iff {p q e d : Nat} {k : PublicKey} {key : PrivateKey} (hp : Prime p) (hq : Prime q)
    (h : ofPrimes p q e = some (k, d, key)) (ciphertext message : ByteArray) :
    pkcs1Decrypt key ciphertext = some message ↔ ∃ ps, pkcs1Encrypt k message ps = some ciphertext := by
  unfold pkcs1Decrypt pkcs1Encrypt
  rw [modulus_ofPrimes h]
  constructor
  · intro decrypted
    split at decrypted
    · next room =>
      obtain ⟨m, hm, decrypted⟩ := Option.bind_eq_some_iff.mp decrypted
      obtain ⟨em, hem, decoded⟩ := Option.bind_eq_some_iff.mp decrypted
      obtain ⟨ps, encoded⟩ := pkcs1Unpad_iff.mp decoded
      rw [(i2osp_spec hem).1] at encoded
      refine ⟨ps, ?_⟩
      rw [encoded, Option.bind_some]
      exact opens_private_unique hp hq h room.1 (by rw [hm, Option.bind_some]; exact hem)
    · simp at decrypted
  · intro ⟨ps, encrypted⟩
    obtain ⟨em, encoded, encrypted⟩ := Option.bind_eq_some_iff.mp encrypted
    obtain ⟨size, opened⟩ := opens_private hp hq h encrypted
    obtain ⟨emSize, _, eleven⟩ := size_pkcs1Pad encoded
    rw [emSize] at opened eleven
    obtain ⟨m, hm, hem⟩ := Option.bind_eq_some_iff.mp opened
    rw [ite_eq_left ⟨size, eleven⟩, hm, Option.bind_some, hem, Option.bind_some]
    exact pkcs1Unpad_iff.mpr ⟨ps, by rw [emSize]; exact encoded⟩

/-! ## Whether a ciphertext is one that some random value gives -/

/-- What `isOaepCiphertext` answers is whether some seed gives the ciphertext (spec 063 FR14). -/
theorem isOaepCiphertext_iff {p q e d : Nat} {k : PublicKey} {key : PrivateKey} (hp : Prime p) (hq : Prime q)
    (h : ofPrimes p q e = some (k, d, key)) (hash : Hash) (mgf : Mgf) (message label ciphertext : ByteArray) :
    isOaepCiphertext key hash mgf message label ciphertext = true ↔
      ∃ seed, oaepEncrypt k hash mgf message label seed = some ciphertext := by
  rw [← oaepDecrypt_iff hp hq h, isOaepCiphertext, beq_iff_eq]

/-- What `isPkcs1Ciphertext` answers is whether some padding gives the ciphertext (spec 063 FR14). -/
theorem isPkcs1Ciphertext_iff {p q e d : Nat} {k : PublicKey} {key : PrivateKey} (hp : Prime p) (hq : Prime q)
    (h : ofPrimes p q e = some (k, d, key)) (message ciphertext : ByteArray) :
    isPkcs1Ciphertext key message ciphertext = true ↔ ∃ ps, pkcs1Encrypt k message ps = some ciphertext := by
  rw [← pkcs1Decrypt_iff hp hq h, isPkcs1Ciphertext, beq_iff_eq]

end Crypto.Rsa
