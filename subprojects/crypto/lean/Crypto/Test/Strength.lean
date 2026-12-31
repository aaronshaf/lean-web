import Crypto.Curve.Ed25519
import Crypto.Rsa.Encryption
import Crypto.Test.RsaOaep

/-!
# What the theorems refuse

A theorem can be true and say too little: that verification accepts what signing gives holds of a verifier that accepts
everything. So each statement here is a predicate of the functions that it is about, which ours satisfy, and a wrong
implementation is shown not to (spec 005 FR13).
-/

namespace Crypto.Test.Strength

open Crypto Crypto.Rsa Crypto.Test.Rsa

/-- The key of `Test/Rsa.lean` is one, as it comes from two primes. -/
theorem made_spec : Belongs pub key := by
  have made_ : ofPrimes Test.Rsa.p Test.Rsa.q 65537 = some (pub, made.2.1, key) := by
    have := rsa_key_limits.1
    unfold pub key made
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp this
    rw [hx, Option.getD_some]
  exact (ofPrimes_belongs Primes.p25519 Primes.l25519 made_).1

/-- A key with four primes, 5, 11, 17 and 23, and e = 3. -/
def fourPub : PublicKey := ⟨21505, 3⟩
def fourKey : PrivateKey := .crt 5 11 3 7 1 [(17, 11, 13), (23, 15, 20)]

theorem four_spec : Belongs fourPub fourKey := by
  have prime {n : Nat} (h : n ∈ Primes.certificates.map Certificate.n) : Prime n := Primes.prime_of_certified h
  refine ⟨by decide +kernel, ⟨prime (by decide +kernel), ?_⟩, ⟨prime (by decide +kernel), ?_⟩, ?_, ⟨prime (by decide +kernel), ?_⟩, ?_,
    ⟨prime (by decide +kernel), ?_⟩, ?_, trivial⟩ <;> decide +kernel

/-! ## RSA's primitives -/

/-- Each of the two primitives undoes the other on every number below n, and the one with the public key is m^e modulo n. -/
def Inverse (encrypt : PublicKey → Nat → Option Nat) (decrypt : PrivateKey → Nat → Option Nat) : Prop :=
  ∀ {k : PublicKey} {key : PrivateKey}, Belongs k key → ∀ m < k.n,
    encrypt k m = some (m ^ k.e % k.n) ∧ (encrypt k m).bind (decrypt key) = some m ∧ (decrypt key m).bind (encrypt k) = some m

/-- spec 063 FR5: RSAEP and RSADP are inverses of each other, with either form of the private key. -/
theorem primitives_inverse : Inverse ep dp := fun h m hm => by
  refine ⟨?_, dp_ep h hm, ep_dp h hm⟩
  simp only [ep, hm, ite_true, Nat.powMod_def]

/-- A power as the kernel computes it, step by step modulo n. -/
theorem powMod_of {m e n : Nat} (h : some m = some (m ^ e % n)) : m = Nat.powMod m e n := by
  rw [Nat.powMod_def]; exact Option.some.inj h

theorem bytes_powMod_of {em : ByteArray} {length e n : Nat} (h : some em = some (ofNatBE length (os2ip em ^ e % n))) :
    em = ofNatBE length (Nat.powMod (os2ip em) e n) := by
  rw [Nat.powMod_def]; exact Option.some.inj h

/-- spec 063 FR5: primitives that change nothing undo each other too, and are refused: 2^65537 is not 2 modulo n. -/
theorem doing_nothing_is_refused : ¬ Inverse (fun _ m => some m) (fun _ m => some m) := fun h => by
  have hk := made_spec
  exact absurd (powMod_of (h hk 2 (by decide +kernel)).1) (by decide +kernel)

/-- RSADP with the primes after the second one from the wrong place: R stays p q, where step 2.b.v makes it the product of all the primes
before (5.1.2). It is right for keys with two and with three primes, the only ones that the suites have. -/
def forgetting (key : PrivateKey) (c : Nat) : Option Nat :=
  let rest := fun (R m : Nat) (others : List (Nat × Nat × Nat)) =>
    others.foldl (fun m (r, d, t) => m + R * (((Nat.powMod c d r + r - m % r) * t) % r)) m
  match key with
  | .exponent _ _ => dp key c
  | .crt p q dP dQ qInv others =>
    let m2 := Nat.powMod c dQ q
    some (rest (p * q) (m2 + q * (((Nat.powMod c dP p + p - m2 % p) * qInv) % p)) others)

/-- spec 063 FR5: that is refused, by a key with four primes. No vector showed it: a change of the code, made to test the theorems, did. -/
theorem forgetting_the_product_is_refused : ¬ Inverse ep forgetting := fun h =>
  absurd (h four_spec 1000 (by decide +kernel)).2.1 (by decide +kernel)

/-! ## Signatures -/

/-- What `pkcs1Sign_isSome`, `pkcs1Verify_iff` and `opens` say of signing and verifying: signing gives a signature exactly when
the modulus has room; it opens with the public key to the encoded message; and verification accepts it and no other. -/
def Pkcs1 (sign : PrivateKey → DigestAlgorithm → ByteArray → Option ByteArray)
    (verify : PublicKey → DigestAlgorithm → ByteArray → ByteArray → Bool) : Prop :=
  ∀ {k : PublicKey} {key : PrivateKey}, Belongs k key →
    ∀ (algorithm : DigestAlgorithm) (message : ByteArray),
      ((sign key algorithm message).isSome ↔ (digestInfo algorithm message).size + 11 ≤ byteLength k.n) ∧
      ∀ signature, (sign key algorithm message = some signature → signature.size = byteLength k.n ∧
          pkcs1Encode algorithm message (byteLength k.n) = some (ofNatBE (byteLength k.n) (os2ip signature ^ k.e % k.n))) ∧
        (verify k algorithm message signature = true ↔ sign key algorithm message = some signature)

/-- spec 063 FR5: ours do. -/
theorem pkcs1_spec : Pkcs1 pkcs1Sign pkcs1Verify := fun {k key} h algorithm message => by
  refine ⟨pkcs1Sign_isSome h algorithm message, fun signature => ⟨fun signed => ?_, pkcs1Verify_iff h algorithm message signature⟩⟩
  change pkcs1Sign key algorithm message = some signature at signed
  unfold pkcs1Sign at signed
  rw [h.modulus] at signed
  obtain ⟨em, encoded, signed⟩ := Option.bind_eq_some_iff.mp signed
  obtain ⟨size, opened⟩ := opens h signed
  refine ⟨size, ?_⟩
  rw [encoded, ← size_pkcs1Encode encoded]
  exact congrArg some (opened_eq opened)

/-- The message 01 02 03 has room for a signature with SHA-256: 51 + 11 bytes in 64. -/
theorem room : (digestInfo .sha256 (bytes 3)).size + 11 ≤ byteLength pub.n := by decide +kernel

/-- spec 063 FR5: a verifier that accepts everything is refused, though it accepts all that signing gives. -/
theorem accepting_everything_is_refused : ¬ Pkcs1 pkcs1Sign (fun _ _ _ _ => true) := fun h => by
  have hk := made_spec
  have empty := (h hk .sha256 (bytes 3)).2 .empty
  have := (empty.1 (empty.2.mp rfl)).1
  exact absurd this (by decide +kernel)

/-- spec 063 FR5: a signer that gives no signature, with a verifier that accepts none, is refused. -/
theorem signing_nothing_is_refused : ¬ Pkcs1 (fun _ _ _ => none) (fun _ _ _ _ => false) := fun h => by
  have hk := made_spec
  have := (h hk .sha256 (bytes 3)).1.mpr room
  simp at this

set_option maxRecDepth 100000 in
/-- spec 063 FR5: a "signature" that is the encoded message, without RSA, is refused, though its verifier accepts exactly that. -/
theorem signing_without_rsa_is_refused :
    ¬ Pkcs1 (fun key algorithm message => pkcs1Encode algorithm message (byteLength key.modulus))
      (fun k algorithm message signature => pkcs1Encode algorithm message (byteLength k.n) == some signature) := fun h => by
  have hk := made_spec
  have modulus : key.modulus = pub.n := hk.modulus
  obtain ⟨em, encoded⟩ := Option.isSome_iff_exists.mp ((h hk .sha256 (bytes 3)).1.mpr room)
  have opened := (((h hk .sha256 (bytes 3)).2 em).1 encoded).2
  change pkcs1Encode .sha256 (bytes 3) (byteLength key.modulus) = some em at encoded
  rw [modulus] at encoded
  rw [encoded] at opened
  have wrong : (pkcs1Encode .sha256 (bytes 3) (byteLength pub.n)).all
      (fun em => em != ofNatBE (byteLength pub.n) (Nat.powMod (os2ip em) pub.e pub.n)) = true := by decide +kernel
  rw [encoded, Option.all_some, ← bytes_powMod_of opened] at wrong
  simp at wrong

/-- What `pssSign_isSome`, `pssVerify_iff` and `opens` say of PSS: signing gives a signature exactly when the modulus has room for
the digest and the salt, and the mask generation function reaches; it opens with the public key to the encoded message; and
verification accepts exactly the signatures that signing gives with some salt of the length that it is told. -/
def Pss (sign : PrivateKey → Hash → Mgf → ByteArray → ByteArray → Option ByteArray)
    (verify : PublicKey → Hash → Mgf → ByteArray → ByteArray → Nat → Bool) : Prop :=
  ∀ {k : PublicKey} {key : PrivateKey}, Belongs k key →
    ∀ (hash : Hash) (mgf : Mgf) (message : ByteArray),
      (∀ salt : ByteArray, (sign key hash mgf message salt).isSome ↔ hash.outputSize + salt.size + 2 ≤ (modBits k.n - 1 + 7) / 8 ∧
        mgf.Reaches ((modBits k.n - 1 + 7) / 8 - hash.outputSize - 1)) ∧
      (∀ salt signature, sign key hash mgf message salt = some signature → signature.size = byteLength k.n ∧
        pssEncode hash mgf message (modBits k.n - 1) salt = some (ofNatBE ((modBits k.n - 1 + 7) / 8) (os2ip signature ^ k.e % k.n))) ∧
      ∀ signature sLen, verify k hash mgf message signature sLen = true ↔
        ∃ salt : ByteArray, salt.size = sLen ∧ sign key hash mgf message salt = some signature

/-- spec 063 FR5: ours do. -/
theorem pss_spec : Pss pssSign pssVerify := fun {k key} h hash mgf message => by
  refine ⟨pssSign_isSome h hash mgf message, fun salt signature signed => ?_, pssVerify_iff h hash mgf message⟩
  unfold pssSign at signed
  rw [h.modulus] at signed
  obtain ⟨em, encoded, signed⟩ := Option.bind_eq_some_iff.mp signed
  obtain ⟨size, opened⟩ := opens h signed
  refine ⟨size, ?_⟩
  rw [encoded, ← (pssOpen_encode encoded).1]
  exact congrArg some (opened_eq opened)

/-- spec 063 FR5: a verifier of PSS that accepts everything is refused. -/
theorem accepting_every_pss_is_refused : ¬ Pss pssSign (fun _ _ _ _ _ _ => true) := fun h => by
  have hk := made_spec
  obtain ⟨_, opens, exact_⟩ := h hk .sha1 (.mgf1 .sha1) (bytes 3)
  obtain ⟨salt, _, signed⟩ := (exact_ .empty 0).mp rfl
  exact absurd (opens salt _ signed).1 (by decide +kernel)

set_option maxRecDepth 100000 in
/-- spec 063 FR5: and so is one that does not look at the length of the salt, which accepts what signing gives with a salt of 42
bytes when it is told 0. -/
theorem ignoring_the_salt_is_refused :
    ¬ Pss pssSign (fun k hash mgf message signature _ => pssVerify k hash mgf message signature 42) := fun h => by
  have hk := made_spec
  obtain ⟨signs, opens, exact_⟩ := h hk .sha1 (.mgf1 .sha1) (bytes 3)
  obtain ⟨signature, signed⟩ := Option.isSome_iff_exists.mp
    ((signs (bytes 42)).mpr ⟨by decide +kernel, by unfold Mgf.Reaches; decide +kernel⟩)
  have accepted := pssVerify_sign hk signed
  rw [show (bytes 42).size = 42 from size_tabulate _ _] at accepted
  obtain ⟨salt, none_, same⟩ := (exact_ signature 0).mp accepted
  -- With a salt of 0 bytes the same signature would be accepted for that length too, and it opens to one salt only.
  have again := pssVerify_sign hk same
  rw [none_] at again
  have refused : (pssSign key .sha1 (.mgf1 .sha1) (bytes 3) (bytes 42)).all
      (fun s => !pssVerify pub .sha1 (.mgf1 .sha1) (bytes 3) s 0) = true := by decide +kernel
  rw [signed, Option.all_some, again] at refused
  simp at refused

/-! ## Encryptions -/

/-- What `oaepDecrypt_iff` says of a decryption with OAEP: it gives a message exactly for the ciphertexts that encryption gives
for it, with some seed. -/
def Oaep (decrypt : PrivateKey → Hash → Mgf → ByteArray → ByteArray → Option ByteArray) : Prop :=
  ∀ {k : PublicKey} {key : PrivateKey}, Belongs k key →
    ∀ (hash : Hash) (mgf : Mgf) (ciphertext label message : ByteArray), decrypt key hash mgf ciphertext label = some message ↔
      ∃ seed, oaepEncrypt k hash mgf message label seed = some ciphertext

/-- spec 063 FR14: ours does. -/
theorem oaep_spec : Oaep oaepDecrypt := oaepDecrypt_iff

set_option maxRecDepth 100000 in
/-- spec 063 FR14: a decryption that does not look at the label is refused, though it decrypts all that encryption gives with its
own. -/
theorem ignoring_the_label_is_refused :
    ¬ Oaep (fun key hash mgf ciphertext _ => oaepDecrypt key hash mgf ciphertext (bytes 3)) := fun h => by
  have hk := made_spec
  have some' : (oaep (bytes 22)).any (fun c => oaepDecrypt key .sha1 (.mgf1 .sha1) c (bytes 3) == some (bytes 22) &&
      oaepDecrypt key .sha1 (.mgf1 .sha1) c (bytes 4) == none) = true := by decide +kernel
  obtain ⟨c, hc⟩ : ∃ c, oaep (bytes 22) = some c := by
    cases found : oaep (bytes 22) with
    | none => rw [found] at some'; simp at some'
    | some c => exact ⟨c, rfl⟩
  rw [hc, Option.any_some, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at some'
  have wrong := (oaepDecrypt_iff hk .sha1 (.mgf1 .sha1) c (bytes 4) (bytes 22)).mpr
    ((h hk .sha1 (.mgf1 .sha1) c (bytes 4) (bytes 22)).mp some'.1)
  rw [some'.2] at wrong
  simp at wrong

/-- What `pkcs1Decrypt_iff` says of a decryption with PKCS #1 v1.5: the same, with some padding. -/
def Pkcs1Encryption (decrypt : PrivateKey → ByteArray → Option ByteArray) : Prop :=
  ∀ {k : PublicKey} {key : PrivateKey}, Belongs k key →
    ∀ ciphertext message : ByteArray, decrypt key ciphertext = some message ↔ ∃ ps, pkcs1Encrypt k message ps = some ciphertext

/-- spec 063 FR14: ours does. -/
theorem pkcs1_encryption_spec : Pkcs1Encryption pkcs1Decrypt := pkcs1Decrypt_iff

/-- A decryption that forgets that the padding has 8 bytes or more. -/
def shortPadding (key : PrivateKey) (ciphertext : ByteArray) : Option ByteArray :=
  (dp key (os2ip ciphertext)).bind fun m => (i2osp m (byteLength key.modulus)).bind fun em =>
    (atZero (em.extract 2 em.size)).bind fun (_, message) => if em[0]! = 0 ∧ em[1]! = 2 then some message else none

/-- The ciphertext of 54 bytes after a padding of 7. -/
def shortPadded : ByteArray :=
  ofNatBE 64 (Nat.powMod (os2ip ((ByteArray.empty.push 0).push 2 ++ (bytes 7 ++ ByteArray.empty.push 0 ++ bytes 54))) 65537 pub.n)

set_option maxRecDepth 100000 in
/-- spec 063 FR14: and it is refused: it decrypts a ciphertext that encryption gives with no padding, since 54 bytes have no room.
-/
theorem short_padding_is_refused : ¬ Pkcs1Encryption shortPadding := fun h => by
  have hk := made_spec
  obtain ⟨ps, encrypted⟩ := (h hk shortPadded (bytes 54)).mp (by decide +kernel)
  have room := (pkcs1Encrypt_isSome hk (bytes 54) ps).mp (Option.isSome_iff_exists.mpr ⟨_, encrypted⟩)
  exact absurd room.1 (by decide +kernel)

/-! ## Decoding points -/

/-- Bytes decode to a point exactly when they are its encoding. -/
def Decodes (decode : ByteArray → Option Ed25519.Point) : Prop := ∀ P bytes, Ed25519.encode P = bytes ↔ decode bytes = some P

/-- spec 063 FR5: `Ed25519.decode` does (RFC 8032, 5.1.3). -/
theorem decode_spec : Decodes Ed25519.decode := fun _ _ => Ed25519.encode_eq_iff

/-- spec 063 FR5: a decoder that gives no point is refused. -/
theorem decoding_nothing_is_refused : ¬ Decodes (fun _ => none) := fun h => by
  have := (h .zero _).mp rfl
  simp at this

set_option maxRecDepth 100000 in
/-- spec 063 FR5: and so is the lenient one, which gives the neutral element for y = p + 1 too. -/
theorem decoding_leniently_is_refused : ¬ Decodes Ed25519.decodeLenient := fun h => by
  have := (h .zero (ofNatLE 32 (Ed25519.p + 1))).mpr (by decide +kernel)
  exact absurd this (by decide +kernel)

end Crypto.Test.Strength
