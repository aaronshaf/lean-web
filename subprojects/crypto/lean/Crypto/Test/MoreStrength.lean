import Crypto.Cipher.Aes
import Crypto.Cipher.ChaCha20
import Crypto.Curve.AssocProof
import Crypto.Curve.Ecdsa
import Crypto.Curve.EcdsaProof
import Crypto.Curve.Ed25519
import Crypto.Curve.Order.P256
import Crypto.Curve.Encoding
import Crypto.Curve.Nist
import Crypto.Number.Field
import Crypto.Number.Pocklington
import Crypto.Number.Primes
import Crypto.Test.Aes

/-!
# What the remaining FR5 theorems refuse

As `Test/Strength.lean` does for RSA and Ed25519 decoding (spec 005 FR13): what each theorem says is a predicate of an
implementation, which ours satisfies, and a wrong one is shown not to.
-/

namespace Crypto.Test.MoreStrength

open Crypto Crypto.Curves

/-! ## AES -/

/-- What `Aes.invCipher_cipher` says of an inverse cipher: with the round keys reversed, it undoes the cipher. -/
def UndoesCipher (invCipher' : List Aes.State → Aes.State → Aes.State) : Prop :=
  ∀ keys s, invCipher' keys.reverse (Aes.cipher keys s) = s

/-- spec 063 FR5: ours does. -/
theorem undoes_cipher_spec : UndoesCipher Aes.invCipher := fun keys s => Aes.invCipher_cipher keys s

/-- The round keys of Appendix B, and the block there. -/
def aes128Keys : List Aes.State := Aes.expandKey (ofNatBE 16 0x2b7e151628aed2a6abf7158809cf4f3c) 10
def aes128Plain : Aes.State := Aes.State.ofBlock (Crypto.Test.Aes.block 0x3243f6a8885a308d313198a2e0370734)

set_option maxRecDepth 100000 in
/-- Appendix B's block is changed by the cipher. -/
theorem aes128_cipher_changes : Aes.cipher aes128Keys aes128Plain ≠ aes128Plain := by decide +kernel

/-- spec 063 FR5: an inverse that changes nothing is refused. -/
theorem doing_nothing_to_cipher_is_refused : ¬ UndoesCipher (fun _ s => s) := fun h =>
  absurd (h aes128Keys aes128Plain) aes128_cipher_changes

/-! ## ChaCha20 -/

/-- What `ChaCha20.apply_apply` says of encryption: it undoes itself on what it gives. -/
def UndoesItself (encrypt : ByteArray → Nat → ByteArray → ByteArray → Option ByteArray) : Prop :=
  ∀ {key counter nonce text result}, encrypt key counter nonce text = some result →
    encrypt key counter nonce result = some text

/-- spec 063 FR5: ours does. -/
theorem undoes_itself_spec : UndoesItself ChaCha20.apply := ChaCha20.apply_apply

/-- Three bytes 01 02 03. -/
def chachaText : ByteArray := tabulate 3 fun i => (i + 1).toUInt8

/-- spec 063 FR5: encryption that appends a byte is refused: the second time appends again. -/
theorem appending_is_refused : ¬ UndoesItself (fun _ _ _ text => some (text.push 42)) := fun h => by
  have enc := h (key := .empty) (counter := 0) (nonce := .empty) (text := chachaText) (result := chachaText.push 42) rfl
  exact absurd enc (by decide +kernel)

/-! ## Ed25519 points -/

/-- Bytes decode to a point exactly when they are its encoding. -/
def DecodesEd (decode : ByteArray → Option Ed25519.Point) : Prop :=
  ∀ P bytes, Ed25519.encode P = bytes ↔ decode bytes = some P

/-- spec 063 FR5: `Ed25519.decode_encode` does (RFC 8032, 5.1.3). -/
theorem decodes_ed_spec : DecodesEd Ed25519.decode := fun _ _ => Ed25519.encode_eq_iff

/-- spec 063 FR5: a decoder that gives no point is refused. -/
theorem decoding_nothing_ed_is_refused : ¬ DecodesEd (fun _ => none) := fun h => by
  have := (h Ed25519.Point.zero _).mp rfl
  simp at this

set_option maxRecDepth 100000 in
/-- spec 063 FR5: and so is the lenient one, which gives the neutral element for y = p + 1 too. -/
theorem decoding_leniently_ed_is_refused : ¬ DecodesEd Ed25519.decodeLenient := fun h => by
  have := (h Ed25519.Point.zero (ofNatLE 32 (Ed25519.p + 1))).mpr (by decide +kernel)
  exact absurd this (by decide +kernel)

/-! ## Points of NIST curves -/

/-- What `Point.decode_encode` says of decoding: each encoding gives its point, compressed or not. -/
def DecodesPoint (decode : ByteArray → Option (Point P256)) : Prop :=
  ∀ (compressed : Bool) (P : Point P256), decode (Point.encode compressed P) = some P

/-- spec 063 FR5: ours does (SEC 1, 2.3.3 and 2.3.4). -/
theorem decodes_point_spec : DecodesPoint Point.decode := fun compressed P => Point.decode_encode compressed P

/-- spec 063 FR5: a decoder that gives no point is refused. -/
theorem decoding_nothing_point_is_refused : ¬ DecodesPoint (fun _ => none) := fun h => by
  have := h false .infinity
  simp at this

/-! ## ECDSA -/

/-- What `Ecdsa.verify_sign` says of verification: with the public key of a private key, it accepts every signature that signing
gives, for every hash function, message and number k. -/
def VerifiesEcdsa (V : (c : Curve) → Hash → Point c → ByteArray → Nat → Nat → Bool) : Prop :=
  ∀ {c : Curve} [IsPrime c.n] (_hassoc : ∀ P Q R : Point c, P + Q + R = P + (Q + R))
    (_order : (Point.base c).mul c.n = .infinity) {hash : Hash} {d k : Nat} {q : Point c} {message : ByteArray}
    {r s : Nat}, c.publicKey d = some q → Ecdsa.sign c hash d k message = some (r, s) → V c hash q message r s = true

/-- spec 063 FR5: ours does. -/
theorem verifies_ecdsa_spec : VerifiesEcdsa Ecdsa.verify := by
  rintro c _ hassoc order hash d k q message r s pubkey signed
  exact Ecdsa.verify_sign hassoc order pubkey signed

set_option maxRecDepth 100000 in
theorem ecdsa_signed : Ecdsa.sign P256 .sha256 1 1 .empty = some
    (48439561293906451759052585252797914202762949526041747995844080717082404635286,
      35634808333104300025890350625971663462565894950104022646801218657129557677466) := by decide +kernel

set_option maxRecDepth 100000 in
theorem ecdsa_key : (P256.publicKey 1).isSome := by decide +kernel

/-- spec 063 FR5: a verification that accepts nothing is refused. -/
theorem accepting_no_ecdsa_is_refused : ¬ VerifiesEcdsa (fun _ _ _ _ _ _ => false) := fun h => by
  obtain ⟨q, key⟩ := Option.isSome_iff_exists.mp ecdsa_key
  have refused := h (Point.add_assoc (by decide +kernel)) P256.order (hash := .sha256) (d := 1) (k := 1) (q := q)
    (message := .empty) key ecdsa_signed
  exact Bool.false_ne_true refused

/-! ## Pocklington's criterion -/

/-- What `Prime.pocklington` says of a certificate check: what it accepts is prime. -/
def Certifies (check : List Nat → Certificate → Bool) : Prop :=
  ∀ {known : List Nat} (_h : ∀ q ∈ known, Prime q) (c : Certificate), check known c = true → Prime c.n

/-- spec 063 FR5: ours does. -/
theorem certifies_spec : Certifies Certificate.check := fun h c hc => Prime.pocklington h c (by simpa using hc)

/-- spec 063 FR5: a check that accepts everything is refused: it would make 15 prime. -/
theorem accepting_every_certificate_is_refused : ¬ Certifies (fun _ _ => true) := fun cert => by
  have := cert (known := []) (fun _ hq => nomatch hq) ⟨15, [⟨7, 1, 4⟩]⟩ rfl
  have not : ¬ Prime 15 := fun h => by
    rcases h.eq_one_or_self 3 (by decide) with h1 | h3 <;> omega
  exact absurd this not

/-! ## Inverses modulo a prime -/

instance : IsPrime 7 := ⟨Primes.prime_of_certified (by decide)⟩

/-- What `Field.mul_inv` says of an inverse: each non-zero element times it is 1. -/
def Inverts (inv : Field 7 → Field 7) : Prop := ∀ {a}, a ≠ 0 → a * inv a = 1

/-- spec 063 FR5: ours does. -/
theorem inverts_spec : Inverts (·⁻¹) := fun h => Field.mul_inv h

/-- spec 063 FR5: an inverse that is always 1 is refused: 2 · 1 is not 1 modulo 7. -/
theorem always_one_is_refused : ¬ Inverts (fun _ => 1) := fun h => absurd (h (a := 2) (by decide)) (by decide +kernel)

end Crypto.Test.MoreStrength