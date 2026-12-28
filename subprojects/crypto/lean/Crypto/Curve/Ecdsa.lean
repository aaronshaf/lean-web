import Crypto.Curve.Ecdh
import Crypto.Mac.Hmac

/-!
# ECDSA

FIPS 186-5, 6.4: signatures with the curves' groups, and the number `k` that deterministic ECDSA computes (A.3.3). Numbers modulo
n are elements of `Field c.n`, whose inverses do not need n to be known as prime; the theorems about signatures do.
-/

namespace Crypto

instance (c : Curve) : NeZero c.n := ⟨by have := c.one_lt; omega⟩

namespace Ecdsa

/-- How many bits the order has, len(n). -/
def nlen (c : Curve) : Nat := c.n.log2 + 1

/-- The number of the leftmost len(n) bits of a string of bytes, or of all of them when it has fewer (FIPS 186-5, 6.4.1, step 2;
B.2.1). The text says log₂(n) bits, which one of NIST's corrections of FIPS 186-5 reads as len(n) (spec 063 DEC-6). -/
def leftmost (c : Curve) (bytes : ByteArray) : Nat :=
  let length := 8 * bytes.size
  if nlen c ≥ length then toNatBE bytes else toNatBE bytes >>> (length - nlen c)

/-- The integer e of a message's digest (FIPS 186-5, 6.4.1, step 2). -/
def digestNumber (c : Curve) (hash : Hash) (message : ByteArray) : Nat := leftmost c (hash.digest message)

/-- A signature (r, s) of the number `e` of a digest with the private key `d` and the number `k` (FIPS 186-5, 6.4.1, steps 3
to 12). `none` when `d` or `k` is not from 1 to n - 1, or when r or s is 0: the standard draws another k then, and for
deterministic ECDSA it fails (step 11). -/
def signNumber (c : Curve) (e d k : Nat) : Option (Nat × Nat) :=
  if 0 < d ∧ d < c.n ∧ 0 < k ∧ k < c.n then
    match (Point.base c).mul k with
    | .infinity => none
    | .affine x _ _ =>
      let r := x.val % c.n
      let s : Field c.n := (k : Field c.n)⁻¹ * ((e : Field c.n) + (r : Field c.n) * (d : Field c.n))
      if r = 0 ∨ s = 0 then none else some (r, s.val)
  else none

/-- A signature of a message (FIPS 186-5, 6.4.1). -/
def sign (c : Curve) (hash : Hash) (d k : Nat) (message : ByteArray) : Option (Nat × Nat) :=
  signNumber c (digestNumber c hash message) d k

/-- Whether (r, s) is a signature of the number `e` of a digest by the public key Q (FIPS 186-5, 6.4.2, steps 1 and 4 to 9). -/
def verifyNumber (c : Curve) (e : Nat) (q : Point c) (r s : Nat) : Bool :=
  if 0 < r ∧ r < c.n ∧ 0 < s ∧ s < c.n then
    let w := (s : Field c.n)⁻¹
    let u := ((e : Field c.n) * w).val
    let v := ((r : Field c.n) * w).val
    match (Point.base c).mul u + q.mul v with
    | .infinity => false
    | .affine x _ _ => x.val % c.n == r
  else false

/-- Whether (r, s) is a signature of a message by the public key Q (FIPS 186-5, 6.4.2). -/
def verify (c : Curve) (hash : Hash) (q : Point c) (message : ByteArray) (r s : Nat) : Bool :=
  verifyNumber c (digestNumber c hash message) q r s

/-- Whether (r, s) is a signature that `sign` gives with the private key `d` for some `k` (spec 063 FR14). There is one `k` that
it can be: k = s⁻¹ (e + r d) mod n. -/
def isSignature (c : Curve) (hash : Hash) (d : Nat) (message : ByteArray) (r s : Nat) : Bool :=
  if 0 < s ∧ s < c.n then
    let k : Field c.n := (s : Field c.n)⁻¹ * ((digestNumber c hash message : Field c.n) + (r : Field c.n) * (d : Field c.n))
    sign c hash d k.val message == some (r, s)
  else false

/-! ## Deterministic ECDSA -/

/-- Candidates for k from the state of HMAC_DRBG, until one is from 1 to n - 1 (FIPS 186-5, A.3.3, step 4). The standard tries
until it finds one; after `fuel` candidates, which no computer reaches with the default of 2^64, the answer is `none`. -/
def candidates (c : Curve) (hash : Hash) : (fuel : Nat) → (key v : ByteArray) → Option Nat
  | 0, _, _ => none
  | fuel + 1, key, v =>
    -- As many digests as len(n) bits need, each the HMAC of the one before (4.2).
    let count := (nlen c + 8 * hash.outputSize - 1) / (8 * hash.outputSize)
    let (v, temp) := (List.range count).foldl (fun (v, temp) _ => let v := hmac hash key v; (v, temp ++ v)) (v, .empty)
    let k := leftmost c temp
    if 0 < k ∧ k < c.n then some k
    else
      let key := hmac hash key (v.push 0)
      candidates c hash fuel key (hmac hash key v)

/-- The number k of deterministic ECDSA for a private key and a message (FIPS 186-5, A.3.3; RFC 6979, 3.2). RFC 6979 also
draws another k when r would be 0, which FIPS 186-5 leaves to its step 11 (its footnote 16): this is FIPS 186-5's. -/
def deterministicNonce (c : Curve) (hash : Hash) (d : Nat) (message : ByteArray) (fuel : Nat := 2 ^ 64) : Option Nat :=
  let size := (nlen c + 7) / 8
  -- The digest as len(n) bits, modulo n, in as many bytes as n has (B.2.4); the private key in as many (B.2.3).
  let seed := ofNatBE size d ++ ofNatBE size (digestNumber c hash message % c.n)
  let key := zeros hash.outputSize
  let v := tabulate hash.outputSize fun _ => 1
  let key := hmac hash key ((v.push 0) ++ seed)
  let v := hmac hash key v
  let key := hmac hash key ((v.push 1) ++ seed)
  candidates c hash fuel key (hmac hash key v)

/-- A signature of deterministic ECDSA (FIPS 186-5, 6.4.1 with A.3.3). -/
def signDeterministic (c : Curve) (hash : Hash) (d : Nat) (message : ByteArray) : Option (Nat × Nat) :=
  (deterministicNonce c hash d message).bind fun k => sign c hash d k message

/-! ## Encodings of signatures -/

/-- r and s, each in as many bytes as n has, one after the other: as Web Crypto, JWS (RFC 7518, 3.4) and IEEE 1363 write them. -/
def encodeP1363 (c : Curve) (rs : Nat × Nat) : ByteArray :=
  let size := (nlen c + 7) / 8
  ofNatBE size rs.1 ++ ofNatBE size rs.2

/-- r and s from that encoding: `none` for a string of another length. Whether they are below n is for `verify` to say. -/
def decodeP1363 (c : Curve) (bytes : ByteArray) : Option (Nat × Nat) :=
  let size := (nlen c + 7) / 8
  if bytes.size = 2 * size then some (toNatBE (bytes.extract 0 size), toNatBE (bytes.extract size bytes.size)) else none

end Ecdsa

end Crypto
