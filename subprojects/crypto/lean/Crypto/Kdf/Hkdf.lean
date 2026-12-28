import Crypto.Mac.Hmac

/-!
# HKDF

RFC 5869: a key derivation function that first extracts a key from its input and then expands it.
-/

namespace Crypto.Hkdf

/-- HKDF-Extract (RFC 5869, 2.2). Without a salt it is as many zeros as a digest has bytes, which gives the same as no byte
at all, for HMAC fills its key with zeros. -/
def extract (hash : Hash) (salt ikm : ByteArray) : ByteArray := hmac hash salt ikm

/-- T(i + 1) | … | T(i + n) (RFC 5869, 2.3), after T(i), which is `previous`. -/
def blocks (hash : Hash) (prk : HmacKey) (info : ByteArray) : (n i : Nat) → (previous output : ByteArray) → ByteArray
  | 0, _, _, output => output
  | n + 1, i, previous, output =>
    let t := prk.mac hash ((previous ++ info).push (i + 1).toUInt8)
    blocks hash prk info n (i + 1) t (output ++ t)

/-- HKDF-Expand (RFC 5869, 2.3): `length` bytes, unless these are more than 255 digests. That the pseudorandom key has at least as
many bytes as a digest, as the RFC asks, is for the caller to see to: TLS and others always have such a key. -/
def expand (hash : Hash) (prk info : ByteArray) (length : Nat) : Option ByteArray :=
  if length ≤ 255 * hash.outputSize then
    some ((blocks hash (hmacKey hash prk) info ((length + hash.outputSize - 1) / hash.outputSize) 0 .empty .empty).extract 0 length)
  else none

/-- HKDF: extract, then expand. -/
def derive (hash : Hash) (ikm salt info : ByteArray) (length : Nat) : Option ByteArray :=
  expand hash (extract hash salt ikm) info length

theorem size_blocks (hash : Hash) (prk : HmacKey) (info : ByteArray) (n i : Nat) (previous output : ByteArray) :
    (blocks hash prk info n i previous output).size = output.size + n * hash.outputSize := by
  induction n generalizing i previous output with
  | zero => simp [blocks]
  | succ n ih => simp [blocks, ih, Nat.succ_mul]; omega

/-- What HKDF-Expand gives has the length that was asked for. -/
theorem size_expand {hash : Hash} {prk info okm : ByteArray} {length : Nat}
    (h : expand hash prk info length = some okm) : okm.size = length := by
  unfold expand at h
  split at h
  · next le =>
    simp only [Option.some.injEq] at h
    subst h
    have enough : length ≤ (length + hash.outputSize - 1) / hash.outputSize * hash.outputSize := by
      rcases Nat.eq_zero_or_pos hash.outputSize with zero | pos
      · simp [zero] at le ⊢; exact le
      · have := Nat.lt_div_mul_add (a := length + hash.outputSize - 1) pos
        omega
    simp [size_blocks, Nat.min_eq_left enough]
  · simp at h

end Crypto.Hkdf
