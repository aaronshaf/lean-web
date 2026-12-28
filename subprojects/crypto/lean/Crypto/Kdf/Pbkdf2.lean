import Crypto.Mac.Hmac

/-!
# PBKDF2

RFC 8018, 5.2: a key from a password, slowly. The pseudorandom function is HMAC with some hash function (B.1).
-/

namespace Crypto.Pbkdf2

/-- The exclusive or of `sum` with the `n` iterates that come after `u`, where each is the HMAC of the one before it. -/
def iterate (hash : Hash) (password : HmacKey) : (n : Nat) → (u sum : ByteArray) → ByteArray
  | 0, _, sum => sum
  | n + 1, u, sum =>
    let u := password.mac hash u
    iterate hash password n u (xor sum u)

/-- F (P, S, c, i) (5.2, step 3), for `c` = `iterations`, at least 1. -/
def block (hash : Hash) (password : HmacKey) (salt : ByteArray) (iterations i : Nat) : ByteArray :=
  let u := password.mac hash (salt ++ ofNatBE 4 i)
  iterate hash password (iterations - 1) u u

/-- T_(i + 1) || … || T_(i + n) after `output`. -/
def blocks (hash : Hash) (password : HmacKey) (salt : ByteArray) (iterations : Nat) :
    (n i : Nat) → (output : ByteArray) → ByteArray
  | 0, _, output => output
  | n + 1, i, output =>
    blocks hash password salt iterations n (i + 1) (output ++ block hash password salt iterations (i + 1))

/-- PBKDF2 (RFC 8018, 5.2): a key of `length` bytes. The iterations and the length are positive numbers, and a key of more than
2^32 - 1 digests is "derived key too long". -/
def derive (hash : Hash) (password salt : ByteArray) (iterations length : Nat) : Option ByteArray :=
  if iterations = 0 ∨ length = 0 ∨ (2 ^ 32 - 1) * hash.outputSize < length then none
  else
    let blockCount := (length + hash.outputSize - 1) / hash.outputSize
    some ((blocks hash (hmacKey hash password) salt iterations blockCount 0 .empty).extract 0 length)

theorem size_iterate (hash : Hash) (password : HmacKey) (n : Nat) {u sum : ByteArray} (h : sum.size = hash.outputSize) :
    (iterate hash password n u sum).size = hash.outputSize := by
  induction n generalizing u sum with
  | zero => exact h
  | succ n ih => exact ih (by simp [h])

@[simp] theorem size_block (hash : Hash) (password : HmacKey) (salt : ByteArray) (iterations i : Nat) :
    (block hash password salt iterations i).size = hash.outputSize := size_iterate _ _ _ (by simp)

theorem size_blocks (hash : Hash) (password : HmacKey) (salt : ByteArray) (iterations n i : Nat) (output : ByteArray) :
    (blocks hash password salt iterations n i output).size = output.size + n * hash.outputSize := by
  induction n generalizing i output with
  | zero => simp [blocks]
  | succ n ih => simp [blocks, ih, Nat.succ_mul]; omega

/-- A derived key has the length that was asked for. -/
theorem size_derive {hash : Hash} {password salt key : ByteArray} {iterations length : Nat}
    (h : derive hash password salt iterations length = some key) : key.size = length := by
  unfold derive at h
  split at h
  · simp at h
  · next allowed =>
    simp only [Option.some.injEq] at h
    subst h
    have enough : length ≤ (length + hash.outputSize - 1) / hash.outputSize * hash.outputSize := by
      rcases Nat.eq_zero_or_pos hash.outputSize with zero | pos
      · simp [zero] at allowed
      · have := Nat.lt_div_mul_add (a := length + hash.outputSize - 1) pos
        omega
    simp [size_blocks, Nat.min_eq_left enough]

end Crypto.Pbkdf2
