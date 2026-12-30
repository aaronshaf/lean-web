import Crypto.Basic.Lemmas

/-!
# RC4

A stream cipher with keys of up to 256 bytes. No standard has it: an Internet-Draft of 1999 describes it by the name Arcfour, step by step
(draft-kaukonen-cipher-arcfour-03, 3.1 and 3.2), and RFC 6229 has vectors for it. It is here to read what was encrypted with it long ago, as
PDF files are. It protects nothing any more.
-/

namespace Crypto.Rc4

/-- The array `S` of 256 bytes, and `i` and `j`, which are places in it: a byte each, so what is added to them is taken modulo 256 by
itself. -/
structure State where
  s : Vector UInt8 256
  i : UInt8
  j : UInt8

/-- `S [place]`. -/
@[inline] def State.entry (state : State) (place : UInt8) : UInt8 := state.s[place.toNat]'place.toNat_lt

/-- `S` with the entries at two places exchanged. -/
@[inline] def exchange (s : Vector UInt8 256) (i j : UInt8) : Vector UInt8 256 := s.swap i.toNat j.toNat i.toNat_lt j.toNat_lt

/-- The last `n` steps of the setup of a key (draft-kaukonen-cipher-arcfour-03, 3.1, step 4), from the place `i` on. The key is repeated as
often as `S` is long (step 3). -/
def mix (key : ByteArray) : (n i : Nat) → (s : Vector UInt8 256) → (j : UInt8) → Vector UInt8 256
  | 0, _, s, _ => s
  | n + 1, i, s, j =>
    let own := s[i % 256]'(Nat.mod_lt _ (by decide))
    let j := j + own + key[i % key.size]!
    mix key n (i + 1) (exchange s i.toUInt8 j) j

/-- The state for a key (draft-kaukonen-cipher-arcfour-03, 3.1): every place has its own number first (step 2), then the key is mixed in, and
`i` and `j` begin at 0 (step 5). -/
def setup (key : ByteArray) : State := ⟨mix key 256 0 (Vector.ofFn fun place => place.val.toUInt8) 0, 0, 0⟩

/-- The state after the next byte of the key stream, `K`, and that byte (draft-kaukonen-cipher-arcfour-03, 3.2). -/
@[inline] def next (state : State) : State × UInt8 :=
  let i := state.i + 1
  let own := state.entry i
  let j := state.j + own
  let other := state.entry j
  let state : State := ⟨exchange state.s i j, i, j⟩
  (state, state.entry (other + own))

/-- `out`, and then the last `n` bytes of a text, from the one at a place on, each combined with the next byte of the key stream. -/
def combine (text : ByteArray) : (n place : Nat) → State → (out : ByteArray) → ByteArray
  | 0, _, _, out => out
  | n + 1, place, state, out =>
    let (state, k) := next state
    combine text n (place + 1) state (out.push (text[place]! ^^^ k))

/-- RC4 encryption, and decryption, which is the same (draft-kaukonen-cipher-arcfour-03, 3.2). `none` for a key without a byte, which cannot be
repeated, and for one of more than 256, whose other bytes the setup would never look at (3.1, step 3). -/
def apply (key text : ByteArray) : Option ByteArray :=
  if key.size = 0 ∨ 256 < key.size then none else some (combine text text.size 0 (setup key) .empty)

/-! ## What is encrypted is decrypted -/

/-- The key stream: its first `n` bytes from a state on. It is what the cipher is about, and never made by itself. -/
def stream : (n : Nat) → State → List UInt8
  | 0, _ => []
  | n + 1, state => (next state).2 :: stream n (next state).1

@[simp] theorem length_stream (n : Nat) (state : State) : (stream n state).length = n := by
  induction n generalizing state with
  | zero => rfl
  | succ n ih => rw [stream, List.length_cons, ih]

/-- The bytes of a combined text, one by one. -/
theorem combine_eq (text : ByteArray) (n place : Nat) (state : State) (out : ByteArray) :
    (combine text n place state out).size = out.size + n ∧
      (∀ k < out.size, (combine text n place state out)[k]! = out[k]!) ∧
      ∀ k < n, (combine text n place state out)[out.size + k]! = text[place + k]! ^^^ (stream n state)[k]! := by
  induction n generalizing place state out with
  | zero => exact ⟨rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    have ⟨size, before, after⟩ := ih (place + 1) (next state).1 (out.push (text[place]! ^^^ (next state).2))
    rw [ByteArray.size_push] at size before after
    refine ⟨by rw [combine, size]; omega, fun k h => ?_, fun k h => ?_⟩
    · rw [combine, before k (by omega), ByteArray.getElem!_push_lt _ _ _ h]
    · rw [combine, stream]
      cases k with
      | zero => exact (before _ (Nat.lt_succ_self _)).trans (ByteArray.getElem!_push_eq ..)
      | succ k =>
        rw [show out.size + (k + 1) = out.size + 1 + k by omega, after k (by omega),
          show place + 1 + k = place + (k + 1) by omega, List.getElem!_cons_succ]

/-- What is combined twice with the same key stream is what it was. -/
theorem combine_combine (text : ByteArray) (state : State) :
    combine (combine text text.size 0 state .empty) text.size 0 state .empty = text := by
  have ⟨size, _, bytes⟩ := combine_eq text text.size 0 state .empty
  have ⟨size', _, bytes'⟩ := combine_eq (combine text text.size 0 state .empty) text.size 0 state .empty
  simp only [ByteArray.size_empty, Nat.zero_add] at size size' bytes bytes'
  refine ext_getElem! size' fun k h => ?_
  rw [size'] at h
  rw [bytes' k h, bytes k h, UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero]

@[simp] theorem size_apply {key text result : ByteArray} (h : apply key text = some result) : result.size = text.size := by
  unfold apply at h
  split at h
  · cases h
  · cases h
    simpa using (combine_eq text text.size 0 (setup key) .empty).1

/-- spec 063 FR5: what is encrypted is decrypted, by every key that there is. -/
theorem apply_apply {key text result : ByteArray} (h : apply key text = some result) : apply key result = some text := by
  have size := size_apply h
  unfold apply at h ⊢
  split at h
  · cases h
  · next allowed =>
    simp only [Option.some.injEq] at h
    rw [ite_eq_right allowed, size, ← h, combine_combine]

/-- spec 063 FR15: every key of 1 to 256 bytes encrypts every text, and no other one does. -/
theorem apply_isSome {key : ByteArray} (text : ByteArray) : (apply key text).isSome ↔ 0 < key.size ∧ key.size ≤ 256 := by
  unfold apply
  split <;> simp <;> omega

end Crypto.Rc4
