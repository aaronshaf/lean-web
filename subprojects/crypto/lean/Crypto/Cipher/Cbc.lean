import Crypto.Cipher.Aead
import Crypto.Cipher.Block

/-!
# Cipher block chaining

SP 800-38A, 6.2, and the padding of RFC 5652, 6.3, which makes whole blocks of any string of bytes.
-/

namespace Crypto.Cbc

/-- CBC encryption of `n` blocks, the first at a place in the plaintext, where `previous` is the ciphertext before them. -/
def encryptBlocks (cipher : BlockCipher) (plaintext : ByteArray) : (n i : Nat) → (previous : Block) → ByteArray → ByteArray
  | 0, _, _, output => output
  | n + 1, i, previous, output =>
    let c := cipher.encrypt ((Block.read plaintext i).xor previous)
    encryptBlocks cipher plaintext n (i + 16) c (c.push output)

/-- CBC decryption of `n` blocks, the first at a place in the ciphertext, where `previous` is the ciphertext before them. -/
def decryptBlocks (cipher : BlockCipher) (ciphertext : ByteArray) : (n i : Nat) → (previous : Block) → ByteArray → ByteArray
  | 0, _, _, output => output
  | n + 1, i, previous, output =>
    let c := Block.read ciphertext i
    decryptBlocks cipher ciphertext n (i + 16) c (((cipher.decrypt c).xor previous).push output)

/-- CBC encryption (6.2) with an initialization vector; `none` when the plaintext is not whole blocks. -/
def encrypt (cipher : BlockCipher) (iv : Block) (plaintext : ByteArray) : Option ByteArray :=
  if plaintext.size % 16 = 0 then some (encryptBlocks cipher plaintext (plaintext.size / 16) 0 iv .empty) else none

/-- CBC decryption (6.2) with an initialization vector; `none` when the ciphertext is not whole blocks. -/
def decrypt (cipher : BlockCipher) (iv : Block) (ciphertext : ByteArray) : Option ByteArray :=
  if ciphertext.size % 16 = 0 then some (decryptBlocks cipher ciphertext (ciphertext.size / 16) 0 iv .empty) else none

/-- The input with its padding (RFC 5652, 6.3): 1 to 16 bytes that each say how many they are. -/
def pad (input : ByteArray) : ByteArray :=
  let n := 16 - input.size % 16
  input ++ tabulate n fun _ => n.toUInt8

/-- What has this padding, without it. -/
def unpad? (padded : ByteArray) : Option ByteArray :=
  if padded.size = 0 then none else
    let n := padded[padded.size - 1]!.toNat
    if padded.size % 16 = 0 ∧ 1 ≤ n ∧ n ≤ 16 ∧ padded.extract (padded.size - n) padded.size = tabulate n fun _ => n.toUInt8 then
      some (padded.extract 0 (padded.size - n))
    else none

/-- CBC encryption of any string of bytes, with padding. -/
def encryptPadded (cipher : BlockCipher) (iv : Block) (plaintext : ByteArray) : ByteArray :=
  let padded := pad plaintext
  encryptBlocks cipher padded (padded.size / 16) 0 iv .empty

/-- CBC decryption that takes the padding away; `none` when the ciphertext is empty or not whole blocks, or the padding is
wrong. -/
def decryptPadded (cipher : BlockCipher) (iv : Block) (ciphertext : ByteArray) : Option ByteArray :=
  (decrypt cipher iv ciphertext).bind unpad?

/-! ## What is encrypted is decrypted -/

theorem encryptBlocks_eq_append (cipher : BlockCipher) (plaintext : ByteArray) (n i : Nat) (previous : Block) (output : ByteArray) :
    encryptBlocks cipher plaintext n i previous output = output ++ encryptBlocks cipher plaintext n i previous .empty := by
  induction n generalizing i previous output with
  | zero => simp [encryptBlocks]
  | succ n ih =>
    rw [encryptBlocks, encryptBlocks, ih, ih (output := Block.push _ .empty), Block.push_eq_append, Block.push_eq_append,
      ByteArray.empty_append, ByteArray.append_assoc]

@[simp] theorem size_encryptBlocks (cipher : BlockCipher) (plaintext : ByteArray) (n i : Nat) (previous : Block)
    (output : ByteArray) : (encryptBlocks cipher plaintext n i previous output).size = output.size + 16 * n := by
  induction n generalizing i previous output with
  | zero => simp [encryptBlocks]
  | succ n ih => rw [encryptBlocks, ih, Block.size_push]; omega

theorem decryptBlocks_eq_append (cipher : BlockCipher) (ciphertext : ByteArray) (n i : Nat) (previous : Block)
    (output : ByteArray) :
    decryptBlocks cipher ciphertext n i previous output = output ++ decryptBlocks cipher ciphertext n i previous .empty := by
  induction n generalizing i previous output with
  | zero => simp [decryptBlocks]
  | succ n ih =>
    rw [decryptBlocks, decryptBlocks, ih, ih (output := Block.push _ .empty), Block.push_eq_append, Block.push_eq_append,
      ByteArray.empty_append, ByteArray.append_assoc]

@[simp] theorem size_decryptBlocks (cipher : BlockCipher) (ciphertext : ByteArray) (n i : Nat) (previous : Block)
    (output : ByteArray) : (decryptBlocks cipher ciphertext n i previous output).size = output.size + 16 * n := by
  induction n generalizing i previous output with
  | zero => simp [decryptBlocks]
  | succ n ih => rw [decryptBlocks, ih, Block.size_push]; omega

/-- The decryption of blocks after `before` gives the plaintext they were made of. -/
theorem decryptBlocks_encryptBlocks (cipher : BlockCipher) (plaintext : ByteArray) (n i : Nat) (h : i + 16 * n ≤ plaintext.size)
    (previous : Block) (before output : ByteArray) :
    decryptBlocks cipher (before ++ encryptBlocks cipher plaintext n i previous .empty) n before.size previous output =
      output ++ plaintext.extract i (i + 16 * n) := by
  induction n generalizing i previous before output with
  | zero => simp [decryptBlocks]
  | succ n ih =>
    simp only [encryptBlocks]
    generalize hc : cipher.encrypt ((Block.read plaintext i).xor previous) = c
    have plain : (cipher.decrypt c).xor previous = Block.read plaintext i := by
      rw [← hc, cipher.decrypt_encrypt, Block.xor_xor_self]
    rw [encryptBlocks_eq_append, Block.push_eq_append, ByteArray.empty_append, ← ByteArray.append_assoc]
    have read : Block.read (before ++ c.bytes ++ encryptBlocks cipher plaintext n (i + 16) c .empty) before.size = c := by
      rw [Block.read_append_left (by simp)]
      exact (Block.read_append_right (i := 0) (by simp)).trans (Block.read_bytes c)
    simp only [decryptBlocks, read, plain]
    rw [show before.size + 16 = (before ++ c.bytes).size by simp, ih _ (by omega), Block.push_eq_append,
      Block.bytes_read (by omega), ByteArray.append_assoc,
      ← ByteArray.extract_eq_extract_append_extract (i + 16) (by omega) (by omega)]
    congr 2
    omega

/-- What is encrypted is decrypted, under any key and initialization vector. -/
theorem decrypt_encrypt {cipher : BlockCipher} {iv : Block} {plaintext ciphertext : ByteArray}
    (h : encrypt cipher iv plaintext = some ciphertext) : decrypt cipher iv ciphertext = some plaintext := by
  unfold encrypt at h
  split at h
  · next whole =>
    simp only [Option.some.injEq] at h
    subst h
    have size : 16 * (plaintext.size / 16) = plaintext.size := by omega
    have := decryptBlocks_encryptBlocks cipher plaintext (plaintext.size / 16) 0 (by omega) iv .empty .empty
    simp only [ByteArray.empty_append, ByteArray.size_empty, Nat.zero_add, size, ByteArray.extract_zero_size] at this
    simp [decrypt, size, whole, this]
  · simp at h

/-- The encryption of blocks after `before` gives the ciphertext they were made of. -/
theorem encryptBlocks_decryptBlocks (cipher : BlockCipher) (ciphertext : ByteArray) (n i : Nat)
    (h : i + 16 * n ≤ ciphertext.size) (previous : Block) (before output : ByteArray) :
    encryptBlocks cipher (before ++ decryptBlocks cipher ciphertext n i previous .empty) n before.size previous output =
      output ++ ciphertext.extract i (i + 16 * n) := by
  induction n generalizing i previous before output with
  | zero => simp [encryptBlocks]
  | succ n ih =>
    simp only [decryptBlocks]
    generalize hc : Block.read ciphertext i = c
    generalize hp : (cipher.decrypt c).xor previous = p
    have again : cipher.encrypt (p.xor previous) = c := by rw [← hp, Block.xor_xor_self, cipher.encrypt_decrypt]
    rw [decryptBlocks_eq_append, Block.push_eq_append, ByteArray.empty_append, ← ByteArray.append_assoc]
    have read : Block.read (before ++ p.bytes ++ decryptBlocks cipher ciphertext n (i + 16) c .empty) before.size = p := by
      rw [Block.read_append_left (by simp)]
      exact (Block.read_append_right (i := 0) (by simp)).trans (Block.read_bytes p)
    simp only [encryptBlocks, read, again]
    rw [show before.size + 16 = (before ++ p.bytes).size by simp, ih _ (by omega), Block.push_eq_append, ← hc,
      Block.bytes_read (by omega), ByteArray.append_assoc,
      ← ByteArray.extract_eq_extract_append_extract (i + 16) (by omega) (by omega)]
    congr 2
    omega

/-- What is decrypted is encrypted to the same ciphertext again. -/
theorem encrypt_decrypt {cipher : BlockCipher} {iv : Block} {plaintext ciphertext : ByteArray}
    (h : decrypt cipher iv ciphertext = some plaintext) : encrypt cipher iv plaintext = some ciphertext := by
  unfold decrypt at h
  split at h
  · next whole =>
    simp only [Option.some.injEq] at h
    subst h
    have size : 16 * (ciphertext.size / 16) = ciphertext.size := by omega
    have := encryptBlocks_decryptBlocks cipher ciphertext (ciphertext.size / 16) 0 (by omega) iv .empty .empty
    simp only [ByteArray.empty_append, ByteArray.size_empty, Nat.zero_add, size, ByteArray.extract_zero_size] at this
    simp [encrypt, size, whole, this]
  · simp at h

/-- The padding of a string is taken away. -/
theorem unpad?_pad (input : ByteArray) : unpad? (pad input) = some input := by
  generalize hn : 16 - input.size % 16 = n
  have bounds : 1 ≤ n ∧ n ≤ 16 := by omega
  have pad : pad input = input ++ tabulate n fun _ => n.toUInt8 := by simp [pad, hn]
  have size : (Cbc.pad input).size = input.size + n := by simp [pad]
  have last : ((Cbc.pad input)[(Cbc.pad input).size - 1]!).toNat = n := by
    rw [size, pad, show input.size + n - 1 = input.size + (n - 1) by omega, getElem!_append_right (by simp; omega),
      getElem!_tabulate _ (by omega)]
    simp
    omega
  have start : input.size + n - n = input.size := by omega
  have padded : (Cbc.pad input).extract input.size (input.size + n) = tabulate n fun _ => n.toUInt8 := by
    rw [pad, ByteArray.extract_append_eq_right rfl (by simp)]
  have whole : (Cbc.pad input).extract 0 input.size = input := by rw [pad, ByteArray.extract_append_eq_left rfl]
  rw [size] at last
  simp only [unpad?, size, last, start, padded, whole]
  rw [ite_eq_right (by omega)]
  exact ite_eq_left ⟨by omega, bounds.1, bounds.2, trivial⟩

/-- spec 063 FR5: what is encrypted with padding is decrypted, for every string of bytes. -/
theorem decryptPadded_encryptPadded (cipher : BlockCipher) (iv : Block) (plaintext : ByteArray) :
    decryptPadded cipher iv (encryptPadded cipher iv plaintext) = some plaintext := by
  have whole : (pad plaintext).size % 16 = 0 := by simp [pad]; omega
  have : encrypt cipher iv (pad plaintext) = some (encryptPadded cipher iv plaintext) := by simp [encrypt, encryptPadded, whole]
  rw [decryptPadded, decrypt_encrypt this, Option.bind_some, unpad?_pad]

/-- Only the padding of a string is taken away. -/
theorem pad_unpad? {padded input : ByteArray} (h : unpad? padded = some input) : pad input = padded := by
  simp only [unpad?] at h
  split at h
  · simp at h
  generalize padded[padded.size - 1]!.toNat = n at h
  split at h
  · next nonempty right =>
    simp only [Option.some.injEq] at h
    subst h
    have ⟨whole, least, most, same⟩ := right
    have size : (padded.extract 0 (padded.size - n)).size = padded.size - n := by simp
    have count : 16 - (padded.size - n) % 16 = n := by omega
    simp only [pad, size, count]
    rw [← same]
    exact append_extract_tag (by omega)
  · simp at h

/-- spec 063 FR5: only what is encrypted with padding is decrypted. -/
theorem encryptPadded_decryptPadded {cipher : BlockCipher} {iv : Block} {plaintext ciphertext : ByteArray}
    (h : decryptPadded cipher iv ciphertext = some plaintext) : encryptPadded cipher iv plaintext = ciphertext := by
  rw [decryptPadded, Option.bind_eq_some_iff] at h
  have ⟨padded, decrypted, unpadded⟩ := h
  have same := encrypt_decrypt decrypted
  have whole : padded.size % 16 = 0 := by
    apply Classical.byContradiction
    intro part
    simp [encrypt, part] at same
  rw [encryptPadded, pad_unpad? unpadded]
  simpa [encrypt, whole] using same

end Crypto.Cbc
