import Crypto.Basic.Bytes

/-!
# Authenticated encryption with additional data

What RFC 5116, 2 asks of such an algorithm, under some key.
-/

namespace Crypto

/-- An algorithm for authenticated encryption under some key (RFC 5116, 2). -/
structure Aead where
  /-- How many bytes a nonce has. -/
  nonceSize : Nat
  /-- How many bytes longer a ciphertext is than its plaintext. -/
  tagSize : Nat
  /-- The ciphertext with its tag after it; `none` for a nonce of another length, and for an input that is too long. -/
  encrypt : (nonce plaintext aad : ByteArray) → Option ByteArray
  /-- The plaintext; `none` where `encrypt` has it, and when the ciphertext, the nonce or the additional data are not those that
  the tag is for. -/
  decrypt : (nonce ciphertext aad : ByteArray) → Option ByteArray
  size_encrypt : ∀ {nonce plaintext aad ciphertext}, encrypt nonce plaintext aad = some ciphertext →
    ciphertext.size = plaintext.size + tagSize
  /-- What is encrypted is decrypted. -/
  decrypt_encrypt : ∀ {nonce plaintext aad ciphertext}, encrypt nonce plaintext aad = some ciphertext →
    decrypt nonce ciphertext aad = some plaintext
  /-- Nothing else is decrypted: a ciphertext with another tag has no plaintext. -/
  encrypt_decrypt : ∀ {nonce plaintext aad ciphertext}, decrypt nonce ciphertext aad = some plaintext →
    encrypt nonce plaintext aad = some ciphertext

/-- Two strings, the second one of `size` bytes, are taken apart again. -/
theorem extract_append_tag {text tag : ByteArray} {size : Nat} (h : tag.size = size) :
    (text ++ tag).extract 0 ((text ++ tag).size - size) = text ∧
      (text ++ tag).extract ((text ++ tag).size - size) (text ++ tag).size = tag := by
  have : (text ++ tag).size - size = text.size := by rw [ByteArray.size_append]; omega
  rw [this]
  exact ⟨ByteArray.extract_append_eq_left rfl, ByteArray.extract_append_eq_right rfl (by simp)⟩

/-- What a string is taken apart into makes it again. -/
theorem append_extract_tag {sealed : ByteArray} {size : Nat} (h : size ≤ sealed.size) :
    sealed.extract 0 (sealed.size - size) ++ sealed.extract (sealed.size - size) sealed.size = sealed := by
  rw [← ByteArray.extract_eq_extract_append_extract _ (by omega) (by omega)]
  simp

end Crypto
