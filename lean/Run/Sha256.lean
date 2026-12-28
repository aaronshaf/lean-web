/-!
# SHA-256

FIPS 180-4, for the names of inputs: the hash of a manifest, and of the files it lists (spec 040 FR9).
The sub-project for cryptography will have its own (spec 063): the one here is for the checker's program alone, and no theorem
is about it.
-/

namespace Run.Sha256

/-- The first 32 bits of the fractional parts of the cube roots of the first 64 primes (§4.2.2). -/
def constants : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- The eight words of a hash value. -/
structure Words where
  (a b c d e f g h : UInt32)

/-- The first 32 bits of the fractional parts of the square roots of the first 8 primes (§5.3.3). -/
def start : Words :=
  ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩

/-- Rotation to the right (§3.2). -/
def rotate (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- The message with a one bit, zeros, and its length in bits: a whole number of 64-byte blocks (§5.1.1). -/
def pad (message : ByteArray) : ByteArray :=
  let zeros := (119 - message.size % 64) % 64
  let length := (List.range 8).map fun i => UInt8.ofNat ((message.size * 8) >>> (8 * (7 - i)))
  ⟨message.data ++ #[0x80] ++ Array.replicate zeros 0 ++ length.toArray⟩

/-- Four bytes as a word, the first one highest. -/
def word (bytes : ByteArray) (i : Nat) : UInt32 :=
  let byte (j : Nat) := (bytes.get! (i + j)).toUInt32
  (byte 0 <<< 24) ||| (byte 1 <<< 16) ||| (byte 2 <<< 8) ||| byte 3

/-- The 64 words that a block becomes (§6.2.2, step 1). -/
def schedule (bytes : ByteArray) (block : Nat) : Array UInt32 :=
  (List.range 48).foldl (init := ((List.range 16).map fun i => word bytes (block + 4 * i)).toArray) fun w i =>
    let small (x a b c : UInt32) := rotate x a ^^^ rotate x b ^^^ (x >>> c)
    w.push (small w[i + 14]! 17 19 10 + w[i + 9]! + small w[i + 1]! 7 18 3 + w[i]!)

/-- One block (§6.2.2, steps 2 to 4). -/
def compress (bytes : ByteArray) (s : Words) (block : Nat) : Words :=
  let w := schedule bytes block
  let t := (List.range 64).foldl (init := s) fun ⟨a, b, c, d, e, f, g, h⟩ i =>
    let t1 := h + (rotate e 6 ^^^ rotate e 11 ^^^ rotate e 25) + ((e &&& f) ^^^ (~~~e &&& g)) + constants[i]! + w[i]!
    let t2 := (rotate a 2 ^^^ rotate a 13 ^^^ rotate a 22) + ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
    ⟨t1 + t2, a, b, c, d + t1, e, f, g⟩
  ⟨s.a + t.a, s.b + t.b, s.c + t.c, s.d + t.d, s.e + t.e, s.f + t.f, s.g + t.g, s.h + t.h⟩

/-- A word as eight hexadecimal digits. -/
def hexadecimal (x : UInt32) : String :=
  let digits := Nat.toDigits 16 x.toNat
  String.ofList (List.replicate (8 - digits.length) '0' ++ digits)

/-- `sha256:` and the hash as 64 hexadecimal digits, as the front end writes it. -/
def hash (message : ByteArray) : String :=
  let bytes := pad message
  let s := (List.range (bytes.size / 64)).foldl (init := start) fun s i => compress bytes s (64 * i)
  "sha256:" ++ String.join ([s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h].map hexadecimal)

/-- spec 040 FR9: the examples of the standard, of no block, one block and two, and one whose length only fits in a
block of its own. -/
def sha256_examples : Bool :=
  hash "".toUTF8 == "sha256:e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" &&
  hash "abc".toUTF8 == "sha256:ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" &&
  hash "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8 ==
    "sha256:248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1" &&
  hash (String.ofList (List.replicate 1000 'a')).toUTF8 ==
    "sha256:41edece42d63e8d9bf515a9ba6932e1c20cbc9f5a5d134645adb5db1b9737ea3"

#guard sha256_examples

end Run.Sha256
