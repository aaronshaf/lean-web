import Crypto.Kdf.Hkdf
import Crypto.Kdf.Pbkdf2
import Crypto.Run.Request

/-! # Hash functions, message authentication codes and key derivation -/

namespace Crypto.Run

open Protocol (Json)
open Request

/-- The digest of a message, or of its first `length` bits. -/
def digest (r : Json) : Answer := do
  let (h, onBits) ← hash r
  let message ← bytes r "message"
  return value "digest" (match nat? r "length" with | some length => onBits message length | none => h.digest message)

/-- An extendable-output function by its name: of a message, how many bytes of output, and how many bits of the message. -/
def xofOf (r : Json) : Except String (ByteArray → Nat → Nat → ByteArray) := do
  match ← string r "function" with
  | "SHAKE128" => return fun m size length => Sha3.shake128 m size length
  | "SHAKE256" => return fun m size length => Sha3.shake256 m size length
  | other => throw s!"no function `{other}`"

def xof (r : Json) : Answer := do
  let message ← bytes r "message"
  let size ← nat r "size"
  let output := (← xofOf r) message size ((nat? r "length").getD (8 * message.size))
  -- Of the last byte, only the first bits may be asked for: the least significant ones (FIPS 202, B.1).
  match (nat? r "bits").map (· % 8) with
  | none | some 0 => return value "output" output
  | some bits => return value "output" (output.set! (size - 1) (output.get! (size - 1) % (1 <<< bits.toUInt8)))

/-- The checkpoint after a seed in the tests of pseudorandomly generated messages (SHAVS, 6.4; SHA3VS, 6.2.3). -/
def digestChain (r : Json) : Answer := do
  let (h, _) ← hash r
  let seed ← bytes r "seed"
  let mut (a, b, c) := (seed, seed, seed)
  if (← string r "hash").startsWith "SHA3" then
    for _ in [0 : 1000] do c := h.digest c
  else
    for _ in [0 : 1000] do (a, b, c) := (b, c, h.digest (a ++ b ++ c))
  return value "digest" c

/-- The same for extendable-output functions (SHA3VS, 6.3.3): each message is the first 128 bits of the output before it,
whose last 16 bits say how long the next one is. -/
def xofChain (r : Json) : Answer := do
  let f ← xofOf r
  let least ← nat r "least"
  let range := (← nat r "most") - least + 1
  let mut output ← bytes r "seed"
  let mut size ← nat r "size"
  for _ in [0 : 1000] do
    output := f (output.extract 0 16 ++ zeros (16 - output.size)) size 128
    size := least + toNatBE (output.extract (output.size - 2) output.size) % range
  return value "output" output

def mac (r : Json) : Answer := do
  let mac := hmac (← hash r).1 (← bytes r "key") (← bytes r "text")
  return value "mac" (mac.extract 0 ((nat? r "size").getD mac.size))

/-- Whether a code, of which only the first bytes are there, is the one of a text. -/
def macVerify (r : Json) : Answer := do
  let mac := hmac (← hash r).1 (← bytes r "key") (← bytes r "text")
  return .obj [("valid", .bool (mac.extract 0 (← nat r "size") == (← bytes r "mac")))]

def hkdf (r : Json) : Answer := do
  let key := Hkdf.derive (← hash r).1 (← bytes r "ikm") (← bytes r "salt") (← bytes r "info") (← nat r "size")
  return value? "key" key "too long"

def pbkdf2 (r : Json) : Answer := do
  let key := Pbkdf2.derive (← hash r).1 (← bytes r "password") (← bytes r "salt") (← nat r "iterations") (← nat r "size")
  return value? "key" key "too long, or no iterations, or no length"

end Crypto.Run
