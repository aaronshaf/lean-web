import Crypto.Hash.Function
import Protocol.Batch

/-!
# Requests and answers

A request is a JSON object that says which algorithm runs, `op`, on which values. Bytes are strings of hexadecimal digits. The
answer is an object with what the algorithm gives, or with an `error` when it gives nothing (spec 063 FR15).
-/

namespace Crypto.Run

open Protocol (Json)

abbrev Answer := Except String Json

namespace Request

def string (r : Json) (name : String) : Except String String := r.get name Json.str?
def nat (r : Json) (name : String) : Except String Nat := r.get name Json.nat?
def bytes (r : Json) (name : String) : Except String ByteArray := r.get name Json.hex?

/-- A number that need not be there. -/
def nat? (r : Json) (name : String) : Option Nat := (r.field? name).bind Json.nat?

/-- How many bits of a message count: its `length`, or all of them. -/
def lengthOf (r : Json) (message : ByteArray) : Except String Nat :=
  match nat? r "length" with
  | some length => if length ≤ 8 * message.size then .ok length else .error s!"a message of fewer than {length} bits"
  | none => .ok (8 * message.size)

/-- Whether a field is there and true. -/
def flag (r : Json) (name : String) : Bool := r.field? name == some (.bool true)

/-- The hash functions by name: on whole bytes, and on the first bits of a message. -/
def hashes : List (String × Hash × (ByteArray → (length : Nat) → ByteArray)) :=
  let onBits := fun (digest : Bits → ByteArray) (message : ByteArray) (length : Nat) => digest (Bits.first length message)
  [("MD4", .md4, onBits Md4.digest), ("MD5", .md5, onBits Md5.digest), ("SHA-1", .sha1, onBits Sha1.digest),
   ("SHA-224", .sha224, onBits Sha2.digest224), ("SHA-256", .sha256, onBits Sha2.digest256),
   ("SHA-384", .sha384, onBits Sha2.digest384), ("SHA-512", .sha512, onBits Sha2.digest512),
   ("SHA-512/224", .sha512_224, onBits Sha2.digest512_224), ("SHA-512/256", .sha512_256, onBits Sha2.digest512_256),
   ("SHA3-224", .sha3_224, (Sha3.digest 28 · ·)), ("SHA3-256", .sha3_256, (Sha3.digest 32 · ·)),
   ("SHA3-384", .sha3_384, (Sha3.digest 48 · ·)), ("SHA3-512", .sha3_512, (Sha3.digest 64 · ·))]

/-- The hash function that a request names. -/
def hash (r : Json) : Except String (Hash × (ByteArray → (length : Nat) → ByteArray)) := do
  let name ← string r "hash"
  match hashes.find? (·.1 == name) with
  | some (_, hash) => return hash
  | none => throw s!"no hash function `{name}`"

end Request

/-- An answer with one value. -/
def value (name : String) (bytes : ByteArray) : Json := .obj [(name, Json.ofHex bytes)]

/-- The answer of an algorithm that gives nothing, with why. -/
def failed (why : String) : Json := .obj [("error", .str why)]

/-- The bytes that an algorithm gives, or that it gives nothing. -/
def value? (name : String) (bytes : Option ByteArray) (why : String) : Json :=
  match bytes with
  | some bytes => value name bytes
  | none => failed why

end Crypto.Run
