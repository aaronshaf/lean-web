import Crypto.Lattice.MlKem
import Crypto.Run.Request

/-! # ML-KEM -/

namespace Crypto.Run

open Protocol (Json)
open Request

/-- What a request asks of ML-KEM with the parameter set that it names. -/
def withKem (r : Json) (f : MlKem.Params → Answer) : Answer := do
  match ← string r "set" with
  | "ML-KEM-512" => f MlKem.mlKem512
  | "ML-KEM-768" => f MlKem.mlKem768
  | "ML-KEM-1024" => f MlKem.mlKem1024
  | other => throw s!"no parameter set `{other}`"

/-- The key pair of the random d and z, which are one string in a seed (FIPS 203, 3.3 and 7.1). -/
def kemKeyPair (r : Json) : Answer := withKem r fun P => do
  match MlKem.keyGen P (← bytes r "d") (← bytes r "z") with
  | some (ek, dk) => return .obj [("ek", Json.ofHex ek), ("dk", Json.ofHex dk)]
  | none => return failed "a seed of another length"

def kemEncapsulate (r : Json) : Answer := withKem r fun P => do
  match MlKem.encaps P (← bytes r "ek") (← bytes r "m") with
  | some (secret, ciphertext) => return .obj [("secret", Json.ofHex secret), ("ciphertext", Json.ofHex ciphertext)]
  | none => return failed "an encapsulation key that does not pass the checks"

/-- With the decapsulation key, or with the d and z that make it. -/
def kemDecapsulate (r : Json) : Answer := withKem r fun P => do
  let ciphertext ← bytes r "ciphertext"
  let dk ← (if (r.field? "dk").isSome then return some (← bytes r "dk")
    else return (MlKem.keyGen P (← bytes r "d") (← bytes r "z")).map (·.2) : Except String (Option ByteArray))
  return value? "secret" (dk.bind (MlKem.decaps P · ciphertext)) "a key or a ciphertext that does not pass the checks"

/-- Whether a key passes the checks (FIPS 203, 7.2 and 7.3). -/
def kemCheck (r : Json) : Answer := withKem r fun P => do
  if (r.field? "ek").isSome then return .obj [("valid", .bool (MlKem.isEncapsulationKey P (← bytes r "ek")))]
  return .obj [("valid", .bool (MlKem.isDecapsulationKey P (← bytes r "dk")))]

end Crypto.Run
