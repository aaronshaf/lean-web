import Crypto.Curve.Ecdsa
import Crypto.Curve.Ed25519
import Crypto.Curve.Nist
import Crypto.Curve.X25519
import Crypto.Curve.X448
import Crypto.Run.Request

/-! # Curves: points, keys, ECDH and ECDSA -/

namespace Crypto.Run

open Protocol (Json)
open Request

/-- A number in hexadecimal digits, without zeros in front. -/
def ofNumber (n : Nat) : Json := .str (String.ofList (Nat.toDigits 16 n))

/-- A number from hexadecimal digits, which come in pairs. -/
def number (r : Json) (name : String) : Except String Nat := return toNatBE (← bytes r name)

/-- The curves by name. -/
def curves : List (String × Curve) := [("P-256", Curves.P256), ("P-384", Curves.P384), ("P-521", Curves.P521)]

/-- What runs on the curve that a request names, and a curve that is not there yet is `unsupported` by its name
(spec 063 FR18). -/
def withCurve (r : Json) (run : Curve → Answer) : Answer := do
  let name ← string r "curve"
  match curves.find? (·.1 == name) with
  | some (_, c) => run c
  | none => return Protocol.unsupported s!"curve {name}"

/-- The hash functions that signatures take, by name. -/
def signatureHash (r : Json) : Except String Hash := do
  match ← string r "hash" with
  | "SHAKE128" => return .shake128_256
  | "SHAKE256" => return .shake256_512
  | _ => return (← hash r).1

/-- The public key of a request: an encoded point in `public`, or its coordinates in `x` and `y`. -/
def publicOf {c : Curve} (r : Json) : Except String (Option (Point c)) := do
  if (r.field? "public").isSome then return Point.decode (← bytes r "public")
  return Point.ofCoordinates? (← number r "x") (← number r "y")

def coordinates {c : Curve} : Point c → Json
  | .infinity => .obj [("infinity", .bool true)]
  | .affine x y _ => .obj [("x", ofNumber x.val), ("y", ofNumber y.val)]

/-- The public key of a private key. -/
def ecPublicKey (r : Json) : Answer := withCurve r fun c => do
  match c.publicKey (← number r "d") with
  | some q => return coordinates q
  | none => return failed "no private key"

/-- Whether a public key is valid (SEC 1, 3.2.2.1). -/
def ecCheck (r : Json) : Answer := withCurve r fun c => do
  return .obj [("valid", .bool (((← publicOf r : Option (Point c))).any Point.isValid))]

/-- The point of a string of bytes (SEC 1, 2.3.4). -/
def ecDecode (r : Json) : Answer := withCurve r fun c => do
  match (Point.decode (← bytes r "public") : Option (Point c)) with
  | some q => return coordinates q
  | none => return failed "no point"

/-- The shared secret of ECDH (SEC 1, 3.3.1), with a public key that has to be valid. -/
def ecdh (r : Json) : Answer := withCurve r fun c => do
  let d ← number r "d"
  match (← publicOf r : Option (Point c)) with
  | some q =>
    if q.isValid then return value? "secret" (Ecdh.derive c d q) "the point at infinity"
    else return failed "no valid public key"
  | none => return failed "no point"

/-- The number of the digest of a request: of `message` with its hash function, or the digest that `digest` is. -/
def digestNumberOf (c : Curve) (r : Json) : Except String Nat := do
  if (r.field? "digest").isSome then return Ecdsa.leftmost c (← bytes r "digest")
  return Ecdsa.digestNumber c (← signatureHash r) (← bytes r "message")

def signature (rs : Option (Nat × Nat)) : Json :=
  match rs with
  | some (r, s) => .obj [("r", ofNumber r), ("s", ofNumber s)]
  | none => failed "no signature"

def ecdsaSign (r : Json) : Answer := withCurve r fun c => do
  return signature (Ecdsa.signNumber c (← digestNumberOf c r) (← number r "d") (← number r "k"))

/-- A signature of deterministic ECDSA, with the number k that it computed. -/
def ecdsaSignDeterministic (r : Json) : Answer := withCurve r fun c => do
  let (h, d, message) := (← signatureHash r, ← number r "d", ← bytes r "message")
  match Ecdsa.deterministicNonce c h d message with
  | none => return failed "no number"
  | some k => match Ecdsa.sign c h d k message with
    | some (r, s) => return .obj [("k", ofNumber k), ("r", ofNumber r), ("s", ofNumber s)]
    | none => return failed "no signature"

/-- Whether a signature is one of a message by a public key, the signature as r and s, or in the encoding of IEEE 1363. -/
def ecdsaVerify (r : Json) : Answer := withCurve r fun c => do
  let some q := (← publicOf r : Option (Point c)) | return .obj [("valid", .bool false)]
  let e ← digestNumberOf c r
  let rs ← if (r.field? "signature").isSome then pure (Ecdsa.decodeP1363 c (← bytes r "signature"))
    else pure (some (← number r "r", ← number r "s"))
  return .obj [("valid", .bool (rs.any fun (rr, ss) => Ecdsa.verifyNumber c e q rr ss))]

/-- X25519 (RFC 7748, 5): the shared secret, and whether it is all zeros (6.1). -/
def x25519 (r : Json) : Answer := do
  match X25519.derive (← bytes r "private") (← bytes r "public") with
  | some secret => return .obj [("secret", Json.ofHex secret), ("zero", .bool (X25519.isAllZero secret))]
  | none => return failed "a key of another length"

/-- The public key of a private key of X25519: its multiple of the base point (6.1). -/
def x25519PublicKey (r : Json) : Answer := do
  return value? "public" (X25519.derive (← bytes r "private") X25519.basePoint) "a key of another length"

/-- Whether bytes are a public key of X25519: 32 of them, which the RFC accepts whatever they are (5). -/
def x25519Check (r : Json) : Answer := do
  return .obj [("valid", .bool ((← bytes r "public").size == 32))]

/-- X448 (RFC 7748, 5): the same three. -/
def x448 (r : Json) : Answer := do
  match X448.derive (← bytes r "private") (← bytes r "public") with
  | some secret => return .obj [("secret", Json.ofHex secret), ("zero", .bool (X25519.isAllZero secret))]
  | none => return failed "a key of another length"
def x448PublicKey (r : Json) : Answer := do
  return value? "public" (X448.derive (← bytes r "private") X448.basePoint) "a key of another length"
def x448Check (r : Json) : Answer := do
  return .obj [("valid", .bool ((← bytes r "public").size == 56))]

/-- The context of a request: none for Ed25519, and the bytes of `context` for Ed25519ctx. -/
def contextOf (r : Json) : Except String (Option ByteArray) := do
  if (r.field? "context").isSome then return some (← bytes r "context") else return none

/-- The public key of a private key of Ed25519 (RFC 8032, 5.1.5). -/
def ed25519PublicKey (r : Json) : Answer := do
  return value? "public" (Ed25519.publicKey (← bytes r "private")) "a key of another length"

/-- A signature of Ed25519 or Ed25519ctx (RFC 8032, 5.1.6). -/
def ed25519Sign (r : Json) : Answer := do
  return value? "signature" (Ed25519.sign (← bytes r "private") (← bytes r "message") (← contextOf r)) "a key or context of another length"

/-- The rule of a request: RFC 8032's own, but for the choices that its `rule` names (spec 063 FR16). -/
def ed25519RuleOf (r : Json) : Ed25519.Rule :=
  let choice (name : String) (default : Bool) := (((r.field? "rule").bind (·.field? name)).bind Json.bool?).getD default
  let rfc := Ed25519.Rule.rfc
  { cofactored := choice "cofactored" rfc.cofactored, reduceK := choice "k modulo L" rfc.reduceK,
    strictKey := choice "strict key" rfc.strictKey, refuseSmallOrder := choice "refuse small order" rfc.refuseSmallOrder }

/-- Whether a signature is one (RFC 8032, 5.1.7), by the rule of the request. -/
def ed25519Verify (r : Json) : Answer := do
  return .obj [("valid", .bool (Ed25519.verify (ed25519RuleOf r) (← bytes r "public") (← bytes r "message") (← bytes r "signature")
    (← contextOf r)))]

/-- Whether bytes are a public key of Ed25519: a point that decodes (RFC 8032, 5.1.3). -/
def ed25519Check (r : Json) : Answer := do
  return .obj [("valid", .bool (Ed25519.decode (← bytes r "public")).isSome)]

end Crypto.Run
