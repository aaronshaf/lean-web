import Net.Gen.Examples.Rfc8448
import Net.Tls.Agreement
import Net.Tls.Records

/-!
# The connections of RFC 8448

What RFC 8448 prints of five connections of TLS 1.3: every secret, key, `Finished`, binder and record in them is computed again
from what goes in.
-/

namespace Net.Test.TlsTraces

open Crypto Net.Tls13 Net.Examples.Rfc8448

/-- A value of a step. -/
def value (step : Step) (name : String) : Bytes :=
  (step.values.lookup name).getD .empty

/-- Whether a step has a value. -/
def has (step : Step) (name : String) : Bool :=
  (step.values.lookup name).isSome

/-- The label between the quotation marks of a step, without "tls13 ". -/
def labelOf (what : String) : String :=
  ((what.splitOn "\"")[1]?.getD "").replace "tls13 " ""

/-- Whether a step of a connection is right, by itself: everything that it computes from the values that it has. All five
connections have `TLS_AES_128_GCM_SHA256`. One that says only that the other side has computed the same has no values. -/
def isRight (step : Step) : Bool :=
  let hash : Kdf := Carrier.kdf .records .sha256
  let own := value step
  let label := labelOf step.what
  if step.values.isEmpty then true
  else if step.what.startsWith "extract secret" then
    Hkdf.extract hash.toHash (if (own "salt").isEmpty then zeros hash else own "salt") (own "IKM") == own "secret"
  else if step.what.startsWith "calculate finished" || step.what.startsWith "calculate PSK binder" then
    -- What the MAC is of stands in the messages, so here is its key only.
    expandLabel hash (own "PRK") "finished" .empty 32 == some (own "expanded")
  else if has step "info" then
    (HkdfLabel.codec.write { length := 32, label := ("tls13 " ++ label).toUTF8, context :=
                             own "hash" }).toOption == some (own "info") &&
      expandLabel hash (own "PRK") label (own "hash") 32 == some (own "expanded")
  else if has step "key info" then
    match Suite.of .TLS_AES_128_GCM_SHA256 with
    | some suite => TrafficKeys.of suite (own "PRK") == some { key := own "key expanded", iv := own "iv expanded" }
    | none => false
  else if step.what == "create an ephemeral x25519 key pair" then
    (offer .x25519 (own "private key")).any fun share => share.key_exchange == own "public key"
  else if step.what == "create an ephemeral P-256 key pair" then
    (offer .secp256r1 (own "private key")).any fun share => share.key_exchange == own "public key"
  else true

/-- How many steps of a connection have something to compute. -/
def computed (steps : List Step) : Nat :=
  (steps.filter fun step => !step.values.isEmpty && !step.what.startsWith "send" && !step.what.startsWith "construct").length

/-- spec 069 FR10: every secret, label, key, `finished_key` and key pair of the five connections of RFC 8448 is what this
library computes from the values before it. -/
def steps_of_rfc8448 : Bool :=
  [simple, resumed, retried, authenticated, compatible].all fun steps => steps.all isRight && computed steps ≥ 14

#guard steps_of_rfc8448

/-- What a connection has at some place in it: the records of each side, one behind the other, open with the keys of that side
which were derived for writing before, and are written again the same. -/
structure Sides where
  client : Option Direction := none
  server : Option Direction := none
  /-- What the server reads with: the client writes with the same, and the text says these keys once. -/
  shared : Option Direction := none
  isRight : Bool := true
  /-- How many records were opened. -/
  count : Nat := 0

/-- One step of the records. -/
def Sides.step (now : Sides) (step : Step) : Sides :=
  let isClient := step.side == "client"
  let own := value step
  if step.what.startsWith "derive write traffic keys" && has step "key info" then
    let direction := (Suite.of .TLS_AES_128_GCM_SHA256).bind (Direction.of · (own "PRK"))
    if isClient then { now with client := direction } else { now with server := direction }
  else if step.what.startsWith "derive read traffic keys" && has step "key info" then
    { now with shared := (Suite.of .TLS_AES_128_GCM_SHA256).bind (Direction.of · (own "PRK")) }
  else if isClient && step.what.startsWith "derive write traffic keys" then { now with client := now.shared }
  else if step.what.startsWith "send" && has step "complete record" then
    let record := own "complete record"
    match if isClient then now.client else now.server with
    | none =>
      let isWritten := (readRecord false (fun _ version => 0x0300 ≤ version) record).any fun
        | (.ok raw, size) => size = record.size && raw.body == own "payload" && raw.write == record
        | _ => false
      { now with isRight := now.isRight && isWritten }
    | some direction =>
      let type : Tls.ContentType := if step.what.startsWith "send handshake" then .handshake
        else if step.what.startsWith "send alert" then .alert else .application_data
      let opened := match readRecord true (fun _ version => version = 0x0303) record with
        | some (.ok raw, size) => match direction.unseal raw with
          | .ok (next, kind, content) => if size = record.size && kind == type && content == own "payload" then some next
              else none
          | .error _ => none
        | _ => none
      let written := direction.seal type (own "payload")
      let isSame := written.any fun (_, bytes) => bytes == record
      if isClient then { now with client := opened, isRight := now.isRight && opened.isSome && isSame, count := now.count + 1 }
      else { now with server := opened, isRight := now.isRight && opened.isSome && isSame, count := now.count + 1 }
  else now

/-- spec 069 FR10: the 27 protected records of the five connections of RFC 8448 open with the keys of their side, and are
written again byte for byte, and so are the records without protection. -/
def records_of_rfc8448 : Bool :=
  let all := [simple, resumed, retried, authenticated, compatible].map fun steps => steps.foldl Sides.step {}
  all.all (·.isRight) && (all.map (·.count)).sum = 27

#guard records_of_rfc8448

end Net.Test.TlsTraces
