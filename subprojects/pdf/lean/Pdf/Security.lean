import Pdf.Password

/-!
# What is encrypted in a file, and by which filter (ISO 32000-2, 7.6.2 and 7.6.6)

Every reader has the standard security handler (7.6.2: 0x50619d14), and here there is no other one. What may be done with an open file is
`Security.permits`, and who shows a file has to keep to that (7.6.4.1: 0x3fceea7c).
-/

namespace Pdf

mutual

/-- An object with each of its strings changed. The value of `Contents` beside `ByteRange` is that of a signature (table 255), and stays: it
is never encrypted (0x7f9fc6ef, 0xc6d9e9d4). -/
def Object.eachString {m : Type → Type} [Monad m] (change : ByteArray → m ByteArray) : Object → m Object
  | .string bytes => return .string (← change bytes)
  | .array items => return .array (← eachItem change items)
  | .dictionary entries => return .dictionary (← eachEntry change (entries.lookup "ByteRange").isSome entries)
  | .stream entries data => return .stream (← eachEntry change false entries) data
  | object => return object

def eachItem {m : Type → Type} [Monad m] (change : ByteArray → m ByteArray) : List Object → m (List Object)
  | [] => return []
  | item :: rest => return (← item.eachString change) :: (← eachItem change rest)

def eachEntry {m : Type → Type} [Monad m] (change : ByteArray → m ByteArray) (isSignature : Bool) : Dictionary → m Dictionary
  | [] => return []
  | (key, value) :: rest => do
    let value ← if isSignature && key == "Contents" then pure value else value.eachString change
    return (key, value) :: (← eachEntry change isSignature rest)

end

/-- What a file is encrypted with, and who has opened it. -/
structure Security where
  handler : Handler
  /-- Who has opened it, with its key; nobody where no password was the right one, but is needed only for some streams. -/
  opened : Option (Access × ByteArray)
  /-- The filters for all strings, for all streams, and for all embedded files that name none of their own: `StrF`, `StmF` and `EFF`. -/
  strings : Method
  streams : Method
  embedded : Method
  /-- The filters of `CF`. -/
  named : List (String × Method)
  /-- The object that is the encryption dictionary, if it is one by itself. -/
  dictionary : Option (Nat × Nat)
  /-- The metadata of the document, if they are not encrypted (table 21, 0x74ec0000). They are known when all objects are. -/
  metadata : Option (Nat × Nat) := none

namespace Security

/-- The method of a crypt filter by its name. `Identity` is always there and is what the standard says, whatever `CF` has by that name
(table 20: 0xd4dfc4f0, 0x83900010, 0xc1ff516c, 0x3ee00fe4). Its data stay as they are (table 26, 0x411520a1). The name of a filter says
nothing of what it does (7.6.4.1: 0x96962923). Revision 4 has RC4 and AES-128, and revision 6 has AES-256 (0x00f8f261, 0x397bbeab). -/
def filter (revision : Nat) (named : List (String × Option Method)) (name : String) : Except Stop Method :=
  if name == "Identity" then .ok .identity
  else match named.lookup name with
    | some (some method) =>
      if method = .identity || (revision = 6) = (method = .aes256) then .ok method else .error (.wrong ⟨0, .encryption⟩)
    | some none => .error (.unsupported s!"the crypt filter {name}, whose method the security handler has to know (table 25)")
    | none => .error (.wrong ⟨0, .encryption⟩)

/-- What the encryption dictionary of a trailer says (0x64954f0b, 0x0cb02d39, 0x35701416). It has to name the standard security handler
(table 20, 0xad93e0cd, 0xfc0d5b3b, 0x5921ec73, 0x73aac329). A file without one is not encrypted (0x2c460ac5). The password is that of its
owner or of a user; without one the empty password is tried (0x7b67366a). A file that needs another one stops with `password` (0x5dde4670,
0x019fee57). When it is needed is said by each filter (table 25: 0x7180e247, 0x0e64860d): as the file opens, which holds without the entry
and for all strings or all streams (0xf86962bf, 0xe0af8b3a), or as an embedded file does (0xe6c510e0, 0x7b93bd42), and only a file with
nothing but such filters opens without one (0xe1aa472f). -/
def of? (place : Place) (trailer : Dictionary) (password : Option String) : Except Stop (Option Security) := do
  let some own := trailer.lookup "Encrypt" | return none
  let entries := (place.follow own).entries
  let common (entry : Entry) := Gen.Encryption.get place entries entry
  let get (entry : Entry) := Gen.StandardEncryption.get place entries entry
  let wrong : Stop := .wrong ⟨0, .encryption⟩
  match common Gen.Encryption.Filter with
  | some (.name "Standard") => pure ()
  | some (.name name) => throw (.unsupported s!"the security handler {name} (7.6.5)")
  | _ => throw wrong
  -- The version says how long the key is (0x4fb44c97, 0x547a9551, 0x04f4b175, 0x1370cbad; table 20, 0xf61527ad), and which revisions go
  -- with it (table 21). The versions 0 and 3 are none of a file (table 20, 0xba471cd2, 0xd91296e9).
  let (version, length) ← match common Gen.Encryption.V, common Gen.Encryption.Length with
    | some (.integer 1), _ => pure (1, 5)
    | some (.integer 2), some (.integer n) => if 40 ≤ n && n ≤ 128 && n % 8 = 0 then pure (2, n.toNat / 8) else throw wrong
    | some (.integer 4), _ => pure (4, 16)
    | some (.integer 5), _ => pure (5, 32)
    | some (.integer 6), _ => throw (.unsupported "AES-GCM (ISO/TS 32003)")
    | _, _ => throw wrong
  let revision ← match version, get Gen.StandardEncryption.R with
    | _, some (.integer 5) => throw (.unsupported "revision 5 of the standard security handler, which no standard has (table 21)")
    | 1, some (.integer 2) => pure 2
    | 1, some (.integer 3) | 2, some (.integer 3) => pure 3
    | 4, some (.integer 4) => pure 4
    | 5, some (.integer 6) => pure 6
    | _, _ => throw wrong
  let bytes (entry : Entry) (size : Nat) : Except Stop ByteArray :=
    match get entry with
    | some (.string bytes) => if bytes.size = size then .ok bytes else .error wrong
    | _ => .error wrong
  let size := if revision = 6 then 48 else 32
  let sixth (entry : Entry) (size : Nat) := if revision = 6 then bytes entry size else .ok .empty
  let encryptsMetadata := match get Gen.StandardEncryption.EncryptMetadata with
    | some (.boolean false) => version < 4
    | _ => true
  let some (.integer permissions) := get Gen.StandardEncryption.P | throw wrong
  let identifier := match (trailer.lookup "ID").map place.follow with
    | some (.array (first :: _)) => match place.follow first with
      | .string bytes => bytes
      | _ => .empty
    | _ => .empty
  let handler : Handler := {
    revision, length, permissions, encryptsMetadata, identifier
    owner := ← bytes Gen.StandardEncryption.O size
    user := ← bytes Gen.StandardEncryption.U size
    ownerKey := ← sixth Gen.StandardEncryption.OE 32
    userKey := ← sixth Gen.StandardEncryption.UE 32
    sealed := ← sixth Gen.StandardEncryption.Perms 16 }
  -- Which filter for what (0x90efb763, 0xed07865c, 0x09e9afc8; table 20: 0x0a038b04, 0xdb545ea2, 0x1b856403, 0x097b79e1, 0xf1dab652;
  -- 7.6.4.1: 0xd9765052). There are three methods (table 25, 0x5e14cc9a, 0x82ae6b5e), and all filters have the one key of the file
  -- (0x6730a2e8).
  let filters := ((common Gen.Encryption.CF).map Object.entries |>.getD []).map fun (name, own) => (name, (place.follow own).entries)
  let named : List (String × Option Method) := filters.map fun (name, own) =>
    (name, match Gen.CryptFilter.get place own Gen.CryptFilter.CFM with
      | some (.name "V2") => some .rc4
      | some (.name "AESV2") => some .aes128
      | some (.name "AESV3") => some .aes256
      -- The security handler decrypts by itself, or in a way that nobody knows (0x96f6d2aa, 0x8addde14).
      | _ => none)
  let default (entry : Entry) : Except Stop Method :=
    match common entry with
    | some (.name name) => filter revision named name
    | _ => .error wrong
  let (strings, streams) ← if version < 4 then pure (.rc4, .rc4) else pure (← default Gen.Encryption.StrF, ← default Gen.Encryption.StmF)
  let embedded ← if version < 4 || (common Gen.Encryption.EFF).isNone then pure streams else default Gen.Encryption.EFF
  let opened ← match password with
    | some password => pure ((← Handler.bytesOf? revision password).bind handler.open?)
    | none => pure (handler.openWithout?.map (.user, ·))
  let opensAlone := strings = .identity && streams = .identity && filters.all fun (name, own) =>
    name == "Identity" || Gen.CryptFilter.get place own Gen.CryptFilter.AuthEvent == some (.name "EFOpen")
  if opened.isNone && !opensAlone then throw .password
  return some {
    handler, opened, strings, streams, embedded
    -- A stream that names a filter of another revision has none.
    named := named.filterMap fun (name, _) => (filter revision named name).toOption.map (name, ·)
    dictionary := own.reference? }

/-- The metadata that stand in the file as they are, if it says so: those of the catalog, which can be in a stream itself. -/
def withMetadata (security : Security) (place : Place) (trailer : Dictionary) : Security :=
  let catalog := (Gen.Trailer.get place trailer Gen.Trailer.Root).map Object.entries |>.getD []
  { security with metadata := if security.handler.encryptsMetadata then none else (catalog.lookup "Metadata").bind Object.reference? }

/-- What is wrong with an open file: `P` or `EncryptMetadata` say something else than `Perms`, so somebody has changed them (algorithm 2.A,
step f: 0x520c0ca3; algorithm 13: 0xf84c4908, 0xd17f30cc). Only revision 6 has that. -/
def faults (security : Security) : List Fault :=
  if security.handler.revision = 6 && security.opened.any fun (_, key) => !security.handler.confirms key then [⟨0, .permissions⟩] else []

/-- What whoever has opened the file may do with it: its owner everything (0xbe3fca1e, 0x051c7c25), and everybody else what the file says
(0x7dfec6a9). In revision 6 that is what `Perms` says, which nobody can change without the key (algorithm 2.A, step f: 0x2fcaf431). -/
def permits (security : Security) (operation : Handler.Operation) : Bool :=
  match security.opened with
  | some (.owner, _) => true
  | some (.user, key) =>
    match security.handler.revision, security.handler.sealedPermissions? key with
    | 6, some (permissions, _) => { security.handler with permissions }.permits operation
    | _, _ => security.handler.permits operation
  | none => security.handler.permits operation

/-- Data without their encryption; nothing where they have none that is right, or where nobody has opened the file (0x928e7126, 0xccbfefc1;
table 25: 0x1a34c43d, 0xf86962bf, 0xe6c510e0, 0xe0af8b3a). -/
def decrypt (security : Security) (method : Method) (number generation : Nat) (data : ByteArray) (isObjectKey : Bool := true) :
    Option ByteArray :=
  if method = .identity then some data
  else security.opened.bind fun (_, key) => method.decrypt (if isObjectKey then method.objectKey key number generation else key) data

/-- An object that stands by itself in the file, with its strings decrypted. The encryption dictionary has none that are encrypted
(0x92489b00, 0xbd7e22f6). -/
def unlock (security : Security) (number generation : Nat) (object : Object) : Option Object :=
  if security.dictionary = some (number, generation) then some object
  else object.eachString (m := Option) (security.decrypt security.strings number generation)

/-- The filter that a stream names for itself: `Crypt`, which has to be the first one (7.4.10: 0xabc7d45c, 0xe4a52d05, 0xe37759fc,
0xafccc9d9; 7.6.6: 0x1d51f543, 0x87671552). -/
def ownFilter? (place : Place) (entries : Dictionary) : Option String :=
  match Filter.named place entries with
  | .ok (("Crypt", parameters) :: _) =>
    match Gen.CryptParameters.get place parameters Gen.CryptParameters.Name with
    | some (.name name) => some name
    | _ => some "Identity"
  | _ => none

/-- The method for the data of a stream, and whether their key is the one of the object. Nothing where the stream asks for a filter that the
file does not have.

- A stream with a filter of its own has the key of the file as it is (7.4.10: 0x06da3450, 0x40dd5321).
- Cross-reference streams are not encrypted (7.5.8.2: 0x4cd7dde4, 0x45d310fe; table 20: 0x1eebe760), and neither are the metadata if the
  file says so.
- Embedded files are encrypted like all others (0x5e0adb6e), and can have another filter (table 20: 0x9a154e5e), which the files that `RF`
  leads to have, too (0x6b59da67). -/
def streamMethod? (security : Security) (place : Place) (isEmbedded : Bool) (number generation : Nat) (entries : Dictionary) :
    Option (Method × Bool) :=
  match ownFilter? place entries with
  | some "Identity" => some (.identity, false)
  | some name => (security.named.lookup name).map (·, false)
  | none =>
    if place.follow ((entries.lookup "Type").getD .null) == .name "XRef" || security.metadata = some (number, generation) then
      some (.identity, false)
    else some (if isEmbedded then security.embedded else security.streams, true)

/-- The data of a stream without their encryption, before any other filter is undone (7.6.3.3: 0xf2250ab3, 0x56814b1a). -/
def streamData (security : Security) (place : Place) (isEmbedded : Bool) (number generation : Nat) (entries : Dictionary)
    (data : ByteArray) : Option ByteArray :=
  (security.streamMethod? place isEmbedded number generation entries).bind fun (method, isObjectKey) =>
    security.decrypt method number generation data isObjectKey

end Security
end Pdf
