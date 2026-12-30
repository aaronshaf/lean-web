import Crypto.Hash.Sha2
import Pdf.Encryption
import Pdf.Gen.Constants
import Pdf.Gen.Data.Fonts

/-!
# The standard security handler (ISO 32000-2, 7.6.4)

A file can have two passwords, one of its owner and one of its users (0x16e7abe3). Each of them opens it, and the empty one is tried without
asking. The entries `O` and `U` of the encryption dictionary say whether a password is one of the two (0x0147ebbe), and lead to the key of
the file. The algorithms have the numbers of the standard here, each for who reads a file and for who writes one. What a writer draws by
chance is given to them.
-/

namespace Pdf

open Crypto (Block ofNatLE toNatLE toNatBE)

/-- What an encryption dictionary has for the standard security handler (tables 20 and 21; 7.6.4.4.1: 0x2af3d18c), and what else is needed
of the file. -/
structure Handler where
  /-- 2 to 4, or 6 (table 21, 0x1f56be77, 0x8f3f9a88). -/
  revision : Nat
  /-- How many bytes the key of the file has. -/
  length : Nat
  /-- `O` and `U` (table 21, 0xbd2612fb, 0x4cb97fde) -/
  owner : ByteArray := .empty
  user : ByteArray := .empty
  /-- `OE`, `UE` and `Perms`, which only revision 6 has (table 21, 0x4b332b19, 0x78ef2e25). -/
  ownerKey : ByteArray := .empty
  userKey : ByteArray := .empty
  sealed : ByteArray := .empty
  /-- `P` (table 21, 0xdacc591d) -/
  permissions : Int
  encryptsMetadata : Bool := true
  /-- The first of the two byte strings of `ID` in the trailer. -/
  identifier : ByteArray := .empty

/-- Who has opened a file: its owner, who may do everything (0xbe3fca1e, 0x051c7c25), or a user, who may do what the file says
(0x7dfec6a9). -/
inductive Access where
  | owner
  | user
deriving DecidableEq, Repr, Inhabited

namespace Handler

/-- `P` as 32 bits (0xea41ced3). -/
def permissionBits (handler : Handler) : Nat := (handler.permissions % 2 ^ 32).toNat

/-- What the permissions of a file are about (table 22; 7.6.4.1: 0xde474577, 0x30c3e7c6, 0x179074e8). -/
inductive Operation where
  | print
  /-- With all of its details. -/
  | printFaithfully
  | modify
  | copy
  | annotate
  | fillForms
  | assemble
deriving DecidableEq, Repr, Inhabited

/-- Whether a bit of `P` is 1, by its number from 1 (0x06f4b40e, 0xa21de761). -/
def isSet (handler : Handler) (bit : Nat) : Bool := handler.permissionBits.testBit (bit - 1)

/-- Whether a user may do something (0x239c1ee9, 0xc149bfe9). Only eight bits say anything (0x0bc3894b), and the one with the number 10 is
ignored (table 22, 0x01aad503). From revision 3 on the bits 9 and 11 allow parts of what 6 and 4 allow, and 12 says whether a print may be
faithful (0xd744d308). Before that these four say nothing. What a program for people who can't see gives them is no copy (0xd737adbf,
0xfc645cdc). -/
def permits (handler : Handler) : Operation → Bool
  | .print => handler.isSet 3
  | .printFaithfully => handler.isSet 3 && (handler.revision = 2 || handler.isSet 12)
  | .modify => handler.isSet 4
  | .copy => handler.isSet 5
  | .annotate => handler.isSet 6
  | .fillForms => handler.isSet 6 || handler.revision ≠ 2 && handler.isSet 9
  | .assemble => handler.isSet 4 || handler.revision ≠ 2 && handler.isSet 11

/-! ## Revisions 2 to 4 -/

def md5 (bytes : ByteArray) : ByteArray := Crypto.Md5.digest { bytes }

/-- 32 bytes of a password: its first ones, and where it has fewer, more from a string that is always the same (algorithm 2, step a:
0xb7ed1611, 0x086e7722, 0x1e93547c, 0xb4a3fb3d). -/
def padded (password : ByteArray) : ByteArray := (password ++ Gen.passwordPadding).extract 0 32

/-- The digest of the first bytes of a digest, so many times. -/
def digested : (times first : Nat) → ByteArray → ByteArray
  | 0, _, digest => digest
  | times + 1, first, digest => digested times first (md5 (digest.extract 0 first))

/-- The key of a file from the password of a user (algorithm 2, 7.6.4.3.2): a digest of the password (0xfbbbb415), `O` (0x05a54389), `P`
with its low byte first (0xf661ad23), the file's identifier (0x115027d2), and four bytes more in revision 4 if the metadata are not
encrypted (0x705a7dcb). From revision 3 on 50 times the digest of as many bytes as the key has (0x60538f7e, 0xd20ed1e3). -/
def fileKey (handler : Handler) (password : ByteArray) : ByteArray :=
  let all := padded password ++ handler.owner ++ ofNatLE 4 handler.permissionBits ++ handler.identifier
  let digest := md5 (if 4 ≤ handler.revision && !handler.encryptsMetadata then all ++ ⟨#[255, 255, 255, 255]⟩ else all)
  (if 3 ≤ handler.revision then digested 50 handler.length digest else digest).extract 0 handler.length

/-- RC4 one time after the other, with the key and a number that is exclusive-or'd to each of its bytes. -/
def chained (key : ByteArray) : (counters : List Nat) → ByteArray → Option ByteArray
  | [], data => some data
  | counter :: rest, data => (Crypto.Rc4.apply ⟨(key.toList.map (· ^^^ counter.toUInt8)).toArray⟩ data).bind (chained key rest)

/-- The numbers for that: in revision 2 the key is used once as it is, and from 3 on it is with 1 to 19 as well. -/
def counters (handler : Handler) : List Nat := if handler.revision = 2 then [0] else List.range 20

/-- The key that the password of an owner gives (algorithm 3, 7.6.4.4.2, steps a to d: 0xec6e6baa, 0x89794260, 0x7b0e9435). -/
def ownerSecret (handler : Handler) (password : ByteArray) : ByteArray :=
  let digest := md5 (padded password)
  (if 3 ≤ handler.revision then digested 50 16 digest else digest).extract 0 handler.length

/-- `O`: the password of the user, encrypted with that key (algorithm 3, steps e to h: 0x9505425e, 0x6cd28aaf, 0xa4fa9c89, 0x0ad40d6a). A
file without a password for its owner has that of the user there (0xfd72352d). -/
def ownerEntry (handler : Handler) (owner user : ByteArray) : Option ByteArray :=
  chained (handler.ownerSecret owner) handler.counters (padded user)

/-- What says whether a key is the right one: the 32 bytes for short passwords in revision 2 (algorithm 4, 7.6.4.4.3: 0xb4d5e2d2,
0xfcb12de4, 0x62eb55aa), and from 3 on the digest of them and of the file's identifier (algorithm 5, 7.6.4.4.4: 0x5eb6e957, 0xc31a6dc0,
0x3929a1bd, 0xcdfa6898), encrypted with it. -/
def userCheck (handler : Handler) (key : ByteArray) : Option ByteArray :=
  chained key handler.counters (if handler.revision = 2 then Gen.passwordPadding else md5 (Gen.passwordPadding ++ handler.identifier))

/-- `U`, which from revision 3 on ends with 16 bytes that say nothing (0x424f2190). -/
def userEntry (handler : Handler) (user : ByteArray) : Option ByteArray :=
  (handler.userCheck (handler.fileKey user)).map fun check => if handler.revision = 2 then check else check ++ Crypto.zeros 16

/-- The key of the file if this is the password of a user (algorithm 6, 7.6.4.4.5: 0x56d80817, 0xd54b516c, 0x1ef89852). -/
def asUser (handler : Handler) (password : ByteArray) : Option ByteArray :=
  let key := handler.fileKey password
  let own := if handler.revision = 2 then handler.user else handler.user.extract 0 16
  if handler.userCheck key = some own then some key else none

/-- The key of the file if this is the password of its owner (algorithm 7, 7.6.4.4.6): it gives that of the user (0x8c58220c, 0xd719d56a,
0xa413f1e4, 0xe70adf3f), which is then tried (0xd98adf7c, 0x4c8b71dc, 0x577fa090). -/
def asOwner (handler : Handler) (password : ByteArray) : Option ByteArray :=
  (chained (handler.ownerSecret password) handler.counters.reverse handler.owner).bind handler.asUser

/-! ## Revision 6 -/

/-- So many times the same bytes. -/
def times : Nat → ByteArray → ByteArray
  | 0, _ => .empty
  | count + 1, bytes => bytes ++ times count bytes

/-- The digest that revision 6 has for its passwords (algorithm 2.B, 7.6.4.3.4). `behind` stands behind the password at first, and `user` is
`U` where the password is that of an owner (0x43c9741b, 0x219433f5), and empty otherwise.

After the first digest (0x95dd730a) come at least 64 rounds (0x4b219c2b). A round encrypts 64 copies of the password and the digest of
before (0x04ed2dc1, 0xa2aece9b), and takes the digest of that with one of three functions, which its first 16 bytes choose (0x5fb6e578,
0xf5eab965, 0x4fc65024, 0x0d08b35a). From then on the last byte of what was encrypted says whether there is one more (0xc54b1dbb,
0x653fa455, 0xfdb3bc37). A byte is at most 255, so the round with the number 287 is the last one, and 32 bytes of its digest are the result
(0xb74b3966). -/
def hash (password behind user : ByteArray) : Option ByteArray :=
  (rounds 287 (Crypto.Sha2.digest256 { bytes := password ++ behind ++ user })).map (·.extract 0 32)
where
  /-- `left` rounds at most, of 287. -/
  rounds : (left : Nat) → ByteArray → Option ByteArray
    | 0, digest => some digest
    | left + 1, digest => do
      let cipher ← Crypto.Aes.withKey (digest.extract 0 16)
      let sealed ← Crypto.Cbc.encrypt cipher (.read digest 16) (times 64 (password ++ digest ++ user))
      let digest := match toNatBE (sealed.extract 0 16) % 3 with
        | 0 => Crypto.Sha2.digest256 { bytes := sealed }
        | 1 => Crypto.Sha2.digest384 { bytes := sealed }
        | _ => Crypto.Sha2.digest512 { bytes := sealed }
      -- The number of the next round.
      let round := 287 - left
      if 64 ≤ round && sealed[sealed.size - 1]!.toNat + 32 ≤ round then some digest else rounds left digest

/-- AES-256 for whole blocks, with a vector of zeros (algorithms 8 and 9). -/
def sealKey (secret key : ByteArray) : Option ByteArray := (Crypto.Aes.withKey secret).bind (Crypto.Cbc.encrypt · .zero key)
def openKey (secret sealed : ByteArray) : Option ByteArray := (Crypto.Aes.withKey secret).bind (Crypto.Cbc.decrypt · .zero sealed)

/-- `U` and `UE`, or `O` and `OE` with `U` as `user`, for a password and the key of the file (algorithm 8, 7.6.4.4.7: 0xf9c89206,
0x7c5feaae, 0xf3fd4d7d, 0xb6ba43de, 0x0da4232a; algorithm 9, 7.6.4.4.8: 0x452c39c0, 0x3cf6c7e8, 0xa7d02ed7, 0x4d65ca77). The two salts are
eight bytes each, drawn by chance (0xe0c4b33a, 0xa64ea3f8, 0x42527c81, 0x17e3a1f2, 0x922fe5fc). -/
def entries6 (password user key validation secretSalt : ByteArray) : Option (ByteArray × ByteArray) := do
  let check ← hash password validation user
  let sealed ← sealKey (← hash password secretSalt user) key
  return (check ++ validation ++ secretSalt, sealed)

/-- The key of the file if a password is that of an entry: 32 bytes to compare and the two salts (algorithm 2.A, 7.6.4.3.3: 0x120c5213,
0x5186bff2, 0x38fab996, 0xbe3f3cf2, 0xbc749f71, 0x5b155b7c, 0xde93b9ae, 0x9100f7e4, 0xba040ece, 0xb30a7e5f, 0x90b97092; algorithm 11,
7.6.4.4.10: 0x0600cddf, 0x4b553860; algorithm 12, 7.6.4.4.11: 0x55c2dc01, 0xa6304b2f). -/
def as6 (password user entry sealed : ByteArray) : Option ByteArray := do
  let check ← hash password (entry.extract 32 40) user
  if check = entry.extract 0 32 then openKey (← hash password (entry.extract 40 48) user) sealed else none

/-- `Perms`: the permissions once more, encrypted with the key of the file (algorithm 10, 7.6.4.4.9: 0x3dd0e187, 0x8137ca6c, 0x95e325ca,
0xbc96f7a1, 0x3092a4a8, 0x2f2c1399, 0x5c1d55fd, 0xcd416a61), with four bytes drawn by chance. -/
def sealPermissions (handler : Handler) (key chance : ByteArray) : Option ByteArray :=
  let block := ofNatLE 4 handler.permissionBits ++ ⟨#[255, 255, 255, 255]⟩
    ++ (if handler.encryptsMetadata then "T" else "F").toUTF8 ++ "adb".toUTF8 ++ chance
  (Crypto.Aes.withKey key).map fun cipher => (cipher.encrypt (.read block 0)).bytes

/-- What `Perms` says: the permissions as 32 bits, and whether the metadata are encrypted (algorithm 2.A, step f: 0x7c79fb3e, 0xfa67bb40,
0x2fcaf431; algorithm 13, 7.6.4.4.12: 0x8714133e, 0xd17f30cc). Nothing where the key of the file has not encrypted it. -/
def sealedPermissions? (handler : Handler) (key : ByteArray) : Option (Nat × Bool) := do
  let cipher ← Crypto.Aes.withKey key
  let block := (cipher.decrypt (.read handler.sealed 0)).bytes
  guard (handler.sealed.size = 16 && block.extract 9 12 = "adb".toUTF8)
  let encryptsMetadata ← [true, false].find? fun is => block.extract 8 9 = (if is then "T" else "F").toUTF8
  return (toNatLE (block.extract 0 4), encryptsMetadata)

/-- Whether `P` and `EncryptMetadata` say the same as `Perms`, so that nobody has changed them (algorithm 2.A, step f: 0x520c0ca3; algorithm
13: 0xf84c4908, 0xd17f30cc). -/
def confirms (handler : Handler) (key : ByteArray) : Bool :=
  handler.sealedPermissions? key = some (handler.permissionBits, handler.encryptsMetadata)

/-! ## Opening a file -/

/-- The bytes of a password. Up to revision 4 it is written in PDFDocEncoding (0xe71426c5, 0x9177f019, 0x87081d9f), and one with other
characters is none. In revision 6 it is Unicode (0x3b36cbca), brought into one form by SASLprep, as UTF-8, and cut after 127 bytes
(0x2f5c2093, 0xd4fc9c76, 0x7bf3cac4, 0x296d705d). Printable characters of ASCII stay as they are there; others wait for the tables of RFC
3454. -/
def bytesOf? (revision : Nat) (password : String) : Except Stop (Option ByteArray) :=
  if revision ≤ 4 then
    let code (c : Char) : Option UInt8 := (Gen.pdfDocEncoding.find? (·.unicode == some c.toNat)).map (·.code.toUInt8)
    .ok ((password.toList.mapM code).map fun codes => ⟨codes.toArray⟩)
  else if password.toList.all fun c => ' ' ≤ c && c ≤ '~' then .ok (some (password.toUTF8.extract 0 127))
  else if password.toList.all fun c => c.toNat < 128 then .ok none
  else .error (.unsupported "a password with characters outside of ASCII (SASLprep, RFC 4013)")

/-- The key of the file for a password that somebody gives: that of the owner, or that of a user. -/
def open? (handler : Handler) (password : ByteArray) : Option (Access × ByteArray) :=
  if handler.revision ≤ 4 then
    match handler.asOwner password with
    | some key => some (.owner, key)
    | none => (handler.asUser password).map (.user, ·)
  else
    match as6 password handler.user handler.owner handler.ownerKey with
    | some key => some (.owner, key)
    | none => (as6 password .empty handler.user handler.userKey).map (.user, ·)

/-- The key of the file without anybody being asked: with the empty password of a user (0x7b67366a, 0xb15e0422). -/
def openWithout? (handler : Handler) : Option ByteArray :=
  if handler.revision ≤ 4 then handler.asUser .empty else as6 .empty .empty handler.user handler.userKey

end Handler
end Pdf
