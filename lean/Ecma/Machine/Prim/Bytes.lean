import Ecma.Format
import Ecma.Machine.Prim.Basic

/-!
# Data Blocks and bytes

"The Data Block specification type is used to describe a distinct and mutable sequence of byte-sized (8 bit) numeric
values" (§6.2.9). A block is a Record of the store whose elements are its bytes. The bytes of Numbers and BigInts are those
of §25.1.3.14 and §25.1.3.17, with the formats of `Ecma.Format`.
-/

namespace Ecma.Machine.Prim

open Notation

variable {M : Model}

/-! ## Data Blocks (§6.2.9, §25.1.3) -/

/-- How many bytes a block can have here: 32 MiB, for which a run takes 2.6 GB. An implementation may create a larger one, and then the run stops (spec 011 FR8). -/
def blockCapacity : Nat := 33554432

/-- Whether an implementation could create a block with `n` bytes. -/
def fitsBlock (M : Model) (n : Nat) : Bool := Nat.ble n M.limits.dataBlockBytes

/-- A new block of a kind. "A Data Block value is created with a fixed number of bytes that each have the initial value 0"
(§6.2.9). -/
def newBlock (kind : Name) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math (.int (.ofNat n))] => match Nat.ble n blockCapacity with
    | true => match M.alloc σ kind [] with
      | (r, σ) => .ok (.record r) (M.setElems σ r (List.replicate n (nat 0)))
    | false => .fail (.limit n%"Data Block size") σ
  | _ => badArgs σ

def newDataBlock (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) := newBlock n%"Data Block" args σ

/-- A block that agents share also has the events that wrote each byte last (`Ecma.Machine.Memory`). -/
def newSharedDataBlock (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match newBlock n%"Shared Data Block" args σ with
  | .ok (.record r) σ => match M.alloc σ n%"List" [] with
    | (ws, σ) => .ok (.record r) (M.setField (M.setElems σ ws (List.replicate (M.length σ r) (.rest []))) r n%"Writes" (.list ws))
  | result => result

def byteCount (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.record r] => pure (nat (M.length σ r)) σ
  | _ => badArgs σ

/-- `n` elements of a block from index `i` on; `none` when it ends before. -/
def elementsAt (σ : M.Store) (r : Ref) : (n i : Nat) → Option (List (Value M))
  | 0, _ => some []
  | n + 1, i => match M.elem σ r i, elementsAt σ r n (i + 1) with
    | some v, some vs => some (v :: vs)
    | _, _ => none

/-- `elementsAt` in a loop. -/
def elementsAtLoop (σ : M.Store) (r : Ref) : (done : List (Value M)) → (n i : Nat) → Option (List (Value M))
  | done, 0, _ => some done.reverse
  | done, n + 1, i => match M.elem σ r i with
    | some v => elementsAtLoop σ r (v :: done) n (i + 1)
    | none => none

theorem elementsAtLoop_eq (σ : M.Store) (r : Ref) : ∀ (n i : Nat) (done : List (Value M)),
    elementsAtLoop σ r done n i = (elementsAt σ r n i).map (done.reverse ++ ·)
  | 0, _, done => by simp [elementsAtLoop, elementsAt]
  | n + 1, i, done => by
    rw [elementsAtLoop, elementsAt]
    cases M.elem σ r i with
    | none => rfl
    | some v => simp only [elementsAtLoop_eq σ r n]; cases elementsAt σ r n (i + 1) <;> simp

def elementsAtByLoop (σ : M.Store) (r : Ref) (n i : Nat) : Option (List (Value M)) := elementsAtLoop σ r [] n i

@[csimp] theorem elementsAt_eq : @elementsAt = @elementsAtByLoop := by
  funext M σ r n i; rw [elementsAtByLoop, elementsAtLoop_eq]; cases elementsAt σ r n i <;> rfl

def bytesAt (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.record r, .math (.int (.ofNat i)), .math (.int (.ofNat n))] => match elementsAt σ r n i with
    | some vs => newList vs σ
    | none => .fail (.stuck n%"block index") σ
  | _ => badArgs σ

/-! ## Numbers as bytes -/

/-- The natural number with these bytes, the lowest first. -/
def ofBytes : List Nat → Nat
  | [] => 0
  | b :: bs => b + 256 * ofBytes bs

/-- `ofBytes` in a loop, from the last byte on. -/
def ofBytesLoop (bs : List Nat) : Nat := bs.reverse.foldl (fun n b => b + 256 * n) 0

@[csimp] theorem ofBytes_eq : @ofBytes = @ofBytesLoop := by
  funext bs
  rw [ofBytesLoop, List.foldl_reverse]
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [ofBytes, List.foldr_cons, ← ih]

/-- The lowest `n` bytes of a number, the lowest first. -/
def toBytes : (n k : Nat) → List Nat
  | 0, _ => []
  | n + 1, k => Nat.mod k 256 :: toBytes n (Nat.div k 256)

/-- `toBytes` in a loop. -/
def toBytesLoop : (done : List Nat) → (n k : Nat) → List Nat
  | done, 0, _ => done.reverse
  | done, n + 1, k => toBytesLoop (Nat.mod k 256 :: done) n (Nat.div k 256)

theorem toBytesLoop_eq : ∀ (n k : Nat) (done : List Nat), toBytesLoop done n k = done.reverse ++ toBytes n k
  | 0, _, _ => by simp [toBytesLoop, toBytes]
  | n + 1, k, done => by rw [toBytesLoop, toBytes, toBytesLoop_eq]; simp

def toBytesByLoop (n k : Nat) : List Nat := toBytesLoop [] n k

@[csimp] theorem toBytes_eq : @toBytes = @toBytesByLoop := by
  funext n k; rw [toBytesByLoop, toBytesLoop_eq]; rfl

/-- The bytes that a List holds. -/
def bytesOf (σ : M.Store) : Value M → Option (List Nat)
  | .list r => natsOf (M.elems σ r)
  | _ => none

def floatFromBytes (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [bytes, .enum f] => match bytesOf σ bytes, Format.named? f with
    | some bs, some f => pure (.num (ofView (f.decode (ofBytes bs)))) σ
    | _, _ => badArgs σ
  | _ => badArgs σ

def floatToBytes (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.num x, .enum f] => match Format.named? f with
    | some f => newList ((toBytes f.bytes (f.encode (M.numView x))).map nat) σ
    | none => badArgs σ
  | _ => badArgs σ

def unsignedFromBytes (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [bytes] => match bytesOf σ bytes with
    | some bs => pure (nat (ofBytes bs)) σ
    | none => badArgs σ
  | _ => badArgs σ

/-- The integer that `n` bytes are in two's complement. -/
def signedOf (n k : Nat) : Int :=
  match Nat.blt (2 * k) (Nat.pow 256 n) with
  | true => .ofNat k
  | false => .ofNat k - .ofNat (Nat.pow 256 n)

def signedFromBytes (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [bytes] => match bytesOf σ bytes with
    | some bs => pure (int (signedOf bs.length (ofBytes bs))) σ
    | none => badArgs σ
  | _ => badArgs σ

/-- A negative integer in two's complement is the natural number that differs from it by a multiple of `2 ^ (8 * n)`. -/
def integerToBytes (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math (.int k), .math (.int (.ofNat n))] =>
    newList ((toBytes n (Int.emod k (.ofNat (Nat.pow 256 n))).toNat).map nat) σ
  | _ => badArgs σ

/-- A value of one of the formats is a Number here: every value of binary16 and binary32 is one of binary64. -/
def convert (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.num x, .enum f] => match Format.named? f with
    | some f => pure (.num (ofView (f.decode (f.encode (M.numView x))))) σ
    | none => badArgs σ
  | _ => badArgs σ

def numberOf (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.num x] => pure (.num x) σ
  | _ => badArgs σ

/-! ## Base64 (RFC 4648) -/

/-- The character for 6 bits, as a code unit; the last two depend on the encoding. -/
def digit64 (url : Bool) (n : Nat) : Nat :=
  match Nat.blt n 26, Nat.blt n 52, Nat.blt n 62, Nat.beq n 62, url with
  | true, _, _, _, _ => 0x41 + n
  | _, true, _, _, _ => 0x61 + (n - 26)
  | _, _, true, _, _ => 0x30 + (n - 52)
  | _, _, _, true, false => 0x2B
  | _, _, _, true, true => 0x2D
  | _, _, _, false, false => 0x2F
  | _, _, _, false, true => 0x5F

/-- The 6 bits that a character of base64 stands for (section 4). -/
def value64 (u : Nat) : Option Nat :=
  match Nat.ble 0x41 u && Nat.ble u 0x5A, Nat.ble 0x61 u && Nat.ble u 0x7A, Nat.ble 0x30 u && Nat.ble u 0x39,
      Nat.beq u 0x2B, Nat.beq u 0x2F with
  | true, _, _, _, _ => some (u - 0x41)
  | _, true, _, _, _ => some (u - 0x61 + 26)
  | _, _, true, _, _ => some (u - 0x30 + 52)
  | _, _, _, true, _ => some 62
  | _, _, _, _, true => some 63
  | _, _, _, _, _ => none

/-- 3 bytes are 4 characters; at the end, 1 byte is 2 characters and 2 bytes are 3, and padding fills them up. -/
def encode64 (url omitPadding : Bool) : List Nat → List Nat
  | a :: b :: c :: rest =>
    let n := (a * 256 + b) * 256 + c
    digit64 url (Nat.div n 262144) :: digit64 url (Nat.mod (Nat.div n 4096) 64) ::
      digit64 url (Nat.mod (Nat.div n 64) 64) :: digit64 url (Nat.mod n 64) :: encode64 url omitPadding rest
  | [a, b] =>
    let n := (a * 256 + b) * 4
    digit64 url (Nat.div n 4096) :: digit64 url (Nat.mod (Nat.div n 64) 64) :: digit64 url (Nat.mod n 64) ::
      match omitPadding with
      | true => []
      | false => [0x3D]
  | [a] =>
    let n := a * 16
    digit64 url (Nat.div n 64) :: digit64 url (Nat.mod n 64) ::
      match omitPadding with
      | true => []
      | false => [0x3D, 0x3D]
  | [] => []

/-- `encode64` in a loop: three bytes at a time, and then the last ones. -/
def encode64Loop (url omitPadding : Bool) : (done : List Nat) → List Nat → List Nat
  | done, a :: b :: c :: rest =>
    let n := (a * 256 + b) * 256 + c
    encode64Loop url omitPadding (digit64 url (Nat.mod n 64) :: digit64 url (Nat.mod (Nat.div n 64) 64) ::
      digit64 url (Nat.mod (Nat.div n 4096) 64) :: digit64 url (Nat.div n 262144) :: done) rest
  | done, [a, b] =>
    let n := (a * 256 + b) * 4
    done.reverseAux (digit64 url (Nat.div n 4096) :: digit64 url (Nat.mod (Nat.div n 64) 64) :: digit64 url (Nat.mod n 64) ::
      match omitPadding with
      | true => []
      | false => [0x3D])
  | done, [a] =>
    let n := a * 16
    done.reverseAux (digit64 url (Nat.div n 64) :: digit64 url (Nat.mod n 64) ::
      match omitPadding with
      | true => []
      | false => [0x3D, 0x3D])
  | done, [] => done.reverse

theorem encode64Loop_eq (url omitPadding : Bool) : ∀ (done bs : List Nat),
    encode64Loop url omitPadding done bs = done.reverse ++ encode64 url omitPadding bs
  | done, a :: b :: c :: rest => by rw [encode64Loop, encode64, encode64Loop_eq]; simp
  | done, [] | done, [_] | done, [_, _] => by simp [encode64Loop, encode64, List.reverseAux_eq]

def encode64ByLoop (url omitPadding : Bool) (bs : List Nat) : List Nat := encode64Loop url omitPadding [] bs

@[csimp] theorem encode64_eq : @encode64 = @encode64ByLoop := by
  funext url omitPadding bs; rw [encode64ByLoop, encode64Loop_eq]; rfl

def base64 (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [bytes, .str kind, .bool omitPadding] => match bytesOf σ bytes with
    | some bs => match stringOf (encode64 (M.strIs kind (M.strLit u%"base64url")) omitPadding bs) with
      | .ok s => pure (.text s) σ
      | .error why => .fail why σ
    | none => badArgs σ
  | _ => badArgs σ

def bytesOfBase64 (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.str s] => match (M.strUnits s).map value64 with
    | [some a, some b, some c, some d] =>
      let n := ((a * 64 + b) * 64 + c) * 64 + d
      newList [nat (Nat.div n 65536), nat (Nat.mod (Nat.div n 256) 256), nat (Nat.mod n 256)] σ
    | _ => badArgs σ
  | _ => badArgs σ

end Ecma.Machine.Prim
