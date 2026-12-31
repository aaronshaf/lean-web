import Ecma.Format
import Ecma.Machine.Prim.Basic
import Web.Assembly.State
import Web.Values

/-!
# The core's data as values of the algorithms

A type, a value or an external address of WebAssembly is a List that begins with its form, as the text writes it: `« ~i32.const~, u32 »`, `« ~ref~, ~null~, ~extern~ »`, `« ~func~, funcaddr »`. A type of one word
is that word, `~i32~`, and what is not there is `~empty~`. An address is a number, and a defined type is the number of its place among those that the agent has met, so two of them are the same when their numbers
are. A float is a Number, or `« ~nan~, sign, payload »`.
-/

namespace Web.Assembly

open Ecma
open Wasm (DefType HeapType ValType)

variable {M : Model}

/-- Making values: Lists go to the store, and defined types to those that the agent has met. -/
abbrev Making (M : Model) := StateM (M.Store × Array DefType)

def list (vs : List (Value M)) : Making M (Value M) := fun (σ, ts) => match newList vs σ with
  | (v, σ) => (v, σ, ts)

def nat (n : Nat) : Value M := .math (.int (.ofNat n))

/-- What begins with a word. -/
def form (word : Name) (rest : List (Value M)) : Making M (Value M) := list (.enum word :: rest)

/-- The items of a List. -/
def items (σ : M.Store) : Value M → Option (List (Value M))
  | .list r => some (M.elems σ r)
  | _ => none

def toNat : Value M → Option Nat
  | .math (.int (.ofNat n)) => some n
  | _ => none

/-! ## Types -/

def ofDefined (dt : DefType) : Making M (Value M) := fun (σ, ts) => match ts.findIdx? fun other => decide (other = dt) with
  | some i => (nat i, σ, ts)
  | none => (nat ts.size, σ, ts.push dt)

def toDefined (ts : Array DefType) (v : Value M) : Option DefType := do ts[← toNat v]?

/-- The heap types that are a word. -/
def heapWords : List (Name × HeapType) :=
  [(n%"any", .ANY), (n%"eq", .EQ), (n%"i31", .I31), (n%"struct", .STRUCT), (n%"array", .ARRAY), (n%"none", .NONE), (n%"func", .FUNC), (n%"nofunc", .NOFUNC), (n%"exn", .EXN), (n%"noexn", .NOEXN),
   (n%"extern", .EXTERN), (n%"noextern", .NOEXTERN), (n%"bot", .BOT)]

def ofHeap : HeapType → Making M (Value M)
  | .DEF rt i => ofDefined ⟨rt, i⟩
  | ht => pure (match heapWords.find? fun (_, other) => decide (other = ht) with
    | some (word, _) => .enum word
    -- An index stands in no closed type.
    | none => .absent)

def toHeap (ts : Array DefType) : Value M → Option HeapType
  | .enum word => heapWords.lookup word
  | v => (toDefined ts v).map DefType.toHeapType

/-- The value types that are a word. -/
def valWords : List (Name × ValType) := [(n%"i32", .I32), (n%"i64", .I64), (n%"f32", .F32), (n%"f64", .F64), (n%"v128", .V128), (n%"bot", .BOT)]

/-- ~null~ or ~mut~ when it is there, and ~empty~ else. -/
def flag {α : Type} (word : Name) (x : Option α) : Value M := .enum (if x.isSome then word else n%"empty")

def isWord (word : Name) : Value M → Bool
  | .enum w => Nat.beq w word
  | _ => false

def ofValType : ValType → Making M (Value M)
  | .REF null? ht => do form n%"ref" [flag n%"null" null?, ← ofHeap ht]
  | t => pure (match valWords.find? fun (_, other) => decide (other = t) with
    | some (word, _) => .enum word
    | none => .absent)

def toValType (σ : M.Store) (ts : Array DefType) : Value M → Option ValType
  | .enum word => valWords.lookup word
  | v => do match ← items σ v with
    | [word, orNull, ht] => if isWord n%"ref" word then some (.REF (if isWord n%"null" orNull then some .NULL else none) (← toHeap ts ht)) else none
    | _ => none

def ofRefType (rt : Wasm.RefType) : Making M (Value M) := ofValType rt.toValType

def toRefType (σ : M.Store) (ts : Array DefType) (v : Value M) : Option Wasm.RefType := do match ← toValType σ ts v with
  | .REF null? ht => some (.REF null? ht)
  | _ => none

def ofValTypes (all : List ValType) : Making M (Value M) := do list (← all.mapM ofValType)

def toValTypes (σ : M.Store) (ts : Array DefType) (v : Value M) : Option (List ValType) := do (← items σ v).mapM (toValType σ ts)

def ofAddrType : Wasm.AddrType → Value M
  | .I32 => .enum n%"i32"
  | .I64 => .enum n%"i64"

def toAddrType (v : Value M) : Option Wasm.AddrType := if isWord n%"i32" v then some .I32 else if isWord n%"i64" v then some .I64 else none

def ofLimits (lim : Wasm.Limits) : Making M (Value M) := list [nat lim.u64.toNat, match lim.u64? with | some n => nat n.toNat | none => .enum n%"empty"]

def toLimits (σ : M.Store) (v : Value M) : Option Wasm.Limits := do match ← items σ v with
  | [least, most] => do
    let n ← Wasm.uN.mk? 64 (← toNat least)
    if isWord n%"empty" most then some ⟨n, none⟩ else some ⟨n, some (← Wasm.uN.mk? 64 (← toNat most))⟩
  | _ => none

/-- A shared memory says so behind its limits, and one of release 3.0 has nothing there. -/
def ofMemType (mt : Wasm.MemType) : Making M (Value M) := do
  let limits ← ofLimits mt.limits
  list (ofAddrType mt.addrtype :: limits :: if mt.share?.isSome then [.enum n%"shared"] else [])

def toMemType (σ : M.Store) (v : Value M) : Option Wasm.MemType := do match ← items σ v with
  | [at_, lim] => some (.PAGE (← toAddrType at_) (← toLimits σ lim) none)
  | [at_, lim, share] => if isWord n%"shared" share then some (.PAGE (← toAddrType at_) (← toLimits σ lim) (some .SHARED)) else none
  | _ => none

def ofTableType (tt : Wasm.TableType) : Making M (Value M) := do list [ofAddrType tt.addrtype, ← ofLimits tt.limits, ← ofRefType tt.reftype]

def toTableType (σ : M.Store) (ts : Array DefType) (v : Value M) : Option Wasm.TableType := do match ← items σ v with
  | [at_, lim, rt] => some (.mk (← toAddrType at_) (← toLimits σ lim) (← toRefType σ ts rt))
  | _ => none

def ofGlobalType (gt : Wasm.GlobalType) : Making M (Value M) := do list [flag n%"mut" gt.mut?, ← ofValType gt.valtype]

def toGlobalType (σ : M.Store) (ts : Array DefType) (v : Value M) : Option Wasm.GlobalType := do match ← items σ v with
  | [mut_, t] => some (.mk (if isWord n%"mut" mut_ then some .MUT else none) (← toValType σ ts t))
  | _ => none

/-- A type use of a closed type is a defined type. -/
def ofUse (tu : Wasm.TypeUse) : Making M (Value M) := match Wasm.Spec.as_deftype tu with
  | some dt => ofDefined dt
  | none => pure .absent

def ofExternType : Wasm.ExternType → Making M (Value M)
  | .TAG tu => do form n%"tag" [← ofUse tu]
  | .GLOBAL gt => do form n%"global" [← ofGlobalType gt]
  | .MEM mt => do form n%"mem" [← ofMemType mt]
  | .TABLE tt => do form n%"table" [← ofTableType tt]
  | .FUNC tu => do form n%"func" [← ofUse tu]

def toExternType (σ : M.Store) (ts : Array DefType) (v : Value M) : Option Wasm.ExternType := do match ← items σ v with
  | [.enum word, t] =>
    if Nat.beq word n%"tag" then some (.TAG (← toDefined ts t).toTypeUse)
    else if Nat.beq word n%"global" then some (.GLOBAL (← toGlobalType σ ts t))
    else if Nat.beq word n%"mem" then some (.MEM (← toMemType σ t))
    else if Nat.beq word n%"table" then some (.TABLE (← toTableType σ ts t))
    else if Nat.beq word n%"func" then some (.FUNC (← toDefined ts t).toTypeUse)
    else none
  | _ => none

/-! ## External addresses -/

def ofExternAddr : Wasm.ExternAddr → Making M (Value M)
  | .TAG a => form n%"tag" [nat a]
  | .GLOBAL a => form n%"global" [nat a]
  | .MEM a => form n%"mem" [nat a]
  | .TABLE a => form n%"table" [nat a]
  | .FUNC a => form n%"func" [nat a]

def toExternAddr (σ : M.Store) (v : Value M) : Option Wasm.ExternAddr := do match ← items σ v with
  | [.enum word, a] => (← [(n%"tag", Wasm.ExternAddr.TAG), (n%"global", .GLOBAL), (n%"mem", .MEM), (n%"table", .TABLE), (n%"func", .FUNC)].lookup word) (← toNat a)
  | _ => none

/-! ## Values -/

/-- A float with these bits. -/
def ofFloat (f : Format) (bits : Nat) : Making M (Value M) := match f.decode bits with
  | .nan => form n%"nan" [nat (bits / f.signBit), nat (bits % f.hidden)]
  | v => pure (.num (Machine.Prim.ofView v))

/-- The bits of a float. -/
def toFloat (σ : M.Store) (f : Format) : Value M → Option Nat
  | .num x => some (f.encode (M.numView x))
  | v => do match ← items σ v with
    | [word, sign, payload] => if isWord n%"nan" word then some ((← toNat sign) * f.signBit + f.infinity + (← toNat payload)) else none
    | _ => none

/-- The number of a type with these bits. -/
def ofBits (nt : Wasm.NumType) (bits : Nat) : Option Wasm.Val := (Wasm.Machine.numAt (Wasm.Machine.putNat (Wasm.Machine.zeros 8) 0 8 bits) 0 nt).map (.CONST nt)

def ofReference : Wasm.Ref → Making M (Value M)
  | .REF_NULL_ADDR => form n%"ref.null" []
  | .REF_I31_NUM n => form n%"ref.i31" [nat n.toNat]
  | .REF_STRUCT_ADDR a => form n%"ref.struct" [nat a]
  | .REF_ARRAY_ADDR a => form n%"ref.array" [nat a]
  | .REF_FUNC_ADDR a => form n%"ref.func" [nat a]
  | .REF_EXN_ADDR a => form n%"ref.exn" [nat a]
  | .REF_HOST_ADDR a => form n%"ref.host" [nat a]
  | .REF_EXTERN r => do form n%"ref.extern" [← ofReference r]

/-- The references that a word and a number are. -/
def references : List (Name × (Nat → Wasm.Ref)) :=
  [(n%"ref.i31", fun n => .REF_I31_NUM (BitVec.ofNat 31 n)), (n%"ref.struct", .REF_STRUCT_ADDR), (n%"ref.array", .REF_ARRAY_ADDR), (n%"ref.func", .REF_FUNC_ADDR), (n%"ref.exn", .REF_EXN_ADDR),
   (n%"ref.host", .REF_HOST_ADDR)]

/-- A reference, which `ref.extern` is once around another one. -/
def toReference (σ : M.Store) : (depth : Nat) → Value M → Option Wasm.Ref
  | 0, _ => none
  | d + 1, v => do match ← items σ v with
    | [word] => if isWord n%"ref.null" word then some .REF_NULL_ADDR else none
    | [.enum word, inner] => if Nat.beq word n%"ref.extern" then (toReference σ d inner).map .REF_EXTERN else (← references.lookup word) <$> toNat inner
    | _ => none

def ofVal : Wasm.Val → Making M (Value M)
  | .CONST .I32 c => form n%"i32.const" [nat c.toNat]
  | .CONST .I64 c => form n%"i64.const" [nat c.toNat]
  | .CONST .F32 c => do form n%"f32.const" [← ofFloat .binary32 ((Wasm.Machine.bitsOf .F32 c).getD 0)]
  | .CONST .F64 c => do form n%"f64.const" [← ofFloat .binary64 ((Wasm.Machine.bitsOf .F64 c).getD 0)]
  | .VCONST _ c => form n%"v128.const" [nat c.toNat]
  | v => match Wasm.Machine.ref? v with
    | some r => ofReference r
    | none => pure .absent

def toVal (σ : M.Store) (v : Value M) : Option Wasm.Val := do match ← items σ v with
  | [.enum word, x] =>
    if Nat.beq word n%"i32.const" then ofBits .I32 (← toNat x)
    else if Nat.beq word n%"i64.const" then ofBits .I64 (← toNat x)
    else if Nat.beq word n%"f32.const" then ofBits .F32 (← toFloat σ .binary32 x)
    else if Nat.beq word n%"f64.const" then ofBits .F64 (← toFloat σ .binary64 x)
    else if Nat.beq word n%"v128.const" then some (.VCONST .V128 (BitVec.ofNat 128 (← toNat x)))
    else (toReference σ 3 v).map Wasm.Ref.toVal
  | _ => (toReference σ 3 v).map Wasm.Ref.toVal

def ofVals (vs : List Wasm.Val) : Making M (Value M) := do list (← vs.mapM ofVal)

def toVals (σ : M.Store) (v : Value M) : Option (List Wasm.Val) := do (← items σ v).mapM (toVal σ)

/-! ## Names -/

/-- A name of the core has characters, and is a String of the language here. -/
def ofName (name : Wasm.Name) : Value M := str (.ofList name)

/-- The name that a String is, unless it has a lone surrogate: no name of a module is one that has. -/
def toName : Value M → Option Wasm.Name
  | .str s => let units := M.strUnits s
    let name := characters units
    if Utf16.unitsOfString (.ofList name) = units then some name else none
  | _ => none

end Web.Assembly
