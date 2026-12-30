import Web.Gen.Encoding.R202612.Indexes
import Web.Ops

/-!
# The indexes of the Encoding Standard

“An index is an ordered list of entries, each entry consisting of a pointer and a corresponding code point. Within an index pointers are unique and code
points can be duplicated.” (Encoding §5) `cargo xtask gen` makes the tables from the page of the text and the files beside it, and the steps ask these
operations for an entry. An index is its name, or, where a step takes some of its entries away, what is left of it: a Record with the index in [[index]] and
with the pointers [[from]] to [[to]] that are left out.
-/

namespace Web.Indexes

open Ecma EcmaEngine.Unicode Gen.Encoding.R202612

variable {M : Model}

/-- The files of the indexes by the names of these, each with the code points of its pointers and with the pointers of its code points. The one of a
single-byte encoding has the name of the encoding: “Index single-byte … depends on the single-byte encoding in use” (§9). -/
def files : List (Name × Table × Table) := Indexes.indexes

/-- The first pointer of each range of index gb18030 ranges, with its code point (§5). -/
def firstOfRanges : List (Nat × Nat) := Gen.Encoding.R202612.Indexes.ranges

/-- What stands beside a name in a list. -/
def beside {α : Type} (name : Name) : List (Name × α) → Option α
  | [] => none
  | (one, what) :: more => match Nat.beq one name with
    | true => some what
    | false => beside name more

/-- An index as the steps have it: its tables, and the first and the last pointer of those that are left out. -/
structure Index where
  points   : Table
  pointers : Table
  without  : Option (Nat × Nat) := none

def indexOf (σ : M.Store) : Value M → Option Index
  | .enum name => (beside name files).map fun (points, pointers) => { points, pointers }
  | .record r => match M.field σ r n%"index", M.field σ r n%"from", M.field σ r n%"to" with
    | .enum name, .math (.int (.ofNat a)), .math (.int (.ofNat b)) =>
      (beside name files).map fun (points, pointers) => { points, pointers, without := some (a, b) }
    | _, _, _ => none
  | _ => none

/-- Whether an index still has the entry of a pointer that its file has. -/
def Index.keeps (index : Index) (pointer : Nat) : Bool := match index.without with
  | none => true
  | some (a, b) => Nat.blt pointer a || Nat.blt b pointer

/-- “The index code point for _pointer_ in _index_ is the code point corresponding to _pointer_ in _index_, or null if _pointer_ is not in _index_.” (§5) -/
def Index.point (index : Index) (pointer : Nat) : Option Nat := match index.keeps pointer with
  | true => (index.points.find pointer).bind (·.head?)
  | false => none

/-- The pointers of a code point, in their order. -/
def Index.pointersOf (index : Index) (point : Nat) : List Nat := ((index.pointers.find point).getD []).filter index.keeps

/-- “The index pointer for _codePoint_ in _index_ is the first pointer corresponding to _codePoint_ in _index_, or null if _codePoint_ is not in _index_.”
(§5) -/
def Index.pointer (index : Index) (point : Nat) : Option Nat := (index.pointersOf point).head?

/-- The last one of some entries, which are in order, that `isUpTo` says yes to. -/
def lastRange (isUpTo : Nat × Nat → Bool) : (last : Option (Nat × Nat)) → List (Nat × Nat) → Option (Nat × Nat)
  | last, [] => last
  | last, one :: more => match isUpTo one with
    | true => lastRange isUpTo (some one) more
    | false => last

/-- The name of an encoding, as the table of §4.2 has it. -/
def nameOf (encoding : Name) : Option Utf16 := beside encoding Indexes.names

/-- “If _label_ is an ASCII case-insensitive match for any of the labels listed in the table below, then return the corresponding encoding” (§4.2). No label of
the table has a capital letter. -/
def encodingOf (label : List Nat) : Option Name :=
  let small := label.map fun c => match Nat.ble 0x41 c && Nat.ble c 0x5A with
    | true => c + 0x20
    | false => c
  (Indexes.labels.find? fun one => decide (one.1.units = small)).map (·.2)

/-! ## The operations -/

def number : Option Nat → Value M
  | some n => .math (.int (.ofNat n))
  | none => .null

def pure (v : Value M) : StoreOp M := fun σ => .value v σ ()

def withIndex (op : Name) (index : Value M) (f : Index → Option Nat) : StoreOp M := fun σ => match indexOf σ index with
  | some one => .value (number (f one)) σ ()
  | none => .stop (.stuck op 0 n%"neither an index nor what is left of one")

/-- The Record of an entry of the ranges. -/
def entry : Option (Nat × Nat) → StoreOp M
  | none => pure .null
  | some (pointer, point) => fun σ =>
    let (r, σ) := M.alloc σ n%"Record" [(n%"pointer", number (some pointer)), (n%"code point", number (some point))]
    .value (.record r) σ ()

/-- The one with a name, of some operations. -/
def called (alg : AlgId) : List (Name × StoreOp M) → Option (StoreOp M)
  | [] => none
  | (name, f) :: more => match Nat.beq alg name with
    | true => some f
    | false => called alg more

/-- The operations by their names and arguments (`spec-data/encoding/2026-12/phrasebook.txt`, `[host]`). -/
def own (alg : AlgId) (args : List (Value M)) : Option (StoreOp M) :=
  match args with
  | [.math (.int (.ofNat n)), index] => called alg [
      (n%"IndexCodePoint", withIndex alg index (·.point n)),
      (n%"IndexPointer", withIndex alg index (·.pointer n)),
      (n%"LastIndexPointer", withIndex alg index fun one => (one.pointersOf n).getLast?)]
  | [.math (.int (.ofNat n))] => called alg [
      (n%"LastRangeUpToThePointer", entry (lastRange (fun one => Nat.ble one.1 n) none firstOfRanges)),
      (n%"LastRangeUpToTheCodePoint", entry (lastRange (fun one => Nat.ble one.2 n) none firstOfRanges))]
  | [.enum encoding] => called alg [
      (n%"NameOfAnEncoding", match nameOf encoding with
        | some name => pure (.str (M.strLit name))
        | none => fun _ => .stop (.stuck alg 0 n%"no encoding has this name"))]
  | [.str label] => called alg [
      (n%"EncodingWithTheLabel", pure (.enum ((encodingOf (M.strUnits label)).getD n%"failure")))]
  | _ => none

end Web.Indexes
