import Ecma.Laws
import EcmaEngine.Binary64.Ops
import EcmaEngine.Pairs
import EcmaEngine.Row
import EcmaEngine.Text

/-!
# What the exact model has at an address

Every value with identity (§5.2.8) is a cell: its kind, fields, elements, properties and bindings, in the order they were made.
-/

namespace EcmaEngine

open Ecma

/-- What the exact model represents JavaScript's data with: exact binary64 values, integers, code units packed in pieces. -/
abbrev sorts : Sorts where
  Number := Binary64
  BigInt := Int
  Str := Text

instance : DecidableEq sorts.Number := inferInstanceAs (DecidableEq Binary64)
instance : DecidableEq sorts.BigInt := inferInstanceAs (DecidableEq Int)
instance : DecidableEq sorts.Str := inferInstanceAs (DecidableEq Text)

/-- What a block of elements that isn't there would have. No List of the store lacks one. -/
instance : Inhabited (Val sorts) := ⟨.undefined⟩

/-! ## Keys -/

/-- Whether two Strings are the same (§5.2.8). -/
def strSame (s t : Text) : Bool := Text.same s t

/-- Whether two property keys are the same. -/
def keySame : Key sorts → Key sorts → Bool
  | .str s, .str t => strSame s t
  | .sym r, .sym r' => Nat.beq r r'
  | _, _ => false

theorem nat_lawful : Lawful Nat.beq where
  refl a := by simp
  symm a b := by rw [Bool.eq_iff_iff, Nat.beq_eq, Nat.beq_eq]; exact eq_comm
  trans a b c := by simp only [Nat.beq_eq]; exact Eq.trans

theorem strSame_iff (s t : Text) : strSame s t = true ↔ s = t := Text.same_iff s t

theorem str_lawful : Lawful strSame where
  refl a := (strSame_iff a a).2 rfl
  symm a b := by rw [Bool.eq_iff_iff, strSame_iff, strSame_iff]; exact eq_comm
  trans a b c := by simp only [strSame_iff]; exact Eq.trans

theorem keySame_iff (a b : Key sorts) : keySame a b = true ↔ a = b := by
  cases a with
  | str s => cases b with
    | str t => exact (strSame_iff s t).trans ⟨congrArg _, fun h => by cases h; rfl⟩
    | sym r => simp [keySame]
  | sym r => cases b with
    | str t => simp [keySame]
    | sym r' => simp [keySame]

theorem key_lawful : Lawful keySame where
  refl a := (keySame_iff a a).2 rfl
  symm a b := by rw [Bool.eq_iff_iff, keySame_iff, keySame_iff]; exact eq_comm
  trans a b c := by simp only [keySame_iff]; exact Eq.trans

/-- A hash of a String: its pieces as the digits of a number, by Horner's rule. With this base and this prime the keys of an Array lie evenly in
an index: with some others, such as 65,599 and 2^31 - 1, hundreds of them fall together. -/
def hashPieces (ps : Array Nat) : (n i : Nat) → (h : Nat) → Nat
  | 0, _, h => h
  | n + 1, i, h => hashPieces ps n (i + 1) (Nat.mod (Nat.add (Nat.mul h 31) (ps.getD i 0)) 1000000007)

def strHash (s : Text) : Nat := hashPieces s.pieces s.pieces.size 0 s.length

def keyHash : Key sorts → Nat
  | .str s => strHash s
  | .sym r => r

instance hashedKey : Hashed (Key sorts) := ⟨keySame, keyHash, keySame_iff⟩
instance hashedText : Hashed Text := ⟨strSame, strHash, strSame_iff⟩

/-- What there is at one address. A cell of one kind leaves the parts of the others empty. -/
structure Cell where
  kind : Name
  fields : List (Name × Val sorts) := []
  /-- The elements of a List: a `Row` in two parts, which saves an object for each cell. -/
  before : Blocks (Val sorts) := .none
  last : Array (Val sorts) := #[]
  props : Pairs (Key sorts) (Property sorts) := .empty
  bindings : Pairs Text (Binding sorts) := .empty
  suspended : List (Frame sorts) := []

instance : DecidableEq Cell
  | ⟨k, f, e, l, p, b, s⟩, ⟨k', f', e', l', p', b', s'⟩ =>
    decidable_of_iff (k = k' ∧ f = f' ∧ e = e' ∧ l = l' ∧ p = p' ∧ b = b' ∧ s = s') (by simp)

/-- The elements of a cell. -/
def Cell.elems (c : Cell) : Row (Val sorts) := ⟨c.before, c.last⟩

/-- A cell with other elements. -/
def Cell.withElems (c : Cell) (r : Row (Val sorts)) : Cell := { c with before := r.before, last := r.last }

end EcmaEngine
