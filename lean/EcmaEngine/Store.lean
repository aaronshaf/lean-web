import Ecma.Laws
import Ecma.Refs
import EcmaEngine.Binary64.Ops
import EcmaEngine.Cells
import EcmaEngine.Pairs
import EcmaEngine.Row
import EcmaEngine.Text

/-!
# The exact model's store

Every value with identity (§5.2.8) is a cell: its kind, fields, elements, properties and bindings, kept as
plain lists in the order they were made. The store numbers cells in the order they are created.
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

/-- The exact store. -/
structure Store where
  /-- How many cells there are: the address of the next one. -/
  size : Nat
  /-- The cells, by address. Some of them may not be in memory (`Cells.gone`). That is no part of what a store is: two that say the same are
  equal. -/
  cells : Memory Cell size

instance : DecidableEq Store
  | ⟨n, cells⟩, ⟨n', cells'⟩ => match decEq n n' with
    | isTrue h => match decEq (h ▸ cells) cells' with
      | isTrue h' => isTrue (by subst h; subst h'; rfl)
      | isFalse h' => isFalse (by subst h; intro e; cases e; exact h' rfl)
    | isFalse h => isFalse (by intro e; cases e; exact h rfl)

namespace Store

/-- The cell at an address. -/
def cell? (σ : Store) (r : Ref) : Option Cell := σ.cells.get? r

/-- The store with one more cell, and its address. -/
def add (σ : Store) (c : Cell) : Ref × Store := (σ.size, ⟨σ.size + 1, σ.cells.push c⟩)

/-- The store with the cell at an address changed, if there is one. -/
def change (f : Cell → Cell) (σ : Store) (r : Ref) : Store := ⟨σ.size, σ.cells.modify f r⟩

theorem cell?_add (σ : Store) (c : Cell) (r : Ref) : (σ.add c).2.cell? r = if r = σ.size then some c else σ.cell? r :=
  Memory.get?_push ..

theorem cell?_change (f : Cell → Cell) (σ : Store) (r r' : Ref) :
    (σ.change f r).cell? r' = if r' = r then (σ.cell? r').map f else σ.cell? r' :=
  Memory.get?_modify ..

theorem cell?_new (σ : Store) (c : Cell) : σ.cell? (σ.add c).1 = none := Memory.get?_none _ (Nat.le_refl _)

/-- Two stores of one size are equal when they have the same cells. -/
theorem ext_cells {n : Nat} {cells cells' : Memory Cell n} (h : ∀ r, cells.get? r = cells'.get? r) :
    Store.mk n cells = Store.mk n cells' := congrArg _ (Memory.ext fun r _ => h r)

/-! ## The operations of `Ecma.Ops` -/

def kind (σ : Store) (r : Ref) : Option Name :=
  match σ.cell? r with
  | some c => some c.kind
  | none => none

def fields (σ : Store) (r : Ref) : List (Name × Val sorts) :=
  match σ.cell? r with
  | some c => c.fields
  | none => []

def field (σ : Store) (r : Ref) (f : Name) : Val sorts :=
  match find? f (σ.fields r) with
  | some v => v
  | none => .absent

def setField (σ : Store) (r : Ref) (f : Name) (v : Val sorts) : Store :=
  σ.change (fun c => { c with fields := setIn f v c.fields }) r

/-- Several changes of one cell are one change. -/
theorem foldl_change {β : Type} (f : β → Cell → Cell) (r : Ref) : ∀ (xs : List β) (σ : Store),
    xs.foldl (fun σ x => σ.change (f x) r) σ = σ.change (fun c => xs.foldl (fun c x => f x c) c) r
  | [], σ => ext_cells fun r' => by
    rw [Memory.get?_modify]
    split
    · simp only [List.foldl_nil, Option.map_id']
    · rfl
  | x :: xs, σ => by
    rw [List.foldl_cons, foldl_change f r xs]
    refine ext_cells fun r' => ?_
    simp only [change, Memory.get?_modify, List.foldl_cons]
    split
    · simp only [Option.map_map]; rfl
    · rfl

/-- The fields after each of `fs` is set. -/
def setAll (cs : List (Name × Val sorts)) : List (Name × Val sorts) → List (Name × Val sorts)
  | [] => cs
  | (f, v) :: fs => setAll (setIn f v cs) fs

def setFields (σ : Store) (r : Ref) (fs : List (Name × Val sorts)) : Store :=
  σ.change (fun c => { c with fields := setAll c.fields fs }) r

theorem setFields_eq (σ : Store) (r : Ref) (fs : List (Name × Val sorts)) :
    σ.setFields r fs = fs.foldl (fun σ p => σ.setField r p.1 p.2) σ := by
  refine .trans ?_ (foldl_change (fun p c => { c with fields := setIn p.1 p.2 c.fields }) r fs σ).symm
  refine congrArg (σ.change · r) (funext fun c => ?_)
  induction fs generalizing c with
  | nil => rfl
  | cons p fs ih => exact ih { c with fields := setIn p.1 p.2 c.fields }

def elems (σ : Store) (r : Ref) : Row (Val sorts) :=
  match σ.cell? r with
  | some c => c.elems
  | none => {}

def setElems (σ : Store) (r : Ref) (vs : List (Val sorts)) : Store :=
  σ.change (·.withElems (.ofList vs)) r

def extend (σ : Store) (r other : Ref) (vs : List (Val sorts)) : Store :=
  let elems := (σ.elems other).pushAll vs
  σ.change (·.withElems elems) r

def setElem (σ : Store) (r : Ref) (i : Nat) (v : Val sorts) : Store :=
  σ.change (fun c => c.withElems (c.elems.set i v)) r

def push (σ : Store) (r : Ref) (v : Val sorts) : Store :=
  σ.change (fun c => c.withElems (c.elems.push v)) r

def props (σ : Store) (r : Ref) : Pairs (Key sorts) (Property sorts) :=
  match σ.cell? r with
  | some c => c.props
  | none => .empty

def setProp (σ : Store) (r : Ref) (k : Key sorts) (p : Property sorts) : Store :=
  σ.change (fun c => { c with props := c.props.set k p }) r

/-- The properties after each of `ps` is set. -/
def writeAll (cs : Pairs (Key sorts) (Property sorts)) : List (Key sorts × Property sorts) → Pairs (Key sorts) (Property sorts)
  | [] => cs
  | (k, p) :: ps => writeAll (cs.set k p) ps

def setProps (σ : Store) (r : Ref) (ps : List (Key sorts × Property sorts)) : Store :=
  σ.change (fun c => { c with props := writeAll c.props ps }) r

theorem setProps_eq (σ : Store) (r : Ref) (ps : List (Key sorts × Property sorts)) :
    σ.setProps r ps = ps.foldl (fun σ p => σ.setProp r p.1 p.2) σ := by
  refine .trans ?_ (foldl_change (fun p c => { c with props := c.props.set p.1 p.2 }) r ps σ).symm
  refine congrArg (σ.change · r) (funext fun c => ?_)
  induction ps generalizing c with
  | nil => rfl
  | cons p ps ih => exact ih { c with props := c.props.set p.1 p.2 }

def removeProp (σ : Store) (r : Ref) (k : Key sorts) : Store :=
  σ.change (fun c => { c with props := c.props.remove k }) r

def bindings (σ : Store) (r : Ref) : Pairs Text (Binding sorts) :=
  match σ.cell? r with
  | some c => c.bindings
  | none => .empty

def setBinding (σ : Store) (r : Ref) (n : Text) (b : Binding sorts) : Store :=
  σ.change (fun c => { c with bindings := c.bindings.set n b }) r

def removeBinding (σ : Store) (r : Ref) (n : Text) : Store :=
  σ.change (fun c => { c with bindings := c.bindings.remove n }) r

def suspended (σ : Store) (r : Ref) : List (Frame sorts) :=
  match σ.cell? r with
  | some c => c.suspended
  | none => []

def setSuspended (σ : Store) (r : Ref) (fs : List (Frame sorts)) : Store :=
  σ.change (fun c => { c with suspended := fs }) r

/-! ## What stays in memory -/

/-- The addresses of all that a cell refers to, weakly or not, in front of those in `acc`: a WeakRef gives its target as long as it has one. -/
@[specialize] def refsOf {β : Type} (look : β → Val sorts → List Ref → β × List Ref) (c : Cell) (acc : β × List Ref) : β × List Ref :=
  c.fields.foldl (fun acc p => p.2.addRefsBy look acc) <| c.elems.foldl (Val.addRefsBy look) <|
    c.props.toList.foldl (fun acc p => p.1.val.addRefsBy look (p.2.addRefsBy look acc)) <|
      c.bindings.toList.foldl (fun acc p => p.2.addRefsBy look acc) <| c.suspended.foldl (Frame.addRefsBy look) acc

/-- How much work a cell is for the search: 32 elements are looked at in about the time that it takes to go to a cell. -/
def sizeOf (c : Cell) : Nat := 1 + Nat.div c.elems.size 32

/-- The store with only those cells in memory that can be reached from `roots`, and how much work these were. A search follows at most a million
million references. -/
def forget {β : Type} (look : β → Val sorts → List Ref → β × List Ref) (been : β) (σ : Store) (again : Thunk Store) (roots : List Ref) :
    (β × Nat) × Store :=
  match σ with
  | ⟨n, cells⟩ => match cells.forget (refsOf look) sizeOf (again.map cell?) 1000000000000 (been, roots) with
    | (looked, cells) => (looked, ⟨n, cells⟩)

/-- spec 011 FR15, FR3: which cells are in memory makes no difference: it is the same store. -/
theorem forget_eq {β : Type} {look : β → Val sorts → List Ref → β × List Ref} {been : β} {σ : Store} {again : Thunk Store} (h : again.get = σ)
    (roots : List Ref) : (forget look been σ again roots).2 = σ := by
  obtain ⟨n, cells⟩ := σ
  refine congrArg (Store.mk n) (Memory.forget_eq fun k _ => ?_)
  show again.get.cell? k = _
  rw [h]
  rfl

end Store

end EcmaEngine
