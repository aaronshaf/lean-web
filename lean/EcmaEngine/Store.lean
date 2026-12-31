import Ecma.Refs
import EcmaEngine.Cell
import EcmaEngine.Cells
import EcmaEngine.Characters
import EcmaEngine.Keyed

/-!
# The exact model's store

Every value with identity (§5.2.8) is a cell: its kind, fields, elements, properties and bindings, kept as
plain lists in the order they were made. The store numbers cells in the order they are created.

Beside the cells a store has what is known of Lists that were asked for elements by their keys (`EcmaEngine.Indexes`) or for their characters (`Texts`). It is no part of what a store is:
it is in a `Squash`, in which any two are equal. The definitions here never know anything, and so the kernel, which computes with them, has only the
cells. Compiled code has the versions with `Knowing` in their names, which say after each write what is known still, and each is proved to give the same
store (`@[csimp]`).
-/

namespace EcmaEngine

open Ecma

/-- The exact store. -/
structure Store where
  /-- How many cells there are: the address of the next one. -/
  size : Nat
  /-- The cells, by address. Some of them may not be in memory (`Cells.gone`). That is no part of what a store is: two that say the same are
  equal. -/
  cells : Memory Cell size
  /-- What is known of the Lists among them. Two stores with the same cells are equal, whatever is known. -/
  known : Squash (Indexes cells)
  /-- The same of those that are the characters of a text. -/
  texts : Squash (Texts cells)

namespace Store

/-- The store with these cells, of whose Lists nothing is known. -/
def of {n : Nat} (cells : Memory Cell n) : Store := ⟨n, cells, .mk ⟨{}, .nothing⟩, .mk .nothing⟩

/-- What is known makes no difference. -/
theorem knowing {n : Nat} {cells : Memory Cell n} (known : Squash (Indexes cells)) (texts : Squash (Texts cells)) : of cells = ⟨n, cells, known, texts⟩ :=
  congr (congrArg (Store.mk n cells) (Subsingleton.elim _ _)) (Subsingleton.elim _ _)

theorem of_cells (σ : Store) : of σ.cells = σ := knowing σ.known σ.texts

end Store

instance : DecidableEq Store
  | ⟨n, cells, known, texts⟩, ⟨n', cells', known', texts'⟩ => match decEq n n' with
    | isTrue h => match decEq (h ▸ cells) cells' with
      | isTrue h' => isTrue (by subst h; subst h'; exact (Store.knowing known texts).symm.trans (Store.knowing known' texts'))
      | isFalse h' => isFalse (by subst h; intro e; cases e; exact h' rfl)
    | isFalse h => isFalse (by intro e; cases e; exact h rfl)

/-- What is known after a write, when that is right for the cells after it. -/
@[inline] def Known.after {n m : Nat} {cells : Memory Cell n} {cells' : Memory Cell m} (known : Squash (Indexes cells)) (f : Indexed → Indexed)
    (h : ∀ x, Fits cells x → Fits cells' (f x)) : Squash (Indexes cells') :=
  Quot.lift (fun x : Indexes cells => .mk ⟨f x.1, h x.1 x.2⟩) (fun _ _ _ => Subsingleton.elim _ _) known

/-- What is known of the characters of texts after a cell is another one. -/
@[inline] def Texts.next {n : Nat} {cells : Memory Cell n} (texts : Squash (Texts cells)) (f : Cell → Cell) (r : Ref) : Squash (Texts (cells.modify f r)) :=
  Quot.lift (fun x : Texts cells => .mk (x.after f r)) (fun _ _ _ => Subsingleton.elim _ _) texts

/-- And after a new cell, which has no elements yet. -/
@[inline] def Texts.more {n : Nat} {cells : Memory Cell n} (texts : Squash (Texts cells)) (c : Cell) (h : c.elems = {}) : Squash (Texts (cells.push c)) :=
  Quot.lift (fun x : Texts cells => .mk (x.new h)) (fun _ _ _ => Subsingleton.elim _ _) texts

namespace Store

/-- The cell at an address. -/
def cell? (σ : Store) (r : Ref) : Option Cell := σ.cells.get? r

/-- The store with one more cell, and its address. -/
def add (σ : Store) (c : Cell) : Ref × Store := (σ.size, .of (σ.cells.push c))

/-- The store with one more value of a kind, and its address. -/
def alloc (σ : Store) (kind : Name) (fields : List (Name × Val sorts)) : Ref × Store := σ.add { kind, fields := present fields }

/-- The store with the cell at an address changed, if there is one. -/
def change (f : Cell → Cell) (σ : Store) (r : Ref) : Store := .of (σ.cells.modify f r)

theorem cell?_add (σ : Store) (c : Cell) (r : Ref) : (σ.add c).2.cell? r = if r = σ.size then some c else σ.cell? r :=
  Memory.get?_push ..

theorem cell?_change (f : Cell → Cell) (σ : Store) (r r' : Ref) :
    (σ.change f r).cell? r' = if r' = r then (σ.cell? r').map f else σ.cell? r' :=
  Memory.get?_modify ..

theorem cell?_new (σ : Store) (c : Cell) : σ.cell? (σ.add c).1 = none := Memory.get?_none _ (Nat.le_refl _)

/-- Two stores of one size are equal when they have the same cells. -/
theorem ext_cells {n : Nat} {cells cells' : Memory Cell n} (h : ∀ r, cells.get? r = cells'.get? r) :
    Store.of cells = Store.of cells' := congrArg _ (Memory.ext fun r _ => h r)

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
  | [], σ => (of_cells σ).symm.trans <| ext_cells fun r' => by
    rw [Memory.get?_modify]
    split
    · simp only [List.foldl_nil, Option.map_id']
    · rfl
  | x :: xs, σ => by
    rw [List.foldl_cons, foldl_change f r xs]
    refine ext_cells fun r' => ?_
    simp only [change, of, Memory.get?_modify, List.foldl_cons]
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

def removeFirst (σ : Store) (r : Ref) : Store :=
  σ.change (fun c => c.withElems c.elems.removeFirst) r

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

/-! ## Elements by their keys -/

/-- The first position from `start` on in a List whose element has the key `k`, and the store. The key is the element itself, or a field of it. There is
no answer when an element before that has no key. -/
def locate (σ : Store) (r : Ref) (f : Option Name) (k : Val sorts) (start : Nat) : Option (Option Nat) × Store :=
  (firstAt (keyIn σ.field f) (same · k) start ((σ.elems r).toList.drop start), σ)

theorem fieldAt_eq (σ : Store) : fieldAt σ.cells = σ.field := by
  funext r f
  unfold fieldAt field fields cell?
  cases σ.cells.get? r with
  | none => rfl
  | some c => show (find? f c.fields).getD .absent = _; cases find? f c.fields <;> rfl

/-- `locate`, as compiled code does it: a List that is asked for the second time gets an index (`Indexed.locate`). -/
def locateKnowing (σ : Store) (r : Ref) (f : Option Name) (k : Val sorts) (start : Nat) : Option (Option Nat) × Store :=
  match σ with
  | ⟨n, cells, known, texts⟩ =>
    let row := elemsAt cells r
    match hh : hashOf k with
    | some h => Quot.lift (fun x : Indexes cells =>
        let found := x.1.locate cells r f row k h start
        (found.1, ⟨n, cells, .mk ⟨found.2, x.2.locate_snd r f k h start⟩, texts⟩))
      (fun x y _ => Prod.ext ((x.2.locate_fst r f k hh start).trans (y.2.locate_fst r f k hh start).symm)
        (congrArg (Store.mk n cells · texts) (Subsingleton.elim _ _)))
      known
    | none => (scan (keyOf cells f row) (same · k) (row.size - start) start, ⟨n, cells, known, texts⟩)

/-- spec 011 FR18, spec 002 FR3: it gives the same answer and the same store, whatever is known. -/
@[csimp] theorem locate_eq : @locate = @locateKnowing := by
  funext σ r f k start
  obtain ⟨n, cells, known, texts⟩ := σ
  have he : (Store.mk n cells known texts).elems r = elemsAt cells r := rfl
  unfold locate locateKnowing
  rw [he, ← fieldAt_eq]
  simp only
  split
  · next h hh =>
    induction known using Quot.ind with
    | mk x => exact Prod.ext (x.2.locate_fst r f k hh start).symm (congrArg (Store.mk n cells · texts) (Subsingleton.elim _ _))
  · exact Prod.ext (scan_from start).symm rfl

/-! ## The characters of a text -/

/-- What is asked of a List of characters (`Ecma.charactersOf`), and the store. -/
def characters (σ : Store) (r : Ref) (unit : Nat) : Option (Nat × Nat) × Store := (charactersOf unit (σ.elems r).toList, σ)

/-- `characters`, as compiled code does it: a long text is gone through once, and the next question goes on where the last one ended. -/
def charactersKnowing (σ : Store) (r : Ref) (unit : Nat) : Option (Nat × Nat) × Store :=
  match σ with
  | ⟨n, cells, known, texts⟩ => Quot.lift (fun x : Texts cells =>
      let found := charactersIn x.1 r (elemsAt cells r) unit
      (found.1, ⟨n, cells, known, .mk ⟨found.2, x.snd r unit⟩⟩))
    (fun x y _ => Prod.ext ((x.fst r unit).trans (y.fst r unit).symm) (congrArg (Store.mk n cells known) (Subsingleton.elim _ _))) texts

/-- spec 011 FR18, spec 002 FR3: it gives the same answer and the same store, whatever is known. -/
@[csimp] theorem characters_eq : @characters = @charactersKnowing := by
  funext σ r unit
  obtain ⟨n, cells, known, texts⟩ := σ
  induction texts using Quot.ind with
  | mk x => exact Prod.ext (x.fst r unit).symm (congrArg (Store.mk n cells known) (Subsingleton.elim _ _))

/-! ## What is known still

What compiled code has in the place of the operations above. -/

/-- `alloc`: nothing was at the new address. -/
def allocKnowing (σ : Store) (kind : Name) (fields : List (Name × Val sorts)) : Ref × Store :=
  match σ with
  | ⟨n, cells, known, texts⟩ =>
    (n, ⟨n + 1, cells.push { kind, fields := present fields }, Known.after known id fun _ h => h.new rfl, Texts.more texts _ rfl⟩)

@[csimp] theorem alloc_eq : @alloc = @allocKnowing := by
  funext σ k fs
  obtain ⟨n, cells, known, texts⟩ := σ
  exact congrArg (Prod.mk n) (knowing _ _)

/-- `change`, where `next` is what is known after it. -/
@[inline] def changeKnowing (f : Cell → Cell) (σ : Store) (r : Ref) (next : {n : Nat} → Memory Cell n → Indexed → Indexed)
    (h : ∀ {n : Nat} {cells : Memory Cell n} (x : Indexed), Fits cells x → Fits (cells.modify f r) (next (cells.modify f r) x)) : Store :=
  match σ with
  | ⟨n, cells, known, texts⟩ =>
    let cells' := cells.modify f r
    ⟨n, cells', Known.after known (next cells') h, Texts.next texts f r⟩

theorem change_eq (f : Cell → Cell) (σ : Store) (r : Ref) (next : {n : Nat} → Memory Cell n → Indexed → Indexed)
    (h : ∀ {n : Nat} {cells : Memory Cell n} (x : Indexed), Fits cells x → Fits (cells.modify f r) (next (cells.modify f r) x)) :
    σ.changeKnowing f r next h = σ.change f r := by
  obtain ⟨n, cells, known, texts⟩ := σ
  exact (knowing _ _).symm

def setFieldKnowing (σ : Store) (r : Ref) (f : Name) (v : Val sorts) : Store :=
  σ.changeKnowing (fun c => { c with fields := setIn f v c.fields }) r (fun _ x => x.afterField f v) fun _ h => h.field f v

@[csimp] theorem setField_eq : @setField = @setFieldKnowing := by
  funext σ r f v; unfold setFieldKnowing; rw [change_eq]; rfl

def setFieldsKnowing (σ : Store) (r : Ref) (fs : List (Name × Val sorts)) : Store :=
  σ.changeKnowing (fun c => { c with fields := setAll c.fields fs }) r (fun _ x => x.afterFields fs) fun _ h =>
    Fits.fields (all := setAll) (fun _ => rfl) (fun _ _ _ _ => rfl) fs h

@[csimp] theorem setFields_eq' : @setFields = @setFieldsKnowing := by
  funext σ r fs; unfold setFieldsKnowing
  rw [change_eq _ _ _ _ fun _ h => Fits.fields (all := setAll) (fun _ => rfl) (fun _ _ _ _ => rfl) fs h]; rfl

def setElemsKnowing (σ : Store) (r : Ref) (vs : List (Val sorts)) : Store :=
  σ.changeKnowing (·.withElems (.ofList vs)) r (fun _ x => x.without r) fun _ h => h.without

@[csimp] theorem setElems_eq : @setElems = @setElemsKnowing := by
  funext σ r vs; unfold setElemsKnowing; rw [change_eq _ _ _ _ fun _ h => h.without]; rfl

def extendKnowing (σ : Store) (r other : Ref) (vs : List (Val sorts)) : Store :=
  let elems := (σ.elems other).pushAll vs
  σ.changeKnowing (·.withElems elems) r (fun _ x => x.without r) fun _ h => h.without

@[csimp] theorem extend_eq : @extend = @extendKnowing := by
  funext σ r other vs; unfold extendKnowing; rw [change_eq _ _ _ _ fun _ h => h.without]; rfl

def setElemKnowing (σ : Store) (r : Ref) (i : Nat) (v : Val sorts) : Store :=
  σ.changeKnowing (fun c => c.withElems (c.elems.set i v)) r (fun cells x => x.replace cells r i v) fun _ h => h.replace i v

@[csimp] theorem setElem_eq : @setElem = @setElemKnowing := by
  funext σ r i v; unfold setElemKnowing; rw [change_eq]; rfl

def pushKnowing (σ : Store) (r : Ref) (v : Val sorts) : Store :=
  σ.changeKnowing (fun c => c.withElems (c.elems.push v)) r (fun cells x => x.push cells r v) fun _ h => h.push v

@[csimp] theorem push_eq : @push = @pushKnowing := by
  funext σ r v; unfold pushKnowing; rw [change_eq]; rfl

def removeFirstKnowing (σ : Store) (r : Ref) : Store :=
  σ.changeKnowing (fun c => c.withElems c.elems.removeFirst) r (fun _ x => x.without r) fun _ h => h.without

@[csimp] theorem removeFirst_eq : @removeFirst = @removeFirstKnowing := by
  funext σ r; unfold removeFirstKnowing; rw [change_eq _ _ _ _ fun _ h => h.without]; rfl

/-- A change of what no index goes by. -/
@[inline] def changeOther (f : Cell → Cell) (σ : Store) (r : Ref) (he : ∀ c, (f c).elems = c.elems) (hf : ∀ c, (f c).fields = c.fields) : Store :=
  σ.changeKnowing f r (fun _ x => x) fun _ h => h.change he hf

def setPropKnowing (σ : Store) (r : Ref) (k : Key sorts) (p : Property sorts) : Store :=
  σ.changeOther (fun c => { c with props := c.props.set k p }) r (fun _ => rfl) fun _ => rfl

@[csimp] theorem setProp_eq : @setProp = @setPropKnowing := by
  funext σ r k p; unfold setPropKnowing changeOther; rw [change_eq]; rfl

def setPropsKnowing (σ : Store) (r : Ref) (ps : List (Key sorts × Property sorts)) : Store :=
  σ.changeOther (fun c => { c with props := writeAll c.props ps }) r (fun _ => rfl) fun _ => rfl

@[csimp] theorem setProps_eq' : @setProps = @setPropsKnowing := by
  funext σ r ps; unfold setPropsKnowing changeOther; rw [change_eq]; rfl

def removePropKnowing (σ : Store) (r : Ref) (k : Key sorts) : Store :=
  σ.changeOther (fun c => { c with props := c.props.remove k }) r (fun _ => rfl) fun _ => rfl

@[csimp] theorem removeProp_eq : @removeProp = @removePropKnowing := by
  funext σ r k; unfold removePropKnowing changeOther; rw [change_eq]; rfl

def setBindingKnowing (σ : Store) (r : Ref) (n : Text) (b : Binding sorts) : Store :=
  σ.changeOther (fun c => { c with bindings := c.bindings.set n b }) r (fun _ => rfl) fun _ => rfl

@[csimp] theorem setBinding_eq : @setBinding = @setBindingKnowing := by
  funext σ r n b; unfold setBindingKnowing changeOther; rw [change_eq]; rfl

def removeBindingKnowing (σ : Store) (r : Ref) (n : Text) : Store :=
  σ.changeOther (fun c => { c with bindings := c.bindings.remove n }) r (fun _ => rfl) fun _ => rfl

@[csimp] theorem removeBinding_eq : @removeBinding = @removeBindingKnowing := by
  funext σ r n; unfold removeBindingKnowing changeOther; rw [change_eq]; rfl

def setSuspendedKnowing (σ : Store) (r : Ref) (fs : List (Frame sorts)) : Store :=
  σ.changeOther (fun c => { c with suspended := fs }) r (fun _ => rfl) fun _ => rfl

@[csimp] theorem setSuspended_eq : @setSuspended = @setSuspendedKnowing := by
  funext σ r fs; unfold setSuspendedKnowing changeOther; rw [change_eq]; rfl

/-! ## What stays in memory -/

/-- The addresses of all that a cell refers to, weakly or not, in front of those in `acc`: a WeakRef gives its target as long as it has one. -/
@[specialize] def refsOf {β : Type} (look : β → Val sorts → List Ref → β × List Ref) (c : Cell) (acc : β × List Ref) : β × List Ref :=
  c.fields.foldl (fun acc p => p.2.addRefsBy look acc) <| c.elems.foldl (Val.addRefsBy look) <|
    c.props.toList.foldl (fun acc p => p.1.val.addRefsBy look (p.2.addRefsBy look acc)) <|
      c.bindings.toList.foldl (fun acc p => p.2.addRefsBy look acc) <| c.suspended.foldl (Frame.addRefsBy look) acc

/-- How much work a cell is for the search: 32 elements are looked at in about the time that it takes to go to a cell. -/
def sizeOf (c : Cell) : Nat := 1 + Nat.div c.elems.size 32

/-- The store with only those cells in memory that can be reached from `roots`, and how much work these were. A search follows at most a million
million references. Nothing is known of Lists afterwards: an index takes memory, too, and many a List is gone. -/
def forget {β : Type} (look : β → Val sorts → List Ref → β × List Ref) (been : β) (σ : Store) (again : Thunk Store) (roots : List Ref) :
    (β × Nat) × Store :=
  match σ with
  | ⟨_, cells, _, _⟩ => match cells.forget (refsOf look) sizeOf (again.map cell?) 1000000000000 (been, roots) with
    | (looked, cells) => (looked, .of cells)

/-- spec 011 FR15, FR3: which cells are in memory makes no difference: it is the same store. -/
theorem forget_eq {β : Type} {look : β → Val sorts → List Ref → β × List Ref} {been : β} {σ : Store} {again : Thunk Store} (h : again.get = σ)
    (roots : List Ref) : (forget look been σ again roots).2 = σ := by
  obtain ⟨n, cells, known, texts⟩ := σ
  refine .trans (congrArg Store.of (Memory.forget_eq fun k _ => ?_)) (knowing known texts)
  show again.get.cell? k = _
  rw [h]
  rfl

end Store

end EcmaEngine
