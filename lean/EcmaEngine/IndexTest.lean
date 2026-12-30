import Ecma.Lower.LoopCorrect
import EcmaEngine.PrimTest
import EcmaEngine.Store

/-!
# Tests of the indexes of Lists

`Index.find_first` and `Store.locate_eq` say for every List that a look into an index finds what one finds in going through the List, and
`Ecma.Lower.first_is_each` that the loops of the text go there in one step. Here are wrong ways to do each of these, refuted, and what a store knows
of a List after questions and writes.
-/

namespace EcmaEngine.IndexTest

open Ecma

/-! ## Wrong ways to look into an index -/

/-- What `Index.find_first` says of `Index.find`, for some way to look for a key, when the keys are numbers with this hash. -/
def Finds (hash : Nat → Nat) (look : Index → (Nat → Option Nat) → (k start : Nat) → Option Nat) : Prop :=
  ∀ (x : Index) (key : Nat → Option Nat) (n : Nat), x.Complete (fun k => some (hash k)) key n → (∀ i, n ≤ i → key i = none) → ∀ k start,
    IsFirst (Index.hasKey Nat.beq key k) start (look x key k start)

theorem find_finds (hash : Nat → Nat) : Finds hash fun x key k start => x.find Nat.beq key k (hash k) start := fun _ _ _ hx hn _ start =>
  Index.find_first hx hn (fun _ h => Nat.eq_of_beq_eq_true h) rfl start

/-- The keys 5, 7, 5 and 9. -/
def keys (i : Nat) : Option Nat := [5, 7, 5, 9][i]?

/-- What a way to look gives when all keys have the same hash, in the index that is built of them. -/
def inOne (look : Index → (Nat → Option Nat) → (k start : Nat) → Option Nat) (k start : Nat) : Option (Option Nat) :=
  (Index.build (fun _ => some 1) keys 4).map fun x => look x keys k start

theorem Finds.inOne {look : Index → (Nat → Option Nat) → (k start : Nat) → Option Nat} (h : Finds (fun _ => 1) look) (k start : Nat)
    {found : Option Nat} (hf : IndexTest.inOne look k start = some found) : IsFirst (Index.hasKey Nat.beq keys k) start found := by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hf
  exact h x keys 4 (Index.complete_build hx) (fun i hi => List.getElem?_eq_none hi) k start

/-- One that trusts the hash, and takes the first position at its place without asking for the key there. -/
def trusting (x : Index) (_ : Nat → Option Nat) (_ start : Nat) : Option Nat := (x.positions 1).reverse.find? (Nat.ble start)

/-- spec 011 FR18, spec 005 FR13: keys whose hashes are the same have to be told apart: 7 is at 1, and not at 0. -/
theorem not_trusting : ¬ Finds (fun _ => 1) trusting := fun h => by
  have := h.inOne 7 0 (show inOne trusting 7 0 = some (some 0) by decide +kernel)
  exact absurd this.2.1 (by decide +kernel)

/-- One that takes the position that was added last. -/
def lastAdded (x : Index) (key : Nat → Option Nat) (k start : Nat) : Option Nat :=
  (x.positions 1).find? fun i => Nat.ble start i && Index.hasKey Nat.beq key k i

/-- spec 011 FR18, spec 005 FR13: it has to be the first one: 5 is at 0 and at 2. -/
theorem not_lastAdded : ¬ Finds (fun _ => 1) lastAdded := fun h => by
  have := h.inOne 5 0 (show inOne lastAdded 5 0 = some (some 2) by decide +kernel)
  exact absurd (this.2.2 0 (Nat.le_refl 0) (by decide +kernel)) (by decide)

/-- One that forgets from where on to look. -/
def fromTheStart (x : Index) (key : Nat → Option Nat) (k _ : Nat) : Option Nat := x.find Nat.beq key k 1 0

/-- spec 011 FR18, spec 005 FR13: "exactly one element" asks for the next one, too. -/
theorem not_fromTheStart : ¬ Finds (fun _ => 1) fromTheStart := fun h => by
  have := h.inOne 5 1 (show inOne fromTheStart 5 1 = some (some 0) by decide +kernel)
  exact absurd this.1 (by decide)

/-! ## What is known of a List

`Store.locateKnowing` and the writes of compiled code keep what they know in a `Squash`, where nothing can tell what it is. Here the same functions on
`Indexed` go with the cells one after the other, and one can look. -/

abbrev V : Type := Val sorts

/-- The String "k" with the code unit `k` behind it. -/
def str (k : Nat) : V := .str (Text.ofUnits [107, k])

/-- The cells of a store with what is known of its Lists. -/
structure Shown where
  size : Nat
  cells : Memory Cell size
  known : Indexed := {}

/-- A Record with this key more, at the end of the List at the address 0, as `Store.allocKnowing` and `Store.pushKnowing` do it. -/
def Shown.push (s : Shown) (key : V) : Shown :=
  let cells := s.cells.push { kind := n%"Entry", fields := [(n%"Key", key)] }
  let cells := cells.modify (fun c => c.withElems (c.elems.push (.record s.size))) 0
  ⟨s.size + 1, cells, s.known.push cells 0 (.record s.size)⟩

/-- An empty List at the address 0, and then Records with these keys. -/
def entries (keys : List V) : Shown :=
  keys.foldl .push ⟨1, (Memory.of .leaf : Memory Cell 0).push { kind := n%"List" }, {}⟩

/-- Which Record has this key. -/
def Shown.ask (s : Shown) (key : V) (start : Nat := 0) : Option (Option Nat) × Shown :=
  match hashOf key with
  | some h => match s.known.locate s.cells 0 (some n%"Key") (elemsAt s.cells 0) key h start with
    | (found, known) => (found, { s with known })
  | none => (none, s)

/-- The key of a Record is another one, as `Store.setFieldKnowing` does it. -/
def Shown.setKey (s : Shown) (r : Ref) (key : V) : Shown :=
  { s with cells := s.cells.modify (fun c => { c with fields := setIn n%"Key" key c.fields }) r, known := s.known.afterField n%"Key" key }

/-- Another Record is at a position, as `Store.setElemKnowing` does it. -/
def Shown.setElem (s : Shown) (i : Nat) (r : Ref) : Shown :=
  let cells := s.cells.modify (fun c => c.withElems (c.elems.set i (.record r))) 0
  { s with cells, known := s.known.replace cells 0 i (.record r) }

/-- What is known of the List by the [[Key]] of its elements: 0 for nothing, 1 when it was asked once, 2 with an index, and of how many positions, and 3
when it can have none. -/
def Shown.state (s : Shown) : Nat × Nat :=
  match s.known.look 0 (some n%"Key") with
  | none => (0, 0)
  | some .asked => (1, 0)
  | some (.index x) => (2, x.count)
  | some .unfit => (3, 0)

def forty : Shown := entries ((List.range 40).map str)

/-- spec 011 FR18: an index is made for the second question; it has what is added after it, and an entry whose key was taken away is found no more.
When it has as many positions as places, it is made again for the next question. -/
theorem an_index_stays_with_its_list :
    let asked := (forty.ask (str 7)).2
    let twice := (asked.ask (str 8)).2
    let more := (twice.push (str 100)).push (str 7)
    let less := more.setKey 8 (.enum n%"empty")
    forty.state = (0, 0) ∧ asked.state = (1, 0) ∧ twice.state = (2, 40) ∧ more.state = (2, 42) ∧ less.state = (2, 42) ∧
      (more.ask (str 100)).1 = some (some 40) ∧ (more.ask (str 7)).1 = some (some 7) ∧ (more.ask (str 7) 8).1 = some (some 41) ∧
      (less.ask (str 7)).1 = some (some 41) ∧ (less.ask (str 99)).1 = some none ∧
      (less.setElem 3 5).state = (2, 42) ∧ ((less.setElem 3 5).ask (str 3)).1 = some none ∧ ((less.setElem 3 5).ask (str 4)).1 = some (some 3) ∧
      ((List.range 41).foldl (fun s k => s.push (str (200 + k))) twice).state = (2, 81) ∧
      ((List.range 42).foldl (fun s k => s.push (str (200 + k))) twice).state = (1, 0) := by
  decide +kernel

/-- spec 011 FR18: another key that could be looked for takes away what is known, and an element without one, or many with the same, leave a List
without an index. Then it is gone through each time, and what is found is the same. -/
theorem lists_without_an_index :
    let twice := ((forty.ask (str 7)).2.ask (str 8)).2
    let same := ((entries (List.replicate 70 (str 1))).ask (str 1)).2
    let keyless := ((entries ((List.range 40).map fun k => if k = 30 then .absent else str k)).ask (str 7)).2
    (twice.setKey 8 (str 90)).state = (0, 0) ∧ ((twice.setKey 8 (str 90)).ask (str 90)).1 = some (some 7) ∧
      (same.ask (str 1)).1 = some (some 0) ∧ (same.ask (str 1)).2.state = (3, 0) ∧ ((same.ask (str 1)).2.push (str 2)).state = (3, 0) ∧
      (keyless.ask (str 8)).1 = some (some 8) ∧ (keyless.ask (str 8)).2.state = (3, 0) ∧ (keyless.ask (str 35)).1 = none := by
  decide +kernel

/-- spec 011 FR18, spec 005 FR13: an index has to go when the key of an entry becomes another one that has a hash (`Indexed.afterField`): kept, it would
not find that entry. -/
theorem not_keeping_other_keys : ¬ ∀ (n : Nat) (cells : Memory Cell n) (x : Indexed) (r : Ref) (v : V), Fits cells x →
    Fits (cells.modify (fun c => { c with fields := setIn n%"Key" v c.fields }) r) x := fun h => by
  -- one entry with the key "k1", and its index
  let s := entries [str 1]
  let f : Option Name := some n%"Key"
  obtain ⟨i, hi⟩ : ∃ i, Index.build hashOf (keyAt s.cells 0 f) (elemsAt s.cells 0).size = some i :=
    Option.isSome_iff_exists.1 (by decide +kernel)
  have fits : Fits s.cells (({} : Indexed).know 0 f (.index i)) := Fits.nothing.know fun _ hy => by cases hy; exact Index.complete_build hi
  -- the key becomes "k2", which the index doesn't have
  let after := s.cells.modify (fun c => { c with fields := setIn n%"Key" (str 2) c.fields }) 1
  have complete := (h _ _ _ 1 (str 2) fits).look (r := 0) (f := f) (i := i) rfl
  obtain ⟨j, hj⟩ : ∃ j, hashOf (str 2) = some j := ⟨_, rfl⟩
  have found := find_eq complete hj 0
  have nowhere : ((Index.build hashOf (keyAt s.cells 0 f) (elemsAt s.cells 0).size).bind fun i => (hashOf (str 2)).map fun j =>
      i.find same (keyAt after 0 f) (str 2) j 0) = some none := by decide +kernel
  rw [hi, hj] at nowhere
  injection nowhere with nowhere
  rw [show i.find same (keyOf after f (elemsAt after 0)) (str 2) j 0 = none from nowhere] at found
  exact absurd found (by decide +kernel)

/-! ## Loops that go to the first element

The same loop two ways: `Ecma.Lower.first_is_each` says that they do the same, and the kernel runs both. When what is done with an element returns,
lowering has `first` for the loop, and otherwise it goes on with the next one. -/

open Ecma.Notation Ecma.Machine EcmaEngine.Test

/-- Looks for _n_ among the values of `count` entries, whose keys are 0 … `count` - 1, the first one being ~empty~, and returns ten times the value of
the one that it finds, or the key of the last one. The loop has another step after it returns when `slow`. -/
def lookUp (id : Name) (slow : Bool) (count : Int) : Alg := alg id [n%"n"] [
  .let_ 1 n%"xs" (.list []),
  .forEach 2 n%"i" (.prim .integersFromTo [num 0, num (count - 1)]) [
    .if_ 0x0201 (.is (var n%"i") (num 0)) [.act 0x020101 .append [.record n%"Entry" [n%"Key", n%"Value"] [.lit (.enum n%"empty"), num 7], var n%"xs"]] [
      .act 0x020102 .append [.record n%"Entry" [n%"Key", n%"Value"] [.prim .toNumber [var n%"i"], var n%"i"], var n%"xs"]]],
  .let_ 3 n%"k" (.prim .toNumber [var n%"n"]),
  .forEach 4 n%"x" (var n%"xs") ([.if_ 0x0401 (.and [.not (.is (.field (var n%"x") n%"Key") (.lit (.enum n%"empty"))),
      .is (.field (var n%"x") n%"Key") (var n%"k")]) [.return_ 0x040101 (.prim .mul [.field (var n%"x") n%"Value", num 10])] []] ++
    match slow with | true => [.set 0x0402 (var n%"k") (var n%"k")] | false => []),
  .return_ 5 (.field (var n%"x") n%"Value")]

/-- The same with something done before it returns, and with the elements that are the keys themselves. -/
def lookUpAndPut (id : Name) (slow : Bool) (count : Int) : Alg := alg id [n%"n"] [
  .let_ 1 n%"xs" (.list []), .let_ 2 n%"seen" (.list []),
  .forEach 3 n%"i" (.prim .integersFromTo [num 1, num count]) [.act 0x0301 .append [.prim .toNumber [var n%"i"], var n%"xs"]],
  .let_ 4 n%"k" (.prim .toNumber [var n%"n"]),
  .forEach 5 n%"x" (var n%"xs") ([.if_ 0x0501 (.is (var n%"x") (var n%"k")) [
      .act 0x050101 .append [var n%"x", var n%"seen"], .assert 0x050102 (.contains (var n%"seen") (var n%"k")),
      .return_ 0x050103 (.prim .add [.prim .toMath [.index (var n%"seen") (num 0)], num 1000])] []] ++
    match slow with | true => [.set 0x0502 (var n%"k") (var n%"k")] | false => []),
  .return_ 6 (.prim .toMath [var n%"x"])]

def program : Machine.Program :=
  lower { algs := .ofEntries (([lookUp n%"a1" false 6, lookUp n%"b1" true 6, lookUp n%"a2" false 40, lookUp n%"b2" true 40, lookUpAndPut n%"a3" false 5,
    lookUpAndPut n%"b3" true 5, lookUpAndPut n%"a4" false 40, lookUpAndPut n%"b4" true 40]).map fun a => (a.id, a)) } PrimTest.parser

/-- How many instructions `first` an algorithm has. -/
def firsts (id : Name) : Nat := match program.def? id with
  | some (.proc q) => q.code.toList.countP (·.instr matches .first ..)
  | _ => 0

/-- What an algorithm returns, without its number of steps. -/
def endOf (id : Name) (n : Int) : Option Int := match outcomeOf program 100000 id [n] with
  | .returns r _ _ => some r
  | _ => none

/-- spec 011 FR4, FR18: a loop that goes to the first element with a key gives what the one gives that goes through all of them: when it is there, and
when it is not and the alias has the last element afterwards. -/
theorem loops_that_go_to_the_first :
    [n%"a1", n%"a2", n%"a3", n%"a4"].map firsts = [1, 1, 1, 1] ∧ [n%"b1", n%"b2", n%"b3", n%"b4"].map firsts = [0, 0, 0, 0] ∧
    ([0, 1, 3, 5, 6] : List Int).map (endOf n%"a1") = [some 5, some 10, some 30, some 50, some 5] ∧
    ([0, 1, 5, 6] : List Int).map (endOf n%"a3") = [some 5, some 1001, some 1005, some 5] ∧
    ([(n%"a1", n%"b1"), (n%"a2", n%"b2"), (n%"a3", n%"b3"), (n%"a4", n%"b4")].all fun (a, b) => ([0, 1, 3, 5, 6, 39, 40, 41] : List Int).all fun n =>
      decide (endOf a n = endOf b n)) = true := by
  decide +kernel

end EcmaEngine.IndexTest
