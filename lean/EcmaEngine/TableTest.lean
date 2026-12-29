import EcmaEngine.Store

/-!
# Tests of the tables

A table does what the list of its pairs does (`Table.toList_set`, `toList_remove` and `found_as_in_the_list`, for every table). Here are three
wrong ways to have one, each refuted, and that the kernel gets through one with an index.
-/

namespace EcmaEngine.TableTest

def same (a b : Nat) : Bool := Nat.beq a b

theorem same_iff (a b : Nat) : same a b = true ↔ a = b := ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

/-- A hash that is the same for all keys. -/
def one (_ : Nat) : Nat := 1

/-- 40 keys, one more than a table made of 17 has room for, one of them removed on the way and added again. -/
def keys : List Nat := List.range 40

def table (hash : Nat → Nat) : Table Nat Nat :=
  ((keys.foldl (fun (t : Table Nat Nat) k => t.set same hash k (k + 100)) (Table.ofList hash [])).remove same hash 7).set same hash 7 0

def list : List (Nat × Nat) := write same 7 0 (erase same 7 (keys.foldl (fun ps k => write same k (k + 100) ps) []))

/-- spec 011 FR18: a table has the pairs of the list, in their order, when all hashes are different and when all are the same; a key that was
removed and added again comes last. -/
theorem table_is_the_list : (table id).toList same id = list ∧ (table one).toList same one = list ∧
    list.getLast? = some (7, 0) ∧ list.length = 40 := by decide +kernel

/-! ## Wrong tables -/

/-- One that takes the first number of a bucket without asking for its key. -/
def trusting (t : Table Nat Nat) (k : Nat) : Option Nat :=
  match t.bucket (t.place id k) with
  | i :: _ => (t.pairs.get? i).map (·.2)
  | [] => none

/-- spec 011 FR18, spec 005 FR13: keys whose hashes fall together have to be told apart. -/
theorem not_trusting : ¬ ∀ (t : Table Nat Nat) (k : Nat), trusting t k = lookup same k (t.toList same id) := fun h => by
  have := h ((Table.ofList id [(1, 5)]).add id 4 6) 4
  revert this; decide +kernel

/-- One that adds a pair without asking whether its key is there. -/
def adding (t : Table Nat Nat) (k a : Nat) : Table Nat Nat := t.add id k a

/-- spec 011 FR18, spec 005 FR13: a property that is there keeps its place. -/
theorem not_adding : ¬ ∀ (t : Table Nat Nat) (k a : Nat),
    (adding t k a).toList same id = write same k a (t.toList same id) := fun h => by
  have := h (.ofList id [(1, 5)]) 1 6
  revert this; decide +kernel

/-- One that sets a pair in the place of a removed one. -/
def reusing (t : Table Nat Nat) (k a : Nat) : Table Nat Nat :=
  match (List.range t.next).find? fun i => (t.live same id i).isNone with
  | some i => { t with pairs := t.pairs.insert (k, a) i, index := t.index.insert (t.bucket (t.place id k) ++ [i]) (t.place id k) }
  | none => t.set same id k a

/-- spec 011 FR18, spec 005 FR13: a new property comes last, also when one before it was removed. -/
theorem not_reusing : ¬ ∀ (t : Table Nat Nat) (k a : Nat), t.get? same id k = none →
    (reusing t k a).toList same id = write same k a (t.toList same id) := fun h => by
  have := h ((Table.ofList id [(1, 5), (2, 6)]).remove same id 1) 3 7 (by decide +kernel)
  revert this; decide +kernel

/-! ## Pairs -/

instance : Hashed Nat := ⟨same, id, same_iff⟩

/-- spec 011 FR18, FR13: pairs in a list and the same pairs in a table are equal, and other ones are not. -/
theorem kept_in_another_way : Pairs.of (.many (Table.ofList id [(1, 5), (2, 6)])) = Pairs.of (.few [(1, 5), (2, 6)]) ∧
    Pairs.of (.many (Table.ofList id [(1, 5), (2, 6)])) ≠ Pairs.of (.few [(2, 6), (1, 5)]) := by decide +kernel

/-- spec 011 FR18: the 17th key makes it a table. A list with a key twice stays one: a table could not hold it. -/
theorem many_keys_make_a_table :
    (match (Layout.few ((List.range 16).map fun k => (k, k))).setFast 16 16 with | .many _ => true | .few _ => false) = true ∧
    (match (Layout.few ((List.range 15).map fun k => (k, k))).setFast 15 15 with | .many _ => true | .few _ => false) = false ∧
    (match (Layout.few ((List.range 16).map fun k => (k % 15, k))).setFast 16 16 with | .many _ => true | .few _ => false) = false := by
  decide +kernel

/-! ## Hashes -/

/-- How many of the keys "0", "1", … fall together at most, with a room of `n` for `n` keys. -/
def worst (n : Nat) : Nat :=
  let counts := (List.range n).foldl (fun (c : Array Nat) k =>
    let i := strHash (Text.ofUnits ((Nat.toDigits 10 k).map (·.toNat))) % n
    c.set! i (c[i]! + 1)) (Array.replicate n 0)
  counts.foldl max 0

/-- spec 011 FR18: the keys of an Array lie evenly in an index. -/
theorem array_keys_lie_evenly : [35, 71, 143].map worst = [2, 3, 3] := by decide +kernel

end EcmaEngine.TableTest
