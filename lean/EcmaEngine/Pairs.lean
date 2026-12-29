import EcmaEngine.Table

/-!
# What a cell has by its keys

The pairs of an object or of an Environment Record: in a list while there are few, and in a `Table` when there are more. Which of the two it is,
and what numbers a table has given out, are no part of what the pairs are: two that have the same pairs in the same order are equal (spec 011
FR13).

Only compiled code makes tables (`Pairs.set_eq`). The kernel stays with lists, so a configuration that is written out has one form, and what the
kernel computes is that form.
-/

namespace EcmaEngine

/-- Keys that can be compared, each with a hash. -/
class Hashed (κ : Type) where
  same : κ → κ → Bool
  hash : κ → Nat
  same_iff : ∀ a b, same a b = true ↔ a = b

/-- How pairs are kept. -/
inductive Layout (κ α : Type) where
  | few (ps : List (κ × α))
  | many (t : Table κ α)

namespace Layout

variable {κ α : Type} [Hashed κ]

@[specialize] def toList : Layout κ α → List (κ × α)
  | few ps => ps
  | many t => t.toList Hashed.same Hashed.hash

@[specialize] def get? (k : κ) : Layout κ α → Option α
  | few ps => lookup Hashed.same k ps
  | many t => t.get? Hashed.same Hashed.hash k

/-- Whether a list has more than `n` elements. -/
def isOver {β : Type} : (n : Nat) → List β → Bool
  | _, [] => false
  | 0, _ :: _ => true
  | n + 1, _ :: l => isOver n l

/-- Whether each key is there once. -/
@[specialize] def distinct : List (κ × α) → Bool
  | [] => true
  | (k, _) :: ps => !(ps.any fun p => Hashed.same k p.1) && distinct ps

/-- How many keys stay in a list. Looking through these takes about as long as finding one of them in a table. -/
def mostInAList : Nat := 16

@[specialize] def set (k : κ) (a : α) : Layout κ α → Layout κ α
  | few ps => few (write Hashed.same k a ps)
  | many t => many (t.set Hashed.same Hashed.hash k a)

/-- `set`, which goes over to a table with the first key that is too much for a list. A list that has a key twice stays one, since a table can't
have it. -/
@[specialize] def setFast (k : κ) (a : α) : Layout κ α → Layout κ α
  | few ps =>
    let ps := write Hashed.same k a ps
    match isOver mostInAList ps && distinct ps with
    | true => many (.ofList Hashed.hash ps)
    | false => few ps
  | many t => many (t.set Hashed.same Hashed.hash k a)

@[specialize] def remove (k : κ) : Layout κ α → Layout κ α
  | few ps => few (erase Hashed.same k ps)
  | many t => many (t.remove Hashed.same Hashed.hash k)

theorem nodup_of_distinct : ∀ {ps : List (κ × α)}, distinct ps = true → (ps.map (·.1)).Nodup
  | [], _ => .nil
  | (k, a) :: ps, h => by
    rw [distinct, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.any_eq_true] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hk => ?_, nodup_of_distinct h.2⟩
    obtain ⟨p, hp, e⟩ := List.mem_map.1 hk
    exact h.1 ⟨p, hp, (Hashed.same_iff _ _).2 e.symm⟩

theorem get?_eq (l : Layout κ α) (k : κ) : l.get? k = lookup Hashed.same k l.toList := by
  cases l with
  | few ps => rfl
  | many t => exact t.found_as_in_the_list Hashed.same_iff k

theorem toList_set (l : Layout κ α) (k : κ) (a : α) : (l.set k a).toList = write Hashed.same k a l.toList := by
  cases l with
  | few ps => rfl
  | many t => exact t.toList_set Hashed.same_iff k a

theorem toList_setFast (l : Layout κ α) (k : κ) (a : α) : (l.setFast k a).toList = write Hashed.same k a l.toList := by
  cases l with
  | few ps =>
    show (match isOver mostInAList (write Hashed.same k a ps) && distinct (write Hashed.same k a ps) with
      | true => many _ | false => few _).toList = _
    split
    · next h => exact Table.toList_ofList Hashed.same_iff (nodup_of_distinct (Bool.and_eq_true .. ▸ h).2)
    · rfl
  | many t => exact t.toList_set Hashed.same_iff k a

theorem toList_remove (l : Layout κ α) (k : κ) : (l.remove k).toList = erase Hashed.same k l.toList := by
  cases l with
  | few ps => rfl
  | many t => exact t.toList_remove Hashed.same_iff k

/-- Two that have the same pairs. -/
def alike (κ α : Type) [Hashed κ] : Setoid (Layout κ α) where
  r l m := l.toList = m.toList
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

end Layout

/-- Pairs, in the order in which their keys were added. -/
def Pairs (κ α : Type) [Hashed κ] : Type := Quotient (Layout.alike κ α)

namespace Pairs

variable {κ α : Type} [Hashed κ]

/-- The pairs that are kept in some way. -/
def of (l : Layout κ α) : Pairs κ α := Quotient.mk (Layout.alike κ α) l

/-- No pairs. -/
def empty : Pairs κ α := of (.few [])

instance : Inhabited (Pairs κ α) := ⟨empty⟩

@[specialize] def toList (p : Pairs κ α) : List (κ × α) := Quotient.lift (s := Layout.alike κ α) Layout.toList (fun _ _ h => h) p

/-- The value at a key. -/
@[specialize] def get? (p : Pairs κ α) (k : κ) : Option α :=
  Quotient.lift (s := Layout.alike κ α) (Layout.get? k) (fun l m h => by rw [Layout.get?_eq, Layout.get?_eq, show l.toList = m.toList from h]) p

/-- The pairs with a value at a key: in the place of the one that is there, or at the end. -/
@[specialize] def set (p : Pairs κ α) (k : κ) (a : α) : Pairs κ α :=
  Quotient.lift (s := Layout.alike κ α) (fun l => of (l.set k a)) (fun l m h => Quotient.sound (s := Layout.alike κ α) <| by
    show (l.set k a).toList = (m.set k a).toList
    rw [Layout.toList_set, Layout.toList_set, show l.toList = m.toList from h]) p

/-- `set` by `Layout.setFast`. -/
@[specialize] def setFast (p : Pairs κ α) (k : κ) (a : α) : Pairs κ α :=
  Quotient.lift (s := Layout.alike κ α) (fun l => of (l.setFast k a)) (fun l m h => Quotient.sound (s := Layout.alike κ α) <| by
    show (l.setFast k a).toList = (m.setFast k a).toList
    rw [Layout.toList_setFast, Layout.toList_setFast, show l.toList = m.toList from h]) p

/-- The pairs without a key. -/
@[specialize] def remove (p : Pairs κ α) (k : κ) : Pairs κ α :=
  Quotient.lift (s := Layout.alike κ α) (fun l => of (l.remove k)) (fun l m h => Quotient.sound (s := Layout.alike κ α) <| by
    show (l.remove k).toList = (m.remove k).toList
    rw [Layout.toList_remove, Layout.toList_remove, show l.toList = m.toList from h]) p

/-- spec 011 FR18, FR13: the same pairs are equal, however they are kept. -/
theorem ext {p q : Pairs κ α} (h : p.toList = q.toList) : p = q := by
  induction p using Quotient.ind with | _ l =>
  induction q using Quotient.ind with | _ m =>
  exact Quotient.sound (s := Layout.alike κ α) h

instance [DecidableEq κ] [DecidableEq α] : DecidableEq (Pairs κ α) := fun p q =>
  decidable_of_iff (p.toList = q.toList) ⟨ext, congrArg _⟩

theorem get?_eq (p : Pairs κ α) (k : κ) : p.get? k = lookup Hashed.same k p.toList := by
  induction p using Quotient.ind with | _ l => exact l.get?_eq k

/-- spec 011 FR3: `set` does to the pairs what `write` says. -/
theorem toList_set (p : Pairs κ α) (k : κ) (a : α) : (p.set k a).toList = write Hashed.same k a p.toList := by
  induction p using Quotient.ind with | _ l => exact l.toList_set k a

/-- spec 011 FR3: `remove` does to the pairs what `erase` says. -/
theorem toList_remove (p : Pairs κ α) (k : κ) : (p.remove k).toList = erase Hashed.same k p.toList := by
  induction p using Quotient.ind with | _ l => exact l.toList_remove k

/-- spec 011 FR18, spec 002 FR3: compiled code goes over to tables. -/
@[csimp] theorem set_eq : @Pairs.set = @Pairs.setFast := by
  funext κ α _ p k a
  refine ext ?_
  induction p using Quotient.ind with
  | _ l => exact (l.toList_set k a).trans (l.toList_setFast k a).symm

end Pairs

end EcmaEngine
