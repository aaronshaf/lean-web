import Ecma.Notation.Name

/-!
# Values of a function that compiled code keeps

The machine looks the definition of an algorithm up at every step, by its name, which is a number with a few hundred bits. A `Memo` has values of such
a function in a table: the last eight characters of a name and how long it is say where it is, and there it is compared with the few names that have
the same place. Every value comes with the proof that it is the function's. So a `Memo` changes nothing but the time, whatever is in it, and the kernel
never looks at one.
-/

namespace Ecma

namespace Memo

variable {α : Type} {f : Name → α}

/-- The names with the same place in the table, each with its value. -/
inductive Place (f : Name → α) where
  | none
  | one (x : Name) (a : α) (h : f x = a) (more : Place f)

/-- The value for a name: the one that is kept, or a new one. -/
@[specialize] def Place.get (x : Name) : Place f → { a : α // f x = a }
  | none => ⟨f x, rfl⟩
  | one y a h more => match decEq x y with
    | isTrue e => ⟨a, by rw [e]; exact h⟩
    | isFalse _ => more.get x

/-- The place of a name. The factors are odd and have no pattern: names that are nearly the same, as those of the rules of one operation are, come to
different places. -/
@[irreducible] def placeOf (x : Name) : Nat :=
  (((x.toUInt64 + (Nat.log2 x).toUInt64 * 0x9E3779B97F4A7C15) * 0xBF58476D1CE4E5B9) >>> 51).toNat

/-- How many places there are: `placeOf` leaves 13 bits. -/
@[irreducible] def howMany : Nat := 8192

end Memo

/-- Some values of a function on names, by the places of the names. -/
structure Memo {α : Type} (f : Name → α) where
  places : Array (Memo.Place f)

namespace Memo

variable {α : Type} {f : Name → α}

/-- None of the values. -/
def empty : Memo f := ⟨#[]⟩

/-- The value for a name: the one that is kept, or a new one. -/
@[specialize] def get (m : Memo f) (x : Name) : { a : α // f x = a } :=
  match m.places[placeOf x]? with
  | some p => p.get x
  | none => ⟨f x, rfl⟩

/-- The values for some names. -/
def of (f : Name → α) (names : List Name) : Memo f :=
  ⟨names.foldl (fun ps x => ps.modify (placeOf x) (.one x (f x) rfl)) (Array.replicate howMany .none)⟩

/-- `f`, with the values of a `Memo`. Which `Memo` it is makes no difference. -/
@[inline] def apply (m : Squash (Memo f)) (x : Name) : α :=
  Quot.lift (fun m : Memo f => (m.get x).1) (fun a b _ => (a.get x).2.symm.trans (b.get x).2) m

/-- A function of a `Memo` that is right for each one is right for one in a `Squash`. The kernel doesn't look into `g` here: that would compute places. -/
theorem lift_eq {β : Type} {g : Memo f → β} {b : β} (h : ∀ m, g m = b) (same : ∀ m m' : Memo f, True → g m = g m') (m : Squash (Memo f)) :
    Quot.lift g same m = b := by
  induction m using Quot.ind with
  | _ m => exact h m

theorem apply_eq (m : Squash (Memo f)) (x : Name) : apply m x = f x := lift_eq (fun m => (m.get x).2.symm) _ m

end Memo

end Ecma
