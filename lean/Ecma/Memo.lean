import Ecma.Notation.Name

/-!
# Values of a function that compiled code keeps

The machine looks the definition of an algorithm up at every step, by its name, which is a number with a few hundred bits. In a
search tree of all names that is a third of the time of a run. A `Memo` has values of such a function in search trees of its own,
one for each length of a name, and every value comes with the proof that it is the function's. So it changes nothing but the time,
whatever is in it, and the kernel never looks at one.
-/

namespace Ecma

namespace Memo

variable {α : Type} {f : Name → α}

/-- Some values of a function on names. `cut x l r` has the names below `x` on the left and the others on the right. -/
inductive Tree (f : Name → α) where
  | none
  | one (x : Name) (a : α) (h : f x = a)
  | cut (x : Name) (l r : Tree f)

/-- The value for a name: the one that is kept, or a new one. -/
def Tree.get (x : Name) : Tree f → { a : α // f x = a }
  | none => ⟨f x, rfl⟩
  | one y a h => match decEq x y with
    | isTrue e => ⟨a, by rw [e]; exact h⟩
    | isFalse _ => ⟨f x, rfl⟩
  | cut y l r => match Nat.ble y x with
    | true => r.get x
    | false => l.get x

/-- The values for some names, given in increasing order. `fuel` bounds how many there are. -/
def Tree.build (f : Name → α) : (fuel : Nat) → List Name → Tree f
  | 0, _ | _, [] => none
  | _, [x] => one x (f x) rfl
  | fuel + 1, xs => match xs.drop (xs.length / 2) with
    | [] => none
    | y :: ys => cut y (build f fuel (xs.take (xs.length / 2))) (build f fuel (y :: ys))

end Memo

/-- Some values of a function on names, by the length of the name in bits. -/
structure Memo {α : Type} (f : Name → α) where
  trees : Array (Memo.Tree f)

namespace Memo

variable {α : Type} {f : Name → α}

/-- None of the values. -/
def empty : Memo f := ⟨#[]⟩

/-- The value for a name: the one that is kept, or a new one. -/
def get (m : Memo f) (x : Name) : { a : α // f x = a } :=
  match m.trees[Nat.log2 x]? with
  | some t => t.get x
  | none => ⟨f x, rfl⟩

/-- The values for some names. -/
def of (f : Name → α) (names : List Name) : Memo f :=
  let longest := names.foldl (fun n x => max n (Nat.log2 x)) 0
  let byLength : Array (List Name) :=
    names.foldl (fun a x => a.modify (Nat.log2 x) (x :: ·)) (Array.replicate (longest + 1) [])
  ⟨byLength.map fun xs => .build f xs.length (xs.mergeSort Nat.ble)⟩

/-- `f`, with the values of a `Memo`. Which `Memo` it is makes no difference. -/
def apply (m : Squash (Memo f)) (x : Name) : α :=
  Quot.lift (fun m : Memo f => (m.get x).1) (fun a b _ => (a.get x).2.symm.trans (b.get x).2) m

theorem apply_eq (m : Squash (Memo f)) (x : Name) : apply m x = f x := by
  induction m using Quot.ind with
  | _ m => exact (m.get x).2.symm

end Memo

end Ecma
