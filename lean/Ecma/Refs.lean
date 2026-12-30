import Ecma.Value

/-!
# What a value refers to

The addresses in values, frames, properties and bindings, for whoever has to know what is still in use: collecting garbage (§9.9),
and telling whether two states are the same but for their addresses.
-/

namespace Ecma

mutual
/-- The addresses in a value, in front of `acc`. -/
def Val.addRefs {S : Sorts} : Val S → (acc : List Ref) → List Ref
  | .sym r, acc | .obj r, acc | .list r, acc | .record r, acc | .node r _, acc => r :: acc
  | .completion _ v w, acc => v.addRefs (w.addRefs acc)
  | .closure _ vs, acc | .rest vs, acc => addRefsOfList vs acc
  | .prop o k, acc => o :: k.addRefs acc
  | _, acc => acc
/-- The addresses in some values, in front of `acc`. -/
def Val.addRefsOfList {S : Sorts} : List (Val S) → (acc : List Ref) → List Ref
  | [], acc => acc
  | v :: vs, acc => addRefsOfList vs (v.addRefs acc)
end

/-! ## A loop for compiled code

A closure can hold another one, and a chain of them can be as long as a String: a matcher holds the matcher of what comes after it. `addRefs` calls
itself for each. Compiled code has the values that are left in lists instead. -/

namespace Val
variable {S : Sorts}

mutual
/-- How many turns the loop takes for a value, and for some. The loop ends because of it, and never computes it. -/
def turns : Val S → Nat
  | .completion _ v w => v.turns + w.turns + 1
  | .closure _ vs | .rest vs => turnsOfList vs + 2
  | .prop _ k => k.turns + 2
  | _ => 1
def turnsOfList : List (Val S) → Nat
  | [] => 0
  | v :: vs => v.turns + turnsOfList vs
end

/-- The turns for lists of values. -/
def turnsOfLists : List (List (Val S)) → Nat
  | [] => 0
  | vs :: more => turnsOfList vs + 1 + turnsOfLists more

theorem turns_pos : ∀ v : Val S, 0 < v.turns := fun v => by cases v <;> simp [turns]

/-- The addresses in `values` and in the lists `more`, in front of `acc`. -/
def refsLoop (acc : List Ref) (values : List (Val S)) (more : List (List (Val S))) : List Ref :=
  match values, more with
  | [], [] => acc
  | [], values :: more => refsLoop acc values more
  | v :: values, more => match v with
    | .sym r | .obj r | .list r | .record r | .node r _ => refsLoop (r :: acc) values more
    | .completion _ v w => refsLoop acc (w :: v :: values) more
    | .closure _ vs | .rest vs => refsLoop acc vs (values :: more)
    | .prop o k => refsLoop acc (k :: .obj o :: values) more
    | .undefined | .null | .bool _ | .str _ | .num _ | .big _ | .math _ | .enum _ | .alg _ | .text _ | .real _ | .charSet _ | .interval _ _ _ |
      .absent => refsLoop acc values more
termination_by turnsOfList values + turnsOfLists more
decreasing_by all_goals simp only [turnsOfList, turnsOfLists, turns]; omega

/-- spec 011 FR17: the loop finds what the definition does, in the same order. -/
theorem refsLoop_eq (acc : List Ref) (values : List (Val S)) (more : List (List (Val S))) :
    refsLoop acc values more = more.foldl (fun acc vs => addRefsOfList vs acc) (addRefsOfList values acc) := by
  fun_induction refsLoop acc values more <;> simp_all [addRefsOfList, addRefs]

def addRefsByLoop (v : Val S) (acc : List Ref) : List Ref := refsLoop acc [v] []
def addRefsOfListByLoop (vs : List (Val S)) (acc : List Ref) : List Ref := refsLoop acc vs []

@[csimp] theorem addRefs_eq_loop : @addRefs = @addRefsByLoop := by
  funext S v acc; rw [addRefsByLoop, refsLoop_eq]; rfl
@[csimp] theorem addRefsOfList_eq_loop : @addRefsOfList = @addRefsOfListByLoop := by
  funext S vs acc; rw [addRefsOfListByLoop, refsLoop_eq]; rfl

end Val

/-! ## What they are -/

namespace Val
variable {S : Sorts}

/-- The addresses in a value. -/
def refs (v : Val S) : List Ref := v.addRefs []

/-- The addresses in some values. -/
def refsOfList (vs : List (Val S)) : List Ref := addRefsOfList vs []

mutual
theorem addRefs_eq : ∀ (v : Val S) (acc : List Ref), v.addRefs acc = v.addRefs [] ++ acc
  | .completion _ v w, acc => by
    simp only [addRefs]
    rw [addRefs_eq v (w.addRefs acc), addRefs_eq w acc, addRefs_eq v (w.addRefs []), List.append_assoc]
  | .closure _ vs, acc => by simp only [addRefs]; exact addRefsOfList_eq vs acc
  | .rest vs, acc => by simp only [addRefs]; exact addRefsOfList_eq vs acc
  | .prop o k, acc => by simp only [addRefs]; rw [addRefs_eq k acc]; rfl
  | .sym _, _ | .obj _, _ | .list _, _ | .record _, _ | .node _ _, _ => rfl
  | .undefined, _ | .null, _ | .bool _, _ | .str _, _ | .num _, _ | .big _, _ | .math _, _ | .enum _, _ | .alg _, _ | .text _, _
  | .real _, _ | .charSet _, _ | .interval _ _ _, _ | .absent, _ => rfl
theorem addRefsOfList_eq : ∀ (vs : List (Val S)) (acc : List Ref), addRefsOfList vs acc = addRefsOfList vs [] ++ acc
  | [], _ => rfl
  | v :: vs, acc => by
    simp only [addRefsOfList]
    rw [addRefsOfList_eq vs (v.addRefs acc), addRefsOfList_eq vs (v.addRefs []), addRefs_eq v acc, List.append_assoc]
end

theorem mem_addRefs {v : Val S} {acc : List Ref} {s : Ref} : s ∈ v.addRefs acc ↔ s ∈ v.refs ∨ s ∈ acc := by
  rw [addRefs_eq, List.mem_append]; rfl

theorem mem_refsOfList {vs : List (Val S)} {s : Ref} : s ∈ refsOfList vs ↔ ∃ v ∈ vs, s ∈ v.refs := by
  induction vs with
  | nil => simp [refsOfList, addRefsOfList]
  | cons v vs ih =>
    rw [refsOfList, addRefsOfList, addRefsOfList_eq, List.mem_append]
    refine (or_congr_left ih).trans ?_
    simp only [List.mem_cons, exists_eq_or_imp]
    exact or_comm

theorem mem_addRefsOfList {vs : List (Val S)} {acc : List Ref} {s : Ref} :
    s ∈ addRefsOfList vs acc ↔ (∃ v ∈ vs, s ∈ v.refs) ∨ s ∈ acc := by
  rw [addRefsOfList_eq, List.mem_append]; exact or_congr_left mem_refsOfList

end Val

/-! ## Looking at what several values have in common once

A closure has what it captured, and that can be closures again: the matcher of a regular expression has the matchers of its parts. Many values
can have the same one in them, and `addRefs` goes through it for each. A search through a whole store can do better: it gives `look` something to
remember where it has been. -/

/-- The addresses in a value, in front of those in `acc`, for a search that has a function for the values with others in them: `look` puts the
addresses in one of them in front of a list, and gives what the search remembers now. -/
@[inline] def Val.addRefsBy {S : Sorts} {β : Type} (look : β → Val S → List Ref → β × List Ref) (acc : β × List Ref) (v : Val S) :
    β × List Ref :=
  match v with
  | .sym r | .obj r | .list r | .record r | .node r _ => (acc.1, r :: acc.2)
  | .completion .. | .closure .. | .rest .. | .prop .. => look acc.1 v acc.2
  | .undefined | .null | .bool _ | .str _ | .num _ | .big _ | .math _ | .enum _ | .alg _ | .text _ | .real _ | .charSet _ | .interval .. |
    .absent => acc

/-- They are the addresses in the value, when `look` gives those. -/
theorem Val.addRefsBy_eq {S : Sorts} {β : Type} (b : β) (acc : List Ref) (v : Val S) :
    v.addRefsBy (fun b v acc => (b, v.addRefs acc)) (b, acc) = (b, v.addRefs acc) := by
  cases v <;> rfl

/-- The addresses in the activation of an algorithm. -/
def Frame.refs {S : Sorts} : Frame S → List Ref
  | .alg _ _ L _ => Val.refsOfList L.toList
  | .resumed c _ => [c]

/-- The addresses in the activation of an algorithm, in front of those in `acc` (`Val.addRefsBy`). -/
@[inline] def Frame.addRefsBy {S : Sorts} {β : Type} (look : β → Val S → List Ref → β × List Ref) (acc : β × List Ref) : Frame S → β × List Ref
  | .alg _ _ L _ => L.foldl (Val.addRefsBy look) acc
  | .resumed c _ => (acc.1, c :: acc.2)

/-- The addresses in an own property, in front of `acc`. -/
def Property.addRefs {S : Sorts} : Property S → (acc : List Ref) → List Ref
  | .data v _ _ _, acc => v.val.addRefs acc
  | .accessor g s _ _, acc => g.val.addRefs (s.val.addRefs acc)

/-- The addresses in an own property. -/
def Property.refs {S : Sorts} : Property S → List Ref
  | .data v _ _ _ => v.val.refs
  | .accessor g s _ _ => g.val.refs ++ s.val.refs

/-- The addresses in an own property, in front of those in `acc` (`Val.addRefsBy`). -/
@[inline] def Property.addRefsBy {S : Sorts} {β : Type} (look : β → Val S → List Ref → β × List Ref) (acc : β × List Ref) :
    Property S → β × List Ref
  | .data v _ _ _ => v.val.addRefsBy look acc
  | .accessor g s _ _ => g.val.addRefsBy look (s.val.addRefsBy look acc)

/-- The addresses in a binding: its value, or the module that it refers to. -/
def Binding.refs {S : Sorts} : Binding S → List Ref
  | .direct v _ _ _ => v.val.refs
  | .uninitialized .. => []
  | .indirect m _ => m.refs

/-- The addresses in a binding, in front of those in `acc` (`Val.addRefsBy`). -/
@[inline] def Binding.addRefsBy {S : Sorts} {β : Type} (look : β → Val S → List Ref → β × List Ref) (acc : β × List Ref) :
    Binding S → β × List Ref
  | .direct v _ _ _ => v.val.addRefsBy look acc
  | .uninitialized .. => acc
  | .indirect m _ => m.addRefsBy look acc

theorem Property.mem_addRefs {S : Sorts} {p : Property S} {acc : List Ref} {s : Ref} :
    s ∈ p.addRefs acc ↔ s ∈ p.refs ∨ s ∈ acc := by
  cases p with
  | data v _ _ _ => exact Val.mem_addRefs
  | accessor g t _ _ => simp only [Property.addRefs, Property.refs, Val.mem_addRefs, List.mem_append, or_assoc]

end Ecma
