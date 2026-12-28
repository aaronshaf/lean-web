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

/-- The addresses in the activation of an algorithm. -/
def Frame.refs {S : Sorts} : Frame S → List Ref
  | .alg _ _ L _ => Val.refsOfList L.toList
  | .resumed c _ => [c]

/-- The addresses in an own property, in front of `acc`. -/
def Property.addRefs {S : Sorts} : Property S → (acc : List Ref) → List Ref
  | .data v _ _ _, acc => v.addRefs acc
  | .accessor g s _ _, acc => g.addRefs (s.addRefs acc)

/-- The addresses in an own property. -/
def Property.refs {S : Sorts} : Property S → List Ref
  | .data v _ _ _ => v.refs
  | .accessor g s _ _ => g.refs ++ s.refs

/-- The addresses in a binding: its value, or the module that it refers to. -/
def Binding.refs {S : Sorts} : Binding S → List Ref
  | .direct v _ _ _ => v.refs
  | .indirect m _ => m.refs

theorem Property.mem_addRefs {S : Sorts} {p : Property S} {acc : List Ref} {s : Ref} :
    s ∈ p.addRefs acc ↔ s ∈ p.refs ∨ s ∈ acc := by
  cases p with
  | data v _ _ _ => exact Val.mem_addRefs
  | accessor g t _ _ => simp only [Property.addRefs, Property.refs, Val.mem_addRefs, List.mem_append, or_assoc]

end Ecma
