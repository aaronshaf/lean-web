/-!
# Sets and Relations (§6.2.3)

The memory model (§29) speaks of Sets and of Relations, which no step of ECMA-262 makes: they are for what is said of an execution. So they are no
values of the machine here, but what they are in Lean: a Set is a predicate, and a Relation one of two values.
-/

namespace Ecma

/-- §6.2.3: "The _Set_ type is used to explain a collection of unordered elements for use in the memory model." "Values of the Set type are simple
collections of elements, where no element appears more than once": an element is in it or not, and nothing else is said of it. -/
def SetOf (α : Type) : Type := α → Prop

namespace SetOf

variable {α : Type}

instance : Membership α (SetOf α) := ⟨fun s a => s a⟩

/-- A Set without any element. -/
def empty : SetOf α := fun _ => False

/-- "Elements may be added to and removed from Sets." -/
def add (s : SetOf α) (a : α) : SetOf α := fun x => x ∈ s ∨ x = a
def remove (s : SetOf α) (a : α) : SetOf α := fun x => x ∈ s ∧ x ≠ a

/-- "Sets may be unioned, intersected, or subtracted from each other." -/
def union (s t : SetOf α) : SetOf α := fun x => x ∈ s ∨ x ∈ t
def inter (s t : SetOf α) : SetOf α := fun x => x ∈ s ∧ x ∈ t
def without (s t : SetOf α) : SetOf α := fun x => x ∈ s ∧ x ∉ t

/-- Two Sets with the same elements are the same Set. -/
theorem ext {s t : SetOf α} (h : ∀ x, x ∈ s ↔ x ∈ t) : s = t := funext fun x => propext (h x)

/-- An element that is added twice is there once, and in which order two are added cannot be told. -/
theorem add_again (s : SetOf α) (a b : α) : (s.add a).add a = s.add a ∧ (s.add a).add b = (s.add b).add a := by
  refine ⟨ext fun x => ⟨?_, .inl⟩, ext fun x => ⟨?_, ?_⟩⟩
  · rintro (h | h)
    · exact h
    · exact .inr h
  · rintro ((h | h) | h)
    · exact .inl (.inl h)
    · exact .inr h
    · exact .inl (.inr h)
  · rintro ((h | h) | h)
    · exact .inl (.inl h)
    · exact .inr h
    · exact .inl (.inr h)

end SetOf

/-- §6.2.3: "Values of the Relation type are Sets of ordered pairs of values from its value domain … _a_ _R_ _b_ is shorthand for saying the ordered pair
(_a_, _b_) is a member of _R_." -/
def Relation (α : Type) : Type := α → α → Prop

namespace Relation

variable {α : Type}

/-- The Set of ordered pairs that a Relation is. -/
def pairs (R : Relation α) : SetOf (α × α) := fun p => R p.1 p.2

/-- §6.2.3: "A Relation is the least Relation with respect to some conditions when it is the smallest Relation that satisfies those conditions." -/
structure IsLeast (conditions : Relation α → Prop) (R : Relation α) : Prop where
  satisfies : conditions R
  smallest : ∀ S, conditions S → ∀ a b, R a b → S a b

/-- spec 010 FR12 (§6.2.3): there is no other least one. -/
theorem IsLeast.unique {conditions : Relation α → Prop} {R S : Relation α} (hR : IsLeast conditions R) (hS : IsLeast conditions S) : R = S :=
  funext fun a => funext fun b => propext ⟨hR.smallest S hS.satisfies a b, hS.smallest R hR.satisfies a b⟩

/-- §6.2.3: "A strict partial order is a Relation value _R_ that satisfies the following. For all _a_, _b_, and _c_ in _R_'s domain", which is `D`. -/
structure StrictPartialOrder (D : SetOf α) (R : Relation α) : Prop where
  /-- "It is not the case that _a_ _R_ _a_" -/
  irrefl : ∀ a ∈ D, ¬R a a
  /-- "If _a_ _R_ _b_ and _b_ _R_ _c_, then _a_ _R_ _c_." -/
  trans : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, R a b → R b c → R a c

/-- §6.2.3: "A strict total order is a Relation value _R_ that satisfies the following. For all _a_, _b_, and _c_ in _R_'s domain". -/
structure StrictTotalOrder (D : SetOf α) (R : Relation α) : Prop where
  /-- "_a_ is _b_ or _a_ _R_ _b_ or _b_ _R_ _a_" -/
  total : ∀ a ∈ D, ∀ b ∈ D, a = b ∨ R a b ∨ R b a
  /-- "It is not the case that _a_ _R_ _a_" -/
  irrefl : ∀ a ∈ D, ¬R a a
  /-- "If _a_ _R_ _b_ and _b_ _R_ _c_, then _a_ _R_ _c_." -/
  trans : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, R a b → R b c → R a c

/-- Every strict total order is a strict partial one. -/
theorem StrictTotalOrder.isStrictPartialOrder {D : SetOf α} {R : Relation α} (h : StrictTotalOrder D R) : StrictPartialOrder D R := ⟨h.irrefl, h.trans⟩

end Relation

end Ecma
