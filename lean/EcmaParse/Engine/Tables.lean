import EcmaParse.Engine.Grammar

/-!
# The tables of a compiled grammar

`CG.build` computes the engine's tables from a list of productions, and `CG.Ok` states what the engine
relies on. Nothing is proved about `build`: `Grammar/Check.lean` checks what it gives.
-/

namespace EcmaParse

namespace Tab
variable {α : Type}

/-- The list at index `n`, empty when there is none. -/
def list (t : Tab (List α)) (n : Nat) : List α := (t.get? n).getD []

/-- File each element under its key. Elements without a key are left out. -/
def file (key : α → Option Nat) : List α → Tab (List α)
  | [] => .nil
  | a :: as =>
    let t := file key as
    match key a with
    | none => t
    | some n => t.set n (a :: t.list n)

/-- An index the tables hold. -/
def fits (n : Nat) : Bool := Nat.blt n (2 ^ 63)

theorem list_nil (n : Nat) : (Tab.nil : Tab (List α)).list n = [] := by
  simp [list, get?, look_nil]

theorem list_set (t : Tab (List α)) (n m : Nat) (as : List α) (h : fits n = true) :
    (t.set n as).list m = if m = n then as else t.list m := by
  have h : n + 1 < 2 ^ depth := by
    simp only [fits, Nat.blt_eq] at h
    simp only [depth]; omega
  unfold list
  rw [get?_set t n m as h]
  split <;> rfl

theorem mem_file (key : α → Option Nat) (as : List α)
    (h : ∀ a ∈ as, ∀ n, key a = some n → fits n = true) (a : α) (n : Nat) :
    a ∈ (file key as).list n ↔ a ∈ as ∧ key a = some n := by
  induction as with
  | nil => simp [file, list_nil]
  | cons b as ih =>
    have ih := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    unfold file
    cases hk : key b with
    | none =>
      simp only [ih, List.mem_cons]
      constructor
      · rintro ⟨h₁, h₂⟩; exact ⟨.inr h₁, h₂⟩
      · rintro ⟨rfl | h₁, h₂⟩
        · rw [hk] at h₂; cases h₂
        · exact ⟨h₁, h₂⟩
    | some m =>
      simp only [list_set _ _ _ _ (h b List.mem_cons_self m hk), List.mem_cons]
      by_cases hn : n = m
      · subst hn
        simp only [ite_true, List.mem_cons, ih]
        constructor
        · rintro (rfl | ⟨h₁, h₂⟩)
          · exact ⟨.inl rfl, hk⟩
          · exact ⟨.inr h₁, h₂⟩
        · rintro ⟨rfl | h₁, h₂⟩
          · exact .inl rfl
          · exact .inr ⟨h₁, h₂⟩
      · simp only [hn, ite_false, ih]
        constructor
        · rintro ⟨h₁, h₂⟩; exact ⟨.inr h₁, h₂⟩
        · rintro ⟨rfl | h₁, h₂⟩
          · rw [hk] at h₂; cases h₂; exact absurd rfl hn
          · exact ⟨h₁, h₂⟩

end Tab

/-- Does the symbol match at least one input element? -/
def Sym.eats : Sym → Bool
  | .t _ | .n _ => true
  | .z _ | .e _ => false

namespace CG

/-- The terminal a production starts with. -/
def firstT (q : Prod) : Option Nat :=
  match q.rhs with
  | .t a :: _ => some a
  | _ => none

/-- The nonterminal a production starts with, when that is not a tail call. -/
def firstN (tail : Nat) (q : Prod) : Option Nat :=
  match q.rhs with
  | .n A :: rest => if rest.isEmpty && tail.testBit A then none else some A
  | _ => none

/-- Is the production's first item one that the table `pre` stands for? The others get an item of
their own as soon as their nonterminal is predicted. -/
def plain (tail : Nat) (q : Prod) : Bool := (firstT q).isSome || (firstN tail q).isSome

/-- The table lookups. -/
def preOf (C : CG) (A : Nat) : Nat := (C.pre.get? A).getD (1 <<< A)
def specOf (C : CG) (A : Nat) : List Prod := C.spec.list A
def startsT (C : CG) (a : Nat) : List Prod := C.startT.list a
def startsN (C : CG) (A : Nat) : List Prod := C.startN.list A

/-- The sum of some numbers, one more for each; `none` when one of them is not there. -/
def sumSome : List (Option Nat) → Option Nat
  | [] => some 0
  | none :: _ => none
  | some n :: ns => (sumSome ns).map (n + ·)

/-- How many steps the engine takes for an item that still has these symbols, and for all that follows from it without reading
anything, but for what waits for it. `none` when tail calls are nested `f` deep. -/
def cost (C : CG) : (f : Nat) → List Sym → Option Nat
  | 0, _ => none
  | _ + 1, [] => some 1
  | _ + 1, .t _ :: _ => some 1
  | f + 1, .e _ :: rest => (cost C f rest).map (· + 1)
  | f + 1, .z _ :: rest => (cost C f rest).map (· + 1)
  | f + 1, .n A :: rest => match C.isTail A rest with
    | true => (sumSome ((C.prodsOf A).map fun q => cost C f q.rhs)).map (· + 1)
    | false => some 1

/-- How deep tail calls and symbols that match nothing may be nested. -/
def nesting : Nat := 32

/-- The most steps that these symbols take, or a part of them from some symbol to the end. -/
def mostOf (C : CG) : List Sym → Nat
  | [] => (C.cost nesting []).getD 0
  | s :: rest => Nat.max ((C.cost nesting (s :: rest)).getD 0) (mostOf C rest)

/-- What the engine relies on. -/
structure Ok (C : CG) : Prop where
  lhs : ∀ A, ∀ q ∈ C.prodsOf A, q.lhs = A
  /-- No production matches nothing. -/
  eats : ∀ A, ∀ q ∈ C.prodsOf A, q.rhs.any Sym.eats = true
  startT : ∀ a q, q ∈ C.startsT a ↔ q ∈ C.prodsOf q.lhs ∧ firstT q = some a
  startN : ∀ A q, q ∈ C.startsN A ↔ q ∈ C.prodsOf q.lhs ∧ firstN C.tail q = some A
  pre_self : ∀ A, (C.preOf A).testBit A = true
  pre_step : ∀ A B, (C.preOf A).testBit B = true → ∀ q ∈ C.prodsOf B, ∀ D,
    firstN C.tail q = some D → (C.preOf A).testBit D = true
  /-- `pre` holds nothing else: a property of `A` that steps preserve holds of all of it. -/
  pre_ind : ∀ A (P : Nat → Prop), P A →
    (∀ B, P B → ∀ q ∈ C.prodsOf B, ∀ D, firstN C.tail q = some D → P D) →
    ∀ B, (C.preOf A).testBit B = true → P B
  spec : ∀ A q, q ∈ C.specOf A ↔
    (C.preOf A).testBit q.lhs = true ∧ q ∈ C.prodsOf q.lhs ∧ plain C.tail q = false

/-- What the engine relies on to come to an end: the numbers `size` and `most` are right. -/
structure Tame (C : CG) : Prop where
  small : ∀ A, ∀ q ∈ C.prodsOf A, A < C.size
  cost : ∀ A, ∀ q ∈ C.prodsOf A, ∀ s, s <:+ q.rhs → ∃ k, C.cost nesting s = some k ∧ k ≤ C.most
  spec : ∀ A, (C.specOf A).length ≤ C.most
  startN : ∀ A, (C.startsN A).length ≤ C.most

/-- Add the nonterminal that `q` starts with to the set, and to the work list when it is new. -/
def grow (tail : Nat) (r : List Nat × Nat) (q : Prod) : List Nat × Nat :=
  match firstN tail q with
  | some D => if r.2.testBit D then r else (D :: r.1, r.2 ||| (1 <<< D))
  | none => r

/-- The closure of a set of nonterminals under `firstN`: `todo` are those in `m` whose productions
are still to be looked at. -/
def closePre (prods : Tab (List Prod)) (tail : Nat) : Nat → List Nat → Nat → Option Nat
  | 0, _, _ => none
  | _ + 1, [], m => some m
  | f + 1, A :: todo, m =>
    let r := (prods.list A).foldl (grow tail) (todo, m)
    closePre prods tail f r.1 r.2

/-- `pre` for the given nonterminals. -/
def preTable (prods : Tab (List Prod)) (tail fuel : Nat) : List Nat → Option (Tab Nat)
  | [] => some .nil
  | A :: As =>
    match preTable prods tail fuel As with
    | none => none
    | some t =>
      if (t.get? A).isSome then some t
      else
        match closePre prods tail fuel [A] (1 <<< A) with
        | none => none
        | some m => some (t.set A m)

/-- `spec` for the given nonterminals; `special` are all productions that are not plain. -/
def specTable (pre : Tab Nat) (special : List Prod) : List Nat → Tab (List Prod)
  | [] => .nil
  | A :: As =>
    let t := specTable pre special As
    if (t.get? A).isSome then t
    else t.set A (special.filter fun q => ((pre.get? A).getD 0).testBit q.lhs)

/-- What `build` asks of a production: its ids fit in the tables and it matches something. -/
def fine (tail : Nat) (q : Prod) : Bool :=
  Tab.fits q.lhs && q.rhs.any Sym.eats && ((firstT q).getD 0 |> Tab.fits) &&
    ((firstN tail q).getD 0 |> Tab.fits)

/-- The compiled grammar with these productions, where instances of the nonterminals in the set
`tail` in last position are tail calls. `none` when a production cannot be used; `compile` then
reports it. -/
def build (ps : List Prod) (tail : Nat) : Option CG :=
  if ps.all (fine tail) then
    let prods := Tab.file (fun q => some q.lhs) ps
    let lhss := ps.map Prod.lhs
    match preTable prods tail (2 ^ 30) lhss with
    | none => none
    | some pre =>
      let C : CG := {
                 prods, pre, tail,
                 spec := specTable pre (ps.filter fun q => !plain tail q) lhss,
                 startT := Tab.file firstT ps,
                 startN := Tab.file (firstN tail) ps,
                 size := lhss.foldl Nat.max 0 + 1, most := 0 }
      some { C with
        most := ((ps.map fun q => C.mostOf q.rhs) ++ lhss.map fun A =>
          Nat.max (C.specOf A).length (C.startsN A).length).foldl Nat.max 0 }
  else none

section proofs
variable {prods : Tab (List Prod)} {tail : Nat}

theorem testBit_one_shift (D B : Nat) : (1 <<< D).testBit B = decide (B = D) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : B = D
  · subst h; simp
  · by_cases h' : D ≤ B
    · have : ¬ (B - D = 0) := by omega
      have h₁ : Nat.testBit 1 (B - D) = false := by
        cases hb : Nat.testBit 1 (B - D) with
        | false => rfl
        | true => exact absurd (Nat.testBit_one_eq_true_iff_self_eq_zero.mp hb) this
      simp [h, h₁]
    · simp [h, h']

theorem testBit_add (m D B : Nat) :
    (m ||| (1 <<< D)).testBit B = (m.testBit B || decide (B = D)) := by
  rw [Nat.testBit_or, testBit_one_shift]

theorem grow_spec (qs : List Prod) (r : List Nat × Nat) :
    let r' := qs.foldl (grow tail) r
    (∀ B, r.2.testBit B = true → r'.2.testBit B = true) ∧ (∀ B ∈ r.1, B ∈ r'.1) ∧
    (∀ B, r'.2.testBit B = true → r.2.testBit B = true ∨
      (B ∈ r'.1 ∧ ∃ q ∈ qs, firstN tail q = some B)) ∧
    (∀ q ∈ qs, ∀ D, firstN tail q = some D → r'.2.testBit D = true) := by
  induction qs generalizing r with
  | nil => simp
  | cons q qs ih =>
    simp only [List.foldl_cons]
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ih (grow tail r q)
    have g : (∀ B, r.2.testBit B = true → (grow tail r q).2.testBit B = true) ∧
        (∀ B ∈ r.1, B ∈ (grow tail r q).1) ∧
        (∀ B, (grow tail r q).2.testBit B = true → r.2.testBit B = true ∨
          (B ∈ (grow tail r q).1 ∧ firstN tail q = some B)) ∧
        (∀ D, firstN tail q = some D → (grow tail r q).2.testBit D = true) := by
      unfold grow
      cases hq : firstN tail q with
      | none => simp
      | some D =>
        by_cases hD : r.2.testBit D = true
        · simp only [hD, ite_true]
          exact ⟨fun _ h => h, fun _ h => h, fun _ h => .inl h, fun _ h => by cases h; exact hD⟩
        · simp only [hD]
          refine ⟨fun B h => ?_, fun B h => List.mem_cons_of_mem _ h, fun B h => ?_, fun D' h => ?_⟩
          · simp [h]
          · simp only [Bool.false_eq_true, ite_false, testBit_add, Bool.or_eq_true,
              decide_eq_true_eq] at h
            rcases h with h | h
            · exact .inl h
            · subst h; exact .inr ⟨List.mem_cons_self, rfl⟩
          · cases h; simp
    obtain ⟨g₁, g₂, g₃, g₄⟩ := g
    refine ⟨fun B h => h₁ B (g₁ B h), fun B h => h₂ B (g₂ B h), fun B h => ?_, fun q' hq' D hD => ?_⟩
    · rcases h₃ B h with h | ⟨h, q', hq', hD⟩
      · rcases g₃ B h with h | ⟨h, hD⟩
        · exact .inl h
        · exact .inr ⟨h₂ B h, q, List.mem_cons_self, hD⟩
      · exact .inr ⟨h, q', List.mem_cons_of_mem _ hq', hD⟩
    · rcases List.mem_cons.mp hq' with rfl | hq'
      · exact h₁ D (g₄ D hD)
      · exact h₄ q' hq' D hD

/-- `closePre` computes the least set that contains `m` and is closed under `firstN`. -/
theorem closePre_spec (P : Nat → Prop)
    (hP : ∀ B, P B → ∀ q ∈ prods.list B, ∀ D, firstN tail q = some D → P D) :
    ∀ (f : Nat) (todo : List Nat) (m m' : Nat), closePre prods tail f todo m = some m' →
      (∀ B, m.testBit B = true → B ∈ todo ∨
        ∀ q ∈ prods.list B, ∀ D, firstN tail q = some D → m.testBit D = true) →
      (∀ B ∈ todo, m.testBit B = true) → (∀ B, m.testBit B = true → P B) →
      (∀ B, m.testBit B = true → m'.testBit B = true) ∧
      (∀ B, m'.testBit B = true →
        ∀ q ∈ prods.list B, ∀ D, firstN tail q = some D → m'.testBit D = true) ∧
      (∀ B, m'.testBit B = true → P B) := by
  intro f
  induction f with
  | zero => intro todo m m' h; simp [closePre] at h
  | succ f ih =>
    intro todo m m' h hc ht hs
    cases todo with
    | nil =>
      simp only [closePre, Option.some.injEq] at h; subst h
      exact ⟨fun _ h => h, fun B hB => (hc B hB).resolve_left (by simp), hs⟩
    | cons A todo =>
      simp only [closePre] at h
      obtain ⟨g₁, g₂, g₃, g₄⟩ := grow_spec (tail := tail) (prods.list A) (todo, m)
      have hA := ht A List.mem_cons_self
      obtain ⟨r₁, r₂, r₃⟩ := ih _ _ m' h
        (fun B hB => by
          rcases g₃ B hB with h | ⟨h, _⟩
          · rcases hc B h with h' | h'
            · rcases List.mem_cons.mp h' with rfl | h'
              · exact .inr fun q hq D hD => g₄ q hq D hD
              · exact .inl (g₂ B h')
            · exact .inr fun q hq D hD => g₁ D (h' q hq D hD)
          · exact .inl h)
        (fun B hB => by
          -- everything on the work list is in the set
          have key : ∀ (qs : List Prod) (r : List Nat × Nat), (∀ B ∈ r.1, r.2.testBit B = true) →
              ∀ B ∈ (qs.foldl (grow tail) r).1, (qs.foldl (grow tail) r).2.testBit B = true := by
            intro qs
            induction qs with
            | nil => intro r h; exact h
            | cons q qs ih =>
              intro r h
              refine ih (grow tail r q) fun B hB => ?_
              unfold grow at hB ⊢
              cases hq : firstN tail q with
              | none => simp only [hq] at hB ⊢; exact h B hB
              | some D =>
                simp only [hq] at hB ⊢
                by_cases hD : r.2.testBit D = true
                · simp only [hD, ite_true] at hB ⊢; exact h B hB
                · simp only [hD, Bool.false_eq_true, ite_false, List.mem_cons] at hB ⊢
                  rcases hB with rfl | hB
                  · simp
                  · simp [h B hB]
          exact key _ _ (fun B hB => ht B (List.mem_cons_of_mem _ hB)) B hB)
        (fun B hB => by
          rcases g₃ B hB with h | ⟨_, q, hq, hD⟩
          · exact hs B h
          · exact hP A (hs A hA) q hq B hD)
      exact ⟨fun B hB => r₁ B (g₁ B hB), r₂, r₃⟩

/-- `closePre` from one nonterminal. -/
theorem closePre_one {f A m : Nat} (h : closePre prods tail f [A] (1 <<< A) = some m) :
    m.testBit A = true ∧
    (∀ B, m.testBit B = true →
      ∀ q ∈ prods.list B, ∀ D, firstN tail q = some D → m.testBit D = true) ∧
    (∀ P : Nat → Prop, P A →
      (∀ B, P B → ∀ q ∈ prods.list B, ∀ D, firstN tail q = some D → P D) →
      ∀ B, m.testBit B = true → P B) := by
  have one : ∀ B, (1 <<< A).testBit B = true → B = A := by
    intro B h; rw [testBit_one_shift] at h; exact of_decide_eq_true h
  have hA : (1 <<< A).testBit A = true := by rw [testBit_one_shift]; exact decide_eq_true rfl
  have go := fun P hPA hP => closePre_spec (prods := prods) (tail := tail) P hP f [A] _ m h
    (fun B hB => .inl (by rw [one B hB]; exact List.mem_cons_self))
    (fun B hB => by rw [List.mem_singleton.mp hB]; exact hA)
    (fun B hB => by rw [one B hB]; exact hPA)
  refine ⟨(go (fun _ => True) trivial fun _ _ _ _ _ _ => trivial).1 A hA,
    (go (fun _ => True) trivial fun _ _ _ _ _ _ => trivial).2.1, fun P hPA hP => (go P hPA hP).2.2⟩

end proofs
end CG
end EcmaParse
