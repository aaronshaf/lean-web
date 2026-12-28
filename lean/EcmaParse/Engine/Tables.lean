import EcmaParse.Engine.Grammar

/-!
# The tables of a compiled grammar

`CG.build` computes the engine's tables from a list of productions, and `CG.Ok` states what the
engine relies on; `CG.build_ok` proves it for every grammar that `build` accepts.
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
      some { prods, pre, tail,
             spec := specTable pre (ps.filter fun q => !plain tail q) lhss,
             startT := Tab.file firstT ps,
             startN := Tab.file (firstN tail) ps }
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

theorem preTable_spec {f : Nat} : ∀ {As : List Nat} {t : Tab Nat},
    (∀ A ∈ As, Tab.fits A = true) → preTable prods tail f As = some t →
    (∀ A m, t.get? A = some m → A ∈ As ∧ closePre prods tail f [A] (1 <<< A) = some m) ∧
    (∀ A ∈ As, (t.get? A).isSome = true) := by
  intro As
  induction As with
  | nil => intro t _ h; simp only [preTable, Option.some.injEq] at h; subst h; simp [Tab.get?, Tab.look_nil]
  | cons A As ih =>
    intro t hf h
    simp only [preTable] at h
    cases ht : preTable prods tail f As with
    | none => simp [ht] at h
    | some t' =>
      obtain ⟨h₁, h₂⟩ := ih (fun B hB => hf B (List.mem_cons_of_mem _ hB)) ht
      simp only [ht] at h
      by_cases hA : (t'.get? A).isSome = true
      · simp only [hA, ite_true, Option.some.injEq] at h; subst h
        refine ⟨fun B m hB => ⟨List.mem_cons_of_mem _ (h₁ B m hB).1, (h₁ B m hB).2⟩, fun B hB => ?_⟩
        rcases List.mem_cons.mp hB with rfl | hB
        · exact hA
        · exact h₂ B hB
      · simp only [hA, Bool.false_eq_true, ite_false] at h
        cases hm : closePre prods tail f [A] (1 <<< A) with
        | none => simp [hm] at h
        | some m =>
          simp only [hm, Option.some.injEq] at h; subst h
          have fit : A + 1 < 2 ^ Tab.depth := by
            have := hf A List.mem_cons_self
            simp only [Tab.fits, Nat.blt_eq] at this
            simp only [Tab.depth]; omega
          refine ⟨fun B m' hB => ?_, fun B hB => ?_⟩
          · rw [Tab.get?_set _ _ _ _ fit] at hB
            by_cases e : B = A
            · subst e; simp only [ite_true, Option.some.injEq] at hB; subst hB
              exact ⟨List.mem_cons_self, hm⟩
            · simp only [e, ite_false] at hB
              exact ⟨List.mem_cons_of_mem _ (h₁ B m' hB).1, (h₁ B m' hB).2⟩
          · rw [Tab.get?_set _ _ _ _ fit]
            by_cases e : B = A
            · simp [e]
            · simp only [e, ite_false]
              exact h₂ B ((List.mem_cons.mp hB).resolve_left e)

theorem specTable_spec {pre : Tab Nat} {sp : List Prod} : ∀ {As : List Nat},
    (∀ A ∈ As, Tab.fits A = true) → ∀ A,
    ((specTable pre sp As).get? A = none ∧ A ∉ As) ∨
    ((specTable pre sp As).get? A =
      some (sp.filter fun q => ((pre.get? A).getD 0).testBit q.lhs) ∧ A ∈ As) := by
  intro As
  induction As with
  | nil => intro _ A; simp [specTable, Tab.get?, Tab.look_nil]
  | cons B As ih =>
    intro hf A
    have ih := ih (fun B hB => hf B (List.mem_cons_of_mem _ hB))
    have fit : B + 1 < 2 ^ Tab.depth := by
      have := hf B List.mem_cons_self
      simp only [Tab.fits, Nat.blt_eq] at this
      simp only [Tab.depth]; omega
    simp only [specTable]
    by_cases hB : ((specTable pre sp As).get? B).isSome = true
    · simp only [hB, ite_true]
      rcases ih A with ⟨h, hn⟩ | ⟨h, hm⟩
      · refine .inl ⟨h, fun hm => ?_⟩
        rcases List.mem_cons.mp hm with rfl | hm
        · rw [h] at hB; simp at hB
        · exact hn hm
      · exact .inr ⟨h, List.mem_cons_of_mem _ hm⟩
    · simp only [hB, Bool.false_eq_true, ite_false]
      rw [Tab.get?_set _ _ _ _ fit]
      by_cases e : A = B
      · subst e; simp
      · simp only [e, ite_false]
        rcases ih A with ⟨h, hn⟩ | ⟨h, hm⟩
        · exact .inl ⟨h, by simp [e, hn]⟩
        · exact .inr ⟨h, List.mem_cons_of_mem _ hm⟩

/-- The productions of a built grammar are the ones it was given. -/
theorem build_mem {ps : List Prod} {tail : Nat} {C : CG} (h : build ps tail = some C) (A : Nat)
    (q : Prod) : q ∈ C.prodsOf A ↔ q ∈ ps ∧ q.lhs = A := by
  simp only [build] at h
  by_cases hf : ps.all (fine tail) = true
  · simp only [hf, ite_true] at h
    split at h
    · cases h
    · cases h
      have hf : ∀ q ∈ ps, fine tail q = true := by simpa using hf
      have := Tab.mem_file (fun q : Prod => some q.lhs) ps
        (fun a ha n hn => by
          cases hn
          have := hf a ha
          simp only [fine, Bool.and_eq_true] at this
          exact this.1.1.1) q A
      show q ∈ (Tab.file (fun q => some q.lhs) ps).list A ↔ _
      rw [this]; simp
  · simp [hf] at h

/-- Every grammar `build` accepts has the right tables. -/
theorem build_ok {ps : List Prod} {tail : Nat} {C : CG} (h : build ps tail = some C) : C.Ok := by
  simp only [build] at h
  by_cases hf : ps.all (fine tail) = true
  · simp only [hf, ite_true] at h
    cases hp : preTable (Tab.file (fun q => some q.lhs) ps) tail (2 ^ 30) (ps.map Prod.lhs) with
    | none => simp [hp] at h
    | some pre =>
      simp only [hp, Option.some.injEq] at h
      have hf : ∀ q ∈ ps, fine tail q = true := by simpa using hf
      have fl : ∀ q ∈ ps, Tab.fits q.lhs = true := fun q hq => by
        have := hf q hq; simp only [fine, Bool.and_eq_true] at this; exact this.1.1.1
      have fT : ∀ q ∈ ps, ∀ n, firstT q = some n → Tab.fits n = true := fun q hq n hn => by
        have := hf q hq; simp only [fine, Bool.and_eq_true] at this
        have := this.1.2; rw [hn] at this; exact this
      have fN : ∀ q ∈ ps, ∀ n, firstN tail q = some n → Tab.fits n = true := fun q hq n hn => by
        have := hf q hq; simp only [fine, Bool.and_eq_true] at this
        have := this.2; rw [hn] at this; exact this
      have mem : ∀ A q, q ∈ C.prodsOf A ↔ q ∈ ps ∧ q.lhs = A := by
        intro A q
        have := Tab.mem_file (fun q : Prod => some q.lhs) ps
          (fun a ha n hn => by cases hn; exact fl a ha) q A
        rw [← h]
        show q ∈ (Tab.file (fun q => some q.lhs) ps).list A ↔ _
        rw [this]; simp
      have list : ∀ A, C.prods.list A = C.prodsOf A := fun _ => rfl
      have tl : C.tail = tail := by rw [← h]
      have pr : C.prods = Tab.file (fun q => some q.lhs) ps := by rw [← h]
      obtain ⟨p₁, p₂⟩ := preTable_spec (by simpa using fl) hp
      rw [← pr] at p₁
      have cpre : C.pre = pre := by rw [← h]
      -- `preOf A` is the closure, or `{A}` when `A` has no productions
      have pre' : ∀ A, (C.preOf A).testBit A = true ∧
          (∀ B, (C.preOf A).testBit B = true → ∀ q ∈ C.prodsOf B, ∀ D,
            firstN tail q = some D → (C.preOf A).testBit D = true) ∧
          (∀ P : Nat → Prop, P A →
            (∀ B, P B → ∀ q ∈ C.prodsOf B, ∀ D, firstN tail q = some D → P D) →
            ∀ B, (C.preOf A).testBit B = true → P B) := by
        intro A
        unfold preOf
        rw [cpre]
        cases hA : pre.get? A with
        | some m => exact closePre_one (p₁ A m hA).2
        | none =>
          simp only [Option.getD_none]
          have empty : C.prodsOf A = [] := by
            apply List.eq_nil_iff_forall_not_mem.mpr
            intro q hq
            obtain ⟨hq, hl⟩ := (mem A q).mp hq
            have := p₂ A (List.mem_map.mpr ⟨q, hq, hl⟩)
            rw [hA] at this; simp at this
          have one : ∀ B, (1 <<< A).testBit B = true → B = A := by
            intro B h; rw [testBit_one_shift] at h; exact of_decide_eq_true h
          refine ⟨by rw [testBit_one_shift]; exact decide_eq_true rfl, fun B hB q hq => ?_,
            fun P hP _ B hB => by rw [one B hB]; exact hP⟩
          rw [one B hB, empty] at hq; cases hq
      refine ⟨fun A q hq => ((mem A q).mp hq).2, fun A q hq => ?_, fun a q => ?_, fun A q => ?_,
        fun A => (pre' A).1, fun A => by rw [tl]; exact (pre' A).2.1,
        fun A P => by rw [tl]; exact (pre' A).2.2 P, fun A q => ?_⟩
      · have := hf q ((mem A q).mp hq).1
        simp only [fine, Bool.and_eq_true] at this; exact this.1.1.2
      · have := Tab.mem_file firstT ps fT q a
        rw [mem, ← h]
        show q ∈ (Tab.file firstT ps).list a ↔ _
        rw [this]; simp
      · have := Tab.mem_file (firstN tail) ps fN q A
        rw [mem, ← h]
        show q ∈ (Tab.file (firstN tail) ps).list A ↔ _
        rw [this]; simp
      · have st := specTable_spec (pre := pre) (sp := ps.filter fun q => !plain tail q)
          (As := ps.map Prod.lhs) (by simpa using fl) A
        rw [mem, tl]
        have cs : C.specOf A = ((specTable pre (ps.filter fun q => !plain tail q)
            (ps.map Prod.lhs)).get? A).getD [] := by rw [← h]; rfl
        rw [cs]
        rcases st with ⟨st, hn⟩ | ⟨st, hm⟩
        · rw [st]
          simp only [Option.getD_none, List.not_mem_nil, false_iff]
          rintro ⟨hb, ⟨hq, _⟩, _⟩
          have : C.preOf A = 1 <<< A := by
            unfold preOf; rw [cpre]
            cases hA : pre.get? A with
            | none => rfl
            | some m => exact absurd (p₁ A m hA).1 hn
          rw [this, testBit_one_shift] at hb
          exact hn (List.mem_map.mpr ⟨q, hq, of_decide_eq_true hb⟩)
        · obtain ⟨m, hA⟩ := Option.isSome_iff_exists.mp (p₂ A hm)
          rw [st]
          simp only [Option.getD_some, List.mem_filter, Bool.not_eq_true', preOf, cpre, hA]
          constructor
          · rintro ⟨⟨h₁, h₂⟩, h₃⟩; exact ⟨h₃, ⟨h₁, trivial⟩, h₂⟩
          · rintro ⟨h₃, ⟨h₁, _⟩, h₂⟩; exact ⟨⟨h₁, h₂⟩, h₃⟩
  · simp [hf] at h

end proofs
end CG
end EcmaParse
