import EcmaParse.Grammar.Correct

/-!
# Checking a compiled grammar

`compile` and `CG.build` are run once, outside the kernel. What they give is data, and here is what the
kernel checks about it, a few instances at a time: `Checked.compiled` turns the answers into
`Compiled G lv X C`. Every check is a Boolean, and none of them needs more than its own part of the grammar,
so no single declaration costs the kernel much memory.
-/

namespace EcmaParse
open Ecma Ecma.Notation

namespace Checked

/-! ## The checks -/

/-- Whether two symbols are the same. -/
def sameSym : Sym → Sym → Bool
  | .t a, .t b => Nat.beq a b
  | .n a, .n b => Nat.beq a b
  | .z a, .z b => Nat.beq a b
  | .e r, .e s => r.same s
  | _, _ => false

/-- Whether two right-hand sides are the same. -/
def sameSyms : List Sym → List Sym → Bool
  | [], [] => true
  | a :: as, b :: bs => sameSym a b && sameSyms as bs
  | _, _ => false

/-- Whether two productions are the same. -/
def sameProd (p q : Prod) : Bool :=
  Nat.beq p.lhs q.lhs && Nat.beq p.alt q.alt && Nat.beq p.args q.args && sameSyms p.rhs q.rhs

/-- Whether two lists of productions are the same. -/
def sameProds : List Prod → List Prod → Bool
  | [], [] => true
  | p :: ps, q :: qs => sameProd p q && sameProds ps qs
  | _, _ => false

/-- Whether a production is in a list. -/
def isIn (p : Prod) : List Prod → Bool
  | [] => false
  | q :: qs => sameProd p q || isIn p qs

/-- `p` on the `n` numbers from `A` on. -/
def range (p : Nat → Bool) : (n A : Nat) → Bool
  | 0, _ => true
  | n + 1, A => p A && range p n (A + 1)

variable (G : Prods) (lv : Level) (X : Tables) (C : CG)

/-- The productions of the instance `A`, and the tree with which it matches nothing, are what `compileAlts`
makes of its alternatives. -/
def inst (A : Nat) : Bool :=
  match X.insts.get? A with
  | none => false
  | some (nt, mask) =>
    match G.find? nt with
    | none => false
    | some p =>
      match compileAlts G lv X p A mask p.alternatives with
      | none => false
      | some (ps, ts) => sameProds ps (C.prodsOf A) && sameEmpty ts (X.empties.get? A)

/-- The productions of the runs of code points, the first of which has the number `A`. -/
def texts : (A : Nat) → List (List Nat) → Bool
  | _, [] => true
  | A, cs :: ts =>
    (match allSome (fun c => X.elemId (.char c)) cs with
      | none => false
      | some as => !as.isEmpty &&
          sameProds [{ lhs := A, alt := 0, args := 0, rhs := as.map .t }] (C.prodsOf A)) &&
      texts (A + 1) ts

/-- The nonterminals that can start an instance of `A`, put together from those of the ones its productions
start with, when each of these but `A` itself has a smaller rank; `none` when one has not. -/
def union (rank : Tab Nat) (A : Nat) : List Prod → Option Nat
  | [] => some (1 <<< A)
  | q :: qs =>
    match union rank A qs with
    | none => none
    | some m =>
      match CG.firstN C.tail q with
      | none => some m
      | some D =>
        if Nat.beq D A then some m
        else if Nat.blt ((rank.get? D).getD 0) ((rank.get? A).getD 0) then some (m ||| C.preOf D)
        else none

/-- The table is right about the nonterminals that can start an instance of `A`. A rank makes this quick
to see where no other nonterminal is left-recursive with `A`; elsewhere they are collected again. -/
def pre (rank : Tab Nat) (A : Nat) : Bool :=
  match union C rank A (C.prodsOf A) with
  | some m => Nat.beq m (C.preOf A)
  | none =>
    match CG.closePre C.prods C.tail (2 ^ 30) [A] (1 <<< A) with
    | some m => Nat.beq m (C.preOf A)
    | none => false

/-- These symbols, and each part of them up to the end, take at most as many steps as the grammar says. -/
def costs : List Sym → Bool
  | [] => within []
  | s :: rest => within (s :: rest) && costs rest
where
  within (ss : List Sym) : Bool := match C.cost CG.nesting ss with
    | some k => Nat.ble k C.most
    | none => false

/-- What the tables hold about the nonterminal `A` is right, and they hold all of it: the nonterminals that
can start one of its instances, and its productions by what they start with. `N` is the number of
nonterminals. -/
def nonterminal (rank : Tab Nat) (N A : Nat) : Bool :=
  pre C rank A && (C.prodsOf A).all fun q =>
    (match CG.firstT q with | some a => isIn q (C.startsT a) | none => true) &&
    (match CG.firstN C.tail q with | some B => isIn q (C.startsN B) | none => true) &&
    (CG.plain C.tail q || range (fun B => !(C.preOf B).testBit A || isIn q (C.specOf B)) N 0) &&
    costs C q.rhs

/-- The tables hold nothing about other nonterminals. -/
def bounds (N : Nat) : Bool :=
  C.prods.all (fun A _ => Nat.blt A N) && C.pre.all (fun A _ => Nat.blt A N) && C.prods.all (fun A _ => Nat.blt A C.size)

/-- Nothing else is in the table of the productions by their first terminal. -/
def startT : Bool :=
  C.startT.all fun a qs => qs.all fun q =>
    (match CG.firstT q with | some b => Nat.beq b a | none => false) && isIn q (C.prodsOf q.lhs)

/-- Nothing else is in the table of the productions by their first nonterminal. -/
def startN : Bool :=
  C.startN.all fun A qs => Nat.ble qs.length C.most && qs.all fun q =>
    (match CG.firstN C.tail q with | some B => Nat.beq B A | none => false) && isIn q (C.prodsOf q.lhs)

/-- Nothing else is in the table of the productions that need an item of their own. -/
def spec : Bool :=
  C.spec.all fun A qs => Nat.ble qs.length C.most && qs.all fun q =>
    (C.preOf A).testBit q.lhs && !CG.plain C.tail q && isIn q (C.prodsOf q.lhs)

/-! ## What they show -/

theorem sameSym_eq : ∀ {a b : Sym}, sameSym a b = true → a = b := by
  intro a b h
  cases a <;> cases b <;> simp only [sameSym] at h <;> first
    | exact congrArg _ (Nat.eq_of_beq_eq_true h)
    | exact congrArg _ (Raw.eq_of_same _ _ h)
    | cases h

theorem sameSyms_eq : ∀ {as bs : List Sym}, sameSyms as bs = true → as = bs := by
  intro as
  induction as with
  | nil => intro bs h; cases bs <;> first | rfl | cases h
  | cons a as ih =>
    intro bs h
    cases bs with
    | nil => cases h
    | cons b bs =>
      simp only [sameSyms, Bool.and_eq_true] at h
      rw [sameSym_eq h.1, ih h.2]

theorem sameProd_eq {p q : Prod} (h : sameProd p q = true) : p = q := by
  simp only [sameProd, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := h
  cases p; cases q
  simp only [Prod.mk.injEq]
  exact ⟨Nat.eq_of_beq_eq_true h₁, Nat.eq_of_beq_eq_true h₂, Nat.eq_of_beq_eq_true h₃, sameSyms_eq h₄⟩

theorem sameProds_eq : ∀ {ps qs : List Prod}, sameProds ps qs = true → ps = qs := by
  intro ps
  induction ps with
  | nil => intro qs h; cases qs <;> first | rfl | cases h
  | cons p ps ih =>
    intro qs h
    cases qs with
    | nil => cases h
    | cons q qs =>
      simp only [sameProds, Bool.and_eq_true] at h
      rw [sameProd_eq h.1, ih h.2]

theorem isIn_mem {p : Prod} : ∀ {qs : List Prod}, isIn p qs = true → p ∈ qs := by
  intro qs
  induction qs with
  | nil => intro h; cases h
  | cons q qs ih =>
    intro h
    simp only [isIn, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [sameProd_eq h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- `p` holds of all numbers below `n`. -/
def Below (p : Nat → Bool) (n : Nat) : Prop := ∀ A, A < n → p A = true

theorem Below.zero (p : Nat → Bool) : Below p 0 := fun _ h => absurd h (Nat.not_lt_zero _)

theorem range_spec {p : Nat → Bool} : ∀ {n A : Nat}, range p n A = true →
    ∀ B, A ≤ B → B < A + n → p B = true := by
  intro n
  induction n with
  | zero => intro A _ B h₁ h₂; omega
  | succ n ih =>
    intro A h B h₁ h₂
    simp only [range, Bool.and_eq_true] at h
    by_cases e : B = A
    · subst e; exact h.1
    · exact ih h.2 B (by omega) (by omega)

/-- The next `n` numbers. -/
theorem Below.more {p : Nat → Bool} {a : Nat} (h : Below p a) (n : Nat) (hn : range p n a = true) :
    Below p (a + n) := fun A hA => by
  by_cases h' : A < a
  · exact h A h'
  · exact range_spec hn A (by omega) hA

theorem costs_spec {C : CG} : ∀ {ss : List Sym}, costs C ss = true → ∀ s, s <:+ ss → ∃ k, C.cost CG.nesting s = some k ∧ k ≤ C.most := by
  have one : ∀ {ss : List Sym}, costs.within C ss = true → ∃ k, C.cost CG.nesting ss = some k ∧ k ≤ C.most := by
    intro ss h
    unfold costs.within at h
    split at h
    · rename_i k hk; exact ⟨k, hk, Nat.le_of_ble_eq_true h⟩
    · cases h
  intro ss
  induction ss with
  | nil => intro h s hs; rw [List.suffix_nil.mp hs]; exact one h
  | cons x ss ih =>
    intro h s hs
    simp only [costs, Bool.and_eq_true] at h
    rcases List.suffix_cons_iff.mp hs with rfl | hs
    · exact one h.1
    · exact ih h.2 s hs

theorem texts_spec {X : Tables} {C : CG} : ∀ {ts : List (List Nat)} {A : Nat},
    texts X C A ts = true → ∀ (k : Nat) (cs : List Nat), ts[k]? = some cs →
      ∃ as, allSome (fun c => X.elemId (.char c)) cs = some as ∧ as ≠ [] ∧
        C.prodsOf (A + k) = [{ lhs := A + k, alt := 0, args := 0, rhs := as.map .t }] := by
  intro ts
  induction ts with
  | nil => intro A _ k cs h; cases k <;> cases h
  | cons t ts ih =>
    intro A h k cs hk
    simp only [texts, Bool.and_eq_true] at h
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk
      have h := h.1
      split at h
      · cases h
      · rename_i as ha
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        exact ⟨as, ha, by intro e; rw [e] at h; simp at h, (sameProds_eq h.2).symm⟩
    | succ k =>
      simp only [List.getElem?_cons_succ] at hk
      have := ih h.2 k cs hk
      rwa [show A + 1 + k = A + (k + 1) by omega] at this

variable {G lv X C}

/-- What the check of an instance shows. -/
theorem inst_ok {A : Nat} (h : inst G lv X C A = true) :
    (∃ nt mask p, InstOk G lv X C A nt mask p) ∧
      ∀ q ∈ C.prodsOf A, q.lhs = A ∧ q.rhs.any Sym.eats = true := by
  simp only [inst] at h
  split at h
  · cases h
  · rename_i nt mask hi
    split at h
    · cases h
    · rename_i p hp
      split at h
      · cases h
      · rename_i ps ts hc
        simp only [Bool.and_eq_true] at h
        have e := sameProds_eq h.1
        have he := sameEmpty_iff h.2
        obtain ⟨a₁, a₂, a₃⟩ := compileAlts_spec hc
        refine ⟨⟨nt, mask, p, hi, hp, fun a hm => ?_, fun q h => ?_, fun t h => ?_⟩, fun q h => ?_⟩
        · obtain ⟨ps', ts', hc, hp', ht'⟩ := a₁ a hm
          rcases compileAlt_spec hc with ⟨h, _⟩ | ⟨qs, rhss, r₁, r₂, r₃, r₄, _⟩
          · exact .inl h
          · refine .inr ⟨qs, rhss, r₁, r₂, fun rhs hr h => ?_, fun rhs hr h => ?_⟩
            · rw [← e]; exact hp' _ ((r₃ _).mpr ⟨rhs, hr, h, rfl⟩)
            · obtain ⟨ks, hk, ht⟩ := r₄ rhs hr h
              exact ⟨ks, hk, (he _).mp (ht' _ ht)⟩
        · obtain ⟨a, hm, ps', ts', hc, hq'⟩ := a₂ q (e ▸ h)
          rcases compileAlt_spec hc with ⟨_, rfl, _⟩ | ⟨qs, rhss, r₁, r₂, r₃, _, _⟩
          · cases hq'
          · obtain ⟨rhs, hr, _, rfl⟩ := (r₃ q).mp hq'
            exact ⟨a, hm, qs, rhss, r₁, r₂, rhs, hr, rfl⟩
        · obtain ⟨a, hm, ps', ts', hc, ht'⟩ := a₃ t ((he t).mpr h)
          rcases compileAlt_spec hc with ⟨_, _, rfl⟩ | ⟨qs, rhss, r₁, r₂, _, _, r₅⟩
          · cases ht'
          · obtain ⟨rhs, hr, ks, hk, rfl⟩ := r₅ t ht'
            exact ⟨a, hm, qs, rhss, r₁, r₂, rhs, hr, ks, hk, rfl⟩
        · obtain ⟨a, hm, ps', ts', hc, hq'⟩ := a₂ q (e ▸ h)
          rcases compileAlt_spec hc with ⟨_, rfl, _⟩ | ⟨qs, rhss, r₁, r₂, r₃, _, _⟩
          · cases hq'
          · obtain ⟨rhs, hr, he, rfl⟩ := (r₃ q).mp hq'
            exact ⟨rfl, he⟩

/-- The nonterminals in the set `m` are those that can start an instance of `A`: `A`, and those that the
productions of a member start with, and no others. -/
structure Closure (C : CG) (A m : Nat) : Prop where
  self : m.testBit A = true
  step : ∀ B, m.testBit B = true → ∀ q ∈ C.prodsOf B, ∀ D,
    CG.firstN C.tail q = some D → m.testBit D = true
  ind : ∀ P : Nat → Prop, P A →
    (∀ B, P B → ∀ q ∈ C.prodsOf B, ∀ D, CG.firstN C.tail q = some D → P D) →
    ∀ B, m.testBit B = true → P B

theorem union_spec {rank : Tab Nat} {A : Nat}
    (ih : ∀ D, (rank.get? D).getD 0 < (rank.get? A).getD 0 → Closure C D (C.preOf D)) :
    ∀ {qs : List Prod} {m : Nat}, union C rank A qs = some m → m.testBit A = true ∧
      (∀ q ∈ qs, ∀ D, CG.firstN C.tail q = some D → D = A ∨
        (Closure C D (C.preOf D) ∧ ∀ B, (C.preOf D).testBit B = true → m.testBit B = true)) ∧
      (∀ B, m.testBit B = true → B = A ∨ ∃ q ∈ qs, ∃ D, CG.firstN C.tail q = some D ∧ D ≠ A ∧
        Closure C D (C.preOf D) ∧ (C.preOf D).testBit B = true) := by
  intro qs
  induction qs with
  | nil =>
    intro m h
    simp only [union, Option.some.injEq] at h; subst h
    refine ⟨by rw [CG.testBit_one_shift]; exact decide_eq_true rfl, by simp, fun B hB => .inl ?_⟩
    rw [CG.testBit_one_shift] at hB; exact of_decide_eq_true hB
  | cons q qs ihq =>
    intro m h
    simp only [union] at h
    split at h
    · cases h
    · rename_i m' hm
      obtain ⟨u₁, u₂, u₃⟩ := ihq hm
      have older : ∀ {B}, (B = A ∨ ∃ q ∈ qs, ∃ D, CG.firstN C.tail q = some D ∧ D ≠ A ∧
          Closure C D (C.preOf D) ∧ (C.preOf D).testBit B = true) →
          B = A ∨ ∃ q' ∈ q :: qs, ∃ D, CG.firstN C.tail q' = some D ∧ D ≠ A ∧
            Closure C D (C.preOf D) ∧ (C.preOf D).testBit B = true := by
        rintro B (h | ⟨q', hq', h⟩)
        · exact .inl h
        · exact .inr ⟨q', List.mem_cons_of_mem _ hq', h⟩
      split at h
      · rename_i hf
        cases h
        refine ⟨u₁, fun q' hq' D hD => ?_, fun B hB => older (u₃ B hB)⟩
        rcases List.mem_cons.mp hq' with rfl | hq'
        · rw [hf] at hD; cases hD
        · exact u₂ q' hq' D hD
      · rename_i D hf
        split at h
        · rename_i hDA
          cases h
          refine ⟨u₁, fun q' hq' D' hD => ?_, fun B hB => older (u₃ B hB)⟩
          rcases List.mem_cons.mp hq' with rfl | hq'
          · rw [hf] at hD; cases hD; exact .inl (Nat.eq_of_beq_eq_true hDA)
          · exact u₂ q' hq' D' hD
        · rename_i hDA
          split at h
          · rename_i hr
            cases h
            have ne : D ≠ A := by intro e; subst e; exact hDA (Nat.beq_refl D)
            have cl := ih D (Nat.blt_eq.mp hr)
            refine ⟨by rw [Nat.testBit_or, u₁, Bool.true_or], fun q' hq' D' hD => ?_, fun B hB => ?_⟩
            · rcases List.mem_cons.mp hq' with rfl | hq'
              · rw [hf] at hD; cases hD
                exact .inr ⟨cl, fun B hB => by rw [Nat.testBit_or, hB, Bool.or_true]⟩
              · rcases u₂ q' hq' D' hD with h | ⟨h₁, h₂⟩
                · exact .inl h
                · exact .inr ⟨h₁, fun B hB => by rw [Nat.testBit_or, h₂ B hB, Bool.true_or]⟩
            · rw [Nat.testBit_or, Bool.or_eq_true] at hB
              rcases hB with hB | hB
              · exact older (u₃ B hB)
              · exact .inr ⟨q, List.mem_cons_self, D, hf, ne, cl, hB⟩
          · cases h

theorem pre_spec {rank : Tab Nat} {N : Nat} (h : ∀ A, A < N → pre C rank A = true)
    (out : ∀ A, N ≤ A → Closure C A (C.preOf A)) : ∀ (r A : Nat), (rank.get? A).getD 0 ≤ r →
      Closure C A (C.preOf A) := by
  intro r
  induction r using Nat.strongRecOn with
  | _ r ih =>
    intro A hr
    by_cases hA : A < N
    · have h := h A hA
      simp only [pre] at h
      split at h
      · rename_i m hm
        rw [← Nat.eq_of_beq_eq_true h]
        obtain ⟨u₁, u₂, u₃⟩ := union_spec
          (fun D hD => ih ((rank.get? D).getD 0) (by omega) D (Nat.le_refl _)) hm
        refine ⟨u₁, fun B hB q hq D hD => ?_, fun P hP hstep B hB => ?_⟩
        · rcases u₃ B hB with rfl | ⟨q', hq', D', hD', ne, cl, hB'⟩
          · rcases u₂ q hq D hD with rfl | ⟨cl, sub⟩
            · exact u₁
            · exact sub D cl.self
          · rcases u₂ q' hq' D' hD' with e | ⟨_, sub⟩
            · exact absurd e ne
            · exact sub D (cl.step B hB' q hq D hD)
        · rcases u₃ B hB with rfl | ⟨q, hq, D, hD, _, cl, hB'⟩
          · exact hP
          · exact cl.ind P (hstep A hP q hq D hD) hstep B hB'
      · split at h
        · rename_i m hm
          rw [← Nat.eq_of_beq_eq_true h]
          obtain ⟨h₁, h₂, h₃⟩ := CG.closePre_one hm
          exact ⟨h₁, h₂, h₃⟩
        · cases h
    · exact out A (by omega)

/-- A compiled grammar that passes every check is what the grammar means. -/
theorem compiled {rank : Tab Nat} (hi : Below (inst G lv X C) X.size) (ht : texts X C X.size X.texts = true)
    (hn : Below (nonterminal C rank (X.size + X.texts.length)) (X.size + X.texts.length))
    (hb : bounds C (X.size + X.texts.length) = true) (hT : startT C = true) (hN : startN C = true)
    (hs : spec C = true) : Compiled G lv X C := by
  simp only [bounds, Bool.and_eq_true] at hb
  obtain ⟨hb, hsize⟩ := hb
  have ht := texts_spec ht
  -- a nonterminal with productions has a number that the tables hold
  have small : ∀ A q, q ∈ C.prodsOf A → A < X.size + X.texts.length := by
    intro A q hq
    cases hA : C.prods.get? A with
    | none => simp [CG.prodsOf, hA] at hq
    | some ps => exact Nat.blt_eq.mp (Tab.all_get? hb.1 hA)
  have prod : ∀ A q, q ∈ C.prodsOf A → q.lhs = A ∧ q.rhs.any Sym.eats = true := by
    intro A q hq
    by_cases hA : A < X.size
    · exact (inst_ok (hi A hA)).2 q hq
    · have := small A q hq
      have hk : A - X.size < X.texts.length := by omega
      obtain ⟨as, _, ne, e⟩ := ht (A - X.size) _ (List.getElem?_eq_getElem hk)
      rw [show X.size + (A - X.size) = A by omega] at e
      rw [e] at hq
      obtain rfl := List.mem_singleton.mp hq
      refine ⟨rfl, ?_⟩
      cases as with
      | nil => exact absurd rfl ne
      | cons a as => rfl
  have one : ∀ {A B : Nat}, (1 <<< A).testBit B = true → B = A := by
    intro A B h; rw [CG.testBit_one_shift] at h; exact of_decide_eq_true h
  -- `preOf` is the closure, also of a nonterminal that the tables do not hold
  have pre : ∀ A, Closure C A (C.preOf A) := by
    intro A
    refine pre_spec (rank := rank) (N := X.size + X.texts.length) (fun A hA => ?_) (fun A hA => ?_) _ A
      (Nat.le_refl _)
    · have h := hn A hA
      simp only [nonterminal, Bool.and_eq_true] at h
      exact h.1
    · have hA : ¬ A < X.size + X.texts.length := by omega
      have none : C.pre.get? A = none := by
        cases h : C.pre.get? A with
        | none => rfl
        | some m => exact absurd (Nat.blt_eq.mp (Tab.all_get? hb.2 h)) hA
      have empty : C.prodsOf A = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro q hq; exact hA (small A q hq)
      unfold CG.preOf; rw [none]
      simp only [Option.getD_none]
      refine ⟨by rw [CG.testBit_one_shift]; exact decide_eq_true rfl, fun B hB q hq => ?_,
        fun P hP _ B hB => by rw [one hB]; exact hP⟩
      rw [one hB, empty] at hq; cases hq
  have at_ : ∀ A q, q ∈ C.prodsOf A → _ := fun A q hq => by
    have h := hn A (small A q hq)
    simp only [nonterminal, Bool.and_eq_true] at h
    have := List.all_eq_true.mp h.2 q hq
    simp only [Bool.and_eq_true] at this
    exact this
  -- an entry of a table is one of its list
  have entry : ∀ {t : Tab (List Prod)} {n : Nat} {q : Prod}, q ∈ t.list n →
      ∃ qs, t.get? n = some qs ∧ q ∈ qs := by
    intro t n q hq
    unfold Tab.list at hq
    cases h : t.get? n with
    | none => rw [h] at hq; simp at hq
    | some qs => rw [h] at hq; exact ⟨qs, rfl, hq⟩
  -- a list of a table is not longer than the longest
  have short : ∀ {t : Tab (List Prod)} {p : Nat → List Prod → Bool} (_ : t.all (fun n qs => Nat.ble qs.length C.most && p n qs) = true)
      (n : Nat), (t.list n).length ≤ C.most := by
    intro t p h n
    unfold Tab.list
    cases hn : t.get? n with
    | none => exact Nat.zero_le _
    | some qs => exact Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp (Tab.all_get? h hn)).1
  have tame : C.Tame := by
    refine ⟨fun A q hq => ?_, fun A q hq => costs_spec (at_ A q hq).2, short hs, short hN⟩
    cases hA : C.prods.get? A with
    | none => simp [CG.prodsOf, hA] at hq
    | some ps => exact Nat.blt_eq.mp (Tab.all_get? hsize hA)
  refine ⟨⟨fun A q hq => (prod A q hq).1, fun A q hq => (prod A q hq).2, fun a q => ?_, fun A q => ?_,
    fun A => (pre A).self, fun A => (pre A).step, fun A => (pre A).ind, fun A q => ?_⟩, tame,
    fun A hA => (inst_ok (hi A hA)).1, fun k cs hk => ?_⟩
  · constructor
    · intro hq
      obtain ⟨qs, h, hq⟩ := entry hq
      have := List.all_eq_true.mp (Tab.all_get? hT h) q hq
      simp only [Bool.and_eq_true] at this
      refine ⟨isIn_mem this.2, ?_⟩
      have h := this.1
      split at h
      · rename_i b hb; rw [hb, Nat.eq_of_beq_eq_true h]
      · cases h
    · rintro ⟨hq, hf⟩
      have := (at_ _ q hq).1.1.1
      rw [hf] at this; exact isIn_mem this
  · constructor
    · intro hq
      obtain ⟨qs, h, hq⟩ := entry hq
      have := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Tab.all_get? hN h)).2 q hq
      simp only [Bool.and_eq_true] at this
      refine ⟨isIn_mem this.2, ?_⟩
      have h := this.1
      split at h
      · rename_i b hb; rw [hb, Nat.eq_of_beq_eq_true h]
      · cases h
    · rintro ⟨hq, hf⟩
      have := (at_ _ q hq).1.1.2
      rw [hf] at this; exact isIn_mem this
  · constructor
    · intro hq
      obtain ⟨qs, h, hq⟩ := entry hq
      have := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Tab.all_get? hs h)).2 q hq
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
      exact ⟨this.1.1, isIn_mem this.2, this.1.2⟩
    · rintro ⟨hb', hq, hp⟩
      have := (at_ _ q hq).1.2
      rw [hp, Bool.false_or] at this
      by_cases hA : A < X.size + X.texts.length
      · have := range_spec this A (Nat.zero_le _) (by omega)
        rw [hb'] at this; exact isIn_mem this
      · have none : C.pre.get? A = none := by
          cases h : C.pre.get? A with
          | none => rfl
          | some m => exact absurd (Nat.blt_eq.mp (Tab.all_get? hb.2 h)) hA
        unfold CG.preOf at hb'; rw [none] at hb'
        have := one hb'
        exact absurd (small _ q hq) (by omega)
  · obtain ⟨as, ha, _, e⟩ := ht k cs hk
    exact ⟨as, ha, fun q => by rw [e]; simp⟩

end Checked
end EcmaParse
