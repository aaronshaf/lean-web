import EcmaParse.Engine.Exact

/-!
# What a derivation starts with

For each nonterminal, the set of terminals that one of its instances can start with. `firsts` computes a table,
`checkFirsts` checks one, and `Der.first` says what it is good for: where the next input element is none of them,
there is no instance, and the engine does not have to run to find that out.
-/

namespace EcmaParse

/-- The first symbol of a right-hand side that matches something. -/
def lead : List Sym → Option Sym
  | [] => none
  | .t a :: _ => some (.t a)
  | .n A :: _ => some (.n A)
  | _ :: rest => lead rest

namespace CG
variable (C : CG)

/-- The set of a nonterminal in a table. -/
def firstOf (first : Tab Nat) (A : Nat) : Nat := (first.get? A).getD 0

/-- Add to the sets of the first `n` nonterminals what their productions start with, by the sets known so far. -/
def addFirsts (first : Tab Nat) : Nat → Tab Nat
  | 0 => first
  | n + 1 =>
    let t := addFirsts first n
    t.set n <| (C.prodsOf n).foldl (fun m q => match lead q.rhs with
      | some (.t a) => m ||| 1 <<< a
      | some (.n B) => m ||| firstOf t B
      | _ => m) (firstOf t n)

/-- The terminals that an instance of each of the first `n` nonterminals can start with, found in `f` rounds. -/
def firsts (n : Nat) : (f : Nat) → Tab Nat
  | 0 => .nil
  | f + 1 => C.addFirsts (firsts n f) n

/-- Whether the sets of the first `n` nonterminals have everything that an instance can start with. -/
def checkFirsts (first : Tab Nat) (n : Nat) : Bool :=
  (List.range n).all fun A => (C.prodsOf A).all fun q => match lead q.rhs with
    | some (.t a) => hasBit (firstOf first A) a
    | some (.n B) => Nat.blt B n && Nat.beq (Nat.land (firstOf first B) (firstOf first A)) (firstOf first B)
    | _ => false

end CG

variable {C : CG} {I : Input}

theorem hasBit_land {a b x : Nat} (h : Nat.beq (Nat.land a b) a = true) (hx : hasBit a x = true) :
    hasBit b x = true := by
  have e : a &&& b = a := Nat.eq_of_beq_eq_true h
  rw [hasBit_eq] at hx ⊢
  rw [← e, Nat.testBit_and, Bool.and_eq_true] at hx
  exact hx.2

/-- An instance starts with one of the terminals in its nonterminal's set. -/
theorem Der.first {first : Tab Nat} {n : Nat} (h : C.checkFirsts first n = true) {A j i : Nat}
    {t : Raw} (hA : A < n) (hd : Der C I A j i t) :
    ∃ a r, I.term j a r ∧ hasBit (CG.firstOf first A) a = true := by
  have here : ∀ A, A < n → ∀ q ∈ C.prodsOf A, (match lead q.rhs with
      | some (.t a) => hasBit (CG.firstOf first A) a
      | some (.n B) => Nat.blt B n &&
          Nat.beq (Nat.land (CG.firstOf first B) (CG.firstOf first A)) (CG.firstOf first B)
      | _ => false) = true := fun A hA q hq =>
    List.all_eq_true.mp (List.all_eq_true.mp h A (List.mem_range.mpr hA)) q hq
  have go : ∀ {rhs : List Sym} {j i : Nat} {ks ks' : List Raw}, Ders C I rhs j i ks ks' → ∀ A,
      (match lead rhs with
        | some (.t a) => hasBit (CG.firstOf first A) a
        | some (.n B) => Nat.blt B n &&
            Nat.beq (Nat.land (CG.firstOf first B) (CG.firstOf first A)) (CG.firstOf first B)
        | _ => false) = true → ∃ a r, I.term j a r ∧ hasBit (CG.firstOf first A) a = true := by
    intro rhs j i ks ks' hd
    induction hd with
    | nil => intro A h; cases h
    | t ht _ _ => intro A h; exact ⟨_, _, ht, h⟩
    | @n B q rest j m i ks ks' ks₁ hq _ _ ih _ =>
      intro A h
      simp only [lead, Bool.and_eq_true] at h
      obtain ⟨a, r, ht, hb⟩ := ih B (here B (Nat.blt_eq.mp h.1) q hq)
      exact ⟨a, r, ht, hasBit_land h.2 hb⟩
    | z _ _ ih => intro A h; exact ih A h
    | e _ ih => intro A h; exact ih A h
  obtain ⟨q, hq, ks, hd, _⟩ := hd
  exact go hd A (here A hA q hq)

end EcmaParse
