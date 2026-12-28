import EcmaParse.Engine.Grammar

/-!
# Items

The engine works on items: a production being matched, and what to do when it is done. `Item C I
goals i θ` says which items are right at boundary `i`, as a deduction system; this file proves that
it describes exactly the derivations (`Item.der`, `Item.complete`) and what may come next
(`Item.open`, `Open.item`). The algorithm is compared with it in `Run.lean` and `Exact.lean`.
-/

namespace EcmaParse

/-- An instance waiting for its last child, which continues in the same item (a tail call). -/
structure Frame where
  alt  : Nat
  args : Nat
  kids : List Raw
deriving Repr

/-- A production being matched. When `rest` is empty and the tail calls in `frames` are closed
around it, it completes an instance of `nt` that began at boundary `org`. -/
structure Thread where
  alt    : Nat
  args   : Nat
  rest   : List Sym
  kids   : List Raw
  frames : List Frame
  org    : Nat
  nt     : Nat
deriving Repr

/-- Close the pending tail calls around `t`. -/
def closeFrames : List Frame → Raw → Raw
  | [], t => t
  | f :: fs, t => closeFrames fs (.node f.alt f.args (t :: f.kids).reverse)

namespace Thread

/-- The tree of a finished item. -/
def tree (θ : Thread) : Raw := closeFrames θ.frames (.node θ.alt θ.args θ.kids.reverse)

/-- The first symbol is matched: `r` is its tree. -/
def step (θ : Thread) (rest : List Sym) (r : Raw) : Thread := { θ with rest, kids := r :: θ.kids }

/-- The first symbol was a check that holds. -/
def skip (θ : Thread) (rest : List Sym) : Thread := { θ with rest }

/-- Start `q` as the last child of `θ`. -/
def into (θ : Thread) (q : Prod) : Thread :=
  { alt := q.alt, args := q.args, rest := q.rhs, kids := [],
    frames := ⟨θ.alt, θ.args, θ.kids⟩ :: θ.frames, org := θ.org, nt := θ.nt }

end Thread

/-- Start `q`, an instance of `A`, at boundary `i`. -/
def fresh (q : Prod) (A i : Nat) : Thread :=
  { alt := q.alt, args := q.args, rest := q.rhs, kids := [], frames := [], org := i, nt := A }

/-- The items at boundary `i`, when parsing one of `goals` from boundary 0. -/
inductive Item (C : CG) (I : Input) (goals : List Nat) : Nat → Thread → Prop where
  | goal {A q} : A ∈ goals → q ∈ C.prodsOf A → Item C I goals 0 (fresh q A 0)
  | t {i θ a r rest k} : Item C I goals i θ → θ.rest = .t a :: rest → I.tok i = some k →
      (a, r) ∈ k.terms → Item C I goals (i + 1) (θ.step rest r)
  | e {i θ r rest} : Item C I goals i θ → θ.rest = .e r :: rest → Item C I goals i (θ.step rest r)
  | z {i θ c rest} : Item C I goals i θ → θ.rest = .z c :: rest → I.zw i c θ.kids = true →
      Item C I goals i (θ.skip rest)
  | call {i θ A rest q} : Item C I goals i θ → θ.rest = .n A :: rest → C.isTail A rest = false →
      q ∈ C.prodsOf A → Item C I goals i (fresh q A i)
  | tcall {i θ A rest q} : Item C I goals i θ → θ.rest = .n A :: rest → C.isTail A rest = true →
      q ∈ C.prodsOf A → Item C I goals i (θ.into q)
  | ret {i θ θ' rest} : Item C I goals i θ → θ.rest = [] → Item C I goals θ.org θ' →
      θ'.rest = .n θ.nt :: rest → C.isTail θ.nt rest = false →
      Item C I goals i (θ'.step rest θ.tree)

variable {C : CG} {I : Input} {goals : List Nat}

theorem isTail_rest {A : Nat} {rest : List Sym} (h : C.isTail A rest = true) : rest = [] := by
  simp only [CG.isTail, Bool.and_eq_true] at h
  cases rest with
  | nil => rfl
  | cons a b => simp at h

/-- What an item promises: whatever finishes it derives an instance of its nonterminal. -/
def Promise (C : CG) (I : Input) (i : Nat) (θ : Thread) : Prop :=
  ∀ i' ks, Ders C I θ.rest i i' θ.kids ks →
    Der C I θ.nt θ.org i' (closeFrames θ.frames (.node θ.alt θ.args ks.reverse))

/-- Items are sound: every item keeps its promise. -/
theorem Item.promise {i : Nat} {θ : Thread} (h : Item C I goals i θ) : Promise C I i θ := by
  induction h with
  | goal _ hq => intro i' ks h; exact ⟨_, hq, ks, h, rfl⟩
  | t _ hr hk hm ih => intro i' ks h; exact ih i' ks (hr ▸ .t hk hm h)
  | e _ hr ih => intro i' ks h; exact ih i' ks (hr ▸ .e h)
  | z _ hr hz ih => intro i' ks h; exact ih i' ks (hr ▸ .z hz h)
  | call _ _ _ hq _ => intro i' ks h; exact ⟨_, hq, ks, h, rfl⟩
  | @tcall i θ A rest q _ hr ht hq ih =>
    intro i' ks h
    have := isTail_rest ht; subst this
    exact ih i' _ (hr ▸ .n hq h .nil)
  | @ret i θ θ' rest _ hr _ hr' _ ih ih' =>
    intro i' ks h
    obtain ⟨q, hq, ks₁, hd, ht⟩ := ih i θ.kids (by rw [hr]; exact .nil)
    refine ih' i' ks ?_
    rw [hr']
    refine .n hq hd ?_
    rw [← ht]; exact h

/-- A finished item is a derivation. -/
theorem Item.der {i : Nat} {θ : Thread} (h : Item C I goals i θ) (hr : θ.rest = []) :
    Der C I θ.nt θ.org i θ.tree :=
  h.promise i θ.kids (by rw [hr]; exact .nil)

/-- Items are complete: an item whose rest derives the input up to `i'` is finished there. -/
theorem Item.complete {rest : List Sym} {i i' : Nat} {ks ks' : List Raw}
    (h : Ders C I rest i i' ks ks') : ∀ {θ : Thread}, Item C I goals i θ → θ.rest = rest →
      θ.kids = ks → ∃ θ', Item C I goals i' θ' ∧ θ'.rest = [] ∧ θ'.org = θ.org ∧ θ'.nt = θ.nt ∧
        θ'.tree = closeFrames θ.frames (.node θ.alt θ.args ks'.reverse) := by
  induction h with
  | nil => intro θ h hr hk; exact ⟨θ, h, hr, rfl, rfl, by rw [Thread.tree, hk]⟩
  | t hk hm _ ih =>
    intro θ h hr hks
    exact ih (θ := θ.step _ _) (.t h hr hk hm) rfl (congrArg _ hks)
  | @n A q rest j m i ks ks' ks₁ hq _ _ ih₁ ih₂ =>
    intro θ h hr hks
    by_cases ht : C.isTail A rest = true
    · have := isTail_rest ht; subst this
      rename_i _ hd
      cases hd
      obtain ⟨θ', h', hr', ho, hn, htr⟩ := ih₁ (.tcall h hr ht hq) rfl rfl
      exact ⟨θ', h', hr', ho, hn, by rw [htr, ← hks]; rfl⟩
    · have ht : C.isTail A rest = false := by simpa using ht
      obtain ⟨θ', h', hr', ho, hn, htr⟩ := ih₁ (.call h hr ht hq) rfl rfl
      have h₂ : Item C I goals m (θ.step rest θ'.tree) :=
        .ret h' hr' (by rw [ho]; exact h) (by rw [hn]; exact hr) (by rw [hn]; exact ht)
      refine ih₂ (θ := θ.step rest θ'.tree) h₂ rfl ?_
      show θ'.tree :: θ.kids = _
      rw [htr, ← hks]; rfl
  | @z c rest j i ks ks' hz _ ih =>
    intro θ h hr hks
    exact ih (θ := θ.skip rest) (.z h hr (by rw [hks]; exact hz)) rfl hks
  | e _ ih =>
    intro θ h hr hks
    exact ih (θ := θ.step _ _) (.e h hr) rfl (congrArg _ hks)

/-- Every derivation of a goal is a finished item. -/
theorem Item.of_der {i A : Nat} {t : Raw} (hA : A ∈ goals) (h : Der C I A 0 i t) :
    ∃ θ, Item C I goals i θ ∧ θ.rest = [] ∧ θ.org = 0 ∧ θ.nt = A ∧ θ.tree = t := by
  obtain ⟨q, hq, ks, hd, rfl⟩ := h
  obtain ⟨θ, h, hr, ho, hn, ht⟩ := Item.complete (goals := goals) hd (.goal hA hq) rfl rfl
  exact ⟨θ, h, hr, ho, hn, ht⟩

/-- Items are inside productions that are open. -/
theorem Item.open {i : Nat} {θ : Thread} (h : Item C I goals i θ) :
    ∃ q, Open C I goals i q θ.rest θ.kids := by
  induction h with
  | goal hA hq => exact ⟨_, .goal hA hq⟩
  | t _ hr hk hm ih => obtain ⟨q, h⟩ := ih; exact ⟨q, .t (hr ▸ h) hk hm⟩
  | e _ hr ih => obtain ⟨q, h⟩ := ih; exact ⟨q, .e (hr ▸ h)⟩
  | z _ hr hz ih => obtain ⟨q, h⟩ := ih; exact ⟨q, .z (hr ▸ h) hz⟩
  | call _ hr _ hq ih => obtain ⟨q, h⟩ := ih; exact ⟨_, .pred (hr ▸ h) hq⟩
  | tcall _ hr _ hq ih => obtain ⟨q, h⟩ := ih; exact ⟨_, .pred (hr ▸ h) hq⟩
  | ret h hr _ hr' _ _ ih' => obtain ⟨q, h'⟩ := ih'; exact ⟨q, .n (hr' ▸ h') (h.der hr)⟩

/-- Every open production with something left to match is an item. -/
theorem Open.item {i : Nat} {q : Prod} {rest : List Sym} {ks : List Raw}
    (h : Open C I goals i q rest ks) (hn : rest ≠ []) :
    ∃ θ, Item C I goals i θ ∧ θ.rest = rest ∧ θ.kids = ks := by
  induction h with
  | goal hA hq => exact ⟨_, .goal hA hq, rfl, rfl⟩
  | @pred i q q' A rest ks _ hq ih =>
    obtain ⟨θ, h, hr, _⟩ := ih (by simp)
    by_cases ht : C.isTail A rest = true
    · exact ⟨_, .tcall h hr ht hq, rfl, rfl⟩
    · exact ⟨_, .call h hr (by simpa using ht) hq, rfl, rfl⟩
  | t _ hk hm ih =>
    obtain ⟨θ, h, hr, hks⟩ := ih (by simp)
    exact ⟨_, .t h hr hk hm, rfl, congrArg _ hks⟩
  | @n j i q A rest ks t _ hd ih =>
    obtain ⟨θ, h, hr, hks⟩ := ih (by simp)
    have ht : C.isTail A rest = false := by
      cases h : C.isTail A rest with
      | false => rfl
      | true => exact absurd (isTail_rest h) hn
    obtain ⟨q', hq', ks', hd', rfl⟩ := hd
    obtain ⟨θ', h', hr', ho, hnt, htr⟩ := Item.complete hd' (.call h hr ht hq') rfl rfl
    refine ⟨θ.step rest θ'.tree,
      .ret h' hr' (by rw [ho]; exact h) (by rw [hnt]; exact hr) (by rw [hnt]; exact ht), rfl, ?_⟩
    show θ'.tree :: θ.kids = _
    rw [htr, hks]; rfl
  | z _ hz ih =>
    obtain ⟨θ, h, hr, hks⟩ := ih (by simp)
    exact ⟨_, .z h hr (by rw [hks]; exact hz), rfl, hks⟩
  | e _ ih =>
    obtain ⟨θ, h, hr, hks⟩ := ih (by simp)
    exact ⟨_, .e h hr, rfl, congrArg _ hks⟩

/-- The terminals that may come next are those of the items. -/
theorem permits_iff {i a : Nat} :
    Permits C I goals i a ↔ ∃ θ rest, Item C I goals i θ ∧ θ.rest = .t a :: rest := by
  constructor
  · rintro ⟨q, rest, ks, h⟩
    obtain ⟨θ, h, hr, _⟩ := h.item (by simp)
    exact ⟨θ, rest, h, hr⟩
  · rintro ⟨θ, rest, h, hr⟩
    obtain ⟨q, h⟩ := h.open
    exact ⟨q, rest, θ.kids, hr ▸ h⟩

end EcmaParse
