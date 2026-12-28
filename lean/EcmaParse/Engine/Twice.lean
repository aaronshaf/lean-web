import EcmaParse.Engine.Exact

/-!
# A closing brace may stand wherever a second semicolon may

A semicolon is inserted before a `}` that is not allowed (§12.10.1), and when the `}` is still not allowed then, the same rule asks
for another one. That comes to an end because the grammar never lets a semicolon follow a semicolon where it does not let a `}`
follow: a second one can only be a |ClassElement|, and a class can be closed there. `Twice.Holds` is about the productions of a
compiled grammar, and `Twice.brace_spec` says what it shows.
-/

namespace EcmaParse

/-- Sets of terminals and nonterminals, as the bits of numbers. `Holds` holds them to what they are said to be. -/
structure Twice where
  /-- The semicolons that can be inserted, and the closing brace. -/
  semis : Nat
  brace : Nat
  /-- The nonterminals that can end with one of the semicolons, and those that can begin with one. -/
  ends : Nat
  begins : Nat
  /-- Nonterminals after which a `}` may stand wherever they may. -/
  closes : Nat
deriving BEq, Repr, Inhabited

namespace Twice
variable (T : Twice)

/-- Can what these symbols match begin with a semicolon? -/
def begin : List Sym → Bool
  | [] => false
  | .t a :: _ => hasBit T.semis a
  | .n A :: _ => hasBit T.begins A
  | .z _ :: rest | .e _ :: rest => begin rest

/-- Can it end with one? -/
def end_ : List Sym → Bool
  | [] => false
  | s :: rest => match rest.any Sym.eats with
    | true => end_ rest
    | false => match s with
      | .t a => hasBit T.semis a
      | .n A => hasBit T.ends A
      | _ => false

/-- What has to hold at each place of a right-hand side of `A` that has `n` symbols, from some place on. -/
def places (A n : Nat) : List Sym → Bool
  | [] => true
  | s :: rest =>
    (match s with
      -- no semicolon right after a semicolon
      | .t a => !hasBit T.semis a || !T.begin rest
      | .n Y =>
        -- and after something that can end with one, only where a `}` may stand
        (!(hasBit T.ends Y && T.begin rest) || hasBit T.closes Y) &&
        (!hasBit T.closes Y || (match rest with
          | [] => hasBit T.closes A
          | .t b :: _ => Nat.beq b T.brace
          | _ => Nat.beq (rest.length + 1) n && Nat.beq A Y) || (Nat.beq (rest.length + 1) n && Nat.beq A Y))
      | _ => true) && places A n rest

/-- What has to hold of a production of `A`. -/
def production (A : Nat) (q : Prod) : Bool :=
  (!T.end_ q.rhs || hasBit T.ends A) && (!T.begin q.rhs || hasBit T.begins A) && T.places A q.rhs.length q.rhs

/-- What has to hold of the productions of a grammar. -/
def Holds (C : CG) : Prop := ∀ A, ∀ q ∈ C.prodsOf A, T.production A q = true

/-- `Holds`, by a look at the table of the productions. -/
def check (C : CG) : Bool := C.prods.all fun A qs => qs.all (T.production A)

theorem holds_of_check {C : CG} (h : T.check C = true) : T.Holds C := by
  intro A q hq
  unfold CG.prodsOf at hq
  cases hA : C.prods.get? A with
  | none => rw [hA] at hq; cases hq
  | some qs => rw [hA] at hq; exact List.all_eq_true.mp (Tab.all_get? h hA) q hq

/-- The sets for a grammar whose nonterminals have the numbers below `n`: the smallest ones, found by going through the productions until
nothing is added, `f` times at most. Nothing relies on this, for what it finds is checked. -/
def find (C : CG) (n semis brace : Nat) (f : Nat) : Twice :=
  let ps := (List.range n).flatMap C.prodsOf
  let ends (T : Twice) (q : Prod) : Twice :=
    { T with
      ends := if T.end_ q.rhs then T.ends ||| 1 <<< q.lhs else T.ends
      begins := if T.begin q.rhs then T.begins ||| 1 <<< q.lhs else T.begins }
  let closes (T : Twice) (q : Prod) : Twice := { T with closes := closesOf T q.lhs q.rhs T.closes }
  rounds (ps.foldl closes) f (rounds (ps.foldl ends) f { semis, brace, ends := 0, begins := 0, closes := 0 })
where
  rounds (go : Twice → Twice) : Nat → Twice → Twice
    | 0, T => T
    | f + 1, T =>
      let T' := go T
      if T' == T then T else rounds go f T'
  closesOf (T : Twice) (A : Nat) : List Sym → Nat → Nat
    | [], m => m
    | .n Y :: rest, m =>
      let m := if hasBit T.ends Y && T.begin rest then m ||| 1 <<< Y else m
      closesOf T A rest (if hasBit m Y && rest.isEmpty then m ||| 1 <<< A else m)
    | _ :: rest, m => closesOf T A rest m

variable {T} {C : CG} {I : Input} {goals : List Nat}

/-- An open production is one of its left-hand side, and what is left of it is the end of it. -/
theorem _root_.EcmaParse.Open.of (hC : C.Ok) {i : Nat} {q : Prod} {rest : List Sym} {ks : List Raw}
    (h : Open C I goals i q rest ks) : q ∈ C.prodsOf q.lhs ∧ rest <:+ q.rhs := by
  induction h with
  | goal _ hq => rw [hC.lhs _ _ hq]; exact ⟨hq, List.suffix_refl _⟩
  | pred _ hq _ => rw [hC.lhs _ _ hq]; exact ⟨hq, List.suffix_refl _⟩
  | t _ _ ih | n _ _ ih | z _ _ ih | e _ ih => exact ⟨ih.1, (List.suffix_cons _ _).trans ih.2⟩

theorem places_suffix {A n : Nat} : ∀ {rhs s : List Sym}, T.places A n rhs = true → s <:+ rhs → T.places A n s = true
  | [], s, h, hs => by rw [List.suffix_nil.mp hs]; exact h
  | x :: rhs, s, h, hs => by
    rcases List.suffix_cons_iff.mp hs with rfl | hs
    · exact h
    · unfold places at h; exact places_suffix (Bool.and_eq_true_iff.mp h).2 hs

/-- What the check says at the place of an open production. -/
theorem Holds.at (h : T.Holds C) (hC : C.Ok) {i : Nat} {q : Prod} {rest : List Sym} {ks : List Raw} (ho : Open C I goals i q rest ks) :
    T.places q.lhs q.rhs.length rest = true := by
  obtain ⟨hq, hs⟩ := ho.of hC
  have := h _ q hq
  simp only [production, Bool.and_eq_true] at this
  exact places_suffix this.2 hs

/-- Symbols that eat nothing end where they begin. -/
theorem ders_idle {rest : List Sym} {j e : Nat} {ks ks' : List Raw} (hd : Ders C I rest j e ks ks') :
    ¬ rest.any Sym.eats = true → e = j := by
  induction hd with
  | nil => intro _; rfl
  | t | n => intro h; simp [Sym.eats] at h
  | z _ _ ih | e _ ih => intro h; exact ih (by simpa [Sym.eats] using h)

/-- What a derivation that ends with a semicolon is of. -/
theorem ders_end (h : T.Holds C) (hC : C.Ok) {i : Nat} (only : ∀ a r, I.term i a r → T.semis.testBit a = true) {rest : List Sym} {j e : Nat}
    {ks ks' : List Raw} (hd : Ders C I rest j e ks ks') : e = i + 1 → rest.any Sym.eats = true → T.end_ rest = true := by
  induction hd with
  | nil => intro _ h; cases h
  | @t a r rest j e ks ks' hk hd ih =>
    intro he _
    unfold end_
    split
    · rename_i hr; exact ih he hr
    · rename_i hr
      have := ders_idle hd (by rw [hr]; exact nofun)
      obtain rfl : j = i := by omega
      show hasBit T.semis a = true
      rw [hasBit_eq]; exact only a r hk
  | @n A q rest j m e ks ks' ks₁ hq _ hd ih₁ ih₂ =>
    intro he _
    unfold end_
    split
    · rename_i hr; exact ih₂ he hr
    · rename_i hr
      have := ders_idle hd (by rw [hr]; exact nofun)
      have := ih₁ (by omega) (hC.eats _ _ hq)
      have hp := h _ q hq
      simp only [production, Bool.and_eq_true, this, Bool.not_true, Bool.false_or] at hp
      exact hp.1.1
  | z _ _ ih | e _ ih =>
    intro he hr
    simp only [List.any_cons, Sym.eats, Bool.false_or] at hr
    unfold end_
    rw [hr]; exact ih he hr

/-- After an instance of one of the nonterminals `closes`, a `}` may stand. -/
def Closed (T : Twice) (C : CG) (I : Input) (goals : List Nat) (j A : Nat) : Prop :=
  T.closes.testBit A = true → ∀ i t, Der C I A j i t → Permits C I goals i T.brace

/-- Where one of them is expected, a `}` may stand after it. -/
theorem closed (h : T.Holds C) (hC : C.Ok) (goal : ∀ A ∈ goals, T.closes.testBit A = false) {j : Nat} {q : Prod} {rest : List Sym}
    {ks : List Raw} (ho : Open C I goals j q rest ks) :
    (∃ org, (rest.length = q.rhs.length → org = j) ∧ Closed T C I goals org q.lhs ∧
      ∀ i ks', Ders C I rest j i ks ks' → ∃ t, Der C I q.lhs org i t) ∧
    ∀ Y rest', rest = .n Y :: rest' → Closed T C I goals j Y := by
  -- the second part follows from the first
  have step : ∀ {j q rest ks}, Open C I goals j q rest ks → (∃ org, (rest.length = q.rhs.length → org = j) ∧
      Closed T C I goals org q.lhs ∧ ∀ i ks', Ders C I rest j i ks ks' → ∃ t, Der C I q.lhs org i t) →
      ∀ Y rest', rest = .n Y :: rest' → Closed T C I goals j Y := by
    rintro j q _ ks ho ⟨org, horg, hc, hall⟩ Y rest' rfl hY i t hd
    have hp := h.at hC ho
    have hY' := hY
    rw [← hasBit_eq] at hY'
    simp only [places, Bool.and_eq_true, hY', Bool.not_true, Bool.false_or, Bool.or_true, true_and] at hp
    obtain ⟨q', hq', ks', hd', rfl⟩ := hd
    -- the whole right-hand side, of itself
    have whole : (Nat.beq (rest'.length + 1) q.rhs.length && Nat.beq q.lhs Y) = true → Permits C I goals i T.brace := by
      intro hw
      simp only [Bool.and_eq_true, Nat.beq_eq] at hw
      obtain rfl := horg (by simpa using hw.1)
      exact hc (by rw [hw.2]; exact hY) i _ (by rw [hw.2]; exact ⟨q', hq', ks', hd', rfl⟩)
    rcases Bool.or_eq_true_iff.mp hp.1 with hp | hp
    · split at hp
      · obtain ⟨t, ht⟩ := hall i _ (.n hq' hd' .nil)
        exact hc (by rw [← hasBit_eq]; exact hp) i t ht
      · rename_i b _
        obtain rfl := Nat.eq_of_beq_eq_true hp
        exact ⟨q, _, _, .n ho ⟨q', hq', ks', hd', rfl⟩⟩
      · exact whole hp
    · exact whole hp
  induction ho with
  | @goal A q hA hq =>
    have hl := hC.lhs _ _ hq
    have first : ∃ org, (q.rhs.length = q.rhs.length → org = 0) ∧ Closed T C I goals org q.lhs ∧
        ∀ i ks', Ders C I q.rhs 0 i [] ks' → ∃ t, Der C I q.lhs org i t :=
      ⟨0, fun _ => rfl, (by intro hc; rw [hl, goal A hA] at hc; cases hc), fun i ks' hd => ⟨_, q, by rw [hl]; exact hq, ks', hd, rfl⟩⟩
    exact ⟨first, step (.goal hA hq) first⟩
  | @pred i q q' A rest ks ho hq ih =>
    have hl := hC.lhs _ _ hq
    have first : ∃ org, (q'.rhs.length = q'.rhs.length → org = i) ∧ Closed T C I goals org q'.lhs ∧
        ∀ e ks', Ders C I q'.rhs i e [] ks' → ∃ t, Der C I q'.lhs org e t :=
      ⟨i, fun _ => rfl, by rw [hl]; exact ih.2 _ _ rfl, fun e ks' hd => ⟨_, q', by rw [hl]; exact hq, ks', hd, rfl⟩⟩
    exact ⟨first, step (.pred ho hq) first⟩
  | @t i q a r rest ks ho hk ih =>
    obtain ⟨⟨org, _, hc, hall⟩, _⟩ := ih
    have := (ho.of hC).2.length_le
    have first : ∃ org, (rest.length = q.rhs.length → org = i + 1) ∧ Closed T C I goals org q.lhs ∧
        ∀ e ks', Ders C I rest (i + 1) e (r :: ks) ks' → ∃ t, Der C I q.lhs org e t :=
      ⟨org, fun h => by simp only [List.length_cons] at this; omega, hc, fun e ks' hd => hall e ks' (.t hk hd)⟩
    exact ⟨first, step (.t ho hk) first⟩
  | @n j i q A rest ks t ho hd ih =>
    obtain ⟨⟨org, _, hc, hall⟩, _⟩ := ih
    have := (ho.of hC).2.length_le
    have first : ∃ org, (rest.length = q.rhs.length → org = i) ∧ Closed T C I goals org q.lhs ∧
        ∀ e ks', Ders C I rest i e (t :: ks) ks' → ∃ t, Der C I q.lhs org e t := by
      refine ⟨org, fun h => by simp only [List.length_cons] at this; omega, hc, fun e ks' h' => ?_⟩
      obtain ⟨q', hq', ks₁, hd', rfl⟩ := hd
      exact hall e ks' (.n hq' hd' h')
    exact ⟨first, step (.n ho hd) first⟩
  | @z i q c rest ks ho hz ih =>
    obtain ⟨⟨org, _, hc, hall⟩, _⟩ := ih
    have := (ho.of hC).2.length_le
    have first : ∃ org, (rest.length = q.rhs.length → org = i) ∧ Closed T C I goals org q.lhs ∧
        ∀ e ks', Ders C I rest i e ks ks' → ∃ t, Der C I q.lhs org e t :=
      ⟨org, fun h => by simp only [List.length_cons] at this; omega, hc, fun e ks' hd => hall e ks' (.z hz hd)⟩
    exact ⟨first, step (.z ho hz) first⟩
  | @e i q r rest ks ho ih =>
    obtain ⟨⟨org, _, hc, hall⟩, _⟩ := ih
    have := (ho.of hC).2.length_le
    have first : ∃ org, (rest.length = q.rhs.length → org = i) ∧ Closed T C I goals org q.lhs ∧
        ∀ e ks', Ders C I rest i e (r :: ks) ks' → ∃ t, Der C I q.lhs org e t :=
      ⟨org, fun h => by simp only [List.length_cons] at this; omega, hc, fun e ks' hd => hall e ks' (.e hd)⟩
    exact ⟨first, step (.e ho) first⟩

/-- Where something may begin with a semicolon right after a semicolon, a `}` may stand. -/
theorem begins_spec (h : T.Holds C) (hC : C.Ok) (goal : ∀ A ∈ goals, T.closes.testBit A = false) {i : Nat}
    (only : ∀ a r, I.term i a r → T.semis.testBit a = true) {j : Nat} {q : Prod} {rest : List Sym} {ks : List Raw}
    (ho : Open C I goals j q rest ks) : j = i + 1 → T.begin rest = true → Permits C I goals j T.brace := by
  induction ho with
  | goal => intro e; omega
  | @pred i' q q' A rest ks ho hq ih =>
    intro e hb
    refine ih e ?_
    have hp := h _ q' hq
    simp only [production, Bool.and_eq_true, hb, Bool.not_true, Bool.false_or] at hp
    exact hp.1.2
  | @t i' q a r rest ks ho hk ih =>
    intro e hb
    obtain rfl : i' = i := by omega
    have hp := h.at hC ho
    simp only [places, Bool.and_eq_true, hb, hasBit_eq, only a r hk, Bool.not_true, Bool.or_false] at hp
    cases hp.1
  | @n j' i' q A rest ks t ho hd ih =>
    intro e hb
    obtain ⟨q', hq', ks', hd', rfl⟩ := hd
    have hend := ders_end h hC only hd' e (hC.eats _ _ hq')
    have hA := h _ q' hq'
    simp only [production, Bool.and_eq_true, hend, Bool.not_true, Bool.false_or] at hA
    have hp := h.at hC ho
    simp only [places, Bool.and_eq_true, hb, hA.1.1, Bool.and_self, Bool.not_true, Bool.false_or] at hp
    exact (closed h hC goal ho).2 _ _ rfl (by rw [← hasBit_eq]; exact hp.1.1) _ _ ⟨q', hq', ks', hd', rfl⟩
  | z _ _ ih => intro e hb; exact ih e hb
  | e _ ih => intro e hb; exact ih e hb

/-- After an input element that is only a semicolon, a `}` may stand where another semicolon may. -/
theorem brace_spec (h : T.Holds C) (hC : C.Ok) (goal : ∀ A ∈ goals, T.closes.testBit A = false) {i a : Nat}
    (only : ∀ a r, I.term i a r → T.semis.testBit a = true) (ha : T.semis.testBit a = true) (hp : Permits C I goals (i + 1) a) :
    Permits C I goals (i + 1) T.brace := by
  obtain ⟨q, rest, ks, ho⟩ := hp
  exact begins_spec h hC goal only ho rfl (by simp only [begin, hasBit_eq, ha])

end Twice
end EcmaParse
