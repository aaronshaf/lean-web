import EcmaParse.Grammar.Compile

/-!
# The compiled grammar derives what the grammar derives

`compile_correct`: when `compile G lv X` succeeds, the engine's derivations of the instance number
`A` are the standard's derivations of the nonterminal and parameters that `X` gives that number,
except the one that matches nothing, which is in `X.empties`.
-/

namespace EcmaParse
open Ecma Ecma.Notation

/-- The input of the engine answers as the reading of the grammar does, under the numbers of `X`. -/
structure Agrees (X : Tables) (R : Reading) (I : Input) : Prop where
  elem : ∀ j a r, (∃ k, I.tok j = some k ∧ (a, r) ∈ k.terms) ↔
    ∃ e, X.elems[a]? = some e ∧ R.elem j e r
  check : ∀ j c ks, I.zw j c ks = true ↔
    ∃ k, X.checks.get? c = some k ∧ R.holds j k ks

mutual
theorem Raw.eq_of_same : ∀ (a b : Raw), a.same b = true → a = b
  | .absent, b, h => by cases b <;> simp_all [Raw.same]
  | .leaf _ _ _, b, h => by cases b <;> simp_all [Raw.same]
  | .node x y ks, b, h => by
    cases b with
    | node x' y' ks' =>
      simp only [Raw.same, Bool.and_eq_true, Nat.beq_eq] at h
      obtain ⟨⟨rfl, rfl⟩, h⟩ := h
      rw [Raw.eq_of_all ks ks' h]
    | _ => simp [Raw.same] at h
theorem Raw.eq_of_all : ∀ (as bs : List Raw), Raw.same.all as bs = true → as = bs
  | [], bs, h => by cases bs <;> simp_all [Raw.same.all]
  | a :: as, bs, h => by
    cases bs with
    | nil => simp [Raw.same.all] at h
    | cons b bs =>
      simp only [Raw.same.all, Bool.and_eq_true] at h
      rw [Raw.eq_of_same a b h.1, Raw.eq_of_all as bs h.2]
end

namespace Tables
variable {X : Tables}

theorem elemId_some {e : Elem} {a : Nat} (h : X.elemId e = some a) : X.elems[a]? = some e := by
  simp only [elemId] at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i he
      split at h
      · cases h; simp_all
      · cases h

theorem checkId_some {c : Check} {a : Nat} (h : X.checkId c = some a) :
    X.checks.get? a = some c := by
  simp only [checkId] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h; simp_all
      · cases h

theorem instId_some {nt : Name} {mask A : Nat} (h : X.instId nt mask = some A) :
    X.insts.get? A = some (nt, mask) ∧ A < X.size := by
  simp only [instId] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · rename_i hc
          simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hc
          cases h
          obtain ⟨⟨rfl, rfl⟩, hA⟩ := hc
          exact ⟨by assumption, hA⟩
        · cases h

theorem textId_go {cs : List Nat} : ∀ {ts : List (List Nat)} {a A : Nat}, textId.go cs ts a = some A →
    ∃ k, A = a + k ∧ ts[k]? = some cs := by
  intro ts
  induction ts with
  | nil => intro a A h; cases h
  | cons t ts ih =>
    intro a A h
    simp only [textId.go] at h
    split at h
    · rename_i ht; cases h; exact ⟨0, rfl, by simp [ht]⟩
    · obtain ⟨k, rfl, hk⟩ := ih h; exact ⟨k + 1, by omega, by simpa using hk⟩

end Tables

theorem allSome_some {α β : Type} {f : α → Option β} : ∀ {as : List α} {bs : List β},
    allSome f as = some bs → (∀ a ∈ as, ∃ b ∈ bs, f a = some b) ∧ (∀ b ∈ bs, ∃ a ∈ as, f a = some b) := by
  intro as
  induction as with
  | nil => intro bs h; simp only [allSome, Option.some.injEq] at h; subst h; simp
  | cons a as ih =>
    intro bs h
    simp only [allSome] at h
    split at h
    · rename_i b bs' hb hbs
      cases h
      obtain ⟨h₁, h₂⟩ := ih hbs
      constructor
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨b, List.mem_cons_self, hb⟩
        · obtain ⟨y, hy, h⟩ := h₁ x hx; exact ⟨y, List.mem_cons_of_mem _ hy, h⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨a, List.mem_cons_self, hb⟩
        · obtain ⟨x, hx, h⟩ := h₂ y hy; exact ⟨x, List.mem_cons_of_mem _ hx, h⟩
    · cases h

variable {G : Prods} {lv : Level} {X : Tables}

/-- What `compileAlt` gives, spelled out. -/
theorem compileAlt_spec {p : Production} {A mask : Nat} {a : Alternative} {ps : List Prod}
    {ts : List Raw} (h : compileAlt G lv X p A mask a = some (ps, ts)) :
    (readAlternative G lv p mask a = none ∧ ps = [] ∧ ts = []) ∨
    ∃ qs rhss, readAlternative G lv p mask a = some qs ∧
      expand G X (isSet p.params mask) qs = some rhss ∧
      (∀ q, q ∈ ps ↔ ∃ rhs ∈ rhss, rhs.any Sym.eats = true ∧
        q = { lhs := A, alt := a.id, args := mask, rhs }) ∧
      (∀ rhs ∈ rhss, rhs.any Sym.eats = false →
        ∃ ks, emptyKids rhs [] = some ks ∧ .node a.id mask ks.reverse ∈ ts) ∧
      (∀ t ∈ ts, ∃ rhs ∈ rhss, ∃ ks, emptyKids rhs [] = some ks ∧ t = .node a.id mask ks.reverse) := by
  simp only [compileAlt] at h
  split at h
  · rename_i hav
    split at h
    · cases h
    · rename_i qs hqs
      split at h
      · cases h
      · rename_i rhss hrhss
        split at h
        · cases h
        · rename_i kss hkss
          simp only [Option.some.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨h₁, h₂⟩ := allSome_some hkss
          refine .inr ⟨qs, rhss, hqs, hrhss, fun q => ?_, fun rhs hr he => ?_, fun t ht => ?_⟩
          · simp only [List.mem_map, List.mem_filter]
            constructor
            · rintro ⟨rhs, ⟨h₁, h₂⟩, rfl⟩; exact ⟨rhs, h₁, h₂, rfl⟩
            · rintro ⟨rhs, h₁, h₂, rfl⟩; exact ⟨rhs, ⟨h₁, h₂⟩, rfl⟩
          · obtain ⟨ks, hks, hk⟩ := h₁ rhs (by simp only [List.mem_filter, he]; exact ⟨hr, rfl⟩)
            exact ⟨ks, hk, List.mem_map.mpr ⟨ks, hks, rfl⟩⟩
          · obtain ⟨ks, hks, rfl⟩ := List.mem_map.mp ht
            obtain ⟨rhs, hr, hk⟩ := h₂ ks hks
            exact ⟨rhs, (List.mem_filter.mp hr).1, ks, hk, rfl⟩
  · rename_i hav
    cases h
    exact .inl ⟨by simp [readAlternative, hav], rfl, rfl⟩

/-- What the compiled grammar `C` holds for the instance number `A`. -/
structure InstOk (G : Prods) (lv : Level) (X : Tables) (C : CG) (A : Nat) (nt : Name) (mask : Nat)
    (p : Production) : Prop where
  inst : X.insts.get? A = some (nt, mask)
  prod : G.find? nt = some p
  /-- Every way of reading an alternative is there. -/
  all : ∀ a ∈ p.alternatives, readAlternative G lv p mask a = none ∨
    ∃ qs rhss, readAlternative G lv p mask a = some qs ∧
      expand G X (isSet p.params mask) qs = some rhss ∧
      (∀ rhs ∈ rhss, rhs.any Sym.eats = true →
        { lhs := A, alt := a.id, args := mask, rhs } ∈ C.prodsOf A) ∧
      (∀ rhs ∈ rhss, rhs.any Sym.eats = false → ∃ ks, emptyKids rhs [] = some ks ∧
        X.empties.get? A = some (.node a.id mask ks.reverse))
  /-- And nothing else is. -/
  only : ∀ q ∈ C.prodsOf A, ∃ a ∈ p.alternatives, ∃ qs rhss,
    readAlternative G lv p mask a = some qs ∧ expand G X (isSet p.params mask) qs = some rhss ∧
    ∃ rhs ∈ rhss, q = { lhs := A, alt := a.id, args := mask, rhs }
  empty : ∀ t, X.empties.get? A = some t → ∃ a ∈ p.alternatives, ∃ qs rhss,
    readAlternative G lv p mask a = some qs ∧ expand G X (isSet p.params mask) qs = some rhss ∧
    ∃ rhs ∈ rhss, ∃ ks, emptyKids rhs [] = some ks ∧ t = .node a.id mask ks.reverse

theorem sameEmpty_iff {ts : List Raw} {o : Option Raw} (h : sameEmpty ts o = true) :
    ∀ t, t ∈ ts ↔ o = some t := by
  unfold sameEmpty at h
  split at h
  · simp
  · intro t; rw [Raw.eq_of_same _ _ h]; simp only [List.mem_singleton, Option.some.injEq]
    exact eq_comm
  · cases h

theorem compileAlts_spec {p : Production} {A mask : Nat} : ∀ {as : List Alternative}
    {ps : List Prod} {ts : List Raw}, compileAlts G lv X p A mask as = some (ps, ts) →
    (∀ a ∈ as, ∃ ps' ts', compileAlt G lv X p A mask a = some (ps', ts') ∧
      (∀ q ∈ ps', q ∈ ps) ∧ (∀ t ∈ ts', t ∈ ts)) ∧
    (∀ q ∈ ps, ∃ a ∈ as, ∃ ps' ts', compileAlt G lv X p A mask a = some (ps', ts') ∧ q ∈ ps') ∧
    (∀ t ∈ ts, ∃ a ∈ as, ∃ ps' ts', compileAlt G lv X p A mask a = some (ps', ts') ∧ t ∈ ts') := by
  intro as
  induction as with
  | nil => intro ps ts h; cases h; simp
  | cons a as ih =>
    intro ps ts h
    simp only [compileAlts] at h
    split at h
    · rename_i ps₁ ts₁ ps₂ ts₂ h₁ h₂
      cases h
      obtain ⟨i₁, i₂, i₃⟩ := ih h₂
      refine ⟨fun b hb => ?_, fun q hq => ?_, fun t ht => ?_⟩
      · rcases List.mem_cons.mp hb with rfl | hb
        · exact ⟨ps₁, ts₁, h₁, fun q hq => List.mem_append.mpr (.inl hq),
            fun t ht => List.mem_append.mpr (.inl ht)⟩
        · obtain ⟨ps', ts', h, hp, ht⟩ := i₁ b hb
          exact ⟨ps', ts', h, fun q hq => List.mem_append.mpr (.inr (hp q hq)),
            fun t h => List.mem_append.mpr (.inr (ht t h))⟩
      · rcases List.mem_append.mp hq with hq | hq
        · exact ⟨a, List.mem_cons_self, ps₁, ts₁, h₁, hq⟩
        · obtain ⟨b, hb, h⟩ := i₂ q hq; exact ⟨b, List.mem_cons_of_mem _ hb, h⟩
      · rcases List.mem_append.mp ht with ht | ht
        · exact ⟨a, List.mem_cons_self, ps₁, ts₁, h₁, ht⟩
        · obtain ⟨b, hb, h⟩ := i₃ t ht; exact ⟨b, List.mem_cons_of_mem _ hb, h⟩
    · cases h

/-- Every production of an alternative has the instance as its left-hand side. -/
theorem compileAlt_lhs {p : Production} {A mask : Nat} {a : Alternative} {ps : List Prod}
    {ts : List Raw} (h : compileAlt G lv X p A mask a = some (ps, ts)) : ∀ q ∈ ps, q.lhs = A := by
  rcases compileAlt_spec h with ⟨_, rfl, _⟩ | ⟨_, _, _, _, hq, _⟩
  · simp
  · intro q h; obtain ⟨_, _, _, rfl⟩ := (hq q).mp h; rfl

theorem compileInsts_spec : ∀ {n A : Nat} {ps : List Prod}, compileInsts G lv X n A = some ps →
    (∀ q ∈ ps, A ≤ q.lhs ∧ q.lhs < A + n) ∧
    ∀ B, A ≤ B → B < A + n → ∃ nt mask p ps' ts, X.insts.get? B = some (nt, mask) ∧
      G.find? nt = some p ∧ compileAlts G lv X p B mask p.alternatives = some (ps', ts) ∧
      sameEmpty ts (X.empties.get? B) = true ∧ (∀ q, q ∈ ps ∧ q.lhs = B ↔ q ∈ ps') := by
  intro n
  induction n with
  | zero => intro A ps h; cases h; exact ⟨by simp, fun B h₁ h₂ => by omega⟩
  | succ n ih =>
    intro A ps h
    simp only [compileInsts] at h
    split at h
    · cases h
    · rename_i nt mask hi
      split at h
      · cases h
      · rename_i p hp
        split at h
        · rename_i ps₁ ts₁ ps₂ h₁ h₂
          split at h
          · rename_i hs
            cases h
            obtain ⟨i₁, i₂⟩ := ih h₂
            have l₁ : ∀ q ∈ ps₁, q.lhs = A := by
              intro q hq
              obtain ⟨a, _, _, _, h, hq⟩ := (compileAlts_spec h₁).2.1 q hq
              exact compileAlt_lhs h q hq
            refine ⟨fun q hq => ?_, fun B hB₁ hB₂ => ?_⟩
            · rcases List.mem_append.mp hq with hq | hq
              · rw [l₁ q hq]; omega
              · have := i₁ q hq; omega
            · by_cases e : B = A
              · subst e
                refine ⟨nt, mask, p, ps₁, ts₁, hi, hp, h₁, hs, fun q => ?_⟩
                constructor
                · rintro ⟨hq, hl⟩
                  rcases List.mem_append.mp hq with hq | hq
                  · exact hq
                  · have := i₁ q hq; omega
                · intro hq; exact ⟨List.mem_append.mpr (.inl hq), l₁ q hq⟩
              · obtain ⟨nt', mask', p', ps', ts', g₁, g₂, g₃, g₄, g₅⟩ := i₂ B (by omega) (by omega)
                refine ⟨nt', mask', p', ps', ts', g₁, g₂, g₃, g₄, fun q => ?_⟩
                rw [← g₅ q]
                constructor
                · rintro ⟨hq, hl⟩
                  rcases List.mem_append.mp hq with hq | hq
                  · exact absurd (hl ▸ l₁ q hq) e
                  · exact ⟨hq, hl⟩
                · rintro ⟨hq, hl⟩; exact ⟨List.mem_append.mpr (.inr hq), hl⟩
          · cases h
        · cases h

theorem compileTexts_spec : ∀ {ts : List (List Nat)} {A : Nat} {ps : List Prod},
    compileTexts X A ts = some ps → (∀ q ∈ ps, A ≤ q.lhs) ∧
    ∀ (k : Nat) (cs : List Nat), ts[k]? = some cs →
      ∃ as, allSome (fun c => X.elemId (.char c)) cs = some as ∧
        ∀ q, q ∈ ps ∧ q.lhs = A + k ↔ q = { lhs := A + k, alt := 0, args := 0, rhs := as.map .t } := by
  intro ts
  induction ts with
  | nil => intro A ps h; cases h; simp
  | cons t ts ih =>
    intro A ps h
    simp only [compileTexts] at h
    split at h
    · rename_i as ps' h₁ h₂
      cases h
      obtain ⟨i₁, i₂⟩ := ih h₂
      refine ⟨fun q hq => ?_, fun k cs hk => ?_⟩
      · rcases List.mem_cons.mp hq with rfl | hq
        · exact Nat.le_refl _
        · have := i₁ q hq; omega
      · cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
          subst hk
          refine ⟨as, h₁, fun q => ?_⟩
          simp only [List.mem_cons, Nat.add_zero]
          constructor
          · rintro ⟨rfl | hq, hl⟩
            · rfl
            · have := i₁ q hq; omega
          · rintro rfl; exact ⟨.inl rfl, rfl⟩
        | succ k =>
          simp only [List.getElem?_cons_succ] at hk
          obtain ⟨as', ha, hq⟩ := i₂ k cs hk
          refine ⟨as', ha, fun q => ?_⟩
          have e : A + (k + 1) = A + 1 + k := by omega
          rw [e, ← hq q, List.mem_cons]
          constructor
          · rintro ⟨rfl | h, hl⟩
            · simp only at hl; omega
            · exact ⟨h, hl⟩
          · rintro ⟨h, hl⟩; exact ⟨.inr h, hl⟩
    · cases h

/-- What the compiled grammar holds. -/
structure Compiled (G : Prods) (lv : Level) (X : Tables) (C : CG) : Prop where
  ok : C.Ok
  inst : ∀ A, A < X.size → ∃ nt mask p, InstOk G lv X C A nt mask p
  text : ∀ (k : Nat) (cs : List Nat), X.texts[k]? = some cs →
    ∃ as, allSome (fun c => X.elemId (.char c)) cs = some as ∧
      ∀ q, q ∈ C.prodsOf (X.size + k) ↔
        q = { lhs := X.size + k, alt := 0, args := 0, rhs := as.map .t }

theorem compile_spec {C : CG} (h : compile G lv X = some C) : Compiled G lv X C := by
  simp only [compile] at h
  split at h
  · rename_i ps ps' h₁ h₂
    have mem := CG.build_mem h
    obtain ⟨i₁, i₂⟩ := compileInsts_spec h₁
    obtain ⟨t₁, t₂⟩ := compileTexts_spec h₂
    refine ⟨CG.build_ok h, fun A hA => ?_, fun k cs hk => ?_⟩
    · obtain ⟨nt, mask, p, ps₁, ts, hi, hp, ha, hs, hq⟩ := i₂ A (Nat.zero_le _) (by omega)
      have mem' : ∀ q, q ∈ C.prodsOf A ↔ q ∈ ps₁ := by
        intro q
        rw [mem, ← hq q, List.mem_append]
        constructor
        · rintro ⟨h | h, hl⟩
          · exact ⟨h, hl⟩
          · have := t₁ q h; omega
        · rintro ⟨h, hl⟩; exact ⟨.inl h, hl⟩
      have he := sameEmpty_iff hs
      obtain ⟨a₁, a₂, a₃⟩ := compileAlts_spec ha
      refine ⟨nt, mask, p, hi, hp, fun a hm => ?_, fun q h => ?_, fun t h => ?_⟩
      · obtain ⟨ps', ts', hc, hp', ht'⟩ := a₁ a hm
        rcases compileAlt_spec hc with ⟨h, _⟩ | ⟨qs, rhss, r₁, r₂, r₃, r₄, _⟩
        · exact .inl h
        · refine .inr ⟨qs, rhss, r₁, r₂, fun rhs hr h => ?_, fun rhs hr h => ?_⟩
          · exact (mem' _).mpr (hp' _ ((r₃ _).mpr ⟨rhs, hr, h, rfl⟩))
          · obtain ⟨ks, hk, ht⟩ := r₄ rhs hr h
            exact ⟨ks, hk, (he _).mp (ht' _ ht)⟩
      · obtain ⟨a, hm, ps', ts', hc, hq'⟩ := a₂ q ((mem' q).mp h)
        rcases compileAlt_spec hc with ⟨_, rfl, _⟩ | ⟨qs, rhss, r₁, r₂, r₃, _, _⟩
        · cases hq'
        · obtain ⟨rhs, hr, _, rfl⟩ := (r₃ q).mp hq'
          exact ⟨a, hm, qs, rhss, r₁, r₂, rhs, hr, rfl⟩
      · obtain ⟨a, hm, ps', ts', hc, ht'⟩ := a₃ t ((he t).mpr h)
        rcases compileAlt_spec hc with ⟨_, _, rfl⟩ | ⟨qs, rhss, r₁, r₂, _, _, r₅⟩
        · cases ht'
        · obtain ⟨rhs, hr, ks, hk, rfl⟩ := r₅ t ht'
          exact ⟨a, hm, qs, rhss, r₁, r₂, rhs, hr, ks, hk, rfl⟩
    · obtain ⟨as, ha, hq⟩ := t₂ k cs hk
      refine ⟨as, ha, fun q => ?_⟩
      rw [mem, ← hq q, List.mem_append]
      constructor
      · rintro ⟨h | h, hl⟩
        · have := i₁ q h; omega
        · exact ⟨h, hl⟩
      · rintro ⟨h, hl⟩; exact ⟨.inr h, hl⟩
  · cases h

section correct
variable {C : CG} {R : Reading} {I : Input}

theorem readsText_ders (hA : Agrees X R I) : ∀ {cs : List Nat} {as : List Nat},
    allSome (fun c => X.elemId (.char c)) cs = some as → ∀ {j i : Nat} {ks ks' : List Raw},
    Ders C I (as.map .t) j i ks ks' ↔
      ∃ rs, ReadsText R cs j rs ∧ i = j + cs.length ∧ ks' = rs.reverse ++ ks := by
  intro cs
  induction cs with
  | nil =>
    intro as h j i ks ks'
    cases h
    constructor
    · intro h; cases h; exact ⟨[], rfl, rfl, rfl⟩
    · rintro ⟨rs, h, rfl, rfl⟩; cases h; exact .nil
  | cons c cs ih =>
    intro as h j i ks ks'
    simp only [allSome] at h
    split at h
    · rename_i a as' ha has
      cases h
      have ha := Tables.elemId_some ha
      constructor
      · intro h
        cases h with
        | t hk hm h =>
          obtain ⟨e, he, hr⟩ := (hA.elem _ _ _).mp ⟨_, hk, hm⟩
          rw [ha] at he; cases he
          obtain ⟨rs, h₁, h₂, h₃⟩ := (ih has).mp h
          refine ⟨_, ⟨_, rs, hr, h₁, rfl⟩, ?_, ?_⟩
          · simp only [List.length_cons]; omega
          · rw [h₃]; simp
      · rintro ⟨_, ⟨r, rs, hr, h, rfl⟩, rfl, rfl⟩
        obtain ⟨k, hk, hm⟩ := (hA.elem j a r).mpr ⟨_, ha, hr⟩
        refine .t hk hm ((ih has).mpr ⟨rs, h, ?_, ?_⟩)
        · simp only [List.length_cons]; omega
        · simp
    · cases h

/-- A symbol of a right-hand side that matches nothing stands for a part that matches nothing. -/
theorem expandPart_e {env : Name → Bool} {r : Raw}
    (hr : ∀ A nt mask p, X.empties.get? A = some r → InstOk G lv X C A nt mask p →
      ∃ a ∈ p.alternatives, ∃ qs, readAlternative G lv p mask a = some qs ∧
        ∀ j, ∃ ks, Parts G lv R (isSet p.params mask) qs j j [] ks ∧ r = .node a.id mask ks.reverse)
    (hC : Compiled G lv X C) :
    ∀ {p : Part} {xs : List Sym}, expandPart G X env p = some xs → .e r ∈ xs →
      ∀ {ps : List Part} {j i : Nat} {ks ks' : List Raw}, Parts G lv R env ps j i (r :: ks) ks' →
        Parts G lv R env (p :: ps) j i ks ks' := by
  intro p
  induction p with
  | elem e =>
    intro xs h hm; simp only [expandPart, Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h; simp at hm
  | text cs =>
    intro xs h hm; simp only [expandPart, Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h; simp at hm
  | check c =>
    intro xs h hm; simp only [expandPart, Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h; simp at hm
  | opt p ih =>
    intro xs h hm ps j i ks ks' hp
    simp only [expandPart, Option.map_eq_some_iff] at h
    obtain ⟨xs', h, rfl⟩ := h
    rcases List.mem_cons.mp hm with he | hm
    · cases he; exact .absent hp
    · exact .present (ih h hm hp)
  | inst nt args =>
    intro xs h hm ps j i ks ks' hp
    simp only [expandPart] at h
    split at h
    · cases h
    · rename_i p hG
      split at h
      · cases h
      · rename_i A hA
        obtain ⟨hi, hlt⟩ := Tables.instId_some hA
        split at h
        · cases h; simp at hm
        · rename_i t ht
          cases h
          have : r = t := by simpa using hm
          subst this
          obtain ⟨nt', mask', p', ok⟩ := hC.inst A hlt
          have := ok.inst; rw [hi] at this; cases this
          have := ok.prod; rw [hG] at this; cases this
          obtain ⟨a, ha, qs, hq, h⟩ := hr A _ _ _ ht ok
          obtain ⟨ks₁, hks, rfl⟩ := h j
          exact .inst hG ha hq hks hp

theorem emptyKids_mem : ∀ {rhs : List Sym} {ks ks' : List Raw}, emptyKids rhs ks = some ks' →
    ∀ r, (r ∈ ks → r ∈ ks') ∧ (.e r ∈ rhs → r ∈ ks') := by
  intro rhs
  induction rhs with
  | nil => intro ks ks' h r; cases h; simp
  | cons x rhs ih =>
    intro ks ks' h r
    cases x <;> simp only [emptyKids] at h <;> try cases h
    rename_i r'
    refine ⟨fun hr => (ih h r).1 (List.mem_cons_of_mem _ hr), fun hr => ?_⟩
    rcases List.mem_cons.mp hr with hr | hr
    · cases hr; exact (ih h r).1 List.mem_cons_self
    · exact (ih h r).2 hr

/-- The trees in `empties` are derivations of nothing, wherever they are. -/
theorem empties_sound (hC : Compiled G lv X C) : ∀ (n : Nat) (t : Raw), sizeOf t ≤ n →
    ∀ A nt mask p, X.empties.get? A = some t → InstOk G lv X C A nt mask p →
      ∃ a ∈ p.alternatives, ∃ qs, readAlternative G lv p mask a = some qs ∧
        ∀ j, ∃ ks, Parts G lv R (isSet p.params mask) qs j j [] ks ∧
          t = .node a.id mask ks.reverse := by
  intro n
  induction n with
  | zero => intro t h; cases t <;> simp at h
  | succ n ih =>
    intro t hn A nt mask p he ok
    obtain ⟨a, ha, qs, rhss, hq, hx, rhs, hr, ks, hk, rfl⟩ := ok.empty t he
    refine ⟨a, ha, qs, hq, fun j => ⟨ks, ?_, rfl⟩⟩
    have small : ∀ r ∈ ks, sizeOf r ≤ n := by
      intro r hr
      have h₁ : sizeOf r < sizeOf ks.reverse := List.sizeOf_lt_of_mem (List.mem_reverse.mpr hr)
      simp only [Raw.node.sizeOf_spec] at hn
      omega
    suffices key : ∀ (ps : List Part) (rhss : List (List Sym)) (rhs : List Sym) (ks₀ : List Raw),
        expand G X (isSet p.params mask) ps = some rhss → rhs ∈ rhss →
        emptyKids rhs ks₀ = some ks → Parts G lv R (isSet p.params mask) ps j j ks₀ ks from
      key qs rhss rhs [] hx hr hk
    intro ps
    induction ps with
    | nil =>
      intro rhss rhs ks₀ hx hr hk
      cases hx
      have : rhs = [] := by simpa using hr
      subst this; cases hk; exact .nil
    | cons q ps ihp =>
      intro rhss rhs ks₀ hx hr hk
      simp only [expand] at hx
      split at hx
      · rename_i xs ys hxs hys
        cases hx
        simp only [List.mem_flatMap, List.mem_map] at hr
        obtain ⟨x, hxm, rhs', hr', rfl⟩ := hr
        cases x with
        | e r =>
          simp only [emptyKids] at hk
          have hrk : r ∈ ks := (emptyKids_mem hk r).1 List.mem_cons_self
          exact expandPart_e (fun A nt mask p he ok => ih r (small r hrk) A nt mask p he ok) hC
            hxs hxm (ihp ys rhs' (r :: ks₀) hys hr' hk)
        | _ => simp [emptyKids] at hk
      · cases hx

theorem ders_no_eats : ∀ {rhs : List Sym} {j i : Nat} {ks ks' ks₀ : List Raw},
    Ders C I rhs j i ks ks' → emptyKids rhs ks = some ks₀ → i = j ∧ ks' = ks₀ := by
  intro rhs j i ks ks' ks₀ h
  induction h with
  | nil => intro h; cases h; exact ⟨rfl, rfl⟩
  | e _ ih => intro h; exact ih h
  | _ => intro h; simp [emptyKids] at h

/-- What the grammar derives, the compiled grammar derives. -/
theorem parts_ders (hC : Compiled G lv X C) (hA : Agrees X R I) {env : Name → Bool}
    {ps : List Part} {j i : Nat} {ks ks' : List Raw} (h : Parts G lv R env ps j i ks ks') :
    ∀ rhss, expand G X env ps = some rhss → ∃ rhs ∈ rhss, Ders C I rhs j i ks ks' := by
  induction h with
  | nil => intro rhss h; cases h; exact ⟨[], by simp, .nil⟩
  | elem hr _ ih =>
    intro rhss h
    simp only [expand] at h
    split at h
    · rename_i xs ys hx hy
      cases h
      simp only [expandPart, Option.map_eq_some_iff] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨rhs, hm, hd⟩ := ih ys hy
      obtain ⟨k, hk, ht⟩ := (hA.elem _ a _).mpr ⟨_, Tables.elemId_some ha, hr⟩
      exact ⟨.t a :: rhs, by simpa using hm, .t hk ht hd⟩
    · cases h
  | @text env cs ps j i rs ks ks' hr _ ih =>
    intro rhss h
    simp only [expand] at h
    split at h
    · rename_i xs ys hx hy
      cases h
      simp only [expandPart, Option.map_eq_some_iff] at hx
      obtain ⟨A, ha, rfl⟩ := hx
      obtain ⟨k, rfl, hk⟩ := Tables.textId_go ha
      obtain ⟨as, has, hq⟩ := hC.text k cs hk
      obtain ⟨rhs, hm, hd⟩ := ih ys hy
      have hd₁ : Ders C I (as.map .t) j (j + cs.length) [] rs.reverse :=
        (readsText_ders hA has).mpr ⟨rs, hr, rfl, by simp⟩
      refine ⟨.n (X.size + k) :: rhs, by simpa using hm, .n ((hq _).mpr rfl) hd₁ ?_⟩
      rw [List.reverse_reverse]; exact hd
    · cases h
  | @inst env nt args p a qs ps j m i ks ks₁ ks' hG ha hq _ _ ih₁ ih₂ =>
    intro rhss h
    simp only [expand] at h
    split at h
    · rename_i xs ys hx hy
      cases h
      simp only [expandPart, hG] at hx
      split at hx
      · cases hx
      · rename_i A hAid
        obtain ⟨hi, hlt⟩ := Tables.instId_some hAid
        obtain ⟨nt', mask', p', ok⟩ := hC.inst A hlt
        have := ok.inst; rw [hi] at this; cases this
        have := ok.prod; rw [hG] at this; cases this
        obtain ⟨rhs₂, hm₂, hd₂⟩ := ih₂ ys hy
        rcases ok.all a ha with hn | ⟨qs', rhss', hq', hx', he, hz⟩
        · rw [hq] at hn; cases hn
        · rw [hq] at hq'; cases hq'
          obtain ⟨rhs₁, hm₁, hd₁⟩ := ih₁ rhss' hx'
          cases hb : rhs₁.any Sym.eats with
          | true =>
            have hxs : .n A ∈ xs := by split at hx <;> cases hx <;> simp
            refine ⟨.n A :: rhs₂, ?_, .n (he rhs₁ hm₁ hb) hd₁ hd₂⟩
            simp only [List.mem_flatMap, List.mem_map]
            exact ⟨_, hxs, _, hm₂, rfl⟩
          | false =>
            obtain ⟨ks₀, hk, ht⟩ := hz rhs₁ hm₁ hb
            obtain ⟨rfl, rfl⟩ := ders_no_eats hd₁ hk
            rw [ht] at hx
            cases hx
            refine ⟨.e (.node a.id (argMask env args p.params) ks₁.reverse) :: rhs₂, ?_, .e hd₂⟩
            simp only [List.mem_flatMap, List.mem_map]
            exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, _, hm₂, rfl⟩
    · cases h
  | check hc _ ih =>
    intro rhss h
    simp only [expand] at h
    split at h
    · rename_i xs ys hx hy
      cases h
      simp only [expandPart, Option.map_eq_some_iff] at hx
      obtain ⟨k, hk, rfl⟩ := hx
      obtain ⟨rhs, hm, hd⟩ := ih ys hy
      exact ⟨.z k :: rhs, by simpa using hm,
        .z ((hA.check _ _ _).mpr ⟨_, Tables.checkId_some hk, hc⟩) hd⟩
    · cases h
  | absent _ ih =>
    intro rhss h
    simp only [expand] at h
    split at h
    · rename_i xs ys hx hy
      cases h
      simp only [expandPart, Option.map_eq_some_iff] at hx
      obtain ⟨xs', _, rfl⟩ := hx
      obtain ⟨rhs, hm, hd⟩ := ih ys hy
      refine ⟨.e .absent :: rhs, ?_, .e hd⟩
      simp only [List.mem_flatMap, List.mem_map]
      exact ⟨_, List.mem_cons_self, _, hm, rfl⟩
    · cases h
  | present _ ih =>
    intro rhss h
    simp only [expand] at h
    split at h
    · rename_i xs ys hx hy
      cases h
      simp only [expandPart, Option.map_eq_some_iff] at hx
      obtain ⟨xs', hx', rfl⟩ := hx
      obtain ⟨rhs, hm, hd⟩ := ih (xs'.flatMap fun x => ys.map (x :: ·)) (by simp only [expand, hx', hy])
      refine ⟨rhs, ?_, hd⟩
      simp only [List.flatMap_cons, List.mem_append]
      exact .inr hm
    · cases h

/-- What matching the first symbol `x` of a right-hand side does: from boundary `j` with children
`ks` to `m` with `ks₁`. An instance comes with what its body stands for. -/
inductive First (G : Prods) (lv : Level) (X : Tables) (C : CG) (R : Reading) (I : Input) (j : Nat)
    (ks : List Raw) : Sym → Nat → List Raw → Prop where
  | t {a r k} : I.tok j = some k → (a, r) ∈ k.terms → First G lv X C R I j ks (.t a) (j + 1) (r :: ks)
  | n {A q m ks₁} : q ∈ C.prodsOf A → Ders C I q.rhs j m [] ks₁ →
      (∀ {env : Name → Bool} {ps : List Part},
        (∃ rhss, expand G X env ps = some rhss ∧ q.rhs ∈ rhss) → Parts G lv R env ps j m [] ks₁) →
      First G lv X C R I j ks (.n A) m (.node q.alt q.args ks₁.reverse :: ks)
  | z {c} : I.zw j c ks = true → First G lv X C R I j ks (.z c) j ks
  | e {r} : First G lv X C R I j ks (.e r) j (r :: ks)

/-- A symbol of the compiled grammar stands for a part. -/
theorem First.part (hC : Compiled G lv X C) (hA : Agrees X R I) {env : Name → Bool} {x : Sym}
    {rhs : List Sym} {j m i : Nat} {ks ks₁ ks' : List Raw} (h : First G lv X C R I j ks x m ks₁)
    (rest : ∀ {ps : List Part}, (∃ rhss, expand G X env ps = some rhss ∧ rhs ∈ rhss) →
      Parts G lv R env ps m i ks₁ ks') :
    ∀ {p : Part} {xs : List Sym} {ps : List Part}, expandPart G X env p = some xs → x ∈ xs →
      (∃ rhss, expand G X env ps = some rhss ∧ rhs ∈ rhss) →
      Parts G lv R env (p :: ps) j i ks ks' := by
  intro p
  induction p with
  | elem e =>
    intro xs ps hx hm hr
    simp only [expandPart, Option.map_eq_some_iff] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    have : x = .t a := by simpa using hm
    subst this
    cases h with
    | t hk ht =>
      obtain ⟨e', he, hr'⟩ := (hA.elem _ _ _).mp ⟨_, hk, ht⟩
      rw [Tables.elemId_some ha] at he; cases he
      exact .elem hr' (rest hr)
  | text cs =>
    intro xs ps hx hm hr
    simp only [expandPart, Option.map_eq_some_iff] at hx
    obtain ⟨A, ha, rfl⟩ := hx
    have : x = .n A := by simpa using hm
    subst this
    obtain ⟨k, rfl, hk⟩ := Tables.textId_go ha
    obtain ⟨as, has, hq⟩ := hC.text k cs hk
    cases h with
    | n hq' hd₁ _ =>
      have := (hq _).mp hq'
      subst this
      obtain ⟨rs, h₁, rfl, rfl⟩ := (readsText_ders hA has).mp hd₁
      refine .text h₁ ?_
      have := rest hr
      simpa [textTree] using this
  | check c =>
    intro xs ps hx hm hr
    simp only [expandPart, Option.map_eq_some_iff] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    have : x = .z k := by simpa using hm
    subst this
    cases h with
    | z hz =>
      obtain ⟨c', hc, hh⟩ := (hA.check _ _ _).mp hz
      rw [Tables.checkId_some hk] at hc; cases hc
      exact .check hh (rest hr)
  | opt p ih =>
    intro xs ps hx hm hr
    simp only [expandPart, Option.map_eq_some_iff] at hx
    obtain ⟨xs', hx, rfl⟩ := hx
    rcases List.mem_cons.mp hm with rfl | hm
    · cases h with
      | e => exact .absent (rest hr)
    · exact .present (ih hx hm hr)
  | inst nt args =>
    intro xs ps hx hm hr
    have hx' := hx
    simp only [expandPart] at hx
    split at hx
    · cases hx
    · rename_i p hG
      split at hx
      · cases hx
      · rename_i A hAid
        obtain ⟨hi, hlt⟩ := Tables.instId_some hAid
        obtain ⟨nt', mask', p', ok⟩ := hC.inst A hlt
        have := ok.inst; rw [hi] at this; cases this
        have := ok.prod; rw [hG] at this; cases this
        have cases_x : x = .n A ∨ ∃ t, X.empties.get? A = some t ∧ x = .e t := by
          split at hx
          · cases hx; exact .inl (by simpa using hm)
          · rename_i t ht; cases hx
            rcases List.mem_cons.mp hm with h | h
            · exact .inl h
            · exact .inr ⟨t, ht, by simpa using h⟩
        rcases cases_x with rfl | ⟨t, ht, rfl⟩
        · cases h with
          | n hq _ body =>
            obtain ⟨a, ha, qs, rhss, hq', hx'', rhs', hr', rfl⟩ := ok.only _ hq
            exact .inst hG ha hq' (body ⟨rhss, hx'', hr'⟩) (rest hr)
        · cases h with
          | e =>
            exact expandPart_e
              (fun B nt mask p he ok => empties_sound hC (sizeOf t) t (Nat.le_refl _) B nt mask p he ok)
              hC hx' hm (rest hr)

/-- What the compiled grammar derives, the grammar derives. -/
theorem ders_parts (hC : Compiled G lv X C) (hA : Agrees X R I) {rhs : List Sym}
    {j i : Nat} {ks ks' : List Raw} (h : Ders C I rhs j i ks ks') :
    ∀ {env : Name → Bool} {ps : List Part}, (∃ rhss, expand G X env ps = some rhss ∧ rhs ∈ rhss) →
      Parts G lv R env ps j i ks ks' := by
  -- the part that the first symbol stands for, once it is known what the rest stands for
  have cons : ∀ {x : Sym} {rhs : List Sym} {env : Name → Bool} {ps : List Part} {j m i : Nat}
      {ks ks₁ ks' : List Raw}, First G lv X C R I j ks x m ks₁ →
      (∀ {ps : List Part}, (∃ rhss, expand G X env ps = some rhss ∧ rhs ∈ rhss) →
        Parts G lv R env ps m i ks₁ ks') →
      (∃ rhss, expand G X env ps = some rhss ∧ x :: rhs ∈ rhss) → Parts G lv R env ps j i ks ks' := by
    rintro x rhs env ps j m i ks ks₁ ks' hf rest ⟨rhss, h, hm⟩
    cases ps with
    | nil => cases h; simp at hm
    | cons p ps =>
      simp only [expand] at h
      split at h
      · rename_i xs ys hx hy
        cases h
        simp only [List.mem_flatMap, List.mem_map] at hm
        obtain ⟨x', hx', rhs', hr', he⟩ := hm
        cases he
        exact hf.part hC hA rest hx hx' ⟨ys, hy, hr'⟩
      · cases h
  induction h with
  | nil =>
    rintro env ps ⟨rhss, h, hm⟩
    cases ps with
    | nil => exact .nil
    | cons p ps =>
      simp only [expand] at h
      split at h
      · cases h; simp at hm
      · cases h
  | t hk ht _ ih => intro env ps h; exact cons (.t hk ht) ih h
  | n hq hd₁ _ ih₁ ih₂ => intro env ps h; exact cons (.n hq hd₁ ih₁) ih₂ h
  | z hz _ ih => intro env ps h; exact cons (.z hz) ih h
  | e _ ih => intro env ps h; exact cons .e ih h

/-- The compiled grammar derives what the grammar derives: the instance number `A` over at least one
input element, and `X.empties` over none. -/
theorem compile_correct (h : compile G lv X = some C) (hA : Agrees X R I) {nt : Name}
    {mask A : Nat} (hi : X.instId nt mask = some A) {j i : Nat} {t : Raw} :
    Derives G lv R nt mask j i t ↔
      Der C I A j i t ∨ (j = i ∧ X.empties.get? A = some t) := by
  have hC := compile_spec h
  obtain ⟨hi, hlt⟩ := Tables.instId_some hi
  obtain ⟨nt', mask', p, ok⟩ := hC.inst A hlt
  have := ok.inst; rw [hi] at this; cases this
  constructor
  · rintro ⟨p', a, qs, ks, hG, ha, hq, hp, rfl⟩
    rw [ok.prod] at hG; cases hG
    rcases ok.all a ha with hn | ⟨qs', rhss, hq', hx, he, hz⟩
    · rw [hq] at hn; cases hn
    · rw [hq] at hq'; cases hq'
      obtain ⟨rhs, hm, hd⟩ := parts_ders hC hA hp rhss hx
      cases hb : rhs.any Sym.eats with
      | true => exact .inl ⟨_, he rhs hm hb, ks, hd, rfl⟩
      | false =>
        obtain ⟨ks₀, hk, ht⟩ := hz rhs hm hb
        obtain ⟨rfl, rfl⟩ := ders_no_eats hd hk
        exact .inr ⟨rfl, ht⟩
  · rintro (⟨q, hq, ks, hd, rfl⟩ | ⟨rfl, ht⟩)
    · obtain ⟨a, ha, qs, rhss, hq', hx, rhs, hr, rfl⟩ := ok.only q hq
      exact ⟨p, a, qs, ks, ok.prod, ha, hq', ders_parts hC hA hd ⟨rhss, hx, hr⟩, rfl⟩
    · obtain ⟨a, ha, qs, hq, h⟩ := empties_sound hC (sizeOf t) t (Nat.le_refl _) A _ _ _ ht ok
      obtain ⟨ks, hp, rfl⟩ := h j
      exact ⟨p, a, qs, ks, ok.prod, ha, hq, hp, rfl⟩

end correct
end EcmaParse
