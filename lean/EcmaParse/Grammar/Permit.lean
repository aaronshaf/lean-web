import EcmaParse.Grammar.Correct

/-!
# What may come next, in the compiled grammar

`permitted_iff`: a terminal may come next in the compiled grammar exactly when the grammar of the
standard permits what it stands for.
-/

namespace EcmaParse
open Ecma Ecma.Notation

variable {G : Prods} {lv : Level} {X : Tables} {C : CG} {R : Reading}

theorem expandPart_ne {env : Name → Bool} : ∀ {p : Part} {xs : List Sym},
    expandPart G X env p = some xs → xs ≠ [] := by
  intro p xs h
  cases p with
  | inst nt args =>
    simp only [expandPart] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h <;> cases h <;> simp
  | _ => simp only [expandPart, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; simp

theorem expand_ne {env : Name → Bool} : ∀ {ps : List Part} {rhss : List (List Sym)},
    expand G X env ps = some rhss → ∃ rhs, rhs ∈ rhss := by
  intro ps
  induction ps with
  | nil => intro rhss h; cases h; exact ⟨[], by simp⟩
  | cons p ps ih =>
    intro rhss h
    simp only [expand] at h
    split at h
    · rename_i xs ys hx hy
      cases h
      obtain ⟨x, hx'⟩ := List.exists_mem_of_ne_nil _ (expandPart_ne hx)
      obtain ⟨rhs, hr⟩ := ih hy
      exact ⟨x :: rhs, by simp only [List.mem_flatMap, List.mem_map]; exact ⟨x, hx', rhs, hr, rfl⟩⟩
    · cases h

/-- Where the grammar is inside an alternative, the compiled grammar is inside each way of deciding
the rest of it. -/
theorem Inside.open (hC : Compiled G lv X C) {nt : Name} {mask A : Nat}
    (hi : X.instId nt mask = some A) {i : Nat} {env : Name → Bool} {ps : List Part}
    {ks : List Raw} (h : Inside G lv R nt mask i env ps ks) :
    ∃ rhss, expand G X env ps = some rhss ∧
      ∀ rhs ∈ rhss, rhs.any Sym.eats = true → ∃ q, Open C (X.input R) [A] i q rhs ks := by
  -- the alternatives of an instance that is a goal or comes next
  have alt : ∀ {B : Nat} {nt : Name} {mask : Nat} {p : Production} {a : Alternative}
      {qs : List Part} {i : Nat}, X.insts.get? B = some (nt, mask) → B < X.size →
      G.find? nt = some p → a ∈ p.alternatives → readAlternative G lv p mask a = some qs →
      (∀ q ∈ C.prodsOf B, Open C (X.input R) [A] i q q.rhs []) →
      ∃ rhss, expand G X (isSet p.params mask) qs = some rhss ∧
        ∀ rhs ∈ rhss, rhs.any Sym.eats = true → ∃ q, Open C (X.input R) [A] i q rhs [] := by
    intro B nt mask p a qs i hB hlt hG ha hq ho
    obtain ⟨nt', mask', p', ok⟩ := hC.inst B hlt
    have := ok.inst; rw [hB] at this; cases this
    have := ok.prod; rw [hG] at this; cases this
    rcases ok.all a ha with hn | ⟨qs', rhss, hq', hx, he, _⟩
    · rw [hq] at hn; cases hn
    · rw [hq] at hq'; cases hq'
      exact ⟨rhss, hx, fun rhs hr hb => ⟨_, ho _ (he rhs hr hb)⟩⟩
  induction h with
  | goal hG ha hq =>
    obtain ⟨hB, hlt⟩ := Tables.instId_some hi
    exact alt hB hlt hG ha hq fun q hq => .goal (by simp) hq
  | inst _ hG ha hq ih =>
    obtain ⟨rhss, hx, ho⟩ := ih
    simp only [expand] at hx
    split at hx
    · rename_i xs ys hxs hys
      cases hx
      have hxs' := hxs
      simp only [expandPart, hG] at hxs
      split at hxs
      · cases hxs
      · rename_i B hB
        obtain ⟨hB, hlt⟩ := Tables.instId_some hB
        have hm : .n B ∈ xs := by split at hxs <;> cases hxs <;> simp
        obtain ⟨rhs, hr⟩ := expand_ne hys
        obtain ⟨q, hq'⟩ := ho (.n B :: rhs)
          (by simp only [List.mem_flatMap, List.mem_map]; exact ⟨_, hm, _, hr, rfl⟩)
          (by simp [Sym.eats])
        exact alt hB hlt hG ha hq fun q hq => .pred hq' hq
    · cases hx
  | opt _ ih =>
    obtain ⟨rhss, hx, ho⟩ := ih
    simp only [expand] at hx
    split at hx
    · rename_i xs ys hxs hys
      cases hx
      simp only [expandPart, Option.map_eq_some_iff] at hxs
      obtain ⟨xs', hxs, rfl⟩ := hxs
      refine ⟨_, by simp only [expand, hxs, hys]; rfl, fun rhs hr => ho rhs ?_⟩
      simp only [List.flatMap_cons, List.mem_append]
      exact .inr hr
    · cases hx
  | step _ hp ih =>
    obtain ⟨rhss, hx, ho⟩ := ih
    simp only [expand] at hx
    split at hx
    · rename_i xs ys hxs hys
      cases hx
      refine ⟨ys, hys, fun rhs hr hb => ?_⟩
      obtain ⟨rhs₁, hm, hd⟩ := parts_ders hC hp _ (by simp only [expand, hxs]; rfl)
      simp only [List.map_cons, List.map_nil, List.mem_flatMap, List.mem_singleton] at hm
      obtain ⟨x, hx, rfl⟩ := hm
      obtain ⟨q, hq⟩ := ho (x :: rhs)
        (by simp only [List.mem_flatMap, List.mem_map]; exact ⟨_, hx, _, hr, rfl⟩)
        (by simp only [List.any_cons, hb, Bool.or_true])
      refine ⟨q, ?_⟩
      cases hd with
      | t hk hd => cases hd; exact .t hq hk
      | n hq' hd₁ hd => cases hd; exact .n hq ⟨_, hq', _, hd₁, rfl⟩
      | z hz hd => cases hd; exact .z hq hz
      | e hd => cases hd; exact .e hq
    · cases hx

/-- Where the compiled grammar is inside a production, the grammar is inside an alternative of which
it is one way of deciding the rest. `X` has no runs of code points: the grammar's terminals are
tokens. -/
theorem Open.inside (hC : Compiled G lv X C) (ht : X.texts = []) {nt : Name}
    {mask A : Nat} (hi : X.instId nt mask = some A) {i : Nat} {q : Prod} {rest : List Sym}
    {ks : List Raw} (h : Open C (X.input R) [A] i q rest ks) :
    ∃ env ps rhss, Inside G lv R nt mask i env ps ks ∧ expand G X env ps = some rhss ∧
      rest ∈ rhss := by
  -- the first symbol is one way of deciding the first part
  have first : ∀ {x : Sym} {rest : List Sym} {i : Nat} {ks : List Raw},
      (∃ env ps rhss, Inside G lv R nt mask i env ps ks ∧ expand G X env ps = some rhss ∧
        x :: rest ∈ rhss) →
      ∃ env p ps xs ys, Inside G lv R nt mask i env (p :: ps) ks ∧ expandPart G X env p = some xs ∧
        x ∈ xs ∧ expand G X env ps = some ys ∧ rest ∈ ys := by
    rintro x rest i ks ⟨env, ps, rhss, h, hx, hm⟩
    cases ps with
    | nil => cases hx; simp at hm
    | cons p ps =>
      simp only [expand] at hx
      split at hx
      · rename_i xs ys hxs hys
        cases hx
        simp only [List.mem_flatMap, List.mem_map] at hm
        obtain ⟨x', hx', rest', hr, he⟩ := hm
        cases he
        exact ⟨env, p, ps, xs, ys, h, hxs, hx', hys, hr⟩
      · cases hx
  -- going past the first symbol goes past the first part
  have past : ∀ {x : Sym} {rest : List Sym} {j m : Nat} {ks ks₁ : List Raw},
      First G lv X C R j ks x m ks₁ →
      (∃ env ps rhss, Inside G lv R nt mask j env ps ks ∧ expand G X env ps = some rhss ∧
        x :: rest ∈ rhss) →
      ∃ env ps rhss, Inside G lv R nt mask m env ps ks₁ ∧ expand G X env ps = some rhss ∧
        rest ∈ rhss := by
    intro x rest j m ks ks₁ hf h
    obtain ⟨env, p, ps, xs, ys, h, hxs, hx, hys, hr⟩ := first h
    refine ⟨env, ps, ys, .step h (hf.part hC (rhs := []) (fun h => ?_) hxs hx ⟨[[]], rfl, by simp⟩),
      hys, hr⟩
    obtain ⟨rhss, he, hm⟩ := h
    rename_i ps'
    cases ps' with
    | nil => exact .nil
    | cons p ps' =>
      simp only [expand] at he
      split at he
      · cases he; simp at hm
      · cases he
  -- the alternative that a production comes from
  have only : ∀ {B : Nat} {nt' : Name} {mask' : Nat} {p : Production} {q : Prod} {i : Nat},
      X.insts.get? B = some (nt', mask') → B < X.size → G.find? nt' = some p → q ∈ C.prodsOf B →
      (∀ {a qs}, a ∈ p.alternatives → readAlternative G lv p mask' a = some qs →
        Inside G lv R nt mask i (isSet p.params mask') qs []) →
      ∃ env ps rhss, Inside G lv R nt mask i env ps [] ∧ expand G X env ps = some rhss ∧
        q.rhs ∈ rhss := by
    intro B nt' mask' p q i hB hlt hG hq h
    obtain ⟨nt'', mask'', p', ok⟩ := hC.inst B hlt
    have := ok.inst; rw [hB] at this; cases this
    have := ok.prod; rw [hG] at this; cases this
    obtain ⟨a, ha, qs, rhss, hq', hx, rhs, hr, rfl⟩ := ok.only q hq
    exact ⟨_, qs, rhss, h ha hq', hx, hr⟩
  induction h with
  | goal hB hq =>
    obtain rfl := List.mem_singleton.mp hB
    obtain ⟨hB, hlt⟩ := Tables.instId_some hi
    obtain ⟨nt', mask', p, ok⟩ := hC.inst _ hlt
    have := ok.inst; rw [hB] at this; cases this
    exact only hB hlt ok.prod hq fun ha hr => .goal ok.prod ha hr
  | @pred i q q' B rest ks _ hq' ih =>
    obtain ⟨env, p, ps, xs, ys, h, hxs, hx, hys, hr⟩ := first ih
    -- the part is an instance, perhaps an optional one
    clear ih
    induction p generalizing xs with
    | inst nt' args =>
      simp only [expandPart] at hxs
      split at hxs
      · cases hxs
      · rename_i p hG
        split at hxs
        · cases hxs
        · rename_i B' hB
          obtain ⟨hB, hlt⟩ := Tables.instId_some hB
          have : B = B' := by
            split at hxs <;> cases hxs <;> simp at hx <;> exact hx
          subst this
          exact only hB hlt hG hq' fun ha hr => .inst h hG ha hr
    | opt p ih =>
      simp only [expandPart, Option.map_eq_some_iff] at hxs
      obtain ⟨xs', hxs, rfl⟩ := hxs
      exact ih xs' h.opt hxs (by simpa using hx)
    | elem e =>
      simp only [expandPart, Option.map_eq_some_iff] at hxs
      obtain ⟨_, _, rfl⟩ := hxs; simp at hx
    | text cs =>
      simp only [expandPart, Tables.textId, ht, Tables.textId.go, Option.map_none] at hxs
      cases hxs
    | check c =>
      simp only [expandPart, Option.map_eq_some_iff] at hxs
      obtain ⟨_, _, rfl⟩ := hxs; simp at hx
  | t _ hk ih => exact past (.t hk) ih
  | n _ hd ih =>
    obtain ⟨q', hq', ks', hd, rfl⟩ := hd
    exact past (.n hq' hd (ders_parts hC hd)) ih
  | z _ hz ih => exact past (.z hz) ih
  | e _ ih => exact past .e ih

/-- What stands for a terminal that may come next in the compiled grammar is permitted. -/
theorem Permits.permitted (hC : Compiled G lv X C) (ht : X.texts = []) {nt : Name} {mask A : Nat}
    (hi : X.instId nt mask = some A) {i a : Nat} {e : Elem}
    (h : Permits C (X.input R) [A] i a) (ha : X.elems[a]? = some e) :
    Permitted G lv R nt mask i e := by
  obtain ⟨q, rest, ks, h⟩ := h
  obtain ⟨env, ps, rhss, hin, hx, hm⟩ := h.inside hC ht hi
  cases ps with
  | nil => cases hx; simp at hm
  | cons p ps =>
    simp only [expand] at hx
    split at hx
    · rename_i xs ys hxs hys
      cases hx
      simp only [List.mem_flatMap, List.mem_map] at hm
      obtain ⟨x', hx', rest', hr, he⟩ := hm
      cases he
      clear hys hr
      induction p generalizing xs with
      | elem e' =>
        simp only [expandPart, Option.map_eq_some_iff] at hxs
        obtain ⟨b, hb, rfl⟩ := hxs
        have : a = b := by simpa using hx'
        subst this
        have h₂ := Tables.elemId_some hb
        rw [ha] at h₂; cases h₂
        exact ⟨env, ps, ks, hin⟩
      | opt p ih =>
        simp only [expandPart, Option.map_eq_some_iff] at hxs
        obtain ⟨xs', hxs, rfl⟩ := hxs
        exact ih hin.opt xs' hxs (by simpa using hx')
      | text cs =>
        simp only [expandPart, Option.map_eq_some_iff] at hxs
        obtain ⟨_, _, rfl⟩ := hxs; simp at hx'
      | check c =>
        simp only [expandPart, Option.map_eq_some_iff] at hxs
        obtain ⟨_, _, rfl⟩ := hxs; simp at hx'
      | inst nt' args =>
        simp only [expandPart] at hxs
        split at hxs
        · cases hxs
        · split at hxs
          · cases hxs
          · split at hxs <;> cases hxs <;> simp at hx'
    · cases hx

/-- A terminal may come next in the compiled grammar exactly when the grammar permits what it stands
for. -/
theorem permitted_iff (hC : Compiled G lv X C) (ht : X.texts = []) {nt : Name}
    {mask A : Nat} (hi : X.instId nt mask = some A) {i : Nat} {e : Elem} :
    Permitted G lv R nt mask i e ↔
      ∃ a, X.elems[a]? = some e ∧ Permits C (X.input R) [A] i a := by
  constructor
  · rintro ⟨env, ps, ks, h⟩
    obtain ⟨rhss, hx, ho⟩ := h.open hC hi
    simp only [expand] at hx
    split at hx
    · rename_i xs ys hxs hys
      cases hx
      simp only [expandPart, Option.map_eq_some_iff] at hxs
      obtain ⟨a, ha, rfl⟩ := hxs
      obtain ⟨rhs, hr⟩ := expand_ne hys
      obtain ⟨q, hq⟩ := ho (.t a :: rhs) (by simpa using hr) (by simp [Sym.eats])
      exact ⟨a, Tables.elemId_some ha, q, rhs, ks, hq⟩
    · cases hx
  · rintro ⟨a, ha, h⟩; exact h.permitted hC ht hi ha

end EcmaParse
