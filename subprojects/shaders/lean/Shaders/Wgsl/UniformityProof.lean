import Shaders.Wgsl.Check.Program

/-!
# Soundness of WGSL uniformity analysis

WGSL §15.2 models uniformity as a directed graph where an edge `u → v` states that node `u` is
uniform only if node `v` is uniform; `RequiredToBeUniform.S` marks nodes that must be uniform,
and `MayBeNonUniform` marks sources that may vary between invocations. Spec 067 FR16 asks that a
WGSL program passing the uniformity analysis reaches every barrier and every derivative (at error
severity) in uniform control flow.

This file proves what the analysis finds in its graphs, not yet what a program does when it runs:
1. **What the graph says (`Consistent`, `Safe`)**: `Safe edges n := ¬ ReachesAll edges n mayBeNonUniform` is the greatest assignment of uniformity that agrees with the edges.
2. **`Uniformity.reach`** finds exactly the nodes that a path leads to without one that was visited before, with the number of steps that `Uniformity.analyze` gives it.
3. **How a graph is built (`GraphExtends`)**: it only gets more nodes, edges and triggers, and `callNode` and `builtinTags` put an edge from `required .error` to the control flow of each barrier,
   `workgroupUniformLoad`, derivative, and call of a function that needs one.
4. **What an accepted program has (`Shaders.uniformity_analysis_sound`, `Shaders.uniform_graphs_of_program`)**: when `checkProgram p = .ok ds`, no diagnostic is an error, and in the graph of each function
   nothing that has to be uniform leads to `MayBeNonUniform`; where it leads to the function's first node, the function's tags say so to its callers. `analyze_eq` says that these are the graphs
   that `analyze` builds.
-/

namespace Shaders.Wgsl.Uniformity

/-! ## Graph reachability and uniformity assignments (§15.2.2) -/

/-- Graph reachability in `edges` from `u` to `v` using only nodes not satisfying `avoid`
(and staying within `edges.size`). -/
inductive Reaches (edges : Array (List Nat)) (avoid : Nat → Prop) : Nat → Nat → Prop where
  | refl {n} : n < edges.size → ¬ avoid n → Reaches edges avoid n n
  | step {u v w} : u < edges.size → ¬ avoid u → v ∈ edges.getD u [] →
      Reaches edges avoid v w → Reaches edges avoid u w

/-- Unrestricted reachability in `edges`. -/
abbrev ReachesAll (edges : Array (List Nat)) : Nat → Nat → Prop :=
  Reaches edges (fun _ => False)

theorem Reaches.src_lt {edges avoid u v} (h : Reaches edges avoid u v) : u < edges.size := by
  cases h with
  | refl hlt _ => exact hlt
  | step hlt _ _ _ => exact hlt

theorem Reaches.target_lt {edges avoid u v} (h : Reaches edges avoid u v) : v < edges.size := by
  induction h with
  | refl hlt _ => exact hlt
  | step _ _ _ _ ih => exact ih

theorem Reaches.not_avoid_src {edges avoid u v} (h : Reaches edges avoid u v) : ¬ avoid u := by
  cases h with
  | refl _ hna => exact hna
  | step _ hna _ _ => exact hna

theorem Reaches.not_avoid_target {edges avoid u v} (h : Reaches edges avoid u v) : ¬ avoid v := by
  induction h with
  | refl _ hna => exact hna
  | step _ _ _ _ ih => exact ih

theorem Reaches.trans {edges avoid u v w}
    (h1 : Reaches edges avoid u v) (h2 : Reaches edges avoid v w) :
    Reaches edges avoid u w := by
  induction h1 with
  | refl _ _ => exact h2
  | step hlt hna he _ ih => exact .step hlt hna he (ih h2)

theorem Reaches.mono_avoid {edges} {avoid₁ avoid₂ : Nat → Prop} {u v}
    (hsub : ∀ x, avoid₂ x → avoid₁ x) (h : Reaches edges avoid₁ u v) :
    Reaches edges avoid₂ u v := by
  induction h with
  | refl hlt hna => exact .refl hlt fun ha => hna (hsub _ ha)
  | step hlt hna he _ ih => exact .step hlt (fun ha => hna (hsub _ ha)) he ih

theorem ReachesAll.step_edge {edges : Array (List Nat)} {u v : Nat}
    (hu : u < edges.size) (hv : v < edges.size) (he : v ∈ edges.getD u []) :
    ReachesAll edges u v :=
  .step hu id he (.refl hv id)

theorem ReachesAll.mono_edges {edges₁ edges₂ : Array (List Nat)} {u v : Nat}
    (hsize : edges₁.size ≤ edges₂.size)
    (hsub : ∀ a b, b ∈ edges₁.getD a [] → b ∈ edges₂.getD a [])
    (h : ReachesAll edges₁ u v) : ReachesAll edges₂ u v := by
  induction h with
  | refl hlt hna => exact .refl (Nat.lt_of_lt_of_le hlt hsize) hna
  | step hlt hna he _ ih => exact .step (Nat.lt_of_lt_of_le hlt hsize) hna (hsub _ _ he) ih

/-- A uniformity assignment is consistent with `edges` when `MayBeNonUniform` is not uniform
and every edge `u → v` preserves uniformity (`isUniform u → isUniform v`). -/
def Consistent (edges : Array (List Nat)) (isUniform : Nat → Prop) : Prop :=
  ¬ isUniform mayBeNonUniform ∧
    ∀ u v, u < edges.size → v ∈ edges.getD u [] → isUniform u → isUniform v

/-- A node is safe (can be uniformly typed) when `MayBeNonUniform` is unreachable from it. -/
def Safe (edges : Array (List Nat)) (n : Nat) : Prop :=
  ¬ ReachesAll edges n mayBeNonUniform

/-- Soundness of non-uniform propagation along any reachability path. -/
theorem consistent_not_uniform_of_reaches_to {edges : Array (List Nat)} {isUniform : Nat → Prop}
    (hc : Consistent edges isUniform) {u v : Nat} (h : ReachesAll edges u v)
    (hv : ¬ isUniform v) : ¬ isUniform u := by
  induction h with
  | refl _ _ => exact hv
  | step hlt _ he _ ih => exact fun hu => ih hv (hc.2 _ _ hlt he hu)

/-- Soundness of non-uniform propagation: any node reaching `MayBeNonUniform` is non-uniform
in every consistent assignment. -/
theorem consistent_not_uniform_of_reaches {edges : Array (List Nat)} {isUniform : Nat → Prop}
    (hc : Consistent edges isUniform) {u : Nat} (h : ReachesAll edges u mayBeNonUniform) :
    ¬ isUniform u :=
  consistent_not_uniform_of_reaches_to hc h hc.1

/-- Every consistent uniformity assignment implies `Safe`. -/
theorem consistent_imp_safe {edges : Array (List Nat)} {isUniform : Nat → Prop}
    (hc : Consistent edges isUniform) {u : Nat} (hu : isUniform u) : Safe edges u :=
  fun hr => consistent_not_uniform_of_reaches hc hr hu

/-- `Safe` is itself a consistent uniformity assignment whenever `MayBeNonUniform` is in the graph. -/
theorem safe_consistent {edges : Array (List Nat)} (hm : mayBeNonUniform < edges.size) :
    Consistent edges (Safe edges) := by
  refine ⟨fun hs => hs (.refl hm id), ?_⟩
  intro u v hu he hsu hr
  exact hsu (.step hu id he hr)

/-- `Safe` is the greatest consistent uniformity assignment on `edges`. -/
theorem safe_greatest {edges : Array (List Nat)} (hm : mayBeNonUniform < edges.size) :
    Consistent edges (Safe edges) ∧
      ∀ isUniform, Consistent edges isUniform → ∀ u, isUniform u → Safe edges u :=
  ⟨safe_consistent hm, fun _ hc _ hu => consistent_imp_safe hc hu⟩

/-- Safety propagates forward along every edge. -/
theorem safe_of_edge {edges : Array (List Nat)} {u v : Nat}
    (hu : u < edges.size) (he : v ∈ edges.getD u []) (hsu : Safe edges u) :
    Safe edges v :=
  fun hr => hsu (.step hu id he hr)

/-- A node with an edge directly to `MayBeNonUniform` is not `Safe`. -/
theorem not_safe_of_edge_nonUniform {edges : Array (List Nat)} {u : Nat}
    (hu : u < edges.size) (hm : mayBeNonUniform < edges.size)
    (he : mayBeNonUniform ∈ edges.getD u []) : ¬ Safe edges u :=
  fun hs => hs (.step hu id he (.refl hm id))

/-! ## Exactness of `Uniformity.reach` -/

/-- Total number of outgoing edges in `edges`. -/
def edgeCount (edges : Array (List Nat)) : Nat :=
  edges.foldl (fun n all => n + all.length) 0

/-- Potential weight of visiting a single node `i` (its out-degree plus one for popping it). -/
def nodeWeight (edges : Array (List Nat)) (i : Nat) : Nat :=
  (edges.getD i []).length + 1

/-- Sum of `nodeWeight` over unvisited nodes in `is`. -/
def unvisitedWeightList (edges : Array (List Nat)) (seen : Array Bool) : List Nat → Nat
  | [] => 0
  | i :: is => (if seen.getD i true then 0 else nodeWeight edges i) + unvisitedWeightList edges seen is

/-- Total potential weight of all unvisited nodes in `seen`. -/
def unvisitedWeight (edges : Array (List Nat)) (seen : Array Bool) : Nat :=
  unvisitedWeightList edges seen (List.range seen.size)

/-- Fuel measure that strictly decreases on every recursive step of `reach`. -/
def reachFuel (edges : Array (List Nat)) (work : List Nat) (seen : Array Bool) : Nat :=
  work.length + unvisitedWeight edges seen

private theorem getD_bool_setIfInBounds_eq (seen : Array Bool) (n : Nat) (b d : Bool)
    (hn : n < seen.size) : (seen.setIfInBounds n b).getD n d = b := by
  simp [Array.getD, Array.size_setIfInBounds, hn]

private theorem getD_bool_setIfInBounds_ne (seen : Array Bool) (n k : Nat) (b d : Bool)
    (hne : k ≠ n) : (seen.setIfInBounds n b).getD k d = seen.getD k d := by
  by_cases hk : k < seen.size
  · simp [Array.getD, Array.size_setIfInBounds, hk, Ne.symm hne]
  · simp [Array.getD, Array.size_setIfInBounds, hk]

private theorem unvisitedWeightList_set_true_not_mem (edges : Array (List Nat))
    (seen : Array Bool) (n : Nat) :
    ∀ is, n ∉ is → unvisitedWeightList edges (seen.setIfInBounds n true) is = unvisitedWeightList edges seen is
  | [], _ => rfl
  | i :: is, hnm => by
    have hne : i ≠ n := fun h => hnm (h ▸ List.mem_cons_self)
    have hni : n ∉ is := fun h => hnm (List.mem_cons_of_mem _ h)
    simp only [unvisitedWeightList, getD_bool_setIfInBounds_ne seen n i true true hne,
      unvisitedWeightList_set_true_not_mem edges seen n is hni]

private theorem unvisitedWeightList_set_true (edges : Array (List Nat))
    (seen : Array Bool) (n : Nat) (hn : n < seen.size) (hfalse : seen.getD n true = false) :
    ∀ is, is.Nodup → n ∈ is →
      unvisitedWeightList edges (seen.setIfInBounds n true) is + nodeWeight edges n =
        unvisitedWeightList edges seen is
  | [], _, hmem => by cases hmem
  | i :: is, hnd, hmem => by
    rw [List.nodup_cons] at hnd
    simp only [unvisitedWeightList]
    by_cases h : i = n
    · subst h
      rw [getD_bool_setIfInBounds_eq seen i true true hn, hfalse,
        unvisitedWeightList_set_true_not_mem edges seen i is hnd.1]
      simp only [↓reduceIte, Bool.false_eq_true]
      omega
    · have hmem' : n ∈ is := (List.mem_cons.mp hmem).resolve_left (Ne.symm h)
      rw [getD_bool_setIfInBounds_ne seen n i true true h]
      have ih := unvisitedWeightList_set_true edges seen n hn hfalse is hnd.2 hmem'
      omega

private theorem unvisitedWeight_set_true (edges : Array (List Nat))
    (seen : Array Bool) (n : Nat) (hn : n < seen.size) (hfalse : seen.getD n true = false) :
    unvisitedWeight edges (seen.setIfInBounds n true) + nodeWeight edges n =
      unvisitedWeight edges seen := by
  unfold unvisitedWeight
  rw [Array.size_setIfInBounds]
  exact unvisitedWeightList_set_true edges seen n hn hfalse (List.range seen.size)
    List.nodup_range (List.mem_range.mpr hn)

private theorem unvisitedWeightList_le_sum (edges : Array (List Nat)) (seen : Array Bool) :
    ∀ is, unvisitedWeightList edges seen is ≤ (is.map (nodeWeight edges)).sum
  | [] => Nat.le_refl 0
  | i :: is => by
    simp only [unvisitedWeightList, List.map_cons, List.sum_cons]
    have ih := unvisitedWeightList_le_sum edges seen is
    cases seen.getD i true <;> simp <;> omega

private theorem foldl_add_length_eq_sum (l : List (List Nat)) (init : Nat) :
    l.foldl (fun n all => n + all.length) init = init + (l.map List.length).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

private theorem sum_range_getD_length (edges : Array (List Nat)) :
    ((List.range edges.size).map fun i => (edges.getD i []).length).sum = edgeCount edges := by
  have hmap : (List.range edges.size).map (fun i => (edges.getD i []).length) =
      edges.toList.map List.length := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range, Array.getD]
      have hlt : i < edges.size := by simpa using hi1
      simp [hlt]
  rw [hmap]
  unfold edgeCount
  rw [← Array.foldl_toList, foldl_add_length_eq_sum]
  simp

private theorem sum_map_nodeWeight (edges : Array (List Nat)) (is : List Nat) :
    (is.map (nodeWeight edges)).sum =
      is.length + (is.map fun i => (edges.getD i []).length).sum := by
  induction is with
  | nil => simp
  | cons i rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, nodeWeight, ih]
    omega

private theorem sum_range_nodeWeight (edges : Array (List Nat)) :
    ((List.range edges.size).map (nodeWeight edges)).sum = edges.size + edgeCount edges := by
  rw [sum_map_nodeWeight, List.length_range, sum_range_getD_length]

theorem unvisitedWeight_le (edges : Array (List Nat)) (seen : Array Bool)
    (hsize : seen.size = edges.size) :
    unvisitedWeight edges seen ≤ edges.size + edgeCount edges := by
  unfold unvisitedWeight
  rw [hsize]
  exact Nat.le_trans (unvisitedWeightList_le_sum edges seen (List.range edges.size))
    (Nat.le_of_eq (sum_range_nodeWeight edges))

theorem reach_size (edges : Array (List Nat)) :
    ∀ fuel work seen, (reach edges fuel work seen).size = seen.size
  | 0, _, seen => rfl
  | _ + 1, [], seen => rfl
  | fuel + 1, n :: rest, seen => by
    simp only [reach]
    split
    · exact reach_size edges fuel rest seen
    · rw [reach_size edges fuel _ _, Array.size_setIfInBounds]

theorem reach_mono (edges : Array (List Nat)) :
    ∀ fuel work seen k, seen.getD k false = true → (reach edges fuel work seen).getD k false = true
  | 0, _, seen, _, hk => hk
  | _ + 1, [], seen, _, hk => hk
  | fuel + 1, n :: rest, seen, k, hk => by
    simp only [reach]
    split
    · exact reach_mono edges fuel rest seen k hk
    · rename_i hf
      have hn : n < seen.size := by
        cases Nat.lt_or_ge n seen.size with
        | inl hlt => exact hlt
        | inr hge =>
          have htrue : seen.getD n true = true := by
            unfold Array.getD
            exact dite_eq_right (Nat.not_lt.mpr hge)
          exact absurd htrue hf
      apply reach_mono edges fuel _ _ k
      by_cases hkn : k = n
      · subst hkn; exact getD_bool_setIfInBounds_eq seen k true false hn
      · rw [getD_bool_setIfInBounds_ne seen n k true false hkn]; exact hk

private theorem getD_true_of_getD_false_eq_false (seen : Array Bool) (n : Nat)
    (hn : n < seen.size) (h : seen.getD n true = false) : seen.getD n false = false := by
  simpa [Array.getD, hn] using h

private theorem getD_false_of_getD_true_eq_true (seen : Array Bool) (n : Nat)
    (hn : n < seen.size) (h : seen.getD n true = true) : seen.getD n false = true := by
  simpa [Array.getD, hn] using h

/-- Soundness of `reach`: every newly marked node is genuinely reachable from `src` avoiding `init`. -/
theorem reach_sound_le (edges : Array (List Nat)) (init : Array Bool) (src : Nat) :
    ∀ fuel work seen,
      seen.size = edges.size →
      (∀ k, init.getD k false = true → seen.getD k false = true) →
      (∀ k, k < edges.size → seen.getD k false = true →
        init.getD k false = true ∨ Reaches edges (fun x => init.getD x false = true) src k) →
      (∀ w ∈ work, w < edges.size →
        init.getD w false = true ∨ Reaches edges (fun x => init.getD x false = true) src w) →
      ∀ k, k < edges.size → (reach edges fuel work seen).getD k false = true →
        init.getD k false = true ∨ Reaches edges (fun x => init.getD x false = true) src k
  | 0, _, seen, _, _, hseen, _, k, hk, hres => hseen k hk hres
  | _ + 1, [], seen, _, _, hseen, _, k, hk, hres => hseen k hk hres
  | fuel + 1, n :: rest, seen, hsize, hinit_le, hseen, hwork, k, hk, hres => by
    simp only [reach] at hres
    split at hres
    · exact reach_sound_le edges init src fuel rest seen hsize hinit_le hseen
        (fun w hw => hwork w (List.mem_cons_of_mem _ hw)) k hk hres
    · rename_i hf
      have hf' : seen.getD n true = false := by
        cases h : seen.getD n true
        · rfl
        · exact False.elim (hf h)
      have hn : n < seen.size := by
        cases Nat.lt_or_ge n seen.size with
        | inl hlt => exact hlt
        | inr hge =>
          have htrue : seen.getD n true = true := by
            unfold Array.getD
            exact dite_eq_right (Nat.not_lt.mpr hge)
          rw [htrue] at hf'; cases hf'
      have hnE : n < edges.size := hsize ▸ hn
      have hnf : seen.getD n false = false := getD_true_of_getD_false_eq_false seen n hn hf'
      have hinit_nf : init.getD n false = false := by
        cases h : init.getD n false
        · rfl
        · have := hinit_le n h; rw [hnf] at this; cases this
      have hrn : Reaches edges (fun x => init.getD x false = true) src n :=
        (hwork n List.mem_cons_self hnE).resolve_left (by simp [hinit_nf])
      apply reach_sound_le edges init src fuel ((edges.getD n []) ++ rest) (seen.setIfInBounds n true)
      · rw [Array.size_setIfInBounds]; exact hsize
      · intro j hj
        by_cases hjn : j = n
        · subst hjn; exact getD_bool_setIfInBounds_eq seen j true false hn
        · rw [getD_bool_setIfInBounds_ne seen n j true false hjn]; exact hinit_le j hj
      · intro j hj hj_true
        by_cases hjn : j = n
        · subst hjn; exact Or.inr hrn
        · rw [getD_bool_setIfInBounds_ne seen n j true false hjn] at hj_true
          exact hseen j hj hj_true
      · intro w hw hwE
        cases List.mem_append.mp hw with
        | inl hwe =>
          by_cases hinit_w : init.getD w false = true
          · exact Or.inl hinit_w
          · exact Or.inr (hrn.trans (.step hnE (by simp [hinit_nf]) hwe (.refl hwE hinit_w)))
        | inr hwr => exact hwork w (List.mem_cons_of_mem _ hwr) hwE
      · exact hk
      · exact hres

/-- Completeness of `reach` with sufficient fuel: every element of `work` is visited, and
every newly visited node has all its in-bounds neighbors visited. -/
theorem reach_complete_aux (edges : Array (List Nat)) (init : Array Bool) :
    ∀ fuel work seen,
      seen.size = edges.size →
      reachFuel edges work seen ≤ fuel →
      (∀ u, u < edges.size → seen.getD u false = true → init.getD u false = false →
        ∀ v ∈ edges.getD u [], v < edges.size →
          v ∈ work ∨ seen.getD v false = true) →
      (∀ w ∈ work, w < edges.size → (reach edges fuel work seen).getD w false = true) ∧
      (∀ u, u < edges.size → (reach edges fuel work seen).getD u false = true →
        init.getD u false = false →
        ∀ v ∈ edges.getD u [], v < edges.size →
          (reach edges fuel work seen).getD v false = true)
  | fuel, [], seen, _, _, hclosed => by
    refine ⟨?_, ?_⟩
    · intro _ hw; cases hw
    · intro u hu hseen hinit v hv hvE
      cases fuel with
      | zero => exact (hclosed u hu hseen hinit v hv hvE).resolve_left (by simp)
      | succ _ => exact (hclosed u hu hseen hinit v hv hvE).resolve_left (by simp)
  | 0, _ :: _, seen, _, hfuel, _ => by
    simp [reachFuel] at hfuel
  | fuel + 1, n :: rest, seen, hsize, hfuel, hclosed => by
    simp only [reach]
    by_cases hseen_n : seen.getD n true = true
    · simp only [hseen_n, ↓reduceIte]
      have hfuel' : reachFuel edges rest seen ≤ fuel := by
        simp only [reachFuel, List.length_cons] at hfuel ⊢
        omega
      have hclosed' : ∀ u, u < edges.size → seen.getD u false = true → init.getD u false = false →
          ∀ v ∈ edges.getD u [], v < edges.size → v ∈ rest ∨ seen.getD v false = true := by
        intro u hu hsu hiu v hv hvE
        cases hclosed u hu hsu hiu v hv hvE with
        | inl hmem =>
          cases List.mem_cons.mp hmem with
          | inl heq =>
            subst heq
            exact Or.inr (getD_false_of_getD_true_eq_true seen v (hsize ▸ hvE) hseen_n)
          | inr hr => exact Or.inl hr
        | inr hs => exact Or.inr hs
      obtain ⟨hwork', hcl'⟩ := reach_complete_aux edges init fuel rest seen hsize hfuel' hclosed'
      refine ⟨?_, hcl'⟩
      intro w hw hwE
      cases List.mem_cons.mp hw with
      | inl heq =>
        subst heq
        exact reach_mono edges fuel rest seen w (getD_false_of_getD_true_eq_true seen w (hsize ▸ hwE) hseen_n)
      | inr hr => exact hwork' w hr hwE
    · have hf : seen.getD n true = false := by cases h : seen.getD n true <;> simp_all
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have hn : n < seen.size := by
        cases Nat.lt_or_ge n seen.size with
        | inl hlt => exact hlt
        | inr hge =>
          have htrue : seen.getD n true = true := by
            unfold Array.getD
            exact dite_eq_right (Nat.not_lt.mpr hge)
          rw [htrue] at hf; cases hf
      have hdec := unvisitedWeight_set_true edges seen n hn hf
      have hfuel' : reachFuel edges ((edges.getD n []) ++ rest) (seen.setIfInBounds n true) ≤ fuel := by
        simp only [reachFuel, List.length_append, List.length_cons, nodeWeight] at hfuel hdec ⊢
        omega
      have hsize' : (seen.setIfInBounds n true).size = edges.size := by
        rw [Array.size_setIfInBounds]; exact hsize
      have hclosed' : ∀ u, u < edges.size →
          (seen.setIfInBounds n true).getD u false = true → init.getD u false = false →
          ∀ v ∈ edges.getD u [], v < edges.size →
            v ∈ (edges.getD n []) ++ rest ∨ (seen.setIfInBounds n true).getD v false = true := by
        intro u hu hsu hiu v hv hvE
        by_cases hun : u = n
        · subst hun; exact Or.inl (List.mem_append_left _ hv)
        · rw [getD_bool_setIfInBounds_ne seen n u true false hun] at hsu
          cases hclosed u hu hsu hiu v hv hvE with
          | inl hmem =>
            cases List.mem_cons.mp hmem with
            | inl heq =>
              subst heq
              exact Or.inr (getD_bool_setIfInBounds_eq seen v true false hn)
            | inr hr => exact Or.inl (List.mem_append_right _ hr)
          | inr hsv =>
            by_cases hvn : v = n
            · subst hvn; exact Or.inr (getD_bool_setIfInBounds_eq seen v true false hn)
            · rw [getD_bool_setIfInBounds_ne seen n v true false hvn]
              exact Or.inr hsv
      obtain ⟨hwork', hcl'⟩ := reach_complete_aux edges init fuel ((edges.getD n []) ++ rest)
        (seen.setIfInBounds n true) hsize' hfuel' hclosed'
      refine ⟨?_, hcl'⟩
      intro w hw hwE
      cases List.mem_cons.mp hw with
      | inl heq =>
        subst heq
        exact reach_mono edges fuel _ _ w (getD_bool_setIfInBounds_eq seen w true false hn)
      | inr hr => exact hwork' w (List.mem_append_right _ hr) hwE

/-- Exact characterization of `Uniformity.reach` with the fuel bound used by `Uniformity.analyze`. -/
theorem reach_iff (edges : Array (List Nat)) (init : Array Bool) (src t fuel : Nat)
    (hsize : init.size = edges.size)
    (hfuel : edges.size + edgeCount edges + 1 ≤ fuel) :
    ((reach edges fuel [src] init).getD t false = true ∧ init.getD t false = false) ↔
      Reaches edges (fun k => init.getD k false = true) src t := by
  constructor
  · rintro ⟨hres, hinit_t⟩
    by_cases ht : t < edges.size
    · by_cases hsrc : src < edges.size
      · by_cases hinit_s : init.getD src false = true
        · have hnoop : reach edges fuel [src] init = init := by
            cases fuel with
            | zero => omega
            | succ f =>
              have hs_true : init.getD src true = true := by
                have hs' : src < init.size := hsize ▸ hsrc
                simpa [Array.getD, hs'] using hinit_s
              cases f with
              | zero => simp [reach, hs_true]
              | succ f' => simp [reach, hs_true]
          rw [hnoop, hinit_t] at hres
          cases hres
        · have h := reach_sound_le edges init src fuel [src] init hsize
            (fun _ hk => hk)
            (fun _ _ hk => Or.inl hk)
            (fun w hw hwE => by
              simp at hw; subst hw
              exact Or.inr (.refl hwE hinit_s))
            t ht hres
          exact h.resolve_left (by simp [hinit_t])
      · have hnoop : reach edges fuel [src] init = init := by
          cases fuel with
          | zero => omega
          | succ f =>
            have hs_ge : ¬ src < init.size := hsize ▸ hsrc
            cases f with
            | zero => simp [reach, Array.getD, hs_ge]
            | succ f' => simp [reach, Array.getD, hs_ge]
        rw [hnoop, hinit_t] at hres
        cases hres
    · have hsize_res : (reach edges fuel [src] init).size = edges.size := by
        rw [reach_size]; exact hsize
      have : (reach edges fuel [src] init).getD t false = false := by
        simp [Array.getD, hsize_res, ht]
      rw [this] at hres
      cases hres
  · intro hr
    have hrf : reachFuel edges [src] init ≤ fuel := by
      have hw := unvisitedWeight_le edges init hsize
      simp only [reachFuel, List.length_singleton]
      omega
    have hclosed : ∀ u, u < edges.size → init.getD u false = true → init.getD u false = false →
        ∀ v ∈ edges.getD u [], v < edges.size → v ∈ [src] ∨ init.getD v false = true :=
      fun _ _ h1 h2 => by rw [h1] at h2; cases h2
    obtain ⟨hwork, hcl⟩ := reach_complete_aux edges init fuel [src] init hsize hrf hclosed
    have hres_src : (reach edges fuel [src] init).getD src false = true :=
      hwork src List.mem_cons_self hr.src_lt
    have hwalk : ∀ u v, Reaches edges (fun k => init.getD k false = true) u v →
        (reach edges fuel [src] init).getD u false = true →
        (reach edges fuel [src] init).getD v false = true := by
      intro u v hru hsu
      induction hru with
      | refl _ _ => exact hsu
      | step hlt hna he hr' ih =>
        rename_i a b c
        have hna' : init.getD a false = false := by
          cases h : init.getD a false
          · rfl
          · exact False.elim (hna h)
        exact ih (hcl a hlt hsu hna' b he hr'.src_lt)
    refine ⟨hwalk src t hr hres_src, ?_⟩
    cases h : init.getD t false
    · rfl
    · exact False.elim (hr.not_avoid_target h)

/-- Corollary for the initial `.error` pass (empty `visited` array). -/
theorem reach_all_iff (edges : Array (List Nat)) (src t fuel : Nat)
    (hfuel : edges.size + edgeCount edges + 1 ≤ fuel) :
    (reach edges fuel [src] (Array.replicate edges.size false)).getD t false = true ↔
      ReachesAll edges src t := by
  have hrep : ∀ x, (Array.replicate edges.size false).getD x false = false := by
    intro x
    by_cases hx : x < edges.size <;> simp [Array.getD, hx]
  have hiff := reach_iff edges (Array.replicate edges.size false) src t fuel
    Array.size_replicate hfuel
  constructor
  · intro h
    have hr := hiff.mp ⟨h, hrep t⟩
    exact hr.mono_avoid (fun _ ha => False.elim ha)
  · intro hr
    exact (hiff.mpr (hr.mono_avoid (fun x ha => by rw [hrep x] at ha; cases ha))).1

/-! ## Well-formed tags and `builtinTags` soundness -/

/-- A requirement is well-formed when a non-`none` requirement carries at least one trigger. -/
def Requirement.WellFormed : Requirement → Prop
  | none => True
  | some (_, triggers) => triggers ≠ []

/-- Every requirement tag on a parameter is well-formed. -/
def ParameterTags.WellFormed (pt : ParameterTags) : Prop :=
  pt.required.WellFormed ∧ pt.contentsRequired.WellFormed

/-- Every requirement tag of a function is well-formed. -/
def Tags.WellFormed (t : Tags) : Prop :=
  t.callSite.WellFormed ∧ ∀ pt ∈ t.parameters, pt.WellFormed

theorem Tags.wellFormed_empty : ({} : Tags).WellFormed :=
  ⟨trivial, fun _ h => nomatch h⟩

/-- Key facts about `builtinTags` for barriers, `workgroupUniformLoad`, and derivatives. -/
theorem builtinTags_barrier (hasSubgroupScope : Bool) (site : Site) (name : String)
    (types : List (Option Ty))
    (hbar : name ∈ ["storageBarrier", "textureBarrier", "workgroupBarrier"]) :
    (builtinTags hasSubgroupScope .whole site name types).callSite =
      some (.error, [⟨none, site.place⟩]) := by
  simp [builtinTags, hbar]

theorem builtinTags_workgroupUniformLoad (hasSubgroupScope : Bool) (site : Site)
    (types : List (Option Ty)) :
    (builtinTags hasSubgroupScope .whole site "workgroupUniformLoad" types).callSite =
      some (.error, [⟨none, site.place⟩]) ∧
    (builtinTags hasSubgroupScope .whole site "workgroupUniformLoad" types).parameters =
      [{ required := some (.error, [⟨none, site.place⟩]) }] := by
  simp [builtinTags]

theorem builtinTags_derivative_error (hasSubgroupScope : Bool) (site : Site) (name : String)
    (types : List (Option Ty))
    (hderiv : name.startsWith "dpd" = true ∨ name.startsWith "fwidth" = true ∨
      name ∈ ["textureSample", "textureSampleBias", "textureSampleCompare"])
    (hnotBar : name ∉ ["storageBarrier", "textureBarrier", "workgroupBarrier"])
    (hnotLoad : name ≠ "workgroupUniformLoad")
    (hfilt : (site.filters.lookup .derivative_uniformity).getD .error = .error) :
    (builtinTags hasSubgroupScope .whole site name types).callSite =
      some (.error, [⟨some .derivative_uniformity, site.place⟩]) ∧
    (builtinTags hasSubgroupScope .whole site name types).returnsNonUniform = true := by
  unfold builtinTags
  simp only [hnotBar, ↓reduceIte, hnotLoad, hderiv]
  change (if (site.filters.lookup .derivative_uniformity).getD .error = .off then none
          else some ((site.filters.lookup .derivative_uniformity).getD .error,
            [(⟨some .derivative_uniformity, site.place⟩ : Trigger)])) =
          some (.error, [(⟨some .derivative_uniformity, site.place⟩ : Trigger)]) ∧ true = true
  rw [hfilt]
  simp

/-! ## Monotone graph construction and `callNode` wiring -/

/-- Monotonicity relation on graph-builder states: nodes, edges, and triggers only grow. -/
structure GraphExtends (w₁ w₂ : Walk) : Prop where
  size_le : w₁.edges.size ≤ w₂.edges.size
  edges_sub : ∀ u v, v ∈ w₁.edges.getD u [] → v ∈ w₂.edges.getD u []
  triggers_sub : ∀ t, t ∈ w₁.triggers → t ∈ w₂.triggers

theorem GraphExtends.refl (w : Walk) : GraphExtends w w :=
  ⟨Nat.le_refl _, fun _ _ h => h, fun _ h => h⟩

theorem GraphExtends.trans {w₁ w₂ w₃ : Walk}
    (h1 : GraphExtends w₁ w₂) (h2 : GraphExtends w₂ w₃) : GraphExtends w₁ w₃ :=
  ⟨Nat.le_trans h1.size_le h2.size_le,
   fun u v h => h2.edges_sub u v (h1.edges_sub u v h),
   fun t h => h2.triggers_sub t (h1.triggers_sub t h)⟩

theorem GraphExtends.reachesAll {w₁ w₂ : Walk} (he : GraphExtends w₁ w₂) {u v : Nat}
    (hr : ReachesAll w₁.edges u v) : ReachesAll w₂.edges u v :=
  ReachesAll.mono_edges he.size_le he.edges_sub hr

theorem GraphExtends.safe_anti {w₁ w₂ : Walk} (he : GraphExtends w₁ w₂) {u : Nat}
    (hs : Safe w₂.edges u) : Safe w₁.edges u :=
  fun hr => hs (he.reachesAll hr)

private theorem array_getD_lt {α : Type} (a : Array α) (i : Nat) (d : α) (h : i < a.size) :
    a.getD i d = a[i] := by
  unfold Array.getD
  exact dite_eq_left h

theorem node_extends (targets : List Nat) (w : Walk) :
    GraphExtends w ((node targets).run w).2 := by
  have heq : ((node targets).run w).2 = { w with edges := w.edges.push targets } := rfl
  rw [heq]
  refine ⟨by simp, ?_, fun _ h => h⟩
  intro u v h
  by_cases hu : u < w.edges.size
  · have hu' : u < (w.edges.push targets).size := by simp; omega
    rw [array_getD_lt _ _ _ hu] at h
    rw [array_getD_lt _ _ _ hu', Array.getElem_push_lt hu]
    exact h
  · simp [Array.getD, hu] at h

theorem node_ret (targets : List Nat) (w : Walk) :
    ((node targets).run w).1 = w.edges.size := rfl

theorem edge_extends (src tgt : Nat) (w : Walk) :
    GraphExtends w ((edge src tgt).run w).2 := by
  have heq : ((edge src tgt).run w).2 = { w with edges := w.edges.modify src (tgt :: ·) } := rfl
  rw [heq]
  refine ⟨by simp, ?_, fun _ h => h⟩
  intro u v h
  by_cases hu : u < w.edges.size
  · have hu' : u < (w.edges.modify src (tgt :: ·)).size := by simp [hu]
    rw [array_getD_lt _ _ _ hu] at h
    rw [array_getD_lt _ _ _ hu']
    by_cases hsu : u = src
    · subst hsu
      rw [Array.getElem_modify_self]
      exact List.mem_cons_of_mem _ h
    · rw [Array.getElem_modify_of_ne (Ne.symm hsu)]
      exact h
  · simp [Array.getD, hu] at h

theorem edge_mem (src tgt : Nat) (w : Walk) (hsrc : src < w.edges.size) :
    tgt ∈ ((edge src tgt).run w).2.edges.getD src [] := by
  have heq : ((edge src tgt).run w).2 = { w with edges := w.edges.modify src (tgt :: ·) } := rfl
  rw [heq]
  have hsrc' : src < (w.edges.modify src (tgt :: ·)).size := by simp [hsrc]
  rw [array_getD_lt _ _ _ hsrc', Array.getElem_modify_self]
  exact List.mem_cons_self

theorem require_extends (r : Requirement) (tgt : Nat) (w : Walk) :
    GraphExtends w ((require r tgt).run w).2 := by
  cases r with
  | none => exact GraphExtends.refl w
  | some p =>
    obtain ⟨sev, ts⟩ := p
    have heq : ((require (some (sev, ts)) tgt).run w).2 =
        { w with
          edges := w.edges.modify (required sev) (tgt :: ·)
          triggers := ts.map (sev, ·) ++ w.triggers } := rfl
    rw [heq]
    have hed := edge_extends (required sev) tgt w
    exact ⟨hed.size_le, hed.edges_sub, fun t ht => List.mem_append_right _ ht⟩

theorem require_adds_edge (sev : Severity) (ts : List Trigger) (tgt : Nat) (w : Walk)
    (hreq : required sev < w.edges.size) :
    tgt ∈ ((require (some (sev, ts)) tgt).run w).2.edges.getD (required sev) [] ∧
    ∀ t ∈ ts, (sev, t) ∈ ((require (some (sev, ts)) tgt).run w).2.triggers := by
  have heq : ((require (some (sev, ts)) tgt).run w).2 =
      { w with
        edges := w.edges.modify (required sev) (tgt :: ·)
        triggers := ts.map (sev, ·) ++ w.triggers } := rfl
  rw [heq]
  refine ⟨?_, ?_⟩
  · have hreq' : required sev < (w.edges.modify (required sev) (tgt :: ·)).size := by simp [hreq]
    rw [array_getD_lt _ _ _ hreq', Array.getElem_modify_self]
    exact List.mem_cons_self
  · intro t ht
    exact List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩)

private theorem setValue_extends (root : RootIdentifier) (n : Nat) (w : Walk) :
    GraphExtends w ((setValue root n).run w).2 := by
  have heq : ((setValue root n).run w).2 =
      { w with values := (root, n) :: w.values.filter (·.1 ≠ root) } := rfl
  rw [heq]
  exact ⟨Nat.le_refl _, fun _ _ h => h, fun _ h => h⟩

private theorem valueOf_extends (root : RootIdentifier) (w : Walk) :
    GraphExtends w ((valueOf root).run w).2 := by
  have heq : ((valueOf root).run w).2 = w := rfl
  rw [heq]
  exact GraphExtends.refl w

/-- Graph monotonicity for `callNode`'s core prelude: `result ← node [cf]`,
`require tags.callSite cf`, and optional `edge result mayBeNonUniform`. -/
theorem callNode_prelude_extends (cf : Nat) (tags : Tags) (w : Walk) :
    let (res, w₁) := (node [cf]).run w
    let w₂ := ((require tags.callSite cf).run w₁).2
    let w₃ := (if tags.returnsNonUniform then ((edge res mayBeNonUniform).run w₂).2 else w₂)
    GraphExtends w w₃ ∧
    cf ∈ w₃.edges.getD res [] ∧
    (∀ sev ts, tags.callSite = some (sev, ts) → required sev < w.edges.size →
      cf ∈ w₃.edges.getD (required sev) [] ∧ ∀ t ∈ ts, (sev, t) ∈ w₃.triggers) ∧
    (tags.returnsNonUniform = true → mayBeNonUniform ∈ w₃.edges.getD res []) := by
  dsimp only
  let w₁ := ((node [cf]).run w).2
  let res := ((node [cf]).run w).1
  let w₂ := ((require tags.callSite cf).run w₁).2
  have h1 : GraphExtends w w₁ := node_extends [cf] w
  have h2 : GraphExtends w₁ w₂ := require_extends tags.callSite cf w₁
  have h3 : GraphExtends w₂ (if tags.returnsNonUniform then ((edge res mayBeNonUniform).run w₂).2 else w₂) := by
    split
    · exact edge_extends res mayBeNonUniform w₂
    · exact GraphExtends.refl w₂
  have hres_lt1 : res < w₁.edges.size := by
    have hsize1 : w₁.edges.size = w.edges.size + 1 := by
      change (w.edges.push [cf]).size = w.edges.size + 1; simp
    have hret1 : res = w.edges.size := node_ret [cf] w
    omega
  have hres_lt2 : res < w₂.edges.size := Nat.lt_of_lt_of_le hres_lt1 h2.size_le
  have hcf_in1 : cf ∈ w₁.edges.getD res [] := by
    have hr : res = w.edges.size := node_ret [cf] w
    have hw : w₁ = { w with edges := w.edges.push [cf] } := rfl
    rw [hw, hr]
    have hlt : w.edges.size < (w.edges.push [cf]).size := by simp
    rw [array_getD_lt _ _ _ hlt, Array.getElem_push_eq]
    exact List.mem_cons_self
  refine ⟨GraphExtends.trans (GraphExtends.trans h1 h2) h3,
          h3.edges_sub _ _ (h2.edges_sub _ _ hcf_in1), ?_, ?_⟩
  · intro sev ts hcs hreq
    have hreq1 : required sev < w₁.edges.size := Nat.lt_of_lt_of_le hreq h1.size_le
    have hw2 : w₂ = ((require (some (sev, ts)) cf).run w₁).2 := by simp [w₂, hcs]
    obtain ⟨hed, htr⟩ := require_adds_edge sev ts cf w₁ hreq1
    rw [← hw2] at hed htr
    exact ⟨h3.edges_sub _ _ hed, fun t ht => h3.triggers_sub _ (htr t ht)⟩
  · intro hret
    simp only [hret, ↓reduceIte]
    exact edge_mem res mayBeNonUniform w₂ hres_lt2

/-! ## `analyze`, `diagnose`, and `checkProgram` soundness -/

/-- The exact graph state produced while analyzing function `f`. -/
def functionWalk (scope : Scope) (hasSubgroupScope : Bool) (tags : List (String × Tags))
    (Γ : Types) (f : Routine) : Walk :=
  let count := f.parameters.length
  let a : Around := {
    scope
    hasSubgroupScope
    tags
    parameters := f.parameters.map (·.type)
    inputs := f.parameters.map (inputOf scope Γ f.stage)
  }
  let values : Values := f.parameters.zipIdx.filterMap fun (p, i) => match p.type with
    | .ptr (.is .function) _ _ => some (.parameter i, contents i)
    | _ => none
  let build : Build Unit := do
    let _ ← walkAll a start (Desugar.body f)
    if ((behaviorOfAll f.body).getD []).contains .next = true then leave a else pure ()
  (StateT.run build { edges := Array.replicate (6 + 3 * count) [], values }).2

/-- One severity pass of `Uniformity.analyze`, parameterized by `fuel` so proofs keep
`reach` and `Array.replicate` abstract. -/
private def severityStep (w : Walk) (count fuel : Nat)
    (state : Tags × Array Bool × List Diagnostic) (severity : Severity) :
    Tags × Array Bool × List Diagnostic :=
  match state with
  | (tags, visited, found) =>
    let seen := reach w.edges fuel [required severity] visited
    let isIn (n : Nat) : Bool := seen.getD n false && !visited.getD n false
    let triggers := ((w.triggers.filter (·.1 = severity)).map (·.2)).eraseDups
    let interior : Array Bool := seen.mapIdx fun n isSeen => isSeen && decide (n ≥ 6 + 3 * count)
    if isIn mayBeNonUniform = true then
      (tags, interior, found ++ triggers.map (⟨severity, ·⟩))
    else
      let requirement : Requirement := some (severity, triggers)
      let parameters := tags.parameters.zipIdx.map fun x =>
        match x with
        | (t, i) =>
          { t with
            required := if t.required.isNone = true ∧ isIn (parameter i) = true then requirement else t.required
            contentsRequired := if t.contentsRequired.isNone = true ∧ isIn (contents i) = true then requirement else t.contentsRequired }
      ({ tags with callSite := if tags.callSite.isNone = true ∧ isIn start = true then requirement else tags.callSite, parameters }, interior, found)

/-- The exact severity-pass computation of `Uniformity.analyze` given a built graph `w` and
parameter count `count`. Exposing `w` lets soundness theorems reason directly about reachability,
triggers, and tags inside `w`. -/
def analyzePass (count : Nat) (w : Walk) : Tags × List Diagnostic :=
  let fuel := w.edges.size + edgeCount w.edges + 1
  let nothing := Array.replicate w.edges.size false
  match [Severity.error, .warning, .info].foldl (severityStep w count fuel)
      ({ parameters := List.replicate count {} }, nothing, []) with
  | (tags, _, diagnostics) =>
    let fromReturn := reach w.edges fuel [returned] nothing
    let parameters := tags.parameters.zipIdx.map fun x =>
      match x with
      | (t, i) =>
        let after := reach w.edges fuel [returnedContents i] nothing
        { t with
          affectsReturn := fromReturn.getD (parameter i) false
          contentsAffectReturn := fromReturn.getD (contents i) false
          mayBeNonUniform := after.getD mayBeNonUniform false
          isWrittenInFlow := after.getD start false
          sources := (List.range count).flatMap fun j =>
            (if after.getD (parameter j) false then [(j, false)] else []) ++
              if after.getD (contents j) false then [(j, true)] else [] }
    ({ tags with returnsNonUniform := fromReturn.getD mayBeNonUniform false, parameters }, diagnostics)

attribute [local irreducible] reach walkAll leave List.eraseDups Array.replicate Array.mapIdx required mayBeNonUniform in
/-- `analyze` is that pass over the graph that it builds, so that what is proved of `analyzePass` is true of what runs. -/
theorem analyze_eq (scope : Scope) (hasSubgroupScope : Bool) (tags : List (String × Tags)) (Γ : Types) (f : Routine) :
    analyze scope hasSubgroupScope tags Γ f = analyzePass f.parameters.length (functionWalk scope hasSubgroupScope tags Γ f) := by
  unfold analyze analyzePass functionWalk edgeCount
  rfl

private theorem analyzePass_snd (count : Nat) (w : Walk) :
    (analyzePass count w).2 =
      ([Severity.error, .warning, .info].foldl
        (severityStep w count (w.edges.size + edgeCount w.edges + 1))
        ({ parameters := List.replicate count {} },
         Array.replicate w.edges.size false, [])).2.2 := by
  unfold analyzePass
  dsimp only

private theorem analyzePass_callSite (count : Nat) (w : Walk) :
    (analyzePass count w).1.callSite =
      ([Severity.error, .warning, .info].foldl
        (severityStep w count (w.edges.size + edgeCount w.edges + 1))
        ({ parameters := List.replicate count {} },
         Array.replicate w.edges.size false, [])).1.callSite := by
  unfold analyzePass
  dsimp only

private theorem severityFold_preserves_diag (w : Walk) (count fuel : Nat)
    (tags : Tags) (visited : Array Bool) (found : List Diagnostic) (sevs : List Severity) :
    ∀ d ∈ found, d ∈ (sevs.foldl (severityStep w count fuel) (tags, visited, found)).2.2 := by
  induction sevs generalizing tags visited found with
  | nil => intro d hd; exact hd
  | cons sev rest ih =>
    intro d hd
    simp only [List.foldl_cons, severityStep]
    split
    · exact ih _ _ _ d (List.mem_append_left _ hd)
    · exact ih _ _ _ d hd

private theorem severityFold_preserves_callSite (w : Walk) (count fuel : Nat)
    (tags : Tags) (visited : Array Bool) (found : List Diagnostic) (sevs : List Severity)
    (r : Severity × List Trigger) (h : tags.callSite = some r) :
    (sevs.foldl (severityStep w count fuel) (tags, visited, found)).1.callSite = some r := by
  induction sevs generalizing tags visited found with
  | nil => exact h
  | cons sev rest ih =>
    simp only [List.foldl_cons, severityStep]
    split
    · exact ih _ _ _ h
    · exact ih _ _ _ (by simp [h])

private theorem severityFold_no_new_error_callSite (w : Walk) (count fuel : Nat)
    (tags : Tags) (visited : Array Bool) (found : List Diagnostic) (sevs : List Severity)
    (hnone : tags.callSite = none) (hne : ∀ s ∈ sevs, s ≠ .error) (ts : List Trigger) :
    (sevs.foldl (severityStep w count fuel) (tags, visited, found)).1.callSite ≠ some (.error, ts) := by
  induction sevs generalizing tags visited found with
  | nil => simp [hnone]
  | cons sev rest ih =>
    simp only [List.foldl_cons, severityStep]
    have hsev_ne : sev ≠ .error := hne sev List.mem_cons_self
    have hrest_ne : ∀ s ∈ rest, s ≠ .error := fun s hs => hne s (List.mem_cons_of_mem _ hs)
    split
    · exact ih _ _ _ hnone hrest_ne
    · simp only [hnone, Option.isNone_none]
      split
      · intro heq
        have hkeep := severityFold_preserves_callSite w count fuel
          ({ tags with
              callSite := some (sev, ((w.triggers.filter (·.1 = sev)).map (·.2)).eraseDups)
              parameters := tags.parameters.zipIdx.map fun x =>
                match x with
                | (t, i) =>
                  { t with
                    required := if t.required.isNone = true ∧
                        ((reach w.edges fuel [required sev] visited).getD (parameter i) false &&
                          !visited.getD (parameter i) false) = true then
                      some (sev, ((w.triggers.filter (·.1 = sev)).map (·.2)).eraseDups) else t.required
                    contentsRequired := if t.contentsRequired.isNone = true ∧
                        ((reach w.edges fuel [required sev] visited).getD (contents i) false &&
                          !visited.getD (contents i) false) = true then
                      some (sev, ((w.triggers.filter (·.1 = sev)).map (·.2)).eraseDups) else t.contentsRequired } })
          (Array.mapIdx (fun n isSeen => isSeen && decide (n ≥ 6 + 3 * count))
            (reach w.edges fuel [required sev] visited))
          found rest
          (sev, ((w.triggers.filter (·.1 = sev)).map (·.2)).eraseDups) rfl
        rw [hkeep] at heq
        exact hsev_ne (Prod.mk.inj (Option.some.inj heq)).1
      · exact ih _ _ _ (by simp) hrest_ne

/-- Core theorem for `analyzePass`: if `mayBeNonUniform` is reachable from `required .error`
and the graph holds at least one `.error` trigger, `analyzePass` emits an `.error` diagnostic. -/
theorem analyzePass_emits_error_of_reaches (count : Nat) (w : Walk)
    (hr : ReachesAll w.edges (required .error) mayBeNonUniform)
    (htrig : ∃ t, (.error, t) ∈ w.triggers) :
    ∃ d ∈ (analyzePass count w).2, d.severity = .error := by
  rw [analyzePass_snd]
  generalize hfuel : w.edges.size + edgeCount w.edges + 1 = fuel
  generalize hrep : Array.replicate w.edges.size false = nothing
  obtain ⟨t, ht⟩ := htrig
  have hmem_t : t ∈ ((w.triggers.filter (·.1 = .error)).map (·.2)).eraseDups := by
    rw [List.mem_eraseDups]
    exact List.mem_map.mpr ⟨(.error, t), List.mem_filter.mpr ⟨ht, by simp⟩, rfl⟩
  have hreach_true : (reach w.edges fuel [required .error] nothing).getD mayBeNonUniform false = true := by
    rw [← hrep]
    exact (reach_all_iff w.edges (required .error) mayBeNonUniform fuel (by omega)).mpr hr
  have hrep_false : nothing.getD mayBeNonUniform false = false := by
    rw [← hrep]
    cases Nat.lt_or_ge mayBeNonUniform w.edges.size with
    | inl h => simp [Array.getD, h]
    | inr h =>
      unfold Array.getD
      have h' : ¬ mayBeNonUniform < (Array.replicate w.edges.size false).size := by simp; omega
      exact dite_eq_right h'
  refine ⟨⟨.error, t⟩, ?_, rfl⟩
  rw [List.foldl_cons]
  have hstep1 :
      severityStep w count fuel ({ parameters := List.replicate count {} }, nothing, []) .error =
      ({ parameters := List.replicate count {} },
       Array.mapIdx (fun n isSeen => isSeen && decide (n ≥ 6 + 3 * count))
         (reach w.edges fuel [required .error] nothing),
       [] ++ ((w.triggers.filter (·.1 = .error)).map (·.2)).eraseDups.map (⟨.error, ·⟩)) := by
    unfold severityStep
    simp only [hreach_true, hrep_false, Bool.not_false, Bool.and_self, ↓reduceIte]
  rw [hstep1]
  apply severityFold_preserves_diag
  simp only [List.nil_append]
  exact List.mem_map.mpr ⟨t, hmem_t, rfl⟩

/-- If `analyzePass` emits no `.error` diagnostic and `w` has at least one `.error` trigger,
then `required .error` is safe (cannot reach `mayBeNonUniform`). -/
theorem analyzePass_error_safe (count : Nat) (w : Walk)
    (hno : ∀ d ∈ (analyzePass count w).2, d.severity ≠ .error)
    (htrig : ∃ t, (.error, t) ∈ w.triggers) :
    Safe w.edges (required .error) :=
  fun hr =>
    let ⟨d, hd, hsev⟩ := analyzePass_emits_error_of_reaches count w hr htrig
    hno d hd hsev

/-- Whenever `analyzePass` sets `callSite = some (.error, _)`, the entry control flow node
`start` is `Safe` in `w`. -/
theorem analyzePass_callSite_error_safe (count : Nat) (w : Walk) (ts : List Trigger)
    (hcs : (analyzePass count w).1.callSite = some (.error, ts)) :
    Safe w.edges start := by
  rw [analyzePass_callSite] at hcs
  generalize hfuel : w.edges.size + edgeCount w.edges + 1 = fuel at hcs
  generalize hrep : Array.replicate w.edges.size false = nothing at hcs
  intro hr_start
  rw [List.foldl_cons] at hcs
  have hrep_m : nothing.getD mayBeNonUniform false = false := by
    rw [← hrep]
    cases Nat.lt_or_ge mayBeNonUniform w.edges.size with
    | inl h => simp [Array.getD, h]
    | inr h =>
      unfold Array.getD
      have h' : ¬ mayBeNonUniform < (Array.replicate w.edges.size false).size := by simp; omega
      exact dite_eq_right h'
  have hrep_s : nothing.getD start false = false := by
    rw [← hrep]
    cases Nat.lt_or_ge start w.edges.size with
    | inl h => simp [Array.getD, h]
    | inr h =>
      unfold Array.getD
      have h' : ¬ start < (Array.replicate w.edges.size false).size := by simp; omega
      exact dite_eq_right h'
  cases hm : (reach w.edges fuel [required .error] nothing).getD mayBeNonUniform false with
  | true =>
    have hstep1 :
        severityStep w count fuel ({ parameters := List.replicate count {} }, nothing, []) .error =
        ({ parameters := List.replicate count {} },
         Array.mapIdx (fun n isSeen => isSeen && decide (n ≥ 6 + 3 * count))
           (reach w.edges fuel [required .error] nothing),
         [] ++ ((w.triggers.filter (·.1 = .error)).map (·.2)).eraseDups.map (⟨.error, ·⟩)) := by
      unfold severityStep
      simp only [hm, hrep_m, Bool.not_false, Bool.and_self, ↓reduceIte]
    rw [hstep1] at hcs
    exact severityFold_no_new_error_callSite w count fuel _ _ _
      [.warning, .info] rfl (by simp) ts hcs
  | false =>
    cases hs : (reach w.edges fuel [required .error] nothing).getD start false with
    | true =>
      have hr_req_start : ReachesAll w.edges (required .error) start :=
        (reach_all_iff w.edges (required .error) start fuel (by omega)).mp (by rwa [hrep])
      have hr_req_m : ReachesAll w.edges (required .error) mayBeNonUniform :=
        hr_req_start.trans hr_start
      have := (reach_all_iff w.edges (required .error) mayBeNonUniform fuel (by omega)).mpr hr_req_m
      rw [hrep, hm] at this
      cases this
    | false =>
      have hstep1 :
          severityStep w count fuel ({ parameters := List.replicate count {} }, nothing, []) .error =
          ({ callSite := none,
             parameters := (List.replicate count ({} : ParameterTags)).zipIdx.map fun x =>
               match x with
               | (t, i) =>
                 { t with
                   required := if t.required.isNone = true ∧
                       ((reach w.edges fuel [required .error] nothing).getD (parameter i) false &&
                         !nothing.getD (parameter i) false) = true then
                     some (.error, ((w.triggers.filter (·.1 = .error)).map (·.2)).eraseDups) else t.required
                   contentsRequired := if t.contentsRequired.isNone = true ∧
                       ((reach w.edges fuel [required .error] nothing).getD (contents i) false &&
                         !nothing.getD (contents i) false) = true then
                     some (.error, ((w.triggers.filter (·.1 = .error)).map (·.2)).eraseDups) else t.contentsRequired } },
           Array.mapIdx (fun n isSeen => isSeen && decide (n ≥ 6 + 3 * count))
             (reach w.edges fuel [required .error] nothing),
           []) := by
        unfold severityStep
        simp [hm, hrep_m, hs, hrep_s]
      rw [hstep1] at hcs
      exact severityFold_no_new_error_callSite w count fuel _ _ _
        [.warning, .info] rfl (by simp) ts hcs

/-- Where the pass finds no error, and what has to be uniform leads to the first node of the function, the tags say so to its callers. -/
theorem analyzePass_callSite_of_reaches (count : Nat) (w : Walk) {t : Trigger} (hno : ∀ d ∈ (analyzePass count w).2, d.severity ≠ .error)
    (there : (.error, t) ∈ w.triggers) (reaches : ReachesAll w.edges (required .error) start) :
    ∃ ts, ts ≠ [] ∧ (analyzePass count w).1.callSite = some (.error, ts) := by
  have safe := analyzePass_error_safe count w hno ⟨t, there⟩
  rw [analyzePass_callSite]
  generalize hfuel : w.edges.size + edgeCount w.edges + 1 = fuel
  generalize hrep : Array.replicate w.edges.size false = nothing
  have hnone : ∀ n, nothing.getD n false = false := by
    intro n
    rw [← hrep]
    by_cases h : n < w.edges.size <;> simp [Array.getD, h]
  have hm : (reach w.edges fuel [required .error] nothing).getD mayBeNonUniform false = false := by
    cases h : (reach w.edges fuel [required .error] nothing).getD mayBeNonUniform false with
    | false => rfl
    | true => exact absurd ((reach_all_iff w.edges (required .error) mayBeNonUniform fuel (by omega)).mp (by rwa [hrep])) safe
  have hs : (reach w.edges fuel [required .error] nothing).getD start false = true := by
    rw [← hrep]
    exact (reach_all_iff w.edges (required .error) start fuel (by omega)).mpr reaches
  have mem : t ∈ ((w.triggers.filter (·.1 = .error)).map (·.2)).eraseDups := by
    rw [List.mem_eraseDups]
    exact List.mem_map.mpr ⟨(.error, t), List.mem_filter.mpr ⟨there, by simp⟩, rfl⟩
  refine ⟨((w.triggers.filter (·.1 = .error)).map (·.2)).eraseDups, List.ne_nil_of_mem mem, ?_⟩
  rw [List.foldl_cons]
  have first : (severityStep w count fuel ({ parameters := List.replicate count {} }, nothing, []) .error).1.callSite =
      some (.error, ((w.triggers.filter (·.1 = .error)).map (·.2)).eraseDups) := by
    unfold severityStep
    simp [hm, hnone, hs]
  generalize severityStep w count fuel ({ parameters := List.replicate count {} }, nothing, []) .error = after at first ⊢
  obtain ⟨tags, visited, found⟩ := after
  exact severityFold_preserves_callSite w count fuel tags visited found _ _ first

/-- The same for what is equal to the pass, with what its nodes keep to. -/
theorem uniform_graphs_of_pass (count : Nat) (w : Walk) (own : Tags × List Diagnostic) (same : own = analyzePass count w) (none : ∀ d ∈ own.2, d.severity ≠ .error) {t : Trigger}
    (there : (.error, t) ∈ w.triggers) (safe : ∀ target ∈ w.edges.getD (required .error) [], Safe w.edges target) :
    (∀ target ∈ w.edges.getD (required .error) [], Safe w.edges target) ∧
      (ReachesAll w.edges (required .error) start → ∃ ts, ts ≠ [] ∧ own.1.callSite = some (.error, ts)) := by
  rw [same] at none ⊢
  exact ⟨safe, analyzePass_callSite_of_reaches count w none there⟩

/-- Call-site safety for any `.error`-tagged call with nonempty triggers wired via `callNode`'s prelude. -/
theorem callNode_error_call_safe (count : Nat) (w₀ w : Walk) (cf : Nat) (ctags : Tags)
    (ts : List Trigger) (hno : ∀ d ∈ (analyzePass count w).2, d.severity ≠ .error)
    (hreq : required .error < w₀.edges.size)
    (hcs : ctags.callSite = some (.error, ts)) (hne : ts ≠ [])
    (hext : GraphExtends
      (let (r, w₁) := (node [cf]).run w₀
       let w₂ := ((require ctags.callSite cf).run w₁).2
       if ctags.returnsNonUniform then ((edge r mayBeNonUniform).run w₂).2 else w₂) w) :
    Safe w.edges cf := by
  have ⟨_, _, hwire, _⟩ := callNode_prelude_extends cf ctags w₀
  obtain ⟨hcf_edge, htr_sub⟩ := hwire .error ts hcs hreq
  cases ts with
  | nil => exact False.elim (hne rfl)
  | cons t rest =>
    have ht_in_w : (.error, t) ∈ w.triggers :=
      hext.triggers_sub _ (htr_sub t List.mem_cons_self)
    have hcf_in_w : cf ∈ w.edges.getD (required .error) [] :=
      hext.edges_sub _ _ hcf_edge
    have hsafe_req := analyzePass_error_safe count w hno ⟨t, ht_in_w⟩
    have hlt : required .error < w.edges.size :=
      Nat.lt_of_lt_of_le hreq (Nat.le_trans (callNode_prelude_extends cf ctags w₀).1.size_le hext.size_le)
    exact safe_of_edge hlt hcf_in_w hsafe_req

/-- Barrier soundness: any `storageBarrier`, `textureBarrier`, or `workgroupBarrier` call at
`.whole` scope whose call site is wired into a passing uniformity graph `w` has a `Safe` control-flow node. -/
theorem barrier_call_safe (count : Nat) (hasSubgroupScope : Bool) (site : Site) (name : String)
    (types : List (Option Ty)) (w₀ w : Walk) (cf : Nat)
    (hbar : name ∈ ["storageBarrier", "textureBarrier", "workgroupBarrier"])
    (hno : ∀ d ∈ (analyzePass count w).2, d.severity ≠ .error)
    (hreq : required .error < w₀.edges.size)
    (hext : GraphExtends
      (let ctags := builtinTags hasSubgroupScope .whole site name types
       let (r, w₁) := (node [cf]).run w₀
       let w₂ := ((require ctags.callSite cf).run w₁).2
       if ctags.returnsNonUniform then ((edge r mayBeNonUniform).run w₂).2 else w₂) w) :
    Safe w.edges cf :=
  callNode_error_call_safe count w₀ w cf (builtinTags hasSubgroupScope .whole site name types)
    [⟨none, site.place⟩] hno hreq (builtinTags_barrier hasSubgroupScope site name types hbar)
    (by simp) hext

/-- `workgroupUniformLoad` soundness: its control-flow node is `Safe` whenever the call site is
wired into a passing uniformity graph `w` at `.whole` scope. -/
theorem workgroupUniformLoad_call_safe (count : Nat) (hasSubgroupScope : Bool) (site : Site)
    (types : List (Option Ty)) (w₀ w : Walk) (cf : Nat)
    (hno : ∀ d ∈ (analyzePass count w).2, d.severity ≠ .error)
    (hreq : required .error < w₀.edges.size)
    (hext : GraphExtends
      (let ctags := builtinTags hasSubgroupScope .whole site "workgroupUniformLoad" types
       let (r, w₁) := (node [cf]).run w₀
       let w₂ := ((require ctags.callSite cf).run w₁).2
       if ctags.returnsNonUniform then ((edge r mayBeNonUniform).run w₂).2 else w₂) w) :
    Safe w.edges cf :=
  callNode_error_call_safe count w₀ w cf
    (builtinTags hasSubgroupScope .whole site "workgroupUniformLoad" types)
    [⟨none, site.place⟩] hno hreq (builtinTags_workgroupUniformLoad hasSubgroupScope site types).1
    (by simp) hext

/-- Derivative soundness: any error-severity derivative (`dpd*`, `fwidth*`, `textureSample`,
`textureSampleBias`, `textureSampleCompare`) at `.whole` scope wired into a passing uniformity
graph `w` has a `Safe` control-flow node, AND its result node reaches `mayBeNonUniform` (so is not `Safe`). -/
theorem derivative_error_call_safe (count : Nat) (hasSubgroupScope : Bool) (site : Site)
    (name : String) (types : List (Option Ty)) (w₀ w : Walk) (cf : Nat)
    (hderiv : name.startsWith "dpd" = true ∨ name.startsWith "fwidth" = true ∨
      name ∈ ["textureSample", "textureSampleBias", "textureSampleCompare"])
    (hnotBar : name ∉ ["storageBarrier", "textureBarrier", "workgroupBarrier"])
    (hnotLoad : name ≠ "workgroupUniformLoad")
    (hfilt : (site.filters.lookup .derivative_uniformity).getD .error = .error)
    (hno : ∀ d ∈ (analyzePass count w).2, d.severity ≠ .error)
    (hreq : required .error < w₀.edges.size)
    (hmem : mayBeNonUniform < w.edges.size)
    (hext : GraphExtends
      (let ctags := builtinTags hasSubgroupScope .whole site name types
       let (r, w₁) := (node [cf]).run w₀
       let w₂ := ((require ctags.callSite cf).run w₁).2
       if ctags.returnsNonUniform then ((edge r mayBeNonUniform).run w₂).2 else w₂) w) :
    Safe w.edges cf ∧ ¬ Safe w.edges ((node [cf]).run w₀).1 := by
  let ctags := builtinTags hasSubgroupScope .whole site name types
  obtain ⟨hcs, hret⟩ := builtinTags_derivative_error hasSubgroupScope site name types hderiv hnotBar hnotLoad hfilt
  refine ⟨callNode_error_call_safe count w₀ w cf ctags
    [⟨some .derivative_uniformity, site.place⟩] hno hreq hcs (by simp) hext, ?_⟩
  have ⟨hpre, _, _, hnonunif⟩ := callNode_prelude_extends cf ctags w₀
  have hres_lt : ((node [cf]).run w₀).1 < w.edges.size := by
    have hr : ((node [cf]).run w₀).1 = w₀.edges.size := node_ret [cf] w₀
    have hlt1 : w₀.edges.size < ((node [cf]).run w₀).2.edges.size := by
      change w₀.edges.size < (w₀.edges.push [cf]).size; simp
    have hstep2 := (require_extends ctags.callSite cf ((node [cf]).run w₀).2).size_le
    have hstep3 : ((require ctags.callSite cf).run ((node [cf]).run w₀).2).2.edges.size ≤
        (if ctags.returnsNonUniform then
          ((edge ((node [cf]).run w₀).1 mayBeNonUniform).run ((require ctags.callSite cf).run ((node [cf]).run w₀).2).2).2
         else ((require ctags.callSite cf).run ((node [cf]).run w₀).2).2).edges.size := by
      rw [ite_eq_left hret]
      exact (edge_extends _ _ _).size_le
    exact Nat.lt_of_lt_of_le (hr ▸ hlt1) (Nat.le_trans hstep2 (Nat.le_trans hstep3 hext.size_le))
  exact not_safe_of_edge_nonUniform hres_lt hmem (hext.edges_sub _ _ (hnonunif hret))

private theorem except_bind_ok_iff {ε α β : Type} (x : Except ε α) (f : α → Except ε β) (b : β) :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [Bind.bind, Except.bind]

/-- If `checkProgram p = .ok ds`, then `ds = Uniformity.diagnose p` and no diagnostic in `ds`
has `.error` severity. -/
theorem checkProgram_ok_no_error {p : Program} {ds : List Diagnostic}
    (hok : checkProgram p = .ok ds) :
    ds = Uniformity.diagnose p ∧ ∀ d ∈ ds, d.severity ≠ .error := by
  unfold checkProgram at hok
  simp only [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at hok
  split at hok
  · cases hok
  split at hok
  · cases hok
  split at hok
  · split at hok
    · cases hok
    split at hok
    · cases hok
    split at hok
    · cases hok
    split at hok
    · cases hok
    · rename_i hfind
      simp only [Except.ok.injEq] at hok
      subst hok
      refine ⟨rfl, ?_⟩
      intro d hd hsev
      cases hf : (Uniformity.diagnose p).find? (·.severity = .error) with
      | some d' => exact hfind d' hf
      | none =>
        have := List.find?_eq_none.mp hf d hd
        simp [hsev] at this
  · split at hok
    · cases hok
    split at hok
    · cases hok
    split at hok
    · cases hok
    · rename_i hfind
      simp only [Except.ok.injEq] at hok
      subst hok
      refine ⟨rfl, ?_⟩
      intro d hd hsev
      cases hf : (Uniformity.diagnose p).find? (·.severity = .error) with
      | some d' => exact hfind d' hf
      | none =>
        have := List.find?_eq_none.mp hf d hd
        simp [hsev] at this

/-- One bottom-up step of `Uniformity.diagnose`. -/
def diagnoseStep (scope : Scope) (hasSubgroupScope : Bool) (Γ : Types)
    (st : List (String × Tags) × List Diagnostic) (f : Routine) :
    List (String × Tags) × List Diagnostic :=
  match st with
  | (tags, found) =>
    match analyze scope hasSubgroupScope tags Γ f with
    | (own, more) => ((f.name, own) :: tags, found ++ more)

private theorem diagnose_eq (p : Program) :
    Uniformity.diagnose p =
      let hasSubgroupScope := p.types.features.supported.contains .subgroup_uniformity
      let of (scope : Scope) := (p.functions.foldl (diagnoseStep scope hasSubgroupScope p.types) ([], [])).2
      (of .whole ++ if hasSubgroupScope = true then of .subgroup else []).eraseDups := by
  unfold Uniformity.diagnose diagnoseStep
  rfl

private theorem foldl_diagnoseStep_mono (scope : Scope) (hasSubgroupScope : Bool) (Γ : Types) :
    ∀ (gs : List Routine) (st : List (String × Tags) × List Diagnostic) (d : Diagnostic),
      d ∈ st.2 → d ∈ (gs.foldl (diagnoseStep scope hasSubgroupScope Γ) st).2
  | [], _, _, hd => hd
  | g :: rest, (tags, found), d, hd => by
    simp only [List.foldl_cons, diagnoseStep]
    cases h : analyze scope hasSubgroupScope tags Γ g with
    | mk own more =>
      exact foldl_diagnoseStep_mono scope hasSubgroupScope Γ rest _ d (List.mem_append_left _ hd)

private theorem diagnoseStep_mem (scope : Scope) (hasSubgroupScope : Bool) (Γ : Types)
    (st : List (String × Tags) × List Diagnostic) (f : Routine) (d : Diagnostic)
    (hd : d ∈ (analyze scope hasSubgroupScope st.1 Γ f).2) :
    d ∈ (diagnoseStep scope hasSubgroupScope Γ st f).2 := by
  cases st with
  | mk tags found =>
    unfold diagnoseStep
    dsimp only
    cases h : analyze scope hasSubgroupScope tags Γ f with
    | mk own more =>
      rw [h] at hd
      dsimp only
      exact List.mem_append_right found hd

/-- Every function analyzed at `.whole` scope (or `.subgroup` scope when supported) in `diagnose`
has its diagnostics included in `Uniformity.diagnose p`. -/
theorem diagnose_mem_of_split {p : Program} {scope : Scope}
    (hscope : scope = .whole ∨ (scope = .subgroup ∧ p.types.features.supported.contains .subgroup_uniformity = true))
    {pre suf : List Routine} {f : Routine} (hsplit : p.functions = pre ++ f :: suf) :
    let hasSubgroupScope := p.types.features.supported.contains .subgroup_uniformity
    let before := pre.foldl (diagnoseStep scope hasSubgroupScope p.types) ([], [])
    ∀ d ∈ (analyze scope hasSubgroupScope before.1 p.types f).2,
      d ∈ Uniformity.diagnose p := by
  intro hasSubgroupScope before d hd
  have hmem : d ∈ (p.functions.foldl (diagnoseStep scope hasSubgroupScope p.types) ([], [])).2 := by
    rw [hsplit, List.foldl_append, List.foldl_cons]
    exact foldl_diagnoseStep_mono scope hasSubgroupScope p.types suf _ d
      (diagnoseStep_mem scope hasSubgroupScope p.types before f d hd)
  rw [diagnose_eq, List.mem_eraseDups]
  dsimp only
  rcases hscope with rfl | ⟨rfl, hsub⟩
  · exact List.mem_append_left _ hmem
  · rw [ite_eq_left hsub]
    exact List.mem_append_right _ hmem

end Shaders.Wgsl.Uniformity

namespace Shaders

open Shaders.Wgsl Shaders.Wgsl.Uniformity

/-- spec 067 FR16: a WGSL program that passes `checkProgram` satisfies uniformity soundness:
1. No uniformity diagnostic has `.error` severity, and `ds = Uniformity.diagnose p`.
2. For every checked scope (`.whole`, and `.subgroup` when `subgroup_uniformity` is supported) and
   every function `f` in `p.functions` analyzed bottom-up in `diagnose` with its accumulated tag
   table, `Uniformity.analyze` emits no `.error` diagnostic for `f`.
3. For any function uniformity graph `w` and parameter count `count` whose severity pass
   `analyzePass count w` emits no `.error` diagnostic:
   - whenever `w` records an `.error` trigger, `Safe w.edges (required .error)` holds (i.e.,
     `mayBeNonUniform` is unreachable from `required .error`), and every node `target` with an
     edge from `required .error` satisfies `Safe w.edges target`;
   - if `(analyzePass count w).1.callSite = some (.error, _)`, then `Safe w.edges start` (the
     function's entry node is safe);
   - every barrier (`storageBarrier`, `textureBarrier`, `workgroupBarrier`),
     `workgroupUniformLoad`, error-severity derivative (`dpd*`, `fwidth*`, `textureSample`,
     `textureSampleBias`, `textureSampleCompare`), or `.error`-tagged call with nonempty triggers
     wired via `callNode`'s prelude into `w` at `.whole` scope has a `Safe` control-flow node `cf`
     (and each derivative result node reaches `mayBeNonUniform`, so is not `Safe`);
   - `Safe w.edges` is the greatest consistent uniformity assignment on `w.edges` whenever
     `mayBeNonUniform < w.edges.size`. -/
theorem uniformity_analysis_sound (p : Program) (ds : List Diagnostic) (hok : checkProgram p = .ok ds) :
    ds = Uniformity.diagnose p ∧
    (∀ d ∈ ds, d.severity ≠ .error) ∧
    (∀ (scope : Uniformity.Scope),
      (scope = .whole ∨ (scope = .subgroup ∧ p.types.features.supported.contains .subgroup_uniformity = true)) →
      ∀ (pre suf : List Routine) (f : Routine),
        p.functions = pre ++ f :: suf →
        let hasSubgroupScope := p.types.features.supported.contains .subgroup_uniformity
        let before := pre.foldl (diagnoseStep scope hasSubgroupScope p.types) ([], [])
        ∀ d ∈ (analyze scope hasSubgroupScope before.1 p.types f).2, d.severity ≠ .error) ∧
    (∀ (count : Nat) (w : Walk),
      (∀ d ∈ (analyzePass count w).2, d.severity ≠ .error) →
      ((∃ t, (.error, t) ∈ w.triggers) →
        Safe w.edges (required .error) ∧
        ∀ target ∈ w.edges.getD (required .error) [], Safe w.edges target) ∧
      (∀ ts, (analyzePass count w).1.callSite = some (.error, ts) → Safe w.edges start) ∧
      (∀ (w₀ : Walk) (cf : Nat) (ctags : Tags) (ts : List Trigger),
        required .error < w₀.edges.size →
        ctags.callSite = some (.error, ts) →
        ts ≠ [] →
        GraphExtends
          (let (r, w₁) := (node [cf]).run w₀
           let w₂ := ((require ctags.callSite cf).run w₁).2
           if ctags.returnsNonUniform then ((edge r mayBeNonUniform).run w₂).2 else w₂)
          w →
        Safe w.edges cf) ∧
      (∀ (hasSubgroupScope : Bool) (site : Site) (name : String) (types : List (Option Ty))
          (w₀ : Walk) (cf : Nat),
        name ∈ ["storageBarrier", "textureBarrier", "workgroupBarrier"] ∨
          name = "workgroupUniformLoad" ∨
          ((name.startsWith "dpd" = true ∨ name.startsWith "fwidth" = true ∨
            name ∈ ["textureSample", "textureSampleBias", "textureSampleCompare"]) ∧
            (site.filters.lookup .derivative_uniformity).getD .error = .error) →
        required .error < w₀.edges.size →
        GraphExtends
          (let ctags := builtinTags hasSubgroupScope .whole site name types
           let (r, w₁) := (node [cf]).run w₀
           let w₂ := ((require ctags.callSite cf).run w₁).2
           if ctags.returnsNonUniform then ((edge r mayBeNonUniform).run w₂).2 else w₂)
          w →
        Safe w.edges cf) ∧
      (mayBeNonUniform < w.edges.size →
        Consistent w.edges (Safe w.edges) ∧
        ∀ isUniform, Consistent w.edges isUniform → ∀ u, isUniform u → Safe w.edges u)) := by
  obtain ⟨hds, hno_ds⟩ := checkProgram_ok_no_error hok
  refine ⟨hds, hno_ds, ?_, ?_⟩
  · intro scope hscope pre suf f hsplit hasSubgroupScope before d hd
    have hmem : d ∈ Uniformity.diagnose p :=
      diagnose_mem_of_split hscope hsplit d hd
    exact hno_ds d (hds ▸ hmem)
  · intro count w hno
    refine ⟨?_, ?_, ?_, ?_, fun hm => safe_greatest hm⟩
    · intro htrig
      have hsafe_req : Safe w.edges (required .error) :=
        analyzePass_error_safe count w hno htrig
      refine ⟨hsafe_req, ?_⟩
      intro target htarget
      by_cases hlt : required .error < w.edges.size
      · exact safe_of_edge hlt htarget hsafe_req
      · simp [Array.getD, hlt] at htarget
    · intro ts hcs
      exact analyzePass_callSite_error_safe count w ts hcs
    · intro w₀ cf ctags ts hreq hcs hne hext
      exact callNode_error_call_safe count w₀ w cf ctags ts hno hreq hcs hne hext
    · intro hasSubgroupScope site name types w₀ cf hkind hreq hext
      rcases hkind with hbar | hload | ⟨hderiv, hfilt⟩
      · exact barrier_call_safe count hasSubgroupScope site name types w₀ w cf hbar hno hreq hext
      · subst hload
        exact workgroupUniformLoad_call_safe count hasSubgroupScope site types w₀ w cf hno hreq hext
      · by_cases hbar : name ∈ ["storageBarrier", "textureBarrier", "workgroupBarrier"]
        · exact barrier_call_safe count hasSubgroupScope site name types w₀ w cf hbar hno hreq hext
        · by_cases hload : name = "workgroupUniformLoad"
          · subst hload
            exact workgroupUniformLoad_call_safe count hasSubgroupScope site types w₀ w cf hno hreq hext
          · exact callNode_error_call_safe count w₀ w cf
              (builtinTags hasSubgroupScope .whole site name types)
              [⟨some .derivative_uniformity, site.place⟩] hno hreq
              (builtinTags_derivative_error hasSubgroupScope site name types hderiv hbar hload hfilt).1
              (by simp) hext

/-- spec 067 FR16: in the graph of each function of a program that is accepted, nothing that has to be uniform, with the severity of an error, leads to what may not be so; and where it leads to the
function's first node, the tags of the function say that a call of it has to be in uniform control flow, by which its callers have that edge in their graphs. -/
theorem uniform_graphs_of_program {p : Program} {ds : List Diagnostic} (hok : checkProgram p = .ok ds) {scope : Uniformity.Scope}
    (hscope : scope = .whole ∨ (scope = .subgroup ∧ p.types.features.supported.contains .subgroup_uniformity = true))
    {pre suf : List Routine} {f : Routine} (hsplit : p.functions = pre ++ f :: suf) :
    let hasSubgroupScope := p.types.features.supported.contains .subgroup_uniformity
    let before := pre.foldl (diagnoseStep scope hasSubgroupScope p.types) ([], [])
    let w := functionWalk scope hasSubgroupScope before.1 p.types f
    ∀ t, (.error, t) ∈ w.triggers →
      (∀ target ∈ w.edges.getD (required .error) [], Safe w.edges target) ∧
        (ReachesAll w.edges (required .error) start →
          ∃ ts, ts ≠ [] ∧ (analyze scope hasSubgroupScope before.1 p.types f).1.callSite = some (.error, ts)) := by
  intro hasSubgroupScope before w t there
  obtain ⟨-, -, each, graphs⟩ := uniformity_analysis_sound p ds hok
  have none := each scope hscope pre suf f hsplit
  have own : analyze scope hasSubgroupScope before.1 p.types f = analyzePass f.parameters.length w := analyze_eq scope hasSubgroupScope before.1 p.types f
  exact uniform_graphs_of_pass f.parameters.length w (analyze scope hasSubgroupScope before.1 p.types f) own none there
    ((graphs f.parameters.length w fun d mem => none d (by rw [own]; exact mem)).1 ⟨t, there⟩).2

end Shaders
