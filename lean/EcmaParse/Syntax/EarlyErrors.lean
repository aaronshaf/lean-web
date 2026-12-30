import EcmaParse.Syntax.Numbers

/-!
# Every node has to answer its early error rules

`ParseNode.earlyErrorNodes` lists the nodes whose rules the machine asks. `Parse.earlyErrors_asked` says that no node of a tree is missing there,
those included that others cover and those of what these were first parsed as. The exceptions are the ones that the text makes (§13.2.5.1), and only
inside of such a first parse.
-/

namespace EcmaParse
open Ecma Ecma.Notation

namespace EarlyErrors
open Numbers ParseNode

mutual
/-- The nodes of the last parse of each part of a text: those that are covered, and not the children of what covers them. -/
def lastOf : ParseNode → List ParseNode
  | .node i a p s u v ks [] => .node i a p s u v ks [] :: lastOfAll ks
  | .node i a p s u v ks (c :: cs) => .node i a p s u v ks (c :: cs) :: (lastOf c ++ lastOfAll cs)
  | _ => []
/-- `lastOf` for a list of trees. -/
def lastOfAll : List ParseNode → List ParseNode
  | [] => []
  | k :: ks => lastOf k ++ lastOfAll ks
end

mutual
theorem mem_of_rest (first : Bool) : ∀ (n : ParseNode) {rest : List ParseNode} {m : ParseNode}, m ∈ rest → m ∈ n.earlyErrorNodes first rest
  | .absent, _, _, h | .term _ _, _, _, h => h
  | .node i a p s u v ks [], rest, m, h => by
    have := mem_of_restAll first ks h
    simp only [earlyErrorNodes]
    split
    · exact this
    · exact List.mem_cons_of_mem _ this
  | .node i a p s u v ks (c :: cs), rest, m, h => by
    have below := mem_of_rest first c (mem_of_restAll first cs h)
    have := mem_of_restAll true ks below
    simp only [earlyErrorNodes]
    split <;> split
    · exact below
    · exact this
    · exact List.mem_cons_of_mem _ below
    · exact List.mem_cons_of_mem _ this
theorem mem_of_restAll (first : Bool) : ∀ (ks : List ParseNode) {rest : List ParseNode} {m : ParseNode}, m ∈ rest →
    m ∈ earlyErrorNodesList first ks rest
  | [], _, _, h => h
  | k :: ks, _, _, h => mem_of_rest first k (mem_of_restAll first ks h)
end

mutual
/-- Only nodes of the tree are asked. -/
theorem mem_tree (first : Bool) : ∀ (n : ParseNode) {rest : List ParseNode} {m : ParseNode}, m ∈ n.earlyErrorNodes first rest →
    m ∈ nodesOf n ∨ m ∈ rest
  | .absent, _, _, h | .term _ _, _, _, h => .inr h
  | .node i a p s u v ks [], rest, m, h => by
    have below : m ∈ earlyErrorNodesList first ks rest → m ∈ nodesOf (.node i a p s u v ks []) ∨ m ∈ rest := fun h =>
      (mem_treeAll first ks h).imp (by simp only [nodesOf, List.mem_cons, List.mem_append]; exact fun h => .inr (.inl h)) id
    simp only [earlyErrorNodes] at h
    split at h
    · exact below h
    · rcases List.mem_cons.mp h with rfl | h
      · exact .inl (by simp only [nodesOf, List.mem_cons, true_or])
      · exact below h
  | .node i a p s u v ks (c :: cs), rest, m, h => by
    have covers : m ∈ earlyErrorNodes first c (earlyErrorNodesList first cs rest) → m ∈ nodesOf (.node i a p s u v ks (c :: cs)) ∨ m ∈ rest := by
      intro h
      simp only [nodesOf, nodesOfAll, List.mem_cons, List.mem_append]
      rcases mem_tree first c h with h | h
      · exact .inl (.inr (.inr (.inl h)))
      · rcases mem_treeAll first cs h with h | h
        · exact .inl (.inr (.inr (.inr h)))
        · exact .inr h
    have kids : m ∈ earlyErrorNodesList true ks (earlyErrorNodes first c (earlyErrorNodesList first cs rest)) →
        m ∈ nodesOf (.node i a p s u v ks (c :: cs)) ∨ m ∈ rest := by
      intro h
      rcases mem_treeAll true ks h with h | h
      · exact .inl (by simp only [nodesOf, List.mem_cons, List.mem_append]; exact .inr (.inl h))
      · exact covers h
    have self : m = .node i a p s u v ks (c :: cs) → m ∈ nodesOf (.node i a p s u v ks (c :: cs)) ∨ m ∈ rest := by
      rintro rfl; exact .inl (by simp only [nodesOf, List.mem_cons, true_or])
    simp only [earlyErrorNodes] at h
    split at h <;> split at h
    · exact covers h
    · exact kids h
    · exact (List.mem_cons.mp h).elim self covers
    · exact (List.mem_cons.mp h).elim self kids
theorem mem_treeAll (first : Bool) : ∀ (ks : List ParseNode) {rest : List ParseNode} {m : ParseNode}, m ∈ earlyErrorNodesList first ks rest →
    m ∈ nodesOfAll ks ∨ m ∈ rest
  | [], _, _, h => .inr h
  | k :: ks, _, _, h => by
    simp only [nodesOfAll, List.mem_append]
    rcases mem_tree first k h with h | h
    · exact .inl (.inl h)
    · exact (mem_treeAll first ks h).imp .inr id
end

mutual
/-- All nodes of the last parses are asked. -/
theorem last_asked : ∀ (n : ParseNode) {rest : List ParseNode} {m : ParseNode}, m ∈ lastOf n → m ∈ n.earlyErrorNodes false rest
  | .absent, _, _, h | .term _ _, _, _, h => by simp [lastOf] at h
  | .node i a p s u v ks [], rest, m, h => by
    simp only [earlyErrorNodes]
    simp only [lastOf, List.mem_cons] at h ⊢
    exact h.imp id fun h => last_askedAll ks h
  | .node i a p s u v ks (c :: cs), rest, m, h => by
    simp only [lastOf, List.mem_cons, List.mem_append] at h
    have below : m ∈ lastOf c ∨ m ∈ lastOfAll cs → m ∈ earlyErrorNodes false c (earlyErrorNodesList false cs rest) := fun h =>
      h.elim (last_asked c) fun h => mem_of_rest false c (last_askedAll cs h)
    simp only [earlyErrorNodes]
    rcases h with rfl | h
    · exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ ?_
      split
      · exact below h
      · exact mem_of_restAll true ks (below h)
theorem last_askedAll : ∀ (ks : List ParseNode) {rest : List ParseNode} {m : ParseNode}, m ∈ lastOfAll ks → m ∈ earlyErrorNodesList false ks rest
  | [], _, _, h => by simp [lastOfAll] at h
  | k :: ks, _, _, h => by
    simp only [lastOfAll, List.mem_append] at h
    exact h.elim (last_asked k) fun h => mem_of_rest false k (last_askedAll ks h)
end

/-- No two nodes of these trees have one number, and none has 0, which is that of a tree's root. -/
structure Below (ns : List ParseNode) : Prop where
  apart : Apart ns
  pos : ∀ m ∈ nodesOfAll ns, m.id ≠ 0

theorem Below.sub {ns ms : List ParseNode} (h : Below ns) (h' : ∀ m ∈ nodesOfAll ms, m ∈ nodesOfAll ns) : Below ms :=
  ⟨fun m hm n hn e => h.apart m (h' m hm) n (h' n hn) e, fun m hm => h.pos m (h' m hm)⟩

/-- The children that `sameNodes` finds the same are the same nodes. -/
theorem sameNodes_spec : ∀ {ks ks' : List ParseNode}, Below (ks ++ ks') → sameNodes ks ks' = true → ∀ m ∈ nodesOfAll ks, m ∈ nodesOfAll ks'
  | [], [], _, _, _, h => h
  | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _ => by simp [sameNodes] at h
  | k :: ks, k' :: ks', hb, h, m, hm => by
    have left : ∀ x ∈ nodesOfAll (k :: ks), x ∈ nodesOfAll (k :: ks ++ k' :: ks') := fun x hx => by
      rw [nodesOfAll_append]; exact List.mem_append_left _ hx
    have right : ∀ x ∈ nodesOfAll (k' :: ks'), x ∈ nodesOfAll (k :: ks ++ k' :: ks') := fun x hx => by
      rw [nodesOfAll_append]; exact List.mem_append_right _ hx
    simp only [sameNodes] at h
    split at h
    · rename_i hid
      have hid := Nat.eq_of_beq_eq_true hid
      simp only [nodesOfAll, List.mem_append] at hm ⊢
      rcases hm with hm | hm
      · refine .inl ?_
        cases k with
        | absent => simp [nodesOf] at hm
        | term => simp [nodesOf] at hm
        | node i a p s u v ks₁ cs₁ =>
          have hk : ParseNode.node i a p s u v ks₁ cs₁ ∈ nodesOfAll (.node i a p s u v ks₁ cs₁ :: ks) := by
            simp only [nodesOfAll, nodesOf, List.cons_append, List.mem_cons, true_or]
          cases k' with
          | absent => exact absurd hid (hb.pos _ (left _ hk))
          | term => exact absurd hid (hb.pos _ (left _ hk))
          | node i' a' p' s' u' v' ks₂ cs₂ =>
            have hk' : ParseNode.node i' a' p' s' u' v' ks₂ cs₂ ∈ nodesOfAll (.node i' a' p' s' u' v' ks₂ cs₂ :: ks') := by
              simp only [nodesOfAll, nodesOf, List.cons_append, List.mem_cons, true_or]
            rwa [hb.apart _ (left _ hk) _ (right _ hk') hid] at hm
      · refine .inr (sameNodes_spec (hb.sub fun x hx => ?_) h m hm)
        rw [nodesOfAll_append, List.mem_append] at hx
        rcases hx with hx | hx
        · exact left x (by simp only [nodesOfAll, List.mem_append]; exact .inr hx)
        · exact right x (by simp only [nodesOfAll, List.mem_append]; exact .inr hx)
    · cases h

mutual
/-- A node that is not asked has one of the alternatives whose rules are not applied to a first parse. -/
theorem asked_or_except (first : Bool) : ∀ (n : ParseNode) {rest : List ParseNode} {m : ParseNode}, Below [n] → m ∈ nodesOf n →
    m ∈ n.earlyErrorNodes first rest ∨ exceptAtFirst m.alt = true
  | .absent, _, _, _, h | .term _ _, _, _, _, h => by simp [nodesOf] at h
  | .node i a p s u v ks [], rest, m, hb, h => by
    have below : ∀ x ∈ nodesOfAll ks, x ∈ nodesOfAll [ParseNode.node i a p s u v ks []] := fun x hx => by
      simp only [nodesOfAll, nodesOf, List.append_nil, List.mem_cons]; exact .inr hx
    simp only [nodesOf, nodesOfAll, List.append_nil, List.mem_cons] at h
    simp only [earlyErrorNodes]
    rcases h with rfl | h
    · cases hx : exceptAtFirst a with
      | true => exact .inr hx
      | false => exact .inl (by simp only [Bool.and_false]; exact List.mem_cons_self)
    · refine (asked_or_exceptAll first ks (rest := rest) (hb.sub below) h).imp (fun h => ?_) id
      split
      · exact h
      · exact List.mem_cons_of_mem _ h
  | .node i a p s u v ks (c :: cs), rest, m, hb, h => by
    have kids : ∀ x ∈ nodesOfAll ks, x ∈ nodesOfAll [ParseNode.node i a p s u v ks (c :: cs)] := fun x hx => by
      simp only [nodesOfAll, nodesOf, List.append_nil, List.mem_cons, List.mem_append]; exact .inr (.inl hx)
    have covers : ∀ x ∈ nodesOfAll (c :: cs), x ∈ nodesOfAll [ParseNode.node i a p s u v ks (c :: cs)] := fun x hx => by
      simp only [nodesOfAll, nodesOf, List.append_nil, List.mem_cons, List.mem_append] at hx ⊢; exact .inr (.inr hx)
    have hc : Below [c] := hb.sub fun x hx => covers x (by
      simp only [nodesOfAll, List.append_nil, List.mem_append] at hx ⊢; exact .inl hx)
    have hcs : Below cs := hb.sub fun x hx => covers x (by simp only [nodesOfAll, List.mem_append]; exact .inr hx)
    -- what is covered, and then the children
    have last : m ∈ nodesOf c ∨ m ∈ nodesOfAll cs →
        m ∈ earlyErrorNodes first c (earlyErrorNodesList first cs rest) ∨ exceptAtFirst m.alt = true := fun h =>
      h.elim (asked_or_except first c hc) fun h =>
        (asked_or_exceptAll first cs hcs h).imp (mem_of_rest first c) id
    have all : m ∈ nodesOfAll ks ∨ m ∈ nodesOf c ∨ m ∈ nodesOfAll cs →
        m ∈ (match sameNodes ks c.kids with
          | true => earlyErrorNodes first c (earlyErrorNodesList first cs rest)
          | false => earlyErrorNodesList true ks (earlyErrorNodes first c (earlyErrorNodesList first cs rest))) ∨
        exceptAtFirst m.alt = true := by
      intro h
      split
      · rename_i hs
        refine last (h.elim (fun h => .inl ?_) id)
        have inside : ∀ x ∈ nodesOfAll c.kids, x ∈ nodesOf c := fun x hx => by
          cases c with
          | absent => simp [ParseNode.kids, nodesOfAll] at hx
          | term => simp [ParseNode.kids, nodesOfAll] at hx
          | node => simp only [nodesOf, List.mem_cons, List.mem_append]; exact .inr (.inl hx)
        refine inside m (sameNodes_spec (hb.sub fun x hx => ?_) hs m h)
        rw [nodesOfAll_append, List.mem_append] at hx
        exact hx.elim (kids x) fun hx => covers x (by simp only [nodesOfAll, List.mem_append]; exact .inl (inside x hx))
      · rcases h with h | h
        · exact asked_or_exceptAll true ks (hb.sub kids) h
        · exact (last h).imp (mem_of_restAll true ks) id
    simp only [nodesOf, nodesOfAll, List.mem_cons, List.mem_append] at h
    simp only [earlyErrorNodes]
    rcases h with rfl | h
    · cases hx : exceptAtFirst a with
      | true => exact .inr hx
      | false => exact .inl (by simp only [Bool.and_false]; exact List.mem_cons_self)
    · refine (all h).imp (fun h => ?_) id
      split
      · exact h
      · exact List.mem_cons_of_mem _ h
theorem asked_or_exceptAll (first : Bool) : ∀ (ks : List ParseNode) {rest : List ParseNode} {m : ParseNode}, Below ks → m ∈ nodesOfAll ks →
    m ∈ earlyErrorNodesList first ks rest ∨ exceptAtFirst m.alt = true
  | [], _, _, _, h => by simp [nodesOfAll] at h
  | k :: ks, _, _, hb, h => by
    have one : Below [k] := hb.sub fun x hx => by
      simp only [nodesOfAll, List.append_nil, List.mem_append] at hx ⊢; exact .inl hx
    have more : Below ks := hb.sub fun x hx => by simp only [nodesOfAll, List.mem_append]; exact .inr hx
    simp only [nodesOfAll, List.mem_append] at h
    exact h.elim (asked_or_except first k one) fun h => (asked_or_exceptAll first ks more h).imp (mem_of_rest first k) id
end

mutual
/-- A node that is asked and has one of the three alternatives is one of the last parse. Inside of a first parse there is none. -/
theorem excepted_asked (first : Bool) : ∀ (n : ParseNode) {rest : List ParseNode} {m : ParseNode}, m ∈ n.earlyErrorNodes first rest →
    exceptAtFirst m.alt = true → (first = false ∧ m ∈ lastOf n) ∨ m ∈ rest
  | .absent, _, _, h, _ | .term _ _, _, _, h, _ => .inr h
  | .node i a p s u v ks [], rest, m, h, hx => by
    have below : m ∈ earlyErrorNodesList first ks rest → (first = false ∧ m ∈ lastOf (.node i a p s u v ks [])) ∨ m ∈ rest := fun h =>
      (excepted_askedAll first ks h hx).imp (fun ⟨h, h'⟩ => ⟨h, by simp only [lastOf, List.mem_cons]; exact .inr h'⟩) id
    simp only [earlyErrorNodes] at h
    split at h
    · exact below h
    · next hf =>
      rcases List.mem_cons.mp h with rfl | h
      · refine .inl ⟨?_, by simp only [lastOf]; exact List.mem_cons_self⟩
        cases first with
        | false => rfl
        | true => exact absurd hx (by simpa [ParseNode.alt] using hf)
      · exact below h
  | .node i a p s u v ks (c :: cs), rest, m, h, hx => by
    have covers : m ∈ earlyErrorNodes first c (earlyErrorNodesList first cs rest) →
        (first = false ∧ m ∈ lastOf (.node i a p s u v ks (c :: cs))) ∨ m ∈ rest := by
      intro h
      simp only [lastOf, List.mem_cons, List.mem_append]
      rcases excepted_asked first c h hx with ⟨h, h'⟩ | h
      · exact .inl ⟨h, .inr (.inl h')⟩
      · rcases excepted_askedAll first cs h hx with ⟨h, h'⟩ | h
        · exact .inl ⟨h, .inr (.inr h')⟩
        · exact .inr h
    have kids : m ∈ earlyErrorNodesList true ks (earlyErrorNodes first c (earlyErrorNodesList first cs rest)) →
        (first = false ∧ m ∈ lastOf (.node i a p s u v ks (c :: cs))) ∨ m ∈ rest := fun h =>
      (excepted_askedAll true ks h hx).elim (fun h => by cases h.1) covers
    have self : (first && exceptAtFirst a) = false → m = .node i a p s u v ks (c :: cs) →
        (first = false ∧ m ∈ lastOf (.node i a p s u v ks (c :: cs))) ∨ m ∈ rest := by
      rintro hf rfl
      refine .inl ⟨?_, by simp only [lastOf]; exact List.mem_cons_self⟩
      cases first with
      | false => rfl
      | true => exact absurd hx (by simpa [ParseNode.alt] using hf)
    simp only [earlyErrorNodes] at h
    split at h <;> split at h
    · exact covers h
    · exact kids h
    · next hf _ _ => exact (List.mem_cons.mp h).elim (self hf) covers
    · next hf _ _ => exact (List.mem_cons.mp h).elim (self hf) kids
theorem excepted_askedAll (first : Bool) : ∀ (ks : List ParseNode) {rest : List ParseNode} {m : ParseNode}, m ∈ earlyErrorNodesList first ks rest →
    exceptAtFirst m.alt = true → (first = false ∧ m ∈ lastOfAll ks) ∨ m ∈ rest
  | [], _, _, h, _ => .inr h
  | k :: ks, _, _, h, hx => by
    simp only [lastOfAll, List.mem_append]
    rcases excepted_asked first k h hx with ⟨h, h'⟩ | h
    · exact .inl ⟨h, .inl h'⟩
    · exact (excepted_askedAll first ks h hx).imp (fun ⟨h, h'⟩ => ⟨h, .inr h'⟩) id
end

end EarlyErrors

open EarlyErrors Numbers in
/-- spec 015 FR2, FR5 (§5.1.4, §5.2.4): the machine asks the early error rules of every node of a tree that the parser returns: of those that are
covered, and of those that a text was first parsed as, too. A node that it leaves out is of the second kind, and of one of the three alternatives
whose rules "are *not* applied" then (§13.2.5.1). It asks no other node, and none of these alternatives but in the last parse. -/
theorem Parse.earlyErrors_asked {P : Parser} {R : Roles} {nt : Name} {mask : Nat} {strict : Bool} {src : List Ch} {n : ParseNode}
    (h : P.parse R nt mask strict src = .ok n) (m : ParseNode) :
    (m ∈ nodesOf n → m ∉ n.earlyErrorNodes false [] → m ∉ lastOf n ∧ ParseNode.exceptAtFirst m.alt = true) ∧
      (m ∈ n.earlyErrorNodes false [] → m ∈ nodesOf n ∧ (ParseNode.exceptAtFirst m.alt = true → m ∈ lastOf n)) := by
  refine ⟨fun hm hn => ⟨fun h => hn (last_asked n h), ?_⟩, fun h => ⟨(mem_tree false n h).elim id (fun h => by cases h),
    fun hx => (excepted_asked false n h hx).elim (·.2) (fun h => by cases h)⟩⟩
  obtain ⟨_, h⟩ := Parse.fresh h
  cases h with
  | absent => simp [nodesOf] at hm
  | term => simp [nodesOf] at hm
  | @node i a p s u v ks _ hk =>
    simp only [nodesOf, nodesOfAll, List.append_nil, List.mem_cons] at hm
    simp only [ParseNode.earlyErrorNodes, List.mem_cons, not_or] at hn
    rcases hm with rfl | hm
    · exact absurd rfl hn.1
    · refine (asked_or_exceptAll false ks (rest := []) ⟨hk.apart, fun m hm => ?_⟩ hm).resolve_left hn.2
      have := hk.within m hm; omega

end EcmaParse
