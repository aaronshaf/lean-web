import EcmaParse.Syntax.Finish

/-!
# No two Parse Nodes have one number

The machine takes two Parse Nodes for "the same Parse Node" when they are of one tree and have one number (`Ecma.Terms.sameParseNode`).
`Parse.numbered` says that this is right: the pass of `Finish.lean` gives every node that it makes the next number.

A node can stand at two places of a tree. The |ParenthesizedExpression| that is covered in `( a )` has the same children as what covers it.
-/

namespace EcmaParse
open Ecma Ecma.Notation

namespace Numbers

mutual
/-- Every node of a tree: the node itself, and those of its children and of what it covers. -/
def nodesOf : ParseNode → List ParseNode
  | .node i a p s x y ks cs => .node i a p s x y ks cs :: (nodesOfAll ks ++ nodesOfAll cs)
  | _ => []
/-- `nodesOf` for a list of trees. -/
def nodesOfAll : List ParseNode → List ParseNode
  | [] => []
  | k :: ks => nodesOf k ++ nodesOfAll ks
end

theorem nodesOfAll_append : ∀ ns ms : List ParseNode, nodesOfAll (ns ++ ms) = nodesOfAll ns ++ nodesOfAll ms
  | [], _ => rfl
  | n :: ns, ms => by simp only [List.cons_append, nodesOfAll, nodesOfAll_append ns ms, List.append_assoc]

theorem nodesOfAll_one (n : ParseNode) : nodesOfAll [n] = nodesOf n := by simp [nodesOfAll]

/-- No two nodes of these trees have one number. -/
def Apart (ns : List ParseNode) : Prop := ∀ m ∈ nodesOfAll ns, ∀ n ∈ nodesOfAll ns, m.id = n.id → m = n

/-- The nodes of these trees have numbers from `lo` on and below `hi`, and no two of them have one. -/
structure Numbered (lo hi : Nat) (ns : List ParseNode) : Prop where
  le : lo ≤ hi
  within : ∀ n ∈ nodesOfAll ns, lo ≤ n.id ∧ n.id < hi
  apart : Apart ns

theorem Numbered.nil {lo hi : Nat} (h : lo ≤ hi) : Numbered lo hi [] :=
  ⟨h, fun _ h => by simp [nodesOfAll] at h, fun _ h => by simp [nodesOfAll] at h⟩

theorem Numbered.append {lo mid hi : Nat} {ns ms : List ParseNode} (h : Numbered lo mid ns) (h' : Numbered mid hi ms) :
    Numbered lo hi (ns ++ ms) := by
  refine ⟨Nat.le_trans h.le h'.le, fun n hn => ?_, fun m hm n hn e => ?_⟩
  · rw [nodesOfAll_append, List.mem_append] at hn
    rcases hn with hn | hn
    · have := h.within n hn; have := h'.le; omega
    · have := h'.within n hn; have := h.le; omega
  · rw [nodesOfAll_append, List.mem_append] at hm hn
    rcases hm with hm | hm <;> rcases hn with hn | hn
    · exact h.apart m hm n hn e
    · have := h.within m hm; have := h'.within n hn; omega
    · have := h'.within m hm; have := h.within n hn; omega
    · exact h'.apart m hm n hn e

theorem Numbered.widen {lo lo' hi hi' : Nat} {ns : List ParseNode} (h : Numbered lo hi ns) (h₁ : lo' ≤ lo) (h₂ : hi ≤ hi') :
    Numbered lo' hi' ns :=
  ⟨by have := h.le; omega, fun n hn => by have := h.within n hn; omega, h.apart⟩

/-- A node whose number none of the nodes below it has. -/
theorem apart_node {i a p x y : Nat} {s : Bool} {ks cs : List ParseNode} (h : Apart (ks ++ cs))
    (h' : ∀ n ∈ nodesOfAll (ks ++ cs), n.id ≠ i) : Apart [.node i a p s x y ks cs] := by
  intro m hm n hn e
  simp only [nodesOfAll_one, nodesOf, ← nodesOfAll_append, List.mem_cons] at hm hn
  rcases hm with rfl | hm <;> rcases hn with rfl | hn
  · rfl
  · exact absurd e.symm (h' n hn)
  · exact absurd e (h' m hm)
  · exact h m hm n hn e

/-- What the pass makes of a tree, with the numbers from `lo` on and below `hi`: nothing that has a number, or a node with children that come after
it. It covers nothing yet. -/
inductive Fresh (lo hi : Nat) : ParseNode → Prop where
  | absent : lo ≤ hi → Fresh lo hi .absent
  | term {s e} : lo ≤ hi → Fresh lo hi (.term s e)
  | node {i a p s x y ks} : lo ≤ i → Numbered (i + 1) hi ks → Fresh lo hi (.node i a p s x y ks [])

theorem numbered_node {lo i mid hi a p x y : Nat} {s : Bool} {ks cs : List ParseNode} (h : lo ≤ i) (hk : Numbered (i + 1) mid ks)
    (hc : Numbered mid hi cs) : Numbered lo hi [.node i a p s x y ks cs] := by
  have all := hk.append hc
  refine ⟨by have := all.le; omega, fun n hn => ?_, apart_node all.apart fun n hn => ?_⟩
  · simp only [nodesOfAll_one, nodesOf, ← nodesOfAll_append, List.mem_cons] at hn
    have := all.le
    rcases hn with rfl | hn
    · simp only [ParseNode.id]; omega
    · have := all.within n hn; omega
  · have := all.within n hn; omega

theorem Fresh.numbered {lo hi : Nat} {n : ParseNode} (h : Fresh lo hi n) : Numbered lo hi [n] := by
  cases h with
  | absent h => exact ⟨h, fun _ h => by simp [nodesOfAll, nodesOf] at h, fun _ h => by simp [nodesOfAll, nodesOf] at h⟩
  | term h => exact ⟨h, fun _ h => by simp [nodesOfAll, nodesOf] at h, fun _ h => by simp [nodesOfAll, nodesOf] at h⟩
  | node h hk => exact numbered_node h hk (.nil (Nat.le_refl _))

theorem Fresh.le {lo hi : Nat} {n : ParseNode} (h : Fresh lo hi n) : lo ≤ hi := h.numbered.le

theorem Fresh.widen {lo hi hi' : Nat} {n : ParseNode} (h : Fresh lo hi n) (h' : hi ≤ hi') : Fresh lo hi' n := by
  cases h with
  | absent h => exact .absent (Nat.le_trans h h')
  | term h => exact .term (Nat.le_trans h h')
  | node h hk => exact .node h (hk.widen (Nat.le_refl _) h')

theorem pass_id (a : Finish.At) : a.pass.id = a.id := by
  unfold Finish.At.pass; split <;> rfl

/-! ## Tokens -/

mutual
theorem lexNode_fresh (strict : Bool) (pos : Nat) :
    ∀ (t : Raw) (id : Nat), Fresh id (Finish.lexNode strict pos t id).2 (Finish.lexNode strict pos t id).1
  | .absent, _ => .absent (Nat.le_refl _)
  | .leaf _ _ _, _ => .term (Nat.le_refl _)
  | .node alt args ks, id => by
    simp only [Finish.lexNode]
    split
    · exact .term (lexNodes_numbered strict pos ks id).le
    · exact .node (Nat.le_refl _) (lexNodes_numbered strict pos ks (id + 1))
theorem lexNodes_numbered (strict : Bool) (pos : Nat) :
    ∀ (ks : List Raw) (id : Nat), Numbered id (Finish.lexNodes strict pos ks id).2 (Finish.lexNodes strict pos ks id).1
  | [], _ => .nil (Nat.le_refl _)
  | k :: ks, id =>
    (lexNode_fresh strict pos k id).numbered.append (lexNodes_numbered strict pos ks (Finish.lexNode strict pos k id).2)
end

/-! ## Blocks that the text does not have -/

/-- What putting nodes around some trees gives, when all numbers from `id` on are free: the nodes that were there, and new ones with numbers below
`id'`. -/
structure Added (id id' : Nat) (ns ms : List ParseNode) : Prop where
  le : id ≤ id'
  from_ : ∀ m ∈ nodesOfAll ms, m ∈ nodesOfAll ns ∨ (id ≤ m.id ∧ m.id < id')
  apart : Apart ms

theorem wrap_added {n : ParseNode} {free : Nat} (hn : Apart [n]) (h : ∀ m ∈ nodesOfAll [n], m.id < free) :
    ∀ (as : List Around) (mask id : Nat), free ≤ id → Added id (Finish.wrap n as mask id).2 [n] [(Finish.wrap n as mask id).1]
  | [], _, _, _ => ⟨Nat.le_refl _, fun _ h => .inl h, hn⟩
  | a :: as, mask, id, hf => by
    obtain ⟨h₁, h₂, h₃⟩ := wrap_added hn h as (a.pass.mask mask) (id + 1) (by omega)
    have kids : ∀ (m : ParseNode) (ks : List ParseNode), nodesOfAll ks = nodesOfAll [m] → Apart [m] →
        (∀ x ∈ nodesOfAll [m], x ∈ nodesOfAll [n] ∨ (id + 1 ≤ x.id ∧ x.id < (Finish.wrap n as (a.pass.mask mask) (id + 1)).2)) →
        Added id (Finish.wrap n as (a.pass.mask mask) (id + 1)).2 [n] [.node id a.alt mask false n.start n.stop ks []] := by
      intro m ks e hm hx
      refine ⟨by omega, fun x hx' => ?_, apart_node (fun x hx' y hy' => ?_) fun x hx' => ?_⟩
      · simp only [nodesOf, nodesOfAll, List.append_nil, List.mem_cons] at hx'
        rcases hx' with rfl | hx'
        · exact .inr ⟨Nat.le_refl _, by simp only [ParseNode.id]; omega⟩
        · rw [e] at hx'
          rcases hx x hx' with h | h
          · exact .inl h
          · exact .inr (by omega)
      · rw [List.append_nil, e] at hx' hy'; exact hm x hx' y hy'
      · rw [List.append_nil, e] at hx'
        rcases hx x hx' with h' | h'
        · have := h x h'; omega
        · omega
    simp only [Finish.wrap]
    cases a.braces with
    | true => exact kids _ _ (by simp [nodesOfAll, nodesOf]) h₃ h₂
    | false => exact kids _ _ rfl h₃ h₂

theorem inBlocks_added (b : Block) (args : Nat) {free : Nat} : ∀ (ns : List ParseNode) (id : Nat), Apart ns →
    (∀ m ∈ nodesOfAll ns, m.id < free) → free ≤ id → Added id (Finish.inBlocks b args ns id).2 ns (Finish.inBlocks b args ns id).1
  | [], _, _, _, _ => ⟨Nat.le_refl _, fun _ h => .inl h, fun _ h => by simp [Finish.inBlocks, nodesOfAll] at h⟩
  | n :: ns, id, ha, h, hf => by
    have first : Apart [n] := fun x hx y hy => by
      rw [nodesOfAll_one] at hx hy
      exact ha x (by simp only [nodesOfAll, List.mem_append]; exact .inl hx) y (by simp only [nodesOfAll, List.mem_append]; exact .inl hy)
    have rest : Apart ns := fun x hx y hy =>
      ha x (by simp only [nodesOfAll, List.mem_append]; exact .inr hx) y (by simp only [nodesOfAll, List.mem_append]; exact .inr hy)
    -- the first tree, which is as it was or has new nodes around it, and the others
    have both : ∀ (m : ParseNode) (mid : Nat), Added id mid [n] [m] →
        Added id (Finish.inBlocks b args ns mid).2 (n :: ns) (m :: (Finish.inBlocks b args ns mid).1) := by
      intro m mid hm
      have := hm.le
      have hs := inBlocks_added b args ns mid rest
        (fun x hx => h x (by simp only [nodesOfAll, List.mem_append]; exact .inr hx)) (by omega)
      have := hs.le
      have one : ∀ x ∈ nodesOf m, x ∈ nodesOf n ∨ (id ≤ x.id ∧ x.id < mid) := by
        intro x hx; have := hm.from_ x (by rwa [nodesOfAll_one]); rwa [nodesOfAll_one] at this
      have old : ∀ x, x ∈ nodesOf n ∨ x ∈ nodesOfAll ns → x ∈ nodesOfAll (n :: ns) := fun x hx => by
        simpa only [nodesOfAll, List.mem_append] using hx
      refine ⟨by omega, fun x hx => ?_, fun x hx y hy e => ?_⟩
      · simp only [nodesOfAll, List.mem_append] at hx ⊢
        rcases hx with hx | hx
        · rcases one x hx with h' | h'
          · exact .inl (.inl h')
          · exact .inr (by omega)
        · rcases hs.from_ x hx with h' | h'
          · exact .inl (.inr h')
          · exact .inr (by omega)
      · simp only [nodesOfAll, List.mem_append] at hx hy
        have across : ∀ x ∈ nodesOf m, ∀ y ∈ nodesOfAll (Finish.inBlocks b args ns mid).1, x.id = y.id → x = y := by
          intro x hx y hy e
          rcases one x hx with h₁ | h₁ <;> rcases hs.from_ y hy with h₂ | h₂
          · exact ha x (old x (.inl h₁)) y (old y (.inr h₂)) e
          · have := h x (old x (.inl h₁)); omega
          · have := h y (old y (.inr h₂)); omega
          · omega
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · exact hm.apart x (by rwa [nodesOfAll_one]) y (by rwa [nodesOfAll_one]) e
        · exact across x hx y hy e
        · exact (across y hy x hx e.symm).symm
        · exact hs.apart x hx y hy e
    simp only [Finish.inBlocks]
    split
    · exact both _ _ (wrap_added first (fun x hx => h x (by rw [nodesOfAll_one] at hx; simp only [nodesOfAll, List.mem_append]; exact .inl hx))
        b.around (b.pass.mask args) id hf)
    · exact both _ _ ⟨Nat.le_refl _, fun _ h => .inl h, first⟩

/-! ## The pass over a tree -/

theorem Added.numbered {lo mid hi : Nat} {ns ms : List ParseNode} (h : Added mid hi ns ms) (hn : Numbered lo mid ns) : Numbered lo hi ms := by
  have := hn.le
  have := h.le
  refine ⟨by omega, fun m hm => ?_, h.apart⟩
  rcases h.from_ m hm with h' | h'
  · have := hn.within m h'; omega
  · omega

/-- A node that covers one with the same children: these are at two places, and still each number is that of one node. -/
theorem numbered_shared {lo i id a p x y a' p' x' y' : Nat} {s s' : Bool} {ks : List ParseNode} (h : lo ≤ i) (hk : Numbered (i + 1) id ks) :
    Numbered lo (id + 1) [.node i a p s x y ks [.node id a' p' s' x' y' ks []]] := by
  have := hk.le
  have below : ∀ n ∈ nodesOfAll (ks ++ [.node id a' p' s' x' y' ks []]), n ∈ nodesOfAll ks ∨ n = .node id a' p' s' x' y' ks [] := by
    intro n hn
    simp only [nodesOfAll_append, nodesOf, nodesOfAll, List.append_nil, List.mem_append, List.mem_cons] at hn
    rcases hn with hn | rfl | hn
    · exact .inl hn
    · exact .inr rfl
    · exact .inl hn
  have new : (ParseNode.node id a' p' s' x' y' ks []).id = id := rfl
  refine ⟨by omega, fun n hn => ?_, apart_node (fun m hm n hn e => ?_) fun n hn => ?_⟩
  · rw [nodesOfAll_one, nodesOf, ← nodesOfAll_append, List.mem_cons] at hn
    rcases hn with rfl | hn
    · simp only [ParseNode.id]; omega
    · rcases below n hn with hn | rfl
      · have := hk.within n hn; omega
      · omega
  · rcases below m hm with hm | rfl <;> rcases below n hn with hn | rfl
    · exact hk.apart m hm n hn e
    · have := hk.within m hm; omega
    · have := hk.within n hn; omega
    · rfl
  · rcases below n hn with hn | rfl
    · have := hk.within n hn; omega
    · omega

section walk
variable {P : Parser} {R : Roles} {covered : (strict : Bool) → Raw → Finish.At → Except ParseFailure (ParseNode × Finish.At)}

/-- The hypothesis about nodes that others cover. -/
def CoversFresh (covered : (strict : Bool) → Raw → Finish.At → Except ParseFailure (ParseNode × Finish.At)) : Prop :=
  ∀ (strict : Bool) (t : Raw) (a : Finish.At) (n : ParseNode) (a' : Finish.At), covered strict t a = .ok (n, a') → Fresh a.id a'.id n

theorem cover_numbered (hcov : CoversFresh covered) {c : Cover} {mask lo id id' : Nat} {strict : Bool} {k : Raw} {n n' : ParseNode}
    {a : Finish.At} (hn : Fresh lo id n) (h : Finish.cover P covered c mask strict k n a id = .ok (n', id')) : Numbered lo id' [n'] := by
  unfold Finish.cover at h
  split at h
  · simp only [Except.ok.injEq, _root_.Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases hn with
    | absent h => exact (Fresh.absent (Nat.le_succ_of_le h)).numbered
    | term h => exact (Fresh.term (Nat.le_succ_of_le h)).numbered
    | node h hk => exact numbered_shared h hk
  · split at h
    · cases h
    · cases h
    · cases h
    · cases h
    · split at h
      · rename_i m a₁ hm
        simp only [Except.ok.injEq, _root_.Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hm := hcov _ _ _ _ _ hm
        have := hm.le
        cases hn with
        | absent h => exact (Fresh.absent (Nat.le_trans h this)).numbered
        | term h => exact (Fresh.term (Nat.le_trans h this)).numbered
        | node h hk => exact numbered_node h hk hm.numbered
      · cases h

mutual
theorem node_fresh (hcov : CoversFresh covered) : ∀ (t : Raw) {strict : Bool} {a : Finish.At} {n : ParseNode} {a' : Finish.At},
    Finish.node P R covered strict t a = .ok (n, a') → Fresh a.id a'.id n
  | .absent, strict, a, n, a', h => by
    simp only [Finish.node, Except.ok.injEq, _root_.Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .absent (Nat.le_refl _)
  | .leaf s e c, strict, a, n, a', h => by
    simp only [Finish.node, Except.ok.injEq, _root_.Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .term (Nat.le_of_eq (pass_id a).symm)
  | .node alt args ks, strict, a, n, a', h => by
    simp only [Finish.node] at h
    split at h
    · -- a token
      split at h
      · rename_i n₁ ns id hl
        simp only [Except.ok.injEq, _root_.Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        cases ks with
        | nil => simp [Finish.lexNodes] at hl
        | cons k ks =>
          simp only [Finish.lexNodes, _root_.Prod.mk.injEq, List.cons.injEq] at hl
          obtain ⟨⟨rfl, _⟩, rfl⟩ := hl
          exact (lexNode_fresh strict a.pos k a.id).widen (lexNodes_numbered strict a.pos ks _).le
      · simp only [Except.ok.injEq, _root_.Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .absent (Nat.le_of_eq (pass_id a).symm)
    · split at h
      · cases h
      · rename_i ns a₁ hns
        have hk := nodes_numbered hcov ks hns
        split at h
        · simp only [Except.ok.injEq, _root_.Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .node (Nat.le_refl _) hk
        · rename_i b _
          split at h
          · cases h
          · simp only [Except.ok.injEq, _root_.Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact .node (Nat.le_refl _)
              ((inBlocks_added b args ns a₁.id hk.apart (fun m hm => (hk.within m hm).2) (Nat.le_refl _)).numbered hk)
theorem nodes_numbered (hcov : CoversFresh covered) : ∀ (ks : List Raw) {outer inner : Bool} {c : Option Cover} {i : Nat} {code : List Bool}
    {a : Finish.At} {ns : List ParseNode} {a' : Finish.At},
    Finish.nodes P R covered outer inner c i code ks a = .ok (ns, a') → Numbered a.id a'.id ns
  | [], outer, inner, c, i, code, a, ns, a', h => by
    simp only [Finish.nodes, Except.ok.injEq, _root_.Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .nil (Nat.le_refl _)
  | k :: ks, outer, inner, c, i, code, a, ns, a', h => by
    simp only [Finish.nodes] at h
    split at h
    · cases h
    · rename_i n a₁ hn
      have hn := node_fresh hcov k hn
      split at h
      · cases h
      · rename_i n' id' hr
        have first : Numbered a.id id' [n'] := by
          split at hr
          · exact cover_numbered hcov hn hr
          · simp only [Except.ok.injEq, _root_.Prod.mk.injEq] at hr
            obtain ⟨rfl, rfl⟩ := hr
            exact hn.numbered
        split at h
        · rename_i ns' a₂ hns
          simp only [Except.ok.injEq, _root_.Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact first.append (nodes_numbered hcov ks hns)
        · cases h
end

theorem nodeTo_fresh : ∀ f : Nat, CoversFresh (Finish.nodeTo P R f)
  | 0 => fun _ _ _ _ _ h => by cases h
  | f + 1 => fun _ t _ _ _ h => node_fresh (nodeTo_fresh f) t h

end walk
end Numbers

theorem Parse.fresh {P : Parser} {R : Roles} {nt : Name} {mask : Nat} {strict : Bool} {src : List Ch} {n : ParseNode}
    (h : P.parse R nt mask strict src = .ok n) : ∃ hi, Numbers.Fresh 0 hi n := by
  unfold Parser.parse at h
  split at h
  · cases h
  · cases h
  · cases h
  · cases h
  · unfold Parser.nodes at h
    split at h
    · rename_i n' a hn
      simp only [Except.ok.injEq] at h; subst h
      exact ⟨_, Numbers.nodeTo_fresh _ _ _ _ _ _ hn⟩
    · cases h

/-- spec 015 FR8 (§5.1.4): no two nodes of a tree that the parser returns have one number, those included that others cover. So Parse Nodes of one
tree are "the same Parse Node" exactly when they have the same number, which is what the machine compares. -/
theorem Parse.numbered {P : Parser} {R : Roles} {nt : Name} {mask : Nat} {strict : Bool} {src : List Ch} {n : ParseNode}
    (h : P.parse R nt mask strict src = .ok n) : ∀ m ∈ Numbers.nodesOf n, ∀ m' ∈ Numbers.nodesOf n, m.id = m'.id → m = m' := by
  obtain ⟨_, h⟩ := Parse.fresh h
  simpa only [Numbers.Apart, Numbers.nodesOfAll_one] using h.numbered.apart

end EcmaParse
