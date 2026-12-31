import Fonts.Incremental.BitSet

/-!
# A sparse bit set that is written is read again

`encode` writes the tree of a set level by level, and `decode` reads it in the same order (spec 064 FR25; Incremental Font Transfer §5.3.3). The proof has four parts:

1. two sets of intervals that don't touch and have the same members are the same, and `Numbers.ofIntervals` gives such a set (`apart_ext`, `ofIntervals_apart`);
2. the bits that `pack` puts into bytes are those that `bits` reads (`at_pack`, `bits_at`);
3. what `levels` does with a node is what `nodesOf` meant by it (`visit_node`, `visit_nodes`);
4. the intervals found so far, and the members below the nodes in the queue, are together the set (`levels_nodesOf`).
-/

namespace Fonts.Incremental.BitSet

/-- A set as `Numbers.ofIntervals` gives it: intervals in their order that don't touch, up to the last character. -/
def IsSet : Numbers → Prop
  | a :: b :: rest => a.first ≤ a.last ∧ a.last + 1 < b.first ∧ IsSet (b :: rest)
  | [a] => a.first ≤ a.last ∧ a.last ≤ last
  | [] => True

/-! ## Members -/

/-- Whether a number is in one of some intervals. -/
def Has (s : List Interval) (x : Nat) : Prop := ∃ i ∈ s, i.first ≤ x ∧ x ≤ i.last

/-- No interval is empty. -/
def Filled (s : List Interval) : Prop := ∀ i ∈ s, i.first ≤ i.last

/-- Intervals in their order that don't touch. -/
def Apart (s : List Interval) : Prop := Filled s ∧ s.Pairwise fun a b => a.last + 1 < b.first

theorem has_nil (x : Nat) : ¬Has [] x := by simp [Has]

theorem has_cons (a : Interval) (s : List Interval) (x : Nat) : Has (a :: s) x ↔ (a.first ≤ x ∧ x ≤ a.last) ∨ Has s x := by simp [Has]

theorem has_append (s t : List Interval) (x : Nat) : Has (s ++ t) x ↔ Has s x ∨ Has t x := by
  simp only [Has, List.mem_append, or_and_right, exists_or]

theorem has_flatMap {α : Type} (l : List α) (g : α → List Interval) (x : Nat) : Has (l.flatMap g) x ↔ ∃ a ∈ l, Has (g a) x := by
  simp only [Has, List.mem_flatMap]
  exact ⟨fun ⟨i, ⟨a, ha, hi⟩, h⟩ => ⟨a, ha, i, hi, h⟩, fun ⟨a, ha, i, hi, h⟩ => ⟨i, ⟨a, ha, hi⟩, h⟩⟩

theorem filled_cons (a : Interval) (s : List Interval) : Filled (a :: s) ↔ a.first ≤ a.last ∧ Filled s := by simp [Filled]

theorem filled_append (s t : List Interval) : Filled (s ++ t) ↔ Filled s ∧ Filled t := by
  simp only [Filled, List.mem_append, or_imp, forall_and]

theorem apart_cons (a : Interval) (s : List Interval) : Apart (a :: s) ↔ a.first ≤ a.last ∧ (∀ i ∈ s, a.last + 1 < i.first) ∧ Apart s := by
  simp only [Apart, filled_cons, List.pairwise_cons]
  constructor
  · rintro ⟨⟨h, f⟩, g, p⟩; exact ⟨h, g, f, p⟩
  · rintro ⟨h, g, f, p⟩; exact ⟨⟨h, f⟩, g, p⟩

/-- Of two such sets with the same members, the first intervals are the same. -/
theorem first_ext {a b : Interval} {s t : List Interval} (hs : Apart (a :: s)) (ht : Apart (b :: t)) (same : ∀ x, Has (a :: s) x ↔ Has (b :: t) x) :
    b.first ≤ a.first ∧ b.last ≤ a.last := by
  rw [apart_cons] at hs ht
  obtain ⟨ha, sa, -⟩ := hs
  obtain ⟨hb, tb, -⟩ := ht
  have low : b.first ≤ a.first := by
    rcases (has_cons b t a.first).1 ((same _).1 ((has_cons ..).2 (.inl ⟨Nat.le_refl _, ha⟩))) with h | ⟨i, hi, h⟩
    · exact h.1
    · have := tb i hi; omega
  refine ⟨low, Nat.le_of_not_lt fun h => ?_⟩
  rcases (has_cons a s (a.last + 1)).1 ((same _).2 ((has_cons ..).2 (.inl ⟨by omega, h⟩))) with h | ⟨i, hi, h⟩
  · omega
  · have := sa i hi; omega

theorem apart_ext : ∀ {s t : List Interval}, Apart s → Apart t → (∀ x, Has s x ↔ Has t x) → s = t
  | [], [], _, _, _ => rfl
  | [], b :: t, _, ht, same => ((has_nil _) ((same b.first).2 ((has_cons ..).2 (.inl ⟨Nat.le_refl _, ((apart_cons ..).1 ht).1⟩)))).elim
  | a :: s, [], hs, _, same => ((has_nil _) ((same a.first).1 ((has_cons ..).2 (.inl ⟨Nat.le_refl _, ((apart_cons ..).1 hs).1⟩)))).elim
  | a :: s, b :: t, hs, ht, same => by
    have h := first_ext hs ht same
    have h' := first_ext ht hs fun x => (same x).symm
    obtain ⟨first, last⟩ := a
    obtain ⟨first', last'⟩ := b
    obtain rfl : first = first' := Nat.le_antisymm h'.1 h.1
    obtain rfl : last = last' := Nat.le_antisymm h'.2 h.2
    rw [apart_cons] at hs ht
    rw [apart_ext hs.2.2 ht.2.2 fun x => ?_]
    have e := same x
    rw [has_cons, has_cons] at e
    constructor
    · intro m
      obtain ⟨i, hi, l⟩ := id m
      have := hs.2.1 i hi
      exact (e.1 (.inr m)).resolve_left (by simp only at this ⊢; omega)
    · intro m
      obtain ⟨i, hi, l⟩ := id m
      have := ht.2.1 i hi
      exact (e.2 (.inr m)).resolve_left (by simp only at this ⊢; omega)

theorem joined_apart (l : List Interval) (f : Filled l) (sorted : l.Pairwise fun a b => a.first ≤ b.first) :
    Apart (Numbers.joined l) ∧ ∀ x, Has (Numbers.joined l) x ↔ Has l x := by
  induction l using Numbers.joined.induct with
  | case1 a b rest touch ih =>
    rw [Numbers.joined, ite_eq_left touch]
    simp only [filled_cons, List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at f sorted ih
    have ih := ih ⟨by omega, f.2.2⟩ ⟨sorted.1.2, sorted.2.2⟩
    refine ⟨ih.1, fun x => ?_⟩
    rw [ih.2 x, has_cons, has_cons, has_cons, ← or_assoc]
    refine or_congr ?_ Iff.rfl
    simp only
    omega
  | case2 a b rest touch ih =>
    rw [Numbers.joined, ite_eq_right touch]
    rw [filled_cons] at f
    rw [List.pairwise_cons] at sorted
    have ih := ih f.2 sorted.2
    refine ⟨(apart_cons ..).2 ⟨f.1, fun i hi => ?_, ih.1⟩, fun x => by rw [has_cons, has_cons a, ih.2 x]⟩
    obtain ⟨j, hj, l⟩ := (ih.2 i.first).1 ⟨i, hi, Nat.le_refl _, ih.1.1 i hi⟩
    have : b.first ≤ j.first := by
      rcases List.mem_cons.1 hj with rfl | hj
      · exact Nat.le_refl _
      · exact (List.pairwise_cons.1 sorted.2).1 j hj
    omega
  | case3 l short =>
    match l, short with
    | [], _ => simp [Numbers.joined, Apart, Filled]
    | [a], _ => simpa [Numbers.joined, Apart, Filled] using f
    | a :: b :: rest, short => exact (short a b rest rfl).elim

/-- The set of some intervals has their members, and its intervals don't touch. -/
theorem ofIntervals_apart (l : List Interval) (f : Filled l) : Apart (Numbers.ofIntervals l) ∧ ∀ x, Has (Numbers.ofIntervals l) x ↔ Has l x := by
  have sorted := List.pairwise_mergeSort (le := fun (a b : Interval) => decide (a.first ≤ b.first))
    (fun a b c h h' => by simp only [decide_eq_true_eq] at *; omega) (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) l
  have := joined_apart _ (fun i hi => f i (List.mem_mergeSort.1 hi)) (sorted.imp fun h => of_decide_eq_true h)
  refine ⟨this.1, fun x => (this.2 x).trans ?_⟩
  simp only [Has, List.mem_mergeSort]

theorem isSet_apart : ∀ {s : Numbers}, IsSet s → Apart s ∧ ∀ i ∈ s, i.last ≤ last
  | [], _ => by simp [Apart, Filled]
  | [a], h => by simpa [Apart, Filled, IsSet] using h
  | a :: b :: rest, h => by
    have ih := isSet_apart h.2.2
    have first := (apart_cons ..).1 ih.1
    have bound := ih.2 b (List.mem_cons_self ..)
    have h1 := h.1
    have h2 := h.2.1
    refine ⟨(apart_cons ..).2 ⟨h.1, fun i hi => ?_, ih.1⟩, fun i hi => ?_⟩
    · rcases List.mem_cons.1 hi with rfl | hi
      · exact h.2.1
      · have := first.2.1 i hi; omega
    · rcases List.mem_cons.1 hi with rfl | hi
      · omega
      · exact ih.2 i hi

/-! ## Bits and bytes -/

/-- A sum of different powers of two has the bits of those. -/
theorem sum_bits (p : Nat → Bool) (n : Nat) : ((List.range n).map fun i => if p i then 2 ^ i else 0).sum < 2 ^ n ∧
    ∀ k, (((List.range n).map fun i => if p i then 2 ^ i else 0).sum).testBit k = (decide (k < n) && p k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    generalize ((List.range n).map fun i => if p i then 2 ^ i else 0).sum = m at ih
    obtain ⟨small, ih⟩ := ih
    have twice : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ ..
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    refine ⟨by split <;> omega, fun k => ?_⟩
    have eq : m + (if p n then 2 ^ n else 0) = 2 ^ n * (if p n then 1 else 0) + m := by split <;> omega
    rw [eq, Nat.testBit_two_pow_mul_add _ small]
    split
    · rename_i lt
      rw [ih, decide_eq_true lt, decide_eq_true (by omega : k < n + 1)]
    · rename_i ge
      by_cases e : k = n
      · subst e
        cases p k <;> simp
      · obtain ⟨d, rfl⟩ : ∃ d, k = n + (d + 1) := ⟨k - n - 1, by omega⟩
        rw [decide_eq_false (by omega : ¬n + (d + 1) < n + 1), Bool.false_and, show n + (d + 1) - n = d + 1 by omega]
        cases p n <;> simp [Nat.testBit_succ]

theorem sum_filter (p : Nat → Bool) (l : List Nat) : ((l.filter p).map (2 ^ ·)).sum = (l.map fun i => if p i then 2 ^ i else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h, ih]

theorem mod_two_pow_succ (n k : Nat) : n % 2 ^ (k + 1) = if n.testBit k then n % 2 ^ k + 2 ^ k else n % 2 ^ k := by
  rw [Nat.pow_succ, Nat.mod_mul, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ k) with h | h <;> simp [h]

/-- The bits from a place on, as the reader takes them. -/
def At (b : Bytes) (place : Nat) (l : List Bool) : Prop :=
  ∀ k (h : k < l.length), place + k < b.size * 8 ∧ ∃ v, b.u8 ((place + k) / 8) = .ok v ∧ v.testBit ((place + k) % 8) = l[k]

theorem at_append {b : Bytes} {place : Nat} {l m : List Bool} (h : At b place (l ++ m)) : At b place l ∧ At b (place + l.length) m := by
  constructor
  · intro k hk
    have := h k (by rw [List.length_append]; omega)
    rwa [List.getElem_append_left hk] at this
  · intro k hk
    have := h (l.length + k) (by rw [List.length_append]; omega)
    rw [List.getElem_append_right (by omega)] at this
    simpa only [Nat.add_assoc, Nat.add_sub_cancel_left] using this

/-- The bits of a node. -/
def bitsOf (branch n : Nat) : List Bool := (List.range branch).map n.testBit

theorem length_bitsOf (branch n : Nat) : (bitsOf branch n).length = branch := by simp [bitsOf]

theorem length_flatMap_bitsOf (branch : Nat) (l : List Nat) : (l.flatMap (bitsOf branch)).length = branch * l.length := by
  induction l with
  | nil => rfl
  | cons n l ih => rw [List.flatMap_cons, List.length_append, length_bitsOf, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]

theorem bits_at {b : Bytes} {place : Nat} (n : Nat) : ∀ {count : Nat}, At b place (bitsOf count n) → bits b place count = .ok (n % 2 ^ count)
  | 0, _ => by simp [bits, Nat.mod_one]; rfl
  | count + 1, h => by
    have split : bitsOf (count + 1) n = bitsOf count n ++ [n.testBit count] := by simp [bitsOf, List.range_succ]
    rw [split] at h
    have ih := bits_at n (at_append h).1
    obtain ⟨inside, v, read, bit⟩ := (at_append h).2 0 (by simp)
    rw [length_bitsOf, Nat.add_zero] at inside read bit
    unfold bits at ih ⊢
    rw [List.range_succ, List.foldlM_append, ih, mod_two_pow_succ]
    simp only [List.getElem_cons_zero] at bit
    simp only [List.foldlM_cons, List.foldlM_nil, ite_eq_right (by omega : ¬b.size * 8 ≤ place + count), read, bit, bind, Except.bind, pure, Except.pure]

theorem size_pack (l : List Bool) : (pack l).size = (l.length + 7) / 8 := by simp [pack, List.size_toByteArray]

/-- What is packed is read. -/
theorem at_pack (l : List Bool) : At (.ofFile (pack l)) 0 l := by
  intro k hk
  have size : (Bytes.ofFile (pack l)).size = (l.length + 7) / 8 := size_pack l
  have inside : (0 + k) / 8 < (Bytes.ofFile (pack l)).size := by omega
  refine ⟨by omega, _, dite_eq_left inside, ?_⟩
  have sum := sum_bits (fun i => l.getD (8 * (k / 8) + i) false) 8
  simp only [Bytes.get, Bytes.ofFile, pack, List.getElem_toByteArray, List.getElem_map, List.getElem_range, Nat.zero_add, UInt8.toNat_ofNat']
  rw [Nat.mod_eq_of_lt sum.1, sum.2, decide_eq_true (Nat.mod_lt _ (by omega)), Bool.true_and, Nat.div_add_mod, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
    Option.getD_some]

/-! ## One node -/

/-- Whether all numbers of an interval are in a set. -/
def isFull (s : Numbers) (first count : Nat) : Bool := s.any fun i => i.first ≤ first && first + count ≤ i.last + 1

/-- Whether some number of an interval is in a set. -/
def meets (s : Numbers) (first count : Nat) : Bool := s.any fun i => i.first < first + count && first ≤ i.last

/-- A node as `nodesOf` writes it, and the nodes below it. -/
def node (s : Numbers) (branch left start : Nat) : Nat × List Nat :=
  if isFull s start (branch ^ left * branch) then (0, []) else
    let children := (List.range branch).filter fun i => meets s (start + i * branch ^ left) (branch ^ left)
    ((children.map (2 ^ ·)).sum, children.map fun i => start + i * branch ^ left)

theorem nodesOf_succ (s : Numbers) (branch left : Nat) (nodes : List Nat) : nodesOf s branch (left + 1) nodes =
    (nodes.map (node s branch left)).map (·.1) ++ nodesOf s branch left ((nodes.map (node s branch left)).flatMap (·.2)) := rfl

/-- What `levels` does with a node. -/
def visit (b : Bytes) (branch left : Nat) : List Nat × Nat × List Interval → Nat → Read (List Nat × Nat × List Interval) :=
  fun (next, at_, found) start => do
    let node ← bits b at_ branch
    let at_ := at_ + branch
    if node = 0 then return (next, at_, charactersOf (start + 0) (branch ^ left * branch) ++ found)
    let children := (List.range branch).filter node.testBit
    if left = 0 then return (next, at_, children.flatMap (fun i => charactersOf (start + 0 + i) 1) ++ found)
    else return ((children.map fun i => start + i * branch ^ left).reverse ++ next, at_, found)

theorem levels_succ (b : Bytes) (branch left : Nat) (nodes : List Nat) (at_ : Nat) (found : List Interval) : levels b branch 0 (left + 1) nodes at_ found =
    (do let (next, at_, found) ← nodes.foldlM (visit b branch left) ([], at_, found); levels b branch 0 left next.reverse at_ found) := rfl

theorem meets_iff {s : Numbers} (f : Filled s) {first count : Nat} (pos : 0 < count) :
    meets s first count = true ↔ ∃ x, Has s x ∧ first ≤ x ∧ x < first + count := by
  simp only [meets, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, h⟩
    have := f i hi
    exact ⟨max i.first first, ⟨i, hi, by omega⟩, by omega⟩
  · rintro ⟨x, ⟨i, hi, h⟩, h'⟩
    exact ⟨i, hi, by omega⟩

/-- A number below a node is below one of its children. -/
theorem below_child {start width branch x : Nat} (pos : 0 < width) :
    (start ≤ x ∧ x < start + width * branch) ↔ ∃ i, i < branch ∧ start + i * width ≤ x ∧ x < start + i * width + width := by
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨(x - start) / width, (Nat.div_lt_iff_lt_mul pos).2 (by rw [Nat.mul_comm]; omega), ?_⟩
    have less := Nat.mod_lt (x - start) pos
    have := Nat.div_add_mod (x - start) width
    rw [Nat.mul_comm] at this
    omega
  · rintro ⟨i, hi, h⟩
    have : (i + 1) * width ≤ branch * width := Nat.mul_le_mul_right _ hi
    rw [Nat.succ_mul, Nat.mul_comm branch] at this
    omega

theorem has_charactersOf {first count x : Nat} (pos : 0 < count) (few : first + count ≤ last + 1) :
    Filled (charactersOf first count) ∧ (Has (charactersOf first count) x ↔ first ≤ x ∧ x < first + count) := by
  rw [charactersOf, ite_eq_right (by omega)]
  simp only [Filled, Has, List.mem_singleton, forall_eq, exists_eq_left]
  omega

/-- A node is read as it was written: what is found below it now, and what is left to its children. -/
theorem visit_node {s : Numbers} (f : Filled s) (few : ∀ i ∈ s, i.last ≤ last) {b : Bytes}
    {branch left start at_ : Nat} (pos : 0 < branch)
    (has : meets s start (branch ^ left * branch) = true) (read : At b at_ (bitsOf branch (node s branch left start).1)) (next : List Nat) (found : List Interval) :
    ∃ new, visit b branch left (next, at_, found) start = .ok ((if left = 0 then [] else (node s branch left start).2.reverse) ++ next, at_ + branch, new ++ found) ∧
      Filled new ∧ ∀ x, Has new x ↔ (isFull s start (branch ^ left * branch) = true ∨ left = 0) ∧ Has s x ∧ start ≤ x ∧ x < start + branch ^ left * branch := by
  have wide : 0 < branch ^ left := Nat.pow_pos pos
  have wider : 0 < branch ^ left * branch := Nat.mul_pos wide pos
  have value := bits_at _ read
  by_cases full : isFull s start (branch ^ left * branch) = true
  · refine ⟨charactersOf start (branch ^ left * branch), ?_, ?_⟩
    · simp only [node, ite_eq_left full, Nat.zero_mod] at value ⊢
      simp [visit, value, bind, Except.bind, pure, Except.pure]
    · obtain ⟨i, hi, h⟩ := List.any_eq_true.1 full
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have := few i hi
      refine ⟨(has_charactersOf (x := 0) wider (by omega)).1, fun x => (has_charactersOf wider (by omega)).2.trans ?_⟩
      exact ⟨fun hx => ⟨.inl full, ⟨i, hi, by omega⟩, hx⟩, fun hx => hx.2.2⟩
  · let p := fun i => meets s (start + i * branch ^ left) (branch ^ left)
    have own : node s branch left start = ((((List.range branch).filter p).map (2 ^ ·)).sum, ((List.range branch).filter p).map fun i => start + i * branch ^ left) := by
      rw [node, ite_eq_right full]
    have sum := sum_bits p branch
    rw [← sum_filter] at sum
    rw [own] at value ⊢
    simp only [Nat.mod_eq_of_lt sum.1] at value ⊢
    generalize (((List.range branch).filter p).map (2 ^ ·)).sum = n at value sum
    have children : (List.range branch).filter n.testBit = (List.range branch).filter p :=
      List.filter_congr fun i hi => by rw [sum.2, decide_eq_true (List.mem_range.1 hi), Bool.true_and]
    have child_iff : ∀ i, i ∈ (List.range branch).filter p ↔ i < branch ∧ p i = true := fun i => by rw [List.mem_filter, List.mem_range]
    have nonzero : n ≠ 0 := by
      rintro rfl
      obtain ⟨x, hx, inside⟩ := (meets_iff f wider).1 has
      obtain ⟨i, hi, h⟩ := (below_child wide).1 inside
      have := sum.2 i
      rw [Nat.zero_testBit, decide_eq_true hi, Bool.true_and, show p i = true from (meets_iff f wide).2 ⟨x, hx, h⟩] at this
      exact Bool.noConfusion this
    by_cases leaf : left = 0
    · subst leaf
      refine ⟨((List.range branch).filter p).flatMap fun i => charactersOf (start + i) 1, ?_, ?_⟩
      · simp [visit, value, nonzero, children, bind, Except.bind, pure, Except.pure]
      · have one : ∀ i ∈ (List.range branch).filter p, Has s (start + i) := fun i hi => by
          obtain ⟨x, hx, h⟩ := (meets_iff f wide).1 ((child_iff i).1 hi).2
          simp only [Nat.pow_zero, Nat.mul_one] at h
          rwa [show start + i = x by omega]
        have small : ∀ x, Has s x → x + 1 ≤ last + 1 := fun x ⟨i, hi, h⟩ => by have := few i hi; omega
        constructor
        · intro j hj
          obtain ⟨i, hi, hj⟩ := List.mem_flatMap.1 hj
          exact (has_charactersOf (x := 0) Nat.one_pos (small _ (one i hi))).1 j hj
        · intro x
          rw [has_flatMap]
          constructor
          · rintro ⟨i, hi, h⟩
            have h := (has_charactersOf Nat.one_pos (small _ (one i hi))).2.1 h
            obtain rfl : x = start + i := by omega
            exact ⟨.inr rfl, one i hi, by have := ((child_iff i).1 hi).1; rw [Nat.pow_zero, Nat.one_mul]; omega⟩
          · rintro ⟨-, hx, h⟩
            obtain ⟨i, hi, h⟩ := (below_child wide).1 h
            have mem := (child_iff i).2 ⟨hi, (meets_iff f wide).2 ⟨x, hx, h⟩⟩
            simp only [Nat.pow_zero, Nat.mul_one] at h
            exact ⟨i, mem, (has_charactersOf Nat.one_pos (small _ (one i mem))).2.2 h⟩
    · refine ⟨[], ?_, by simp [Filled], fun x => ?_⟩
      · simp [visit, value, nonzero, children, leaf, bind, Except.bind, pure, Except.pure]
      · simp [has_nil, full, leaf]

/-! ## All nodes -/

/-- The nodes of one level are read as they were written. -/
theorem visit_nodes {s : Numbers} (f : Filled s) (few : ∀ i ∈ s, i.last ≤ last) {b : Bytes} {branch left : Nat} (pos : 0 < branch) :
    ∀ (nodes : List Nat) (next : List Nat) (at_ : Nat) (found : List Interval), (∀ n ∈ nodes, meets s n (branch ^ left * branch) = true) →
    At b at_ (((nodes.map (node s branch left)).map (·.1)).flatMap (bitsOf branch)) →
    ∃ new, nodes.foldlM (visit b branch left) (next, at_, found) =
        .ok ((if left = 0 then [] else ((nodes.map (node s branch left)).flatMap (·.2)).reverse) ++ next, at_ + branch * nodes.length, new ++ found) ∧
      Filled new ∧ ∀ x, Has new x ↔ ∃ n ∈ nodes, (isFull s n (branch ^ left * branch) = true ∨ left = 0) ∧ Has s x ∧ n ≤ x ∧ x < n + branch ^ left * branch
  | [], next, at_, found, _, _ => ⟨[], by simp [pure, Except.pure], by simp [Filled], by simp [Has]⟩
  | start :: nodes, next, at_, found, has, read => by
    simp only [List.map_cons, List.flatMap_cons] at read ⊢
    have read := at_append read
    rw [length_bitsOf] at read
    obtain ⟨new, eq, full, mem⟩ := visit_node f few pos (has start (List.mem_cons_self ..)) read.1 next found
    obtain ⟨new', eq', full', mem'⟩ := visit_nodes f few pos nodes ((if left = 0 then [] else (node s branch left start).2.reverse) ++ next)
      (at_ + branch) (new ++ found) (fun n hn => has n (List.mem_cons_of_mem _ hn)) read.2
    refine ⟨new' ++ new, ?_, (filled_append ..).2 ⟨full', full⟩, fun x => ?_⟩
    · rw [List.foldlM_cons, eq]
      simp only [bind, Except.bind]
      rw [eq', List.length_cons, Nat.mul_succ, List.append_assoc new', Nat.add_assoc at_, Nat.add_comm branch]
      split <;> simp
    · simp only [has_append, mem, mem', List.mem_cons, exists_eq_or_imp, or_comm]

/-- Reading the levels that `nodesOf` wrote finds the members of the set below the nodes. -/
theorem levels_nodesOf {s : Numbers} (f : Filled s) (few : ∀ i ∈ s, i.last ≤ last) {b : Bytes} {branch : Nat} (pos : 0 < branch) :
    ∀ (left : Nat) (nodes : List Nat) (at_ : Nat) (found : List Interval), (∀ n ∈ nodes, meets s n (branch ^ left * branch) = true) → Filled found →
    At b at_ ((nodesOf s branch (left + 1) nodes).flatMap (bitsOf branch)) →
    ∃ all, levels b branch 0 (left + 1) nodes at_ found = .ok (all, at_ + branch * (nodesOf s branch (left + 1) nodes).length) ∧
      Filled all ∧ ∀ x, Has all x ↔ Has found x ∨ (Has s x ∧ ∃ n ∈ nodes, n ≤ x ∧ x < n + branch ^ left * branch) := by
  intro left
  induction left with
  | zero =>
    intro nodes at_ found has full read
    rw [nodesOf_succ, List.flatMap_append] at read
    obtain ⟨new, eq, full', mem⟩ := visit_nodes f few pos nodes [] at_ found has (at_append read).1
    refine ⟨new ++ found, ?_, (filled_append ..).2 ⟨full', full⟩, fun x => ?_⟩
    · rw [levels_succ, eq]
      simp [nodesOf, levels, bind, Except.bind, pure, Except.pure]
    · rw [has_append, mem, or_comm]
      refine or_congr Iff.rfl ⟨?_, ?_⟩
      · rintro ⟨n, hn, -, hx, h⟩; exact ⟨hx, n, hn, h⟩
      · rintro ⟨hx, n, hn, h⟩; exact ⟨n, hn, .inr rfl, hx, h⟩
  | succ left ih =>
    intro nodes at_ found has full read
    have wide : 0 < branch ^ (left + 1) := Nat.pow_pos pos
    rw [nodesOf_succ, List.flatMap_append] at read
    have read := at_append read
    obtain ⟨new, eq, full', mem⟩ := visit_nodes f few pos nodes [] at_ found has read.1
    have size : (((nodes.map (node s branch (left + 1))).map (·.1)).flatMap (bitsOf branch)).length = branch * nodes.length := by
      rw [length_flatMap_bitsOf, List.length_map, List.length_map]
    rw [size] at read
    -- the children are those parts of the nodes that are not full where the set has something
    have child : ∀ c, c ∈ (nodes.map (node s branch (left + 1))).flatMap (·.2) ↔ ∃ n ∈ nodes, isFull s n (branch ^ (left + 1) * branch) = false ∧
        ∃ i, i < branch ∧ meets s (n + i * branch ^ (left + 1)) (branch ^ (left + 1)) = true ∧ n + i * branch ^ (left + 1) = c := by
      intro c
      rw [List.flatMap_map, List.mem_flatMap]
      refine exists_congr fun n => and_congr_right fun _ => ?_
      cases h : isFull s n (branch ^ (left + 1) * branch) <;> simp [node, h, and_assoc]
    obtain ⟨all, eq', full'', mem'⟩ := ih ((nodes.map (node s branch (left + 1))).flatMap (·.2)) (at_ + branch * nodes.length) (new ++ found)
      (fun c hc => by obtain ⟨n, -, -, i, -, h, rfl⟩ := (child c).1 hc; exact h) ((filled_append ..).2 ⟨full', full⟩) read.2
    refine ⟨all, ?_, full'', fun x => ?_⟩
    · rw [levels_succ, eq]
      simp only [bind, Except.bind, ite_eq_right (Nat.succ_ne_zero left), List.append_nil, List.reverse_reverse]
      rw [eq', nodesOf_succ s branch (left + 1), List.length_append, List.length_map, List.length_map, Nat.mul_add, Nat.add_assoc]
    · rw [mem', has_append, mem, or_comm (b := Has found x), or_assoc]
      refine or_congr Iff.rfl ⟨?_, ?_⟩
      · rintro (⟨n, hn, -, hx, h⟩ | ⟨hx, c, hc, h⟩)
        · exact ⟨hx, n, hn, h⟩
        · obtain ⟨n, hn, -, i, hi, -, rfl⟩ := (child c).1 hc
          exact ⟨hx, n, hn, (below_child wide).2 ⟨i, hi, h⟩⟩
      · rintro ⟨hx, n, hn, h⟩
        cases full : isFull s n (branch ^ (left + 1) * branch) with
        | true => exact .inl ⟨n, hn, .inl full, hx, h⟩
        | false =>
          obtain ⟨i, hi, h⟩ := (below_child wide).1 h
          exact .inr ⟨hx, _, (child _).2 ⟨n, hn, full, i, hi, (meets_iff f wide).2 ⟨x, hx, h⟩, rfl⟩, h⟩

/-! ## The whole set -/

theorem foldl_max (l : List Nat) : ∀ a, a ≤ l.foldl max a ∧ (∀ x ∈ l, x ≤ l.foldl max a) ∧ ∀ m, a ≤ m → (∀ x ∈ l, x ≤ m) → l.foldl max a ≤ m := by
  induction l with
  | nil => simp
  | cons b l ih =>
    intro a
    obtain ⟨h, h', h''⟩ := ih (max a b)
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨by omega, ⟨by omega, h'⟩, fun m ha hb => h'' m (by omega) hb.2⟩

/-- The tree that `encode` writes for a kind of tree and a height. -/
def tree (s : Numbers) (kind branch height : Nat) : List Bool := bitsOf 8 (kind + 4 * height) ++ (nodesOf s branch height [0]).flatMap (bitsOf branch)

theorem length_tree (s : Numbers) (kind branch height : Nat) : (tree s kind branch height).length = 8 + branch * (nodesOf s branch height [0]).length := by
  rw [tree, List.length_append, length_bitsOf, length_flatMap_bitsOf]

/-- The first byte is the header. -/
theorem header_tree (s : Numbers) {kind branch height : Nat} (few : kind < 4) (low : height < 32) :
    (Bytes.ofFile (pack (tree s kind branch height))).u8 0 = .ok (kind + 4 * height) := by
  have read := (at_append (at_pack (tree s kind branch height))).1
  obtain ⟨-, v, eq, -⟩ := read 0 (by simp [bitsOf])
  rw [show (0 + 0) / 8 = 0 from rfl] at eq
  rw [eq]
  congr 1
  have byte : v < 2 ^ 8 := by
    unfold Bytes.u8 at eq
    split at eq
    · injection eq with eq
      rw [← eq]
      exact UInt8.toNat_lt _
    · exact nomatch eq
  refine Nat.eq_of_testBit_eq fun k => ?_
  by_cases h : k < 8
  · obtain ⟨-, w, eq', bit⟩ := read k (by simpa [bitsOf] using h)
    rw [show (0 + k) / 8 = 0 by omega, eq] at eq'
    injection eq' with eq'
    rw [show (0 + k) % 8 = k by omega, ← eq'] at bit
    rw [bit]
    simp [bitsOf]
  · have wide : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le byte wide), Nat.testBit_lt_two_pow (by omega)]

/-- A tree that is high enough for the set is read as it was written. -/
theorem decode_tree {s : Numbers} (is : IsSet s) {kind branch most left : Nat} (few : kind < 4) (kinds : branches[kind]? = some (branch, most))
    (pos : 0 < branch) (low : most < 32) (fits : left + 1 ≤ most) (nonempty : s ≠ []) (high : ∀ i ∈ s, i.last < branch ^ (left + 1)) :
    decode (.ofFile (pack (tree s kind branch (left + 1)))) 0 = .ok (s, (pack (tree s kind branch (left + 1))).size) := by
  obtain ⟨apart, bound⟩ := isSet_apart is
  have below : ∀ x, Has s x → 0 ≤ x ∧ x < 0 + branch ^ left * branch := fun x ⟨i, hi, h⟩ => by
    have := high i hi; rw [Nat.pow_succ] at this; omega
  have has : meets s 0 (branch ^ left * branch) = true := by
    obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil s nonempty
    have h : Has s i.first := ⟨i, hi, Nat.le_refl _, apart.1 i hi⟩
    exact (meets_iff apart.1 (Nat.mul_pos (Nat.pow_pos pos) pos)).2 ⟨_, h, below _ h⟩
  have read := (at_append (at_pack (tree s kind branch (left + 1)))).2
  rw [length_bitsOf] at read
  obtain ⟨all, eq, full, mem⟩ := levels_nodesOf apart.1 bound pos left [0] (0 + 8) [] (by simpa using has) (by simp [Filled]) read
  have back := ofIntervals_apart all full
  have same : Numbers.ofIntervals all = s := apart_ext back.1 apart fun x => by
    rw [back.2, mem]
    simp only [has_nil, false_or, List.mem_singleton, exists_eq_left]
    exact ⟨And.left, fun h => ⟨h, below x h⟩⟩
  rw [size_pack, length_tree]
  simp only [decode, header_tree s few (by omega : left + 1 < 32), bind, Except.bind, show (kind + 4 * (left + 1)) / 4 % 32 = left + 1 by omega,
    show (kind + 4 * (left + 1)) % 4 = kind by omega, kinds, ite_eq_right (by omega : ¬most < left + 1), ite_eq_right (Nat.succ_ne_zero left)]
  rw [Nat.zero_add] at eq
  simp only [eq, same, pure, Except.pure]

/-- spec 064 FR25: a sparse bit set that is written is read again. -/
theorem decode_encode (s : Numbers) (is : IsSet s) (kind : Nat) (few : kind < 4) :
    decode (.ofFile (encode s kind)) 0 = .ok (s, (encode s kind).size) := by
  obtain ⟨branch, most, kinds, pos, low, high⟩ : ∃ branch most, branches[kind]? = .some (branch, most) ∧ 0 < branch ∧ most < 32 ∧ last < branch ^ most := by
    match kind, few with
    | 0, _ => exact ⟨2, 31, rfl, by decide⟩
    | 1, _ => exact ⟨4, 16, rfl, by decide⟩
    | 2, _ => exact ⟨8, 11, rfl, by decide⟩
    | 3, _ => exact ⟨32, 7, rfl, by decide⟩
  have kinds' : branches.getD kind (4, 16) = (branch, most) := by rw [List.getD_eq_getElem?_getD, kinds]; rfl
  by_cases nonempty : s = []
  · subst nonempty
    have eq : encode [] kind = pack (tree [] kind branch 0) := by simp only [encode, kinds']; rfl
    rw [eq, size_pack, length_tree]
    simp only [decode, header_tree [] few (by omega : 0 < 32), bind, Except.bind, show (kind + 4 * 0) / 4 % 32 = 0 by omega,
      show (kind + 4 * 0) % 4 = kind by omega, kinds, ite_eq_right (Nat.not_lt_zero most), ite_eq_left]
    simp [nodesOf, pure, Except.pure]
  · have top := foldl_max (s.map (·.last)) 0
    have bound := (isSet_apart is).2
    have least := top.2.2 last (Nat.zero_le _) (by simpa using bound)
    obtain ⟨height, find, positive, fits, enough⟩ : ∃ height,
        ((List.range (most + 1)).find? fun h => 0 < h && (s.map (·.last)).foldl max 0 < branch ^ h) = .some height ∧
        0 < height ∧ height ≤ most ∧ (s.map (·.last)).foldl max 0 < branch ^ height := by
      cases find : (List.range (most + 1)).find? fun h => 0 < h && (s.map (·.last)).foldl max 0 < branch ^ h with
      | none =>
        have none := List.find?_eq_none.1 find most (List.mem_range.2 (Nat.lt_succ_self _))
        have : 0 < most := Nat.pos_of_ne_zero fun h => by rw [h, Nat.pow_zero] at high; exact absurd high (by decide)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at none
        exact (none ⟨this, by omega⟩).elim
      | some height =>
        have found := List.find?_some find
        simp only [Bool.and_eq_true, decide_eq_true_eq] at found
        exact ⟨height, rfl, found.1, Nat.le_of_lt_succ (List.mem_range.1 (List.mem_of_find?_eq_some find)), found.2⟩
    obtain ⟨left, rfl⟩ : ∃ left, height = left + 1 := ⟨height - 1, by omega⟩
    have eq : encode s kind = pack (tree s kind branch (left + 1)) := by
      simp only [encode, kinds', find, Option.getD_some, List.isEmpty_iff, ite_eq_right nonempty]
      rfl
    rw [eq]
    exact decode_tree is few kinds pos low fits nonempty fun i hi => Nat.lt_of_le_of_lt (top.2.1 _ (List.mem_map_of_mem hi)) enough

end Fonts.Incremental.BitSet
