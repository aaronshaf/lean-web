import Compression.PrefixCode

/-!
# Kraft's inequality

RFC 1951 §3.2.2 gives each symbol a code from nothing but the lengths of the codes, "using consecutive values for all codes of the
same length". So the series of bits that begin with a code follow each other from the shortest codes to the longest, and there
is room for all of them exactly when their number, Kraft's sum, is not more than there are series.
-/

namespace Compression

/-- Whether one series of bits is the beginning of the other. -/
def Meets (c d : List Bool) : Prop := c <+: d ∨ d <+: c

namespace Tree

/-- Whether there is room for a code: it is not the beginning of another one, nor has one as its beginning. -/
def Free : Tree → List Bool → Prop
  | unused, _ => True
  | symbol _, _ => False
  | node _ _, [] => False
  | node l _, false :: bs => l.Free bs
  | node _ r, true :: bs => r.Free bs

theorem insert_unused {s : Nat} (b : Bool) (bs : List Bool) :
    insert s (b :: bs) unused = (insert s bs unused).map fun t => if b then node unused t else node t unused := by
  rw [insert.eq_def]
  dsimp only
  cases insert s bs unused <;> cases b <;> rfl

theorem insert_zero {s : Nat} (bs : List Bool) (l r : Tree) :
    insert s (false :: bs) (node l r) = (l.insert s bs).map (node · r) := by
  rw [insert.eq_def]
  dsimp only
  cases l.insert s bs <;> rfl

theorem insert_one {s : Nat} (bs : List Bool) (l r : Tree) :
    insert s (true :: bs) (node l r) = (r.insert s bs).map (node l ·) := by
  rw [insert.eq_def]
  dsimp only
  cases r.insert s bs <;> rfl

theorem insert_isSome {s : Nat} : (code : List Bool) → (t : Tree) → ((t.insert s code).isSome ↔ t.Free code)
  | [], unused | [], symbol _ | [], node _ _ | _ :: _, symbol _ => by simp [insert, Free]
  | b :: bs, unused => by simpa [insert_unused, Free] using insert_isSome (s := s) bs unused
  | false :: bs, node l r => by simpa [insert_zero, Free] using insert_isSome (s := s) bs l
  | true :: bs, node l r => by simpa [insert_one, Free] using insert_isSome (s := s) bs r

theorem meets_nil (d : List Bool) : Meets [] d := .inl List.nil_prefix

theorem meets_cons {b b' : Bool} {bs ds : List Bool} : Meets (b :: bs) (b' :: ds) ↔ b = b' ∧ Meets bs ds := by
  unfold Meets
  rw [List.cons_prefix_cons, List.cons_prefix_cons]
  constructor
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact ⟨rfl, .inl h⟩
    · exact ⟨rfl, .inr h⟩
  · rintro ⟨rfl, h | h⟩
    · exact .inl ⟨rfl, h⟩
    · exact .inr ⟨rfl, h⟩

/-- After a code is in the tree there is room for the same codes, but for those that meet it. -/
theorem free_insert {s : Nat} : (code : List Bool) → (t : Tree) → {t' : Tree} → t.insert s code = some t' →
    (d : List Bool) → (t'.Free d ↔ t.Free d ∧ ¬ Meets code d)
  | [], unused, t', h, d => by
    cases h
    simp [Free, meets_nil]
  | [], symbol _, _, h, _ => by cases h
  | [], node _ _, _, h, _ => by cases h
  | _ :: _, symbol _, _, h, _ => by cases h
  | b :: bs, unused, _, h, d => by
    rw [insert_unused] at h
    obtain ⟨t, hi, rfl⟩ := Option.map_eq_some_iff.mp h
    have ih := free_insert bs unused hi
    cases d with
    | nil => cases b <;> simp [Free, Meets]
    | cons b' ds => cases b <;> cases b' <;> simp [Free, meets_cons, ih ds]
  | false :: bs, node l r, _, h, d => by
    rw [insert_zero] at h
    obtain ⟨l', hi, rfl⟩ := Option.map_eq_some_iff.mp h
    have ih := free_insert bs l hi
    cases d with
    | nil => simp [Free]
    | cons b' ds => cases b' <;> simp [Free, meets_cons, ih ds]
  | true :: bs, node l r, _, h, d => by
    rw [insert_one] at h
    obtain ⟨r', hi, rfl⟩ := Option.map_eq_some_iff.mp h
    have ih := free_insert bs r hi
    cases d with
    | nil => simp [Free]
    | cons b' ds => cases b' <;> simp [Free, meets_cons, ih ds]

/-- Several codes get into a tree exactly when there is room for each and no two of them meet. -/
theorem insertAll_isSome : (codes : List (Nat × List Bool)) → (t : Tree) →
    ((insertAll codes t).isSome ↔ (∀ c ∈ codes, t.Free c.2) ∧ codes.Pairwise fun c d => ¬ Meets c.2 d.2)
  | [], t => by simp [insertAll]
  | (s, code) :: codes, t => by
    rw [insertAll, List.pairwise_cons]
    cases hi : t.insert s code with
    | none =>
      have : ¬ t.Free code := by rw [← insert_isSome (s := s), hi]; simp
      simp [this]
    | some t' =>
      have : t.Free code := by rw [← insert_isSome (s := s), hi]; rfl
      dsimp only
      rw [insertAll_isSome codes t']
      simp only [free_insert code t hi, List.mem_cons, forall_eq_or_imp, this, true_and]
      constructor
      · rintro ⟨h, hp⟩
        exact ⟨fun c hc => (h c hc).1, fun c hc => (h c hc).2, hp⟩
      · rintro ⟨h, h', hp⟩
        exact ⟨fun c hc => ⟨h c hc, h' c hc⟩, hp⟩

/-- Whether no code is longer than `n` bits. -/
def Within : (n : Nat) → Tree → Prop
  | _, unused | _, symbol _ => True
  | 0, node _ _ => False
  | n + 1, node l r => l.Within n ∧ r.Within n

/-- How many of the series of `n` bits begin with a code. -/
def weight : (n : Nat) → Tree → Nat
  | _, unused | 0, node _ _ => 0
  | n, symbol _ => 2 ^ n
  | n + 1, node l r => l.weight n + r.weight n

theorem weight_le : {n : Nat} → {t : Tree} → t.Within n → t.weight n ≤ 2 ^ n
  | _, unused, _ => by simp [weight]
  | _, symbol _, _ => by simp [weight]
  | n + 1, node l r, h => by
    have := weight_le h.1
    have := weight_le h.2
    rw [weight, Nat.pow_succ]
    omega

/-- All of them do when the tree has no edge without a symbol. -/
theorem weight_eq : {n : Nat} → {t : Tree} → t.Within n → (t.weight n = 2 ^ n ↔ t.isComplete = true)
  | n, unused, _ => by
    have := Nat.pow_pos (n := n) (show 0 < 2 by decide)
    simp only [weight, isComplete, Bool.false_eq_true, iff_false]
    omega
  | _, symbol _, _ => by simp [weight, isComplete]
  | n + 1, node l r, h => by
    have hl := weight_le h.1
    have hr := weight_le h.2
    rw [weight, isComplete, Bool.and_eq_true, ← weight_eq h.1, ← weight_eq h.2, Nat.pow_succ]
    omega

theorem weight_insert {s : Nat} : {n : Nat} → (code : List Bool) → (t : Tree) → {t' : Tree} → code.length ≤ n → t.Within n →
    t.insert s code = some t' → t'.Within n ∧ t'.weight n = t.weight n + 2 ^ (n - code.length)
  | n, [], unused, _, _, _, h => by cases h; simp [Within, weight]
  | _, [], symbol _, _, _, _, h | _, [], node _ _, _, _, _, h | _, _ :: _, symbol _, _, _, _, h => by cases h
  | n + 1, b :: bs, unused, _, hn, _, h => by
    rw [insert_unused] at h
    obtain ⟨t, hi, rfl⟩ := Option.map_eq_some_iff.mp h
    have ⟨hw, hs⟩ := weight_insert (n := n) bs unused (Nat.le_of_succ_le_succ hn) (by simp [Within]) hi
    cases b <;> simp [Within, weight, hw, hs]
  | n + 1, false :: bs, node l r, _, hn, ht, h => by
    rw [insert_zero] at h
    obtain ⟨l', hi, rfl⟩ := Option.map_eq_some_iff.mp h
    have ⟨hw, hs⟩ := weight_insert (n := n) bs l (Nat.le_of_succ_le_succ hn) ht.1 hi
    refine ⟨⟨hw, ht.2⟩, ?_⟩
    rw [weight, weight, hs, List.length_cons, Nat.add_sub_add_right]
    omega
  | n + 1, true :: bs, node l r, _, hn, ht, h => by
    rw [insert_one] at h
    obtain ⟨r', hi, rfl⟩ := Option.map_eq_some_iff.mp h
    have ⟨hw, hs⟩ := weight_insert (n := n) bs r (Nat.le_of_succ_le_succ hn) ht.2 hi
    refine ⟨⟨ht.1, hw⟩, ?_⟩
    rw [weight, weight, hs, List.length_cons, Nat.add_sub_add_right]
    omega

theorem insertAll_node : (codes : List (Nat × List Bool)) → (l r : Tree) → {t : Tree} → insertAll codes (node l r) = some t →
    ∃ l' r', t = node l' r'
  | [], l, r, _, h => by cases h; exact ⟨l, r, rfl⟩
  | (_, []) :: _, _, _, _, h => by simp [insertAll, insert] at h
  | (s, false :: bs) :: codes, l, r, _, h => by
    rw [insertAll, insert_zero] at h
    cases hi : l.insert s bs with
    | none => rw [hi] at h; cases h
    | some l' => rw [hi] at h; exact insertAll_node codes l' r h
  | (s, true :: bs) :: codes, l, r, _, h => by
    rw [insertAll, insert_one] at h
    cases hi : r.insert s bs with
    | none => rw [hi] at h; cases h
    | some r' => rw [hi] at h; exact insertAll_node codes l r' h

theorem full?_isSome : (t : Tree) → (t.full?.isSome ↔ t.isComplete = true)
  | unused | symbol _ => by simp [full?, isComplete]
  | node l r => by
    rw [isComplete, Bool.and_eq_true, ← full?_isSome l, ← full?_isSome r, full?]
    cases l.full? <;> cases r.full? <;> simp

theorem weight_insertAll {n : Nat} : (codes : List (Nat × List Bool)) → (t : Tree) → {t' : Tree} →
    (∀ c ∈ codes, c.2.length ≤ n) → t.Within n → insertAll codes t = some t' →
    t'.Within n ∧ t'.weight n = t.weight n + (codes.map fun c => 2 ^ (n - c.2.length)).sum
  | [], t, _, _, ht, h => by cases h; exact ⟨ht, rfl⟩
  | (s, code) :: codes, t, t', hc, ht, h => by
    rw [insertAll] at h
    cases hi : t.insert s code with
    | none => rw [hi] at h; cases h
    | some t₁ =>
      rw [hi] at h
      have ⟨hw, hs⟩ := weight_insert code t (hc _ (List.mem_cons_self ..)) ht hi
      have ⟨hw', hs'⟩ := weight_insertAll codes t₁ (fun c h => hc c (List.mem_cons_of_mem _ h)) hw h
      refine ⟨hw', ?_⟩
      rw [hs', hs, List.map_cons, List.sum_cons, Nat.add_assoc]

end Tree

/-! ## The codes of some lengths -/

theorem codeBits_length : (length code : Nat) → (codeBits length code).length = length
  | 0, _ => rfl
  | length + 1, code => by rw [codeBits, List.length_cons, codeBits_length length code]

/-- The first bits of a code are those of a smaller number. -/
theorem codeBits_add (more : Nat) : (length code : Nat) →
    codeBits (length + more) code = codeBits length (code >>> more) ++ codeBits more code
  | 0, _ => by rw [Nat.zero_add]; rfl
  | length + 1, code => by
    rw [Nat.succ_add, codeBits, codeBits, codeBits_add more length code, List.cons_append, Nat.testBit_shiftRight,
      Nat.add_comm more]

theorem codeBits_inj : (length : Nat) → {c d : Nat} → codeBits length c = codeBits length d → c % 2 ^ length = d % 2 ^ length
  | 0, c, d, _ => by rw [Nat.pow_zero, Nat.mod_one, Nat.mod_one]
  | length + 1, c, d, h => by
    rw [codeBits, codeBits, List.cons.injEq] at h
    rw [Nat.mod_pow_succ, Nat.mod_pow_succ, ← Nat.toNat_testBit, ← Nat.toNat_testBit, h.1, codeBits_inj length h.2]

/-- Two codes meet when the first bits of the longer one are the shorter one. -/
theorem meets_codeBits {length more c d : Nat} (hc : c < 2 ^ length) (hd : d < 2 ^ (length + more))
    (h : Meets (codeBits length c) (codeBits (length + more) d)) : c = d / 2 ^ more := by
  have hp : codeBits length c <+: codeBits (length + more) d := by
    rcases h with h | h
    · exact h
    · have hl := h.length_le
      rw [codeBits_length, codeBits_length] at hl
      have : more = 0 := by omega
      subst this
      rw [h.eq_of_length (by rw [codeBits_length, codeBits_length]; rfl)]
      exact List.prefix_rfl
  obtain ⟨rest, hr⟩ := hp
  rw [codeBits_add] at hr
  have := codeBits_inj length (List.append_inj hr (by rw [codeBits_length, codeBits_length])).1
  rw [Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt] at this
  · exact this
  · rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), ← Nat.pow_add]
    exact hd

/-- Kraft's sum of some lengths, in units of the longest codes: how many of the series of `most` bits begin with a code, if no
two codes meet. A length of 0 is of a symbol without a code. -/
def kraft (most : Nat) (lengths : List Nat) : Nat := (lengths.map fun l => if l = 0 then 0 else 2 ^ (most - l)).sum

/-- The part of the sum that the lengths up to `m` have. -/
def upTo (most m : Nat) (lengths : List Nat) : Nat := (lengths.map fun l => if l = 0 ∨ m < l then 0 else 2 ^ (most - l)).sum

/-- The smallest code of a length (RFC 1951 §3.2.2, step 2). -/
def first (lengths : List Nat) : Nat → Nat
  | 0 => 0
  | l + 1 => (first lengths l + if l = 0 then 0 else lengths.count l) * 2

theorem smallestCodes_eq (lengths : List Nat) : (left l : Nat) →
    smallestCodes lengths left (l + 1) (first lengths l) = (List.range' (l + 1) left).map (first lengths)
  | 0, _ => rfl
  | left + 1, l => by
    have : (first lengths l + if l + 1 = 1 then 0 else lengths.count (l + 1 - 1)) * 2 = first lengths (l + 1) := by
      rw [first, Nat.add_sub_cancel]
      simp only [Nat.add_eq_right]
    rw [smallestCodes, this]
    dsimp only
    rw [List.range'_succ, List.map_cons, smallestCodes_eq lengths left (l + 1)]

theorem upTo_succ (most m : Nat) (lengths : List Nat) :
    upTo most (m + 1) lengths = upTo most m lengths + lengths.count (m + 1) * 2 ^ (most - (m + 1)) := by
  unfold upTo
  induction lengths with
  | nil => simp
  | cons l lengths ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, List.count_cons]
    by_cases h : l = m + 1
    · subst h
      simp [Nat.succ_mul]
      omega
    · have : (l == m + 1) = false := by simp [h]
      rw [this]
      by_cases h0 : l = 0
      · simp [h0]
      · by_cases hm : m < l
        · rw [ite_eq_left (.inr (by omega)), ite_eq_left (.inr hm)]
          simp
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          simp
          omega

theorem upTo_le (most : Nat) (lengths : List Nat) {m m' : Nat} (h : m ≤ m') : upTo most m lengths ≤ upTo most m' lengths := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [upTo_succ]; omega

theorem upTo_most {most : Nat} {lengths : List Nat} (h : ∀ l ∈ lengths, l ≤ most) :
    upTo most most lengths = kraft most lengths := by
  unfold upTo kraft
  congr 1
  refine List.map_congr_left fun l hl => ?_
  have := h l hl
  by_cases h0 : l = 0
  · simp [h0]
  · rw [ite_eq_right (by omega), ite_eq_right h0]

/-- The codes up to a length are next to each other, from the first one on. -/
theorem first_eq (most : Nat) (lengths : List Nat) : (l : Nat) → l ≤ most →
    (first lengths l + if l = 0 then 0 else lengths.count l) * 2 ^ (most - l) = upTo most l lengths
  | 0, _ => by
    have : ∀ lengths, upTo most 0 lengths = 0 := fun lengths => by
      unfold upTo
      induction lengths with
      | nil => rfl
      | cons l lengths ih => rw [List.map_cons, List.sum_cons, ih, ite_eq_left (by omega)]
    rw [this, first, ite_eq_left rfl, Nat.add_zero, Nat.zero_mul]
  | l + 1, h => by
    have ih := first_eq most lengths l (by omega)
    rw [upTo_succ, ← ih, first, show most - l = most - (l + 1) + 1 by omega, Nat.pow_succ]
    simp only [Nat.add_one_ne_zero, ite_false, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 2]

theorem codesOf_next (most : Nat) (lengths : List Nat) {l : Nat} (h : l ≤ most) :
    (0 :: smallestCodes lengths most 1 0).toArray[l]! = first lengths l := by
  have := smallestCodes_eq lengths most 0
  rw [first] at this
  rw [Nat.zero_add] at this
  rw [this, getElem!_pos _ _ (by simp; omega), List.getElem_toArray]
  cases l with
  | zero => rfl
  | succ l => simp [Nat.add_comm 1]

/-- What holds of the next codes when they are given out: for each length there is room for as many codes as are still to come,
before those of the next length begin. -/
structure Ordered (most : Nat) (next : Array Nat) (lengths : List Nat) : Prop where
  size : next.size = most + 1
  known : ∀ l ∈ lengths, l ≤ most
  apart : ∀ l more, 0 < l → 0 < more → l + more ≤ most → (next[l]! + lengths.count l) * 2 ^ more ≤ next[l + more]!
  room : ∀ l, 0 < l → l ≤ most → next[l]! + lengths.count l ≤ 2 ^ l

theorem Ordered.tail {most : Nat} {next : Array Nat} {l : Nat} {lengths : List Nat} (h : Ordered most next (l :: lengths))
    (h0 : 0 < l) : Ordered most (next.set! l (next[l]! + 1)) lengths := by
  have hl : l < next.size := by
    have := h.known l (List.mem_cons_self ..)
    have := h.size
    omega
  have same : (next.set! l (next[l]! + 1))[l]! = next[l]! + 1 := Array.getElem!_set!_self _ _ _ hl
  have other (k : Nat) (hk : k ≠ l) : (next.set! l (next[l]! + 1))[k]! = next[k]! :=
    Array.getElem!_set!_ne _ _ _ _ (Ne.symm hk)
  have sum (k : Nat) : (next.set! l (next[l]! + 1))[k]! + lengths.count k = next[k]! + (l :: lengths).count k := by
    rw [List.count_cons]
    by_cases hk : k = l
    · subst hk
      rw [same]
      simp
      omega
    · rw [other k hk]
      have : (l == k) = false := by simp [Ne.symm hk]
      simp [this]
  refine ⟨by rw [Array.size_set!]; exact h.size, fun k hk => h.known k (List.mem_cons_of_mem _ hk), fun k more hk hm hs => ?_,
    fun k hk hs => by rw [sum]; exact h.room k hk hs⟩
  rw [sum]
  refine Nat.le_trans (h.apart k more hk hm hs) ?_
  by_cases hkm : k + more = l
  · rw [hkm, same]; omega
  · rw [other _ hkm]; exact Nat.le_refl _

/-- A code that is given out is one of those for which there is room. -/
theorem mem_assignCodes {most : Nat} : (lengths : List Nat) → {next : Array Nat} → {s : Nat} → Ordered most next lengths →
    ∀ c ∈ assignCodes next s lengths, ∃ l code, c.2 = codeBits l code ∧ 0 < l ∧ l ≤ most ∧ next[l]! ≤ code ∧
      code < next[l]! + lengths.count l
  | [], _, _, _, c, hc => by cases hc
  | 0 :: lengths, next, s, h, c, hc => by
    have h' : Ordered most next lengths := ⟨h.size, fun k hk => h.known k (List.mem_cons_of_mem _ hk),
      fun k more hk hm hs => by simpa [List.count_cons, Nat.ne_of_lt hk] using h.apart k more hk hm hs,
      fun k hk hs => by simpa [List.count_cons, Nat.ne_of_lt hk] using h.room k hk hs⟩
    obtain ⟨l, code, h1, h2, h3, h4, h5⟩ := mem_assignCodes lengths h' c hc
    exact ⟨l, code, h1, h2, h3, h4, by simpa [List.count_cons, Nat.ne_of_lt h2] using h5⟩
  | (l + 1) :: lengths, next, s, h, c, hc => by
    rw [assignCodes] at hc
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨l + 1, next[l + 1]!, rfl, Nat.succ_pos _, h.known _ (List.mem_cons_self ..), Nat.le_refl _, by simp⟩
      · obtain ⟨k, code, h1, h2, h3, h4, h5⟩ := mem_assignCodes lengths (h.tail (Nat.succ_pos _)) c hc
        have hl : l + 1 < next.size := by
          have := h.known (l + 1) (List.mem_cons_self ..)
          have := h.size
          omega
        by_cases hk : k = l + 1
        · subst hk
          rw [Array.getElem!_set!_self _ _ _ hl] at h4 h5
          exact ⟨l + 1, code, h1, h2, h3, by omega, by simp; omega⟩
        · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hk)] at h4 h5
          have : (l + 1 == k) = false := by simp [Ne.symm hk]
          exact ⟨k, code, h1, h2, h3, h4, by rw [List.count_cons, this]; simpa using h5⟩
    · exact Nat.succ_ne_zero _

/-- When a number begins later than a shorter one ends, the shorter one is not its beginning. -/
theorem not_meets {k more c d : Nat} (hd : d < 2 ^ (k + more)) (hc : c < 2 ^ k) (h : (c + 1) * 2 ^ more ≤ d ∨ d < c * 2 ^ more) :
    ¬ Meets (codeBits k c) (codeBits (k + more) d) := fun hm => by
  have := meets_codeBits hc hd hm
  have := Nat.div_add_mod d (2 ^ more)
  have := Nat.mod_lt d (show 0 < 2 ^ more from Nat.pow_pos (by decide))
  subst_vars
  rw [Nat.add_mul, Nat.mul_comm (d / 2 ^ more)] at h
  omega

/-- No two of the codes that are given out meet. -/
theorem assignCodes_pairwise {most : Nat} : (lengths : List Nat) → {next : Array Nat} → {s : Nat} → Ordered most next lengths →
    (assignCodes next s lengths).Pairwise fun c d => ¬ Meets c.2 d.2
  | [], _, _, _ => .nil
  | 0 :: lengths, next, s, h => by
    have h' : Ordered most next lengths := ⟨h.size, fun k hk => h.known k (List.mem_cons_of_mem _ hk),
      fun k more hk hm hs => by simpa [List.count_cons, Nat.ne_of_lt hk] using h.apart k more hk hm hs,
      fun k hk hs => by simpa [List.count_cons, Nat.ne_of_lt hk] using h.room k hk hs⟩
    exact assignCodes_pairwise lengths h'
  | (l + 1) :: lengths, next, s, h => by
    rw [assignCodes]
    · refine List.pairwise_cons.mpr ⟨fun c hc => ?_, assignCodes_pairwise lengths (h.tail (Nat.succ_pos _))⟩
      have ht := h.tail (Nat.succ_pos l)
      obtain ⟨k, code, h1, h2, h3, h4, h5⟩ := mem_assignCodes lengths ht c hc
      have hl := h.known (l + 1) (List.mem_cons_self ..)
      have hsize : l + 1 < next.size := by have := h.size; omega
      have hroom := h.room (l + 1) (Nat.succ_pos _) hl
      have hroom' := ht.room k h2 h3
      rw [List.count_cons_self] at hroom
      rw [h1]
      show ¬ Meets (codeBits (l + 1) next[l + 1]!) (codeBits k code)
      rcases Nat.lt_trichotomy k (l + 1) with hk | hk | hk
      · obtain ⟨more, hmore⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hk)
        have := h.apart k more h2 (by omega) (by omega)
        rw [← hmore] at this
        rw [Array.getElem!_set!_ne _ _ _ _ (Nat.ne_of_gt hk)] at h4 h5 hroom'
        have hle : (code + 1) * 2 ^ more ≤ next[l + 1]! := by
          refine Nat.le_trans (Nat.mul_le_mul_right _ ?_) this
          rw [List.count_cons]
          omega
        generalize next[l + 1]! = n at hroom hle ⊢
        rw [hmore] at hroom ⊢
        exact fun hm => not_meets (by omega) (by omega) (.inl hle) hm.symm
      · subst hk
        rw [Array.getElem!_set!_self _ _ _ hsize] at h4 h5 hroom'
        refine not_meets (k := l + 1) (more := 0) ?_ ?_ (.inl ?_)
        · rw [Nat.add_zero]; omega
        · omega
        · rw [Nat.pow_zero, Nat.mul_one]; exact h4
      · obtain ⟨more, hmore⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hk)
        subst hmore
        have := h.apart (l + 1) more (Nat.succ_pos _) (by omega) (by omega)
        rw [Array.getElem!_set!_ne _ _ _ _ (Nat.ne_of_lt hk)] at h4 h5 hroom'
        refine not_meets (k := l + 1) (more := more) (by omega) (by omega) (.inl ?_)
        refine Nat.le_trans (Nat.mul_le_mul_right _ ?_) (Nat.le_trans this h4)
        rw [List.count_cons_self]
        omega
    · exact Nat.succ_ne_zero _

theorem first_apart (lengths : List Nat) {l : Nat} (hl : 0 < l) : (more : Nat) →
    (first lengths l + lengths.count l) * 2 ^ (more + 1) ≤ first lengths (l + (more + 1))
  | 0 => by
    rw [Nat.zero_add, Nat.pow_one, first, ite_eq_right (by omega)]
    exact Nat.le_refl _
  | more + 1 => by
    have ih := first_apart lengths hl more
    rw [Nat.pow_succ, ← Nat.mul_assoc, ← Nat.add_assoc, first]
    exact Nat.mul_le_mul_right _ (Nat.le_trans ih (Nat.le_add_right ..))

/-- There is room for all the codes when their sum is not too large. -/
theorem ordered {most : Nat} {lengths : List Nat} (h : ∀ l ∈ lengths, l ≤ most) (hk : kraft most lengths ≤ 2 ^ most) :
    Ordered most (0 :: smallestCodes lengths most 1 0).toArray lengths where
  size := by
    have := smallestCodes_eq lengths most 0
    rw [first, Nat.zero_add] at this
    rw [this]
    simp
  known := h
  apart l more hl hm hs := by
    rw [codesOf_next most lengths (by omega), codesOf_next most lengths hs]
    obtain ⟨more, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    exact first_apart lengths hl more
  room l hl hs := by
    rw [codesOf_next most lengths hs]
    have h1 := first_eq most lengths l hs
    rw [ite_eq_right (by omega)] at h1
    have h2 := upTo_le most lengths hs
    rw [upTo_most h] at h2
    refine Nat.le_of_mul_le_mul_right (c := 2 ^ (most - l)) ?_ (Nat.pow_pos (by decide))
    rw [h1, ← Nat.pow_add, Nat.add_sub_cancel' hs]
    exact Nat.le_trans h2 hk

/-- Every code has as many bits as its length says, one at least. -/
theorem codes_sum (most : Nat) : (lengths : List Nat) → (next : Array Nat) → (s : Nat) →
    ((assignCodes next s lengths).map fun c => 2 ^ (most - c.2.length)).sum = kraft most lengths
  | [], _, _ => rfl
  | 0 :: lengths, next, s => by
    rw [assignCodes, codes_sum most lengths next (s + 1)]
    simp [kraft]
  | (l + 1) :: lengths, next, s => by
    rw [assignCodes, List.map_cons, List.sum_cons, codes_sum most lengths, codeBits_length]
    · simp [kraft]
    · exact Nat.succ_ne_zero _

theorem codesOf_sum (most : Nat) (lengths : List Nat) :
    ((codesOf most lengths).map fun c => 2 ^ (most - c.2.length)).sum = kraft most lengths := codes_sum most lengths _ 0

theorem codes_length {most : Nat} : (lengths : List Nat) → (next : Array Nat) → (s : Nat) → (∀ l ∈ lengths, l ≤ most) →
    ∀ c ∈ assignCodes next s lengths, c.2 ≠ [] ∧ c.2.length ≤ most
  | [], _, _, _, _, hc => by cases hc
  | 0 :: lengths, next, s, h, c, hc => codes_length lengths next (s + 1) (fun l hl => h l (List.mem_cons_of_mem _ hl)) c hc
  | (l + 1) :: lengths, next, s, h, c, hc => by
    rw [assignCodes] at hc
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨by simp [codeBits], by rw [codeBits_length]; exact h _ (List.mem_cons_self ..)⟩
      · exact codes_length lengths _ _ (fun l hl => h l (List.mem_cons_of_mem _ hl)) c hc
    · exact Nat.succ_ne_zero _

variable {most : Nat} {lengths : List Nat}

theorem codesOf_length (h : ∀ l ∈ lengths, l ≤ most) : ∀ c ∈ codesOf most lengths, c.2 ≠ [] ∧ c.2.length ≤ most :=
  codes_length lengths _ _ h

/-! ## Kraft's inequality -/

/-- What spec 062 FR4 asks of codes that are made from lengths: each symbol that has a length has one code, with as many bits; and
none of them is the beginning of another one exactly when the lengths satisfy Kraft's inequality. -/
structure KeepsKraft (codes : (most : Nat) → (lengths : List Nat) → List (Nat × List Bool)) : Prop where
  lengths : ∀ most lengths, (codes most lengths).map (fun c => (c.1, c.2.length)) =
    lengths.zipIdx.filterMap fun (l, s) => if l = 0 then none else some (s, l)
  free : ∀ most lengths, (∀ l ∈ lengths, l ≤ most) →
    ((codes most lengths).Pairwise (fun c d => ¬ Meets c.2 d.2) ↔ kraft most lengths ≤ 2 ^ most)

theorem assignCodes_lengths : (lengths : List Nat) → (next : Array Nat) → (s : Nat) →
    (assignCodes next s lengths).map (fun c => (c.1, c.2.length)) =
      (lengths.zipIdx s).filterMap fun (l, s) => if l = 0 then none else some (s, l)
  | [], _, _ => rfl
  | 0 :: lengths, next, s => by
    rw [assignCodes, assignCodes_lengths lengths next (s + 1), List.zipIdx_cons, List.filterMap_cons]
    rfl
  | (l + 1) :: lengths, next, s => by
    rw [assignCodes, List.map_cons, assignCodes_lengths lengths, codeBits_length, List.zipIdx_cons, List.filterMap_cons]
    · rfl
    · exact Nat.succ_ne_zero _

theorem prefix_free_iff_kraft (h : ∀ l ∈ lengths, l ≤ most) :
    (codesOf most lengths).Pairwise (fun c d => ¬ Meets c.2 d.2) ↔ kraft most lengths ≤ 2 ^ most := by
  refine ⟨fun hp => ?_, fun hk => assignCodes_pairwise lengths (ordered h hk)⟩
  have hs := (Tree.insertAll_isSome (codesOf most lengths) .unused).mpr ⟨fun _ _ => trivial, hp⟩
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hs
  have ⟨hw, hsum⟩ := Tree.weight_insertAll (n := most) _ _ (fun c hc => (codesOf_length h c hc).2) (by simp [Tree.Within]) ht
  have := Tree.weight_le hw
  rw [hsum, codesOf_sum] at this
  simpa [Tree.weight] using this

/-- spec 062 FR4: the codes that RFC 1951 §3.2.2 gives symbols with some lengths have these lengths, and are those of a prefix
code exactly when the lengths satisfy Kraft's inequality. -/
theorem codes_keep_kraft : KeepsKraft codesOf where
  lengths _ lengths := assignCodes_lengths lengths _ 0
  free _ _ h := prefix_free_iff_kraft h

theorem ofLengths_tree (h : ∀ l ∈ lengths, l ≤ most) {c : Code} (hc : Code.ofLengths most lengths = some c) :
    (Tree.node c.zero c.one).Within (most + 1) ∧
      Tree.insertAll (codesOf most lengths) (.node .unused .unused) = some (.node c.zero c.one) := by
  unfold Code.ofLengths at hc
  split at hc
  · next heq =>
    cases hc
    exact ⟨(Tree.weight_insertAll (n := most + 1) _ _ (fun c hc => Nat.le_succ_of_le (codesOf_length h c hc).2)
      (by simp [Tree.Within]) heq).1, heq⟩
  · cases hc

/-- spec 062 FR4: these lengths give a code exactly when they satisfy Kraft's inequality. -/
theorem Code.ofLengths_isSome (h : ∀ l ∈ lengths, l ≤ most) :
    (Code.ofLengths most lengths).isSome ↔ kraft most lengths ≤ 2 ^ most := by
  have free : ∀ c ∈ codesOf most lengths, (Tree.node .unused .unused).Free c.2 := fun c hc => by
    have := (codesOf_length h c hc).1
    match hc2 : c.2 with
    | [] => exact absurd hc2 this
    | false :: _ | true :: _ => exact trivial
  have hs := Tree.insertAll_isSome (codesOf most lengths) (.node .unused .unused)
  rw [← prefix_free_iff_kraft h]
  constructor
  · intro hc
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hc
    exact (hs.mp (by rw [(ofLengths_tree h hc).2]; rfl)).2
  · intro hp
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (hs.mpr ⟨free, hp⟩)
    obtain ⟨l, r, rfl⟩ := Tree.insertAll_node _ _ _ ht
    rw [Code.ofLengths, ht]
    rfl

/-- spec 062 FR4: every series of bits begins with one of the codes exactly when Kraft's sum of the lengths is reached. -/
theorem Code.isComplete_iff_kraft (hm : 0 < most) (h : ∀ l ∈ lengths, l ≤ most) {c : Code}
    (hc : Code.ofLengths most lengths = some c) : c.isComplete = true ↔ kraft most lengths = 2 ^ most := by
  have ⟨hw, hsum⟩ := Tree.weight_insertAll (n := most) _ _ (fun c hc => (codesOf_length h c hc).2)
    (by cases most with | zero => cases hm | succ => simp [Tree.Within]) (ofLengths_tree h hc).2
  rw [codesOf_sum] at hsum
  have := Tree.weight_eq hw
  rw [hsum] at this
  rw [show c.isComplete = (Tree.node c.zero c.one).isComplete from rfl, ← this]
  cases most with
  | zero => cases hm
  | succ => simp [Tree.weight]

/-- spec 062 FR4: the codes that use every series of bits, which Brotli asks for, are those whose lengths reach Kraft's sum. -/
theorem Full.ofLengths?_isSome (h : ∀ l ∈ lengths, l ≤ most) :
    (Full.ofLengths? most lengths).isSome ↔ kraft most lengths = 2 ^ most := by
  have hs := Tree.insertAll_isSome (codesOf most lengths) .unused
  unfold Full.ofLengths?
  cases ht : Tree.insertAll (codesOf most lengths) .unused with
  | none =>
    have : ¬ kraft most lengths ≤ 2 ^ most := fun hk => by
      have := hs.mpr ⟨fun _ _ => trivial, (prefix_free_iff_kraft h).mpr hk⟩
      rw [ht] at this
      cases this
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    omega
  | some t =>
    have ⟨hw, hsum⟩ := Tree.weight_insertAll (n := most) _ _ (fun c hc => (codesOf_length h c hc).2)
      (by simp [Tree.Within]) ht
    dsimp only
    rw [Tree.full?_isSome, ← Tree.weight_eq hw, hsum, codesOf_sum]
    simp [Tree.weight]

end Compression
