import Ecma.Notation.Name

/-!
# Sets of characters

"A CharSet is a mathematical set of CharSetElements" (§22.2.2.1): of characters and, with the `v` flag, of sequences of
characters. A character is a natural number here, a code unit or a code point.

A set of characters is the list of the places where membership changes. Everything that combines two sets is then one
function, `Chars.combine`, and one theorem says that it does what it should.
-/

namespace Ecma

/-- A set of characters: the places where membership changes, in increasing order. The characters from the first place up to
the second one are in the set, those from there up to the third one are not, and so on: `[0x30, 0x3A]` has the decimal digits. -/
abbrev Chars := List Nat

namespace Chars

/-- Whether a character is in the set. `inside` tells it for those before the first place. -/
def has (inside : Bool) : Chars → Nat → Bool
  | [], _ => inside
  | p :: ps, c => match Nat.blt c p with
    | true => inside
    | false => has (!inside) ps c

/-- Whether a character is in the set. -/
def contains (s : Chars) (c : Nat) : Bool := has false s c

/-- The characters from `lo` to `hi`, both included. -/
def interval (lo hi : Nat) : Chars := [lo, hi + 1]

/-- The places are in increasing order. -/
def Ordered (s : Chars) : Prop := s.Pairwise (· < ·)

/-- A place before the others, if membership changes there. -/
def change (before after : Bool) (p : Nat) (ps : Chars) : Chars :=
  match before, after with
  | true, true | false, false => ps
  | _, _ => p :: ps

/-- The characters for which `f` of the memberships in two sets is true. `x` and `y` are the memberships before the first
places, and `fuel` bounds how many places there are. -/
def combineFrom (f : Bool → Bool → Bool) : (fuel : Nat) → (x y : Bool) → Chars → Chars → Chars
  | 0, _, _, _, _ => []
  | _ + 1, _, _, [], [] => []
  | fuel + 1, x, y, p :: ps, [] => change (f x y) (f (!x) y) p (combineFrom f fuel (!x) y ps [])
  | fuel + 1, x, y, [], q :: qs => change (f x y) (f x (!y)) q (combineFrom f fuel x (!y) [] qs)
  | fuel + 1, x, y, p :: ps, q :: qs => match Nat.blt p q, Nat.blt q p with
    | true, _ => change (f x y) (f (!x) y) p (combineFrom f fuel (!x) y ps (q :: qs))
    | false, true => change (f x y) (f x (!y)) q (combineFrom f fuel x (!y) (p :: ps) qs)
    | false, false => change (f x y) (f (!x) (!y)) p (combineFrom f fuel (!x) (!y) ps qs)

/-- `combineFrom` in a loop: a class can have as many places as there are characters. -/
def combineLoop (f : Bool → Bool → Bool) : (done : Chars) → (fuel : Nat) → (x y : Bool) → Chars → Chars → Chars
  | done, 0, _, _, _, _ => done.reverse
  | done, _ + 1, _, _, [], [] => done.reverse
  | done, fuel + 1, x, y, p :: ps, [] => combineLoop f (change (f x y) (f (!x) y) p done) fuel (!x) y ps []
  | done, fuel + 1, x, y, [], q :: qs => combineLoop f (change (f x y) (f x (!y)) q done) fuel x (!y) [] qs
  | done, fuel + 1, x, y, p :: ps, q :: qs => match Nat.blt p q, Nat.blt q p with
    | true, _ => combineLoop f (change (f x y) (f (!x) y) p done) fuel (!x) y ps (q :: qs)
    | false, true => combineLoop f (change (f x y) (f x (!y)) q done) fuel x (!y) (p :: ps) qs
    | false, false => combineLoop f (change (f x y) (f (!x) (!y)) p done) fuel (!x) (!y) ps qs

theorem reverse_change (a b : Bool) (p : Nat) (done rest : Chars) : (change a b p done).reverse ++ rest = done.reverse ++ change a b p rest := by
  unfold change; split <;> simp

theorem combineLoop_eq (f : Bool → Bool → Bool) : ∀ (fuel : Nat) (done : Chars) (x y : Bool) (s t : Chars),
    combineLoop f done fuel x y s t = done.reverse ++ combineFrom f fuel x y s t
  | 0, done, _, _, _, _ => by simp [combineLoop, combineFrom]
  | _ + 1, done, _, _, [], [] => by simp [combineLoop, combineFrom]
  | fuel + 1, done, x, y, p :: ps, [] => by rw [combineLoop, combineFrom, combineLoop_eq f fuel, reverse_change]
  | fuel + 1, done, x, y, [], q :: qs => by rw [combineLoop, combineFrom, combineLoop_eq f fuel, reverse_change]
  | fuel + 1, done, x, y, p :: ps, q :: qs => by
    rw [combineLoop, combineFrom]
    split <;> rw [combineLoop_eq f fuel, reverse_change]

def combineByLoop (f : Bool → Bool → Bool) (fuel : Nat) (x y : Bool) (s t : Chars) : Chars := combineLoop f [] fuel x y s t

@[csimp] theorem combineFrom_eq : @combineFrom = @combineByLoop := by
  funext f fuel x y s t; rw [combineByLoop, combineLoop_eq]; rfl

/-- The characters for which `f` of the memberships in two sets is true. `f false false` has to be false: characters without
a bound are in no set. -/
def combine (f : Bool → Bool → Bool) (s t : Chars) : Chars := combineFrom f (s.length + t.length) false false s t

def union : Chars → Chars → Chars := combine (· || ·)
def inter : Chars → Chars → Chars := combine (· && ·)
def diff : Chars → Chars → Chars := combine fun a b => a && !b

/-- The characters of a set, in order. -/
def toList : Chars → List Nat
  | p :: q :: ps => List.range' p (q - p) ++ toList ps
  | _ => []

/-- `toList` in a loop. -/
def toListLoop : (done : List Nat) → Chars → List Nat
  | done, p :: q :: ps => toListLoop ((List.range' p (q - p)).reverseAux done) ps
  | done, _ => done.reverse

theorem toListLoop_eq : ∀ (done : List Nat) (s : Chars), toListLoop done s = done.reverse ++ toList s
  | done, p :: q :: ps => by rw [toListLoop, toList, toListLoop_eq]; simp [List.reverseAux_eq]
  | done, [] | done, [_] => by simp [toListLoop, toList]

def toListByLoop (s : Chars) : List Nat := toListLoop [] s

@[csimp] theorem toList_eq : @toList = @toListByLoop := by
  funext s; rw [toListByLoop, toListLoop_eq]; rfl

/-- How many characters a set has. -/
def size : Chars → Nat
  | p :: q :: ps => (q - p) + size ps
  | _ => 0

/-- `size` in a loop. -/
def sizeLoop : (n : Nat) → Chars → Nat
  | n, p :: q :: ps => sizeLoop (n + (q - p)) ps
  | n, _ => n

theorem sizeLoop_eq : ∀ (n : Nat) (s : Chars), sizeLoop n s = n + size s
  | n, p :: q :: ps => by rw [sizeLoop, size, sizeLoop_eq, Nat.add_assoc]
  | n, [] | n, [_] => rfl

def sizeByLoop (s : Chars) : Nat := sizeLoop 0 s

@[csimp] theorem size_eq : @size = @sizeByLoop := by
  funext s; rw [sizeByLoop, sizeLoop_eq, Nat.zero_add]

/-- The set of characters in increasing order. -/
def ofOrdered : List Nat → Chars
  | [] => []
  | c :: cs => match ofOrdered cs with
    | [] => [c, c + 1]
    | p :: ps => match Nat.beq p (c + 1) with
      | true => c :: ps
      | false => c :: (c + 1) :: p :: ps

/-- One character more, before the others: what `ofOrdered` does with each. -/
def before (c : Nat) (s : Chars) : Chars :=
  match s with
  | [] => [c, c + 1]
  | p :: ps => match Nat.beq p (c + 1) with
    | true => c :: ps
    | false => c :: (c + 1) :: p :: ps

/-- `ofOrdered` in a loop, from the last character on. -/
def ofOrderedLoop (cs : List Nat) : Chars := cs.reverse.foldl (fun s c => before c s) []

@[csimp] theorem ofOrdered_eq : @ofOrdered = @ofOrderedLoop := by
  funext cs
  rw [ofOrderedLoop, List.foldl_reverse]
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [List.foldr_cons, ← ih, ofOrdered]; rfl

/-! ## What the operations are -/

theorem blt_true {a b : Nat} (h : a < b) : Nat.blt a b = true := by rw [Nat.blt_eq]; exact h
theorem blt_false {a b : Nat} (h : b ≤ a) : Nat.blt a b = false := by
  rw [← Bool.not_eq_true, Nat.blt_eq]; omega

theorem has_before {x : Bool} {s : Chars} {c : Nat} (h : ∀ p ∈ s, c < p) : has x s c = x := by
  cases s with
  | nil => rfl
  | cons p ps =>
    unfold has
    rw [blt_true (h p (by simp))]

theorem has_after {x : Bool} {p c : Nat} {ps : Chars} (h : p ≤ c) : has x (p :: ps) c = has (!x) ps c := by
  show (match Nat.blt c p with | true => x | false => has (!x) ps c) = _
  rw [blt_false h]

/-- Reading `change`: before the place it is the membership before, and from there on the rest decides. -/
theorem has_change {before after : Bool} {p c : Nat} {ps : Chars} (h : c < p → has after ps c = after) :
    has before (change before after p ps) c = if c < p then before else has after ps c := by
  by_cases hc : c < p
  · rw [ite_eq_left hc]
    cases before <;> cases after <;> simp only [change] <;>
      first | exact h hc | exact has_before_one hc
  · rw [ite_eq_right hc]
    cases before <;> cases after <;> simp only [change] <;>
      first | rfl | exact has_after (by omega)
where
  has_before_one {x : Bool} {p c : Nat} {ps : Chars} (h : c < p) : has x (p :: ps) c = x := by
    show (match Nat.blt c p with | true => x | false => has (!x) ps c) = _
    rw [blt_true h]

theorem has_combineFrom (f : Bool → Bool → Bool) (c fuel : Nat) (x y : Bool) (s t : Chars) (hs : Ordered s) (ht : Ordered t)
    (hf : s.length + t.length ≤ fuel) :
    has (f x y) (combineFrom f fuel x y s t) c = f (has x s c) (has y t c) := by
  induction fuel generalizing x y s t with
  | zero =>
    cases s <;> cases t <;> first | rfl | (simp only [List.length_cons, List.length_nil] at hf; omega)
  | succ fuel ih =>
    cases s with
    | nil =>
      cases t with
      | nil => rfl
      | cons q qs =>
        obtain ⟨hq, ht'⟩ := List.pairwise_cons.1 ht
        have ih := ih x (!y) [] qs hs ht' (by simp only [List.length_cons, List.length_nil] at hf ⊢; omega)
        unfold combineFrom
        rw [has_change (fun hc => by rw [ih, has_before (s := qs) fun p hp => Nat.lt_trans hc (hq p hp)]; rfl), ih]
        by_cases hc : c < q
        · rw [ite_eq_left hc, has_before (s := q :: qs)]
          · rfl
          · intro p hp
            rcases List.mem_cons.1 hp with rfl | hp
            · exact hc
            · exact Nat.lt_trans hc (hq p hp)
        · rw [ite_eq_right hc, has_after (by omega : q ≤ c)]
    | cons p ps =>
      obtain ⟨hp, hs'⟩ := List.pairwise_cons.1 hs
      have low {z : Bool} (hc : c < p) : has z ps c = z := has_before fun r hr => Nat.lt_trans hc (hp r hr)
      have low' {z : Bool} (hc : c < p) : has z (p :: ps) c = z := has_before fun r hr => by
        rcases List.mem_cons.1 hr with rfl | hr
        · exact hc
        · exact Nat.lt_trans hc (hp r hr)
      cases t with
      | nil =>
        have ih := ih (!x) y ps [] hs' ht (by simp only [List.length_cons, List.length_nil] at hf ⊢; omega)
        unfold combineFrom
        rw [has_change (fun hc => by rw [ih, low hc]; rfl), ih]
        by_cases hc : c < p
        · rw [ite_eq_left hc, low' hc]; rfl
        · rw [ite_eq_right hc, has_after (by omega : p ≤ c)]
      | cons q qs =>
        obtain ⟨hq, ht'⟩ := List.pairwise_cons.1 ht
        have lowt {z : Bool} (hc : c < q) : has z qs c = z := has_before fun r hr => Nat.lt_trans hc (hq r hr)
        have lowt' {z : Bool} (hc : c < q) : has z (q :: qs) c = z := has_before fun r hr => by
          rcases List.mem_cons.1 hr with rfl | hr
          · exact hc
          · exact Nat.lt_trans hc (hq r hr)
        simp only [List.length_cons] at hf
        unfold combineFrom
        split
        · next h =>
          rw [Nat.blt_eq] at h
          have ih := ih (!x) y ps (q :: qs) hs' ht (by simp only [List.length_cons]; omega)
          rw [has_change (fun hc => by rw [ih, low hc, lowt' (by omega)]), ih]
          by_cases hc : c < p
          · rw [ite_eq_left hc, low' hc, lowt' (by omega)]
          · rw [ite_eq_right hc, has_after (by omega : p ≤ c)]
        · next h1 h2 =>
          rw [← Bool.not_eq_true, Nat.blt_eq] at h1
          rw [Nat.blt_eq] at h2
          have ih := ih x (!y) (p :: ps) qs hs ht' (by simp only [List.length_cons]; omega)
          rw [has_change (fun hc => by rw [ih, low' (by omega), lowt hc]), ih]
          by_cases hc : c < q
          · rw [ite_eq_left hc, low' (by omega), lowt' hc]
          · rw [ite_eq_right hc, has_after (by omega : q ≤ c)]
        · next h1 h2 =>
          rw [← Bool.not_eq_true, Nat.blt_eq] at h1 h2
          have ih := ih (!x) (!y) ps qs hs' ht' (by omega)
          rw [has_change (fun hc => by rw [ih, low hc, lowt (by omega)]), ih]
          by_cases hc : c < p
          · rw [ite_eq_left hc, low' hc, lowt' (by omega)]
          · rw [ite_eq_right hc, has_after (by omega : p ≤ c), has_after (by omega : q ≤ c)]

/-- spec 011 FR2: a combination of two sets has the characters for which `f` of the two memberships is true. -/
theorem contains_combine {f : Bool → Bool → Bool} (hf : f false false = false) {s t : Chars} (hs : Ordered s)
    (ht : Ordered t) (c : Nat) : contains (combine f s t) c = f (contains s c) (contains t c) := by
  have := has_combineFrom f c _ false false s t hs ht (Nat.le_refl _)
  rw [hf] at this
  exact this

/-- spec 011 FR2: "the union of CharSets", for their characters. -/
theorem contains_union {s t : Chars} (hs : Ordered s) (ht : Ordered t) (c : Nat) :
    contains (union s t) c = (contains s c || contains t c) := contains_combine rfl hs ht c

/-- spec 011 FR2: "the intersection of CharSets", for their characters. -/
theorem contains_inter {s t : Chars} (hs : Ordered s) (ht : Ordered t) (c : Nat) :
    contains (inter s t) c = (contains s c && contains t c) := contains_combine rfl hs ht c

/-- spec 011 FR2: the characters of one set "which are not also" in the other one. -/
theorem contains_diff {s t : Chars} (hs : Ordered s) (ht : Ordered t) (c : Nat) :
    contains (diff s t) c = (contains s c && !contains t c) := contains_combine rfl hs ht c

theorem mem_change {before after : Bool} {p r : Nat} {ps : Chars} (h : r ∈ change before after p ps) : r = p ∨ r ∈ ps := by
  cases before <;> cases after <;> simp only [change] at h <;> first | exact .inr h | exact List.mem_cons.1 h

theorem ordered_change {before after : Bool} {p : Nat} {ps : Chars} (h : ∀ r ∈ ps, p < r) (hs : Ordered ps) :
    Ordered (change before after p ps) := by
  cases before <;> cases after <;> simp only [change] <;> first | exact hs | exact List.pairwise_cons.2 ⟨h, hs⟩

/-- Every place of a combination is a place of one of the sets. -/
theorem mem_combineFrom (f : Bool → Bool → Bool) {fuel : Nat} {x y : Bool} {s t : Chars} {r : Nat}
    (h : r ∈ combineFrom f fuel x y s t) : r ∈ s ∨ r ∈ t := by
  induction fuel generalizing x y s t with
  | zero => cases h
  | succ fuel ih =>
    cases s <;> cases t <;> unfold combineFrom at h
    · cases h
    · rcases mem_change h with rfl | h
      · exact .inr (by simp)
      · rcases ih h with h | h
        · cases h
        · exact .inr (List.mem_cons_of_mem _ h)
    · rcases mem_change h with rfl | h
      · exact .inl (by simp)
      · rcases ih h with h | h
        · exact .inl (List.mem_cons_of_mem _ h)
        · cases h
    · split at h
      · rcases mem_change h with rfl | h
        · exact .inl (by simp)
        · rcases ih h with h | h
          · exact .inl (List.mem_cons_of_mem _ h)
          · exact .inr h
      · rcases mem_change h with rfl | h
        · exact .inr (by simp)
        · rcases ih h with h | h
          · exact .inl h
          · exact .inr (List.mem_cons_of_mem _ h)
      · rcases mem_change h with rfl | h
        · exact .inl (by simp)
        · rcases ih h with h | h
          · exact .inl (List.mem_cons_of_mem _ h)
          · exact .inr (List.mem_cons_of_mem _ h)

theorem ordered_combineFrom (f : Bool → Bool → Bool) (fuel : Nat) (x y : Bool) (s t : Chars) (hs : Ordered s)
    (ht : Ordered t) : Ordered (combineFrom f fuel x y s t) := by
  induction fuel generalizing x y s t with
  | zero => exact List.Pairwise.nil
  | succ fuel ih =>
    cases s with
    | nil =>
      cases t with
      | nil => exact List.Pairwise.nil
      | cons q qs =>
        obtain ⟨hq, ht'⟩ := List.pairwise_cons.1 ht
        unfold combineFrom
        refine ordered_change (fun r hr => ?_) (ih _ _ _ _ hs ht')
        rcases mem_combineFrom f hr with h | h
        · cases h
        · exact hq r h
    | cons p ps =>
      obtain ⟨hp, hs'⟩ := List.pairwise_cons.1 hs
      cases t with
      | nil =>
        unfold combineFrom
        refine ordered_change (fun r hr => ?_) (ih _ _ _ _ hs' ht)
        rcases mem_combineFrom f hr with h | h
        · exact hp r h
        · cases h
      | cons q qs =>
        obtain ⟨hq, ht'⟩ := List.pairwise_cons.1 ht
        unfold combineFrom
        split
        · next h =>
          rw [Nat.blt_eq] at h
          refine ordered_change (fun r hr => ?_) (ih _ _ _ _ hs' ht)
          rcases mem_combineFrom f hr with h' | h'
          · exact hp r h'
          · rcases List.mem_cons.1 h' with rfl | h'
            · exact h
            · exact Nat.lt_trans h (hq r h')
        · next h1 h2 =>
          rw [Nat.blt_eq] at h2
          refine ordered_change (fun r hr => ?_) (ih _ _ _ _ hs ht')
          rcases mem_combineFrom f hr with h' | h'
          · rcases List.mem_cons.1 h' with rfl | h'
            · exact h2
            · exact Nat.lt_trans h2 (hp r h')
          · exact hq r h'
        · next h1 h2 =>
          rw [← Bool.not_eq_true, Nat.blt_eq] at h1 h2
          refine ordered_change (fun r hr => ?_) (ih _ _ _ _ hs' ht')
          rcases mem_combineFrom f hr with h' | h'
          · exact hp r h'
          · have := hq r h'; omega

/-- spec 011 FR2: the places of a combination are in order again. -/
theorem ordered_combine (f : Bool → Bool → Bool) {s t : Chars} (hs : Ordered s) (ht : Ordered t) :
    Ordered (combine f s t) := ordered_combineFrom f _ _ _ s t hs ht

theorem eq_of_has {x : Bool} {s t : Chars} (hs : Ordered s) (ht : Ordered t) (h : ∀ c, has x s c = has x t c) : s = t := by
  induction s generalizing x t with
  | nil =>
    cases t with
    | nil => rfl
    | cons q qs =>
      have := h q
      rw [has_after (Nat.le_refl _), has_before (s := qs) (List.pairwise_cons.1 ht).1] at this
      cases x <;> cases this
  | cons p ps ih =>
    obtain ⟨hp, hs'⟩ := List.pairwise_cons.1 hs
    cases t with
    | nil =>
      have := h p
      rw [has_after (Nat.le_refl _), has_before (s := ps) hp] at this
      cases x <;> cases this
    | cons q qs =>
      obtain ⟨hq, ht'⟩ := List.pairwise_cons.1 ht
      have at_ (z : Bool) {r : Nat} {rs : Chars} (hr : ∀ a ∈ rs, r < a) : has z (r :: rs) r = !z := by
        rw [has_after (Nat.le_refl _), has_before hr]
      have below (z : Bool) {r c : Nat} {rs : Chars} (hr : ∀ a ∈ rs, r < a) (hc : c < r) : has z (r :: rs) c = z :=
        has_before fun a ha => by
          rcases List.mem_cons.1 ha with rfl | ha
          · exact hc
          · exact Nat.lt_trans hc (hr a ha)
      have hpq : p = q := by
        rcases Nat.lt_trichotomy p q with hlt | heq | hlt
        · have := h p
          rw [at_ x hp, below x hq hlt] at this
          cases x <;> cases this
        · exact heq
        · have := h q
          rw [at_ x hq, below x hp hlt] at this
          cases x <;> cases this
      subst hpq
      congr 1
      refine ih (x := !x) hs' ht' fun c => ?_
      by_cases hc : p ≤ c
      · have := h c
        rwa [has_after hc, has_after hc] at this
      · rw [has_before fun a ha => Nat.lt_trans (by omega) (hp a ha), has_before fun a ha => Nat.lt_trans (by omega) (hq a ha)]

/-- spec 011 FR2: two sets with the same characters are the same data, so comparing the data compares the sets. -/
theorem ext {s t : Chars} (hs : Ordered s) (ht : Ordered t) (h : ∀ c, contains s c = contains t c) : s = t :=
  eq_of_has hs ht h

/-- spec 011 FR2: a set made from characters in increasing order has these characters and no others, and its places are in
order. -/
theorem ofOrdered_spec : ∀ {cs : List Nat}, cs.Pairwise (· < ·) → Ordered (ofOrdered cs) ∧
    (∀ p ps, ofOrdered cs = p :: ps → p ∈ cs) ∧ ∀ c, contains (ofOrdered cs) c = true ↔ c ∈ cs
  | [], _ => ⟨List.Pairwise.nil, fun _ _ h => (by cases h), fun c => (by simp [ofOrdered, contains, has])⟩
  | a :: cs, h => by
    obtain ⟨ha, hcs⟩ := List.pairwise_cons.1 h
    obtain ⟨ho, hhead, hmem⟩ := ofOrdered_spec hcs
    -- Reading a set that starts at `a`.
    have start {ps : Chars} (c : Nat) (hc : a ≤ c) : contains (a :: ps) c = has true ps c := has_after hc
    have low {ps : Chars} (c : Nat) (hc : c < a) : contains (a :: ps) c = false := by
      show (match Nat.blt c a with | true => false | false => has (!false) ps c) = _
      rw [blt_true hc]
    have notMem {c : Nat} (hc : c < a) : c ∉ a :: cs := fun h => by
      rcases List.mem_cons.1 h with rfl | h
      · omega
      · have := ha c h; omega
    unfold ofOrdered
    split
    · next he =>
      have hnil : cs = [] := by
        cases cs with
        | nil => rfl
        | cons b bs => have := (hmem b).2 (by simp); rw [he] at this; cases this
      subst hnil
      refine ⟨List.pairwise_cons.2 ⟨by simp, List.pairwise_singleton _ _⟩, fun p ps h => (by cases h; simp), fun c => ?_⟩
      by_cases hc : c < a
      · rw [low c hc]; exact ⟨fun h => by (cases h), fun h => absurd h (notMem hc)⟩
      · rw [start c (by omega)]
        by_cases h' : c < a + 1
        · rw [has_before fun p hp => by simp at hp; omega]; simp; omega
        · rw [has_after (by omega)]; simp [has]; omega
    · next p ps he =>
      rw [he] at ho hmem
      obtain ⟨hp, hps⟩ := List.pairwise_cons.1 ho
      have hap : a < p := ha p (hhead p ps he)
      split
      · next h1 =>
        rw [Nat.beq_eq] at h1
        subst h1
        refine ⟨List.pairwise_cons.2 ⟨fun r hr => Nat.lt_trans hap (hp r hr), hps⟩, fun p ps h => (by cases h; simp), fun c => ?_⟩
        by_cases hc : c < a
        · rw [low c hc]; exact ⟨fun h => by (cases h), fun h => absurd h (notMem hc)⟩
        · rw [start c (by omega), List.mem_cons, ← hmem c]
          by_cases h' : c = a
          · subst h'
            rw [has_before fun r hr => Nat.lt_trans hap (hp r hr)]
            simp
          · rw [show contains ((a + 1) :: ps) c = has true ps c from has_after (by omega)]
            simp [h']
      · next h1 =>
        rw [← Bool.not_eq_true, Nat.beq_eq] at h1
        have hp1 : a + 1 < p := by omega
        refine ⟨List.pairwise_cons.2 ⟨fun r hr => ?_, List.pairwise_cons.2 ⟨fun r hr => ?_, ho⟩⟩, fun p ps h => (by cases h; simp),
          fun c => ?_⟩
        · rcases List.mem_cons.1 hr with rfl | hr
          · omega
          · rcases List.mem_cons.1 hr with rfl | hr
            · exact hap
            · exact Nat.lt_trans hap (hp r hr)
        · rcases List.mem_cons.1 hr with rfl | hr
          · exact hp1
          · exact Nat.lt_trans hp1 (hp r hr)
        · by_cases hc : c < a
          · rw [low c hc]; exact ⟨fun h => by (cases h), fun h => absurd h (notMem hc)⟩
          · rw [start c (by omega), List.mem_cons, ← hmem c]
            by_cases h' : c = a
            · subst h'
              rw [has_before fun r hr => ?_]
              · simp
              · rcases List.mem_cons.1 hr with rfl | hr
                · omega
                · rcases List.mem_cons.1 hr with rfl | hr
                  · exact hap
                  · exact Nat.lt_trans hap (hp r hr)
            · rw [has_after (by omega)]
              simp [h', contains]

/-- spec 011 FR2: a character is in the list of a set exactly when it is in the set, if the set has an end. -/
theorem mem_toList : ∀ {s : Chars}, Ordered s → s.length % 2 = 0 → ∀ {c : Nat}, c ∈ toList s ↔ contains s c = true
  | [], _, _, c => by simp [toList, contains, has]
  | [_], _, hn, _ => by simp at hn
  | p :: q :: ps, hs, hn, c => by
    obtain ⟨hp, hs'⟩ := List.pairwise_cons.1 hs
    obtain ⟨hq, hs''⟩ := List.pairwise_cons.1 hs'
    have hpq : p < q := hp q (by simp)
    have ih := mem_toList (s := ps) hs'' (by simp only [List.length_cons] at hn; omega) (c := c)
    unfold toList
    rw [List.mem_append, List.mem_range'_1, ih]
    unfold contains
    by_cases h : c < p
    · rw [has_before (s := p :: q :: ps) fun r hr => ?_, has_before (s := ps) fun r hr => by have := hq r hr; omega]
      · simp; omega
      · rcases List.mem_cons.1 hr with rfl | hr
        · exact h
        · exact Nat.lt_trans h (hp r hr)
    · rw [has_after (by omega)]
      by_cases h' : c < q
      · rw [has_before (s := q :: ps) fun r hr => ?_]
        · simp; omega
        · rcases List.mem_cons.1 hr with rfl | hr
          · exact h'
          · exact Nat.lt_trans h' (hq r hr)
      · rw [has_after (by omega)]
        simp; omega

/-- Whether numbers are in increasing order, by looking. A table is checked with it once. -/
def isIncreasing : List Nat → Bool
  | a :: b :: cs => Nat.blt a b && isIncreasing (b :: cs)
  | _ => true

theorem pairwise_of_isIncreasing : ∀ {cs : List Nat}, isIncreasing cs = true → cs.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: cs, h => by
    unfold isIncreasing at h
    rw [Bool.and_eq_true, Nat.blt_eq] at h
    have ih := pairwise_of_isIncreasing h.2
    refine List.pairwise_cons.2 ⟨fun r hr => ?_, ih⟩
    rcases List.mem_cons.1 hr with rfl | hr
    · exact h.1
    · exact Nat.lt_trans h.1 ((List.pairwise_cons.1 ih).1 r hr)

/-- spec 011 FR2: a set made from a table has the characters in it. -/
theorem contains_ofOrdered {cs : List Nat} (h : isIncreasing cs = true) (c : Nat) :
    contains (ofOrdered cs) c = true ↔ c ∈ cs := (ofOrdered_spec (pairwise_of_isIncreasing h)).2.2 c

end Chars

/-! ## CharSets -/

/-- A CharSet, in which "an individual character is treated interchangeably with a sequence of one character" (§22.2.2.1): it is kept
with the characters. -/
structure CharSet where
  chars : Chars
  /-- The sequences that are not a single character, each once: the longer ones first, and those of one length in the order
  of their characters. -/
  strings : List (List Nat)
deriving DecidableEq, Repr, Inhabited

namespace CharSet

/-- Whether two sequences are the same. -/
def sameSequence : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => match Nat.beq a b with
    | true => sameSequence as bs
    | false => false
  | _, _ => false

theorem sameSequence_iff : ∀ {s t : List Nat}, sameSequence s t = true ↔ s = t
  | [], t => by cases t <;> simp [sameSequence]
  | a :: as, t => by
    cases t with
    | nil => simp [sameSequence]
    | cons b bs =>
      unfold sameSequence
      split
      · next h => rw [Nat.beq_eq] at h; rw [sameSequence_iff, h]; simp
      · next h => rw [← Bool.not_eq_true, Nat.beq_eq] at h; simp [h]

/-- Whether two CharSets are the same data; with `Chars.ext`, whether they have the same elements. -/
def same (A B : CharSet) : Bool :=
  sameSequence A.chars B.chars && go A.strings B.strings
where
  go : List (List Nat) → List (List Nat) → Bool
    | [], [] => true
    | s :: ss, t :: ts => sameSequence s t && go ss ts
    | _, _ => false

/-- The order of sequences with the same length. -/
def before : List Nat → List Nat → Bool
  | a :: as, b :: bs => match Nat.blt a b, Nat.beq a b with
    | true, _ => true
    | false, true => before as bs
    | false, false => false
  | _, _ => false

/-- A sequence among others that are in order. -/
def insert (s : List Nat) : List (List Nat) → List (List Nat)
  | [] => [s]
  | t :: ts => match sameSequence s t with
    | true => t :: ts
    | false => match Nat.blt t.length s.length || (Nat.beq t.length s.length && before s t) with
      | true => s :: t :: ts
      | false => t :: insert s ts

/-- `insert` in a loop. -/
def insertLoop (s : List Nat) : (done ts : List (List Nat)) → List (List Nat)
  | done, [] => (s :: done).reverse
  | done, t :: ts => match sameSequence s t with
    | true => done.reverseAux (t :: ts)
    | false => match Nat.blt t.length s.length || (Nat.beq t.length s.length && before s t) with
      | true => done.reverseAux (s :: t :: ts)
      | false => insertLoop s (t :: done) ts

theorem insertLoop_eq (s : List Nat) : ∀ ts done : List (List Nat), insertLoop s done ts = done.reverse ++ insert s ts
  | [], done => by simp [insertLoop, insert]
  | t :: ts, done => by
    rw [insertLoop, insert]
    split
    · simp [List.reverseAux_eq]
    · split
      · simp [List.reverseAux_eq]
      · rw [insertLoop_eq s ts]; simp

def insertByLoop (s : List Nat) (ts : List (List Nat)) : List (List Nat) := insertLoop s [] ts

@[csimp] theorem insert_eq : @insert = @insertByLoop := by
  funext s ts; rw [insertByLoop, insertLoop_eq]; rfl

/-- "the empty CharSet" -/
def empty : CharSet := ⟨[], []⟩

/-- The CharSet of one CharSetElement. -/
def single : List Nat → CharSet
  | [c] => ⟨Chars.interval c c, []⟩
  | s => ⟨[], [s]⟩

def union (A B : CharSet) : CharSet := ⟨A.chars.union B.chars, A.strings.foldr insert B.strings⟩

/-- Whether a sequence is among some. -/
def among (s : List Nat) (ss : List (List Nat)) : Bool := ss.any (sameSequence s)

def inter (A B : CharSet) : CharSet := ⟨A.chars.inter B.chars, A.strings.filter (among · B.strings)⟩
def diff (A B : CharSet) : CharSet := ⟨A.chars.diff B.chars, A.strings.filter fun s => !among s B.strings⟩

/-- Whether a sequence of characters is a CharSetElement of the set. -/
def contains (A : CharSet) : List Nat → Bool
  | [c] => A.chars.contains c
  | s => among s A.strings

/-- "every CharSetElement … consists of a single character (including if … is empty)" (§22.2.2.7). -/
def hasOnlyCharacters (A : CharSet) : Bool := A.strings.isEmpty

/-- Every CharSetElement, as a sequence of characters. -/
def elements (A : CharSet) : List (List Nat) := A.chars.toList.map (fun c => [c]) ++ A.strings

/-! ### What the operations are -/

theorem among_iff {s : List Nat} {ss : List (List Nat)} : among s ss = true ↔ s ∈ ss := by
  unfold among
  rw [List.any_eq_true]
  constructor
  · rintro ⟨t, ht, h⟩; rw [sameSequence_iff] at h; subst h; exact ht
  · exact fun h => ⟨s, h, sameSequence_iff.2 rfl⟩

theorem mem_insert {s t : List Nat} {ts : List (List Nat)} : t ∈ insert s ts ↔ t = s ∨ t ∈ ts := by
  induction ts with
  | nil => simp [insert]
  | cons r rs ih =>
    unfold insert
    split
    · next h =>
      rw [sameSequence_iff] at h
      subst h
      constructor
      · exact fun h => .inr h
      · rintro (rfl | h)
        · exact List.mem_cons_self
        · exact h
    · split
      · exact List.mem_cons
      · rw [List.mem_cons, List.mem_cons, ih]
        constructor
        · rintro (h | h | h)
          · exact .inr (.inl h)
          · exact .inl h
          · exact .inr (.inr h)
        · rintro (h | h | h)
          · exact .inr (.inl h)
          · exact .inl h
          · exact .inr (.inr h)

theorem mem_foldr_insert {t : List Nat} {ss ts : List (List Nat)} : t ∈ ss.foldr insert ts ↔ t ∈ ss ∨ t ∈ ts := by
  induction ss with
  | nil => simp
  | cons s ss ih => rw [List.foldr_cons, mem_insert, ih, List.mem_cons, or_assoc]

/-- The places of the characters are in order. Every operation keeps them so. -/
def Ordered (A : CharSet) : Prop := A.chars.Ordered

theorem Ordered.union {A B : CharSet} (hA : A.Ordered) (hB : B.Ordered) : (A.union B).Ordered := Chars.ordered_combine _ hA hB
theorem Ordered.inter {A B : CharSet} (hA : A.Ordered) (hB : B.Ordered) : (A.inter B).Ordered := Chars.ordered_combine _ hA hB
theorem Ordered.diff {A B : CharSet} (hA : A.Ordered) (hB : B.Ordered) : (A.diff B).Ordered := Chars.ordered_combine _ hA hB
theorem ordered_single (s : List Nat) : (single s).Ordered := by
  unfold single
  split
  · exact List.pairwise_cons.2 ⟨by simp, List.pairwise_singleton _ _⟩
  · exact List.Pairwise.nil

theorem Bool.eq_of_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

/-- What `contains` says about a sequence, from what it is for a character and for a sequence that is none. -/
theorem contains_cases {A : CharSet} (P : List Nat → Bool → Prop) (h₁ : ∀ c, P [c] (A.chars.contains c))
    (h₂ : ∀ s, P s (among s A.strings)) (s : List Nat) : P s (A.contains s) := by
  unfold contains
  split
  · exact h₁ _
  · exact h₂ _

/-- spec 011 FR2: "the union of CharSets". -/
theorem contains_union {A B : CharSet} (hA : A.Ordered) (hB : B.Ordered) (s : List Nat) :
    (A.union B).contains s = (A.contains s || B.contains s) := by
  unfold contains
  split
  · exact Chars.contains_union hA hB _
  · refine Bool.eq_of_iff ?_
    rw [Bool.or_eq_true, among_iff, among_iff, among_iff]
    exact mem_foldr_insert

/-- spec 011 FR2: "the intersection of CharSets". -/
theorem contains_inter {A B : CharSet} (hA : A.Ordered) (hB : B.Ordered) (s : List Nat) :
    (A.inter B).contains s = (A.contains s && B.contains s) := by
  unfold contains
  split
  · exact Chars.contains_inter hA hB _
  · refine Bool.eq_of_iff ?_
    rw [Bool.and_eq_true, among_iff, among_iff]
    exact List.mem_filter

/-- spec 011 FR2: "the CharSet containing the CharSetElements of _A_ which are not also CharSetElements of _B_" (§22.2.2.9). -/
theorem contains_diff {A B : CharSet} (hA : A.Ordered) (hB : B.Ordered) (s : List Nat) :
    (A.diff B).contains s = (A.contains s && !B.contains s) := by
  unfold contains
  split
  · exact Chars.contains_diff hA hB _
  · refine Bool.eq_of_iff ?_
    rw [Bool.and_eq_true, among_iff, among_iff]
    exact List.mem_filter

theorem contains_single (s t : List Nat) : (single s).contains t = sameSequence t s := by
  refine Bool.eq_of_iff ?_
  rw [sameSequence_iff]
  match s, t with
  | [c], [d] =>
    show Chars.has false [c, c + 1] d = true ↔ _
    by_cases h : d < c
    · rw [Chars.has_before fun p hp => by simp at hp; omega]; simp; omega
    · rw [Chars.has_after (by omega)]
      by_cases h' : d < c + 1
      · rw [Chars.has_before fun p hp => by simp at hp; omega]; simp; omega
      · rw [Chars.has_after (by omega)]; simp [Chars.has]; omega
  | [c], [] => simp [contains, single, among]
  | [c], _ :: _ :: _ => simp [contains, single, among]
  | [], [d] => simp [contains, single, Chars.contains, Chars.has]
  | _ :: _ :: _, [d] => simp [contains, single, Chars.contains, Chars.has]
  | [], [] => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _ :: _ :: _ => simp [contains, single, among_iff]
  | _ :: _ :: _, [] => simp [contains, single, among_iff]
  | _ :: _ :: _, _ :: _ :: _ => simp [contains, single, among_iff]

end CharSet

/-- spec 011 FR2: sequences are in one order, however the set was made. -/
example :
    let a := CharSet.single [0x61, 0x62]
    let b := CharSet.single [0x7A]
    let c := CharSet.single []
    let d := CharSet.single [0x61, 0x61]
    (((a.union b).union c).union d).strings = [[0x61, 0x61], [0x61, 0x62], []] ∧
    ((d.union c).union (a.union b)).strings = [[0x61, 0x61], [0x61, 0x62], []] ∧
    ((a.union b).diff a).strings = [] ∧ ((a.union b).inter (b.union d)).elements = [[0x7A]] := by decide

end Ecma
