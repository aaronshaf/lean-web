import Intl.Syntax.Grammar

/-!
# What a production matches

ECMA-402 and UTS #35 ask of a production whether it matches a text, and which is the longest beginning or part of a text that it matches. `restsWithin`
looks at every way that a match can end. For a grammar without left recursion it finds exactly the matches (`Grammar.mem_rests`), so every question has
an answer.
-/

namespace Intl.Syntax

open Ecma (Name find?)

/-! ## Finding the matches -/

/-- What stands behind `units` in a text that begins with them. -/
def behind : (units text : List Nat) → Option (List Nat)
  | [], t => some t
  | _ :: _, [] => none
  | u :: us, c :: t => match Nat.beq u c with
    | true => behind us t
    | false => none

/-- Two lists as one, without what is there twice. -/
def merge (a b : List (List Nat)) : List (List Nat) := a ++ b.filter fun s => !a.contains s

/-- What a function finds for each of some texts, all together. -/
def forEach (f : List Nat → List (List Nat)) : List (List Nat) → List (List Nat)
  | [] => []
  | s :: ss => merge (f s) (forEach f ss)

/-- One time less, where there is a bound. -/
def oneLess : Option Nat → Option Nat
  | none => none
  | some n => some (n - 1)

/-- What can stand behind a match at the beginning of a text: one rest for each way that the match can end. `fuel` bounds how deep the search goes, and
what is deeper is not found. -/
def restsWithin (g : Productions) : (fuel : Nat) → Expression → List Nat → List (List Nat)
  | 0, _, _ => []
  | _ + 1, .text units, s => (behind units s).toList
  | _ + 1, .set ranges, s => match s with
    | [] => []
    | c :: t => if isIn c ranges then [t] else []
  | fuel + 1, .name n, s => match find? n g with
    | some e => restsWithin g fuel e s
    | none => []
  | fuel + 1, .sequence a b, s => forEach (restsWithin g fuel b) (restsWithin g fuel a s)
  | fuel + 1, .choice a b, s => merge (restsWithin g fuel a s) (restsWithin g fuel b s)
  | fuel + 1, .repeated a least most, s =>
    if most.any (Nat.blt · least) then []
    else if most = some 0 then [s]
    else
      let ts := restsWithin g fuel a s
      -- What matches without a character does so as often as it is needed.
      let least := if ts.contains s then 0 else least
      let more := forEach (restsWithin g fuel (.repeated a (least - 1) (oneLess most))) (ts.filter fun t => Nat.blt t.length s.length)
      if least = 0 then merge more [s] else more

/-! ## How deep the search has to go -/

def size : Expression → Nat
  | .text _ | .set _ | .name _ => 1
  | .sequence a b | .choice a b => size a + size b + 1
  | .repeated a _ _ => size a + 1

/-- The largest size of a right side. -/
def width (g : Productions) : Nat := (g.map fun p => size p.2).foldr Nat.max 1

/-- The highest rank of the names that an expression begins with. -/
def rankOf (g : Productions) (e : Expression) : Nat := ((firstNames g e).map (rank g)).foldr Nat.max 0

/-- No search for a match goes deeper: each name on the way has a lower rank than the one before it until a character is read. -/
def depth (g : Productions) (e : Expression) (length : Nat) : Nat :=
  length * ((g.length + 1) * (width g + 1)) + rankOf g e * (width g + 1) + size e

/-- What can stand behind a match of a production at the beginning of a text. -/
def Grammar.rests (g : Grammar) (n : Name) (s : List Nat) : List (List Nat) :=
  restsWithin g.productions (depth g.productions (.name n) s.length) (.name n) s

/-! ## It finds exactly the matches -/

theorem behind_eq_some : ∀ {units s t : List Nat}, behind units s = some t ↔ s = units ++ t
  | [], s, t => by simp [behind]
  | u :: us, [], t => by simp [behind]
  | u :: us, c :: s, t => by
    unfold behind
    split
    · next h => rw [Nat.eq_of_beq_eq_true h, behind_eq_some]; simp
    · next h =>
      have : u ≠ c := Nat.ne_of_beq_eq_false h
      simp only [List.cons_append, List.cons.injEq, reduceCtorEq, false_iff, not_and]
      intro hc
      exact absurd hc.symm this

theorem mem_merge {a b : List (List Nat)} {t : List Nat} : t ∈ merge a b ↔ t ∈ a ∨ t ∈ b := by
  simp only [merge, List.mem_append, List.mem_filter, Bool.not_eq_true']
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact .inl h
    · exact .inr h
  · rintro (h | h)
    · exact .inl h
    · by_cases ha : t ∈ a
      · exact .inl ha
      · exact .inr ⟨h, by simpa using ha⟩

theorem mem_forEach {f : List Nat → List (List Nat)} {t : List Nat} : ∀ {ss : List (List Nat)}, t ∈ forEach f ss ↔ ∃ s ∈ ss, t ∈ f s
  | [] => by simp [forEach]
  | s :: ss => by simp [forEach, mem_merge, mem_forEach]

theorem le_foldr_max {b : Nat} : ∀ {l : List Nat} {n : Nat}, n ∈ l → n ≤ l.foldr Nat.max b
  | _ :: _, _, .head _ => Nat.le_max_left _ _
  | _ :: _, _, .tail _ h => Nat.le_trans (le_foldr_max h) (Nat.le_max_right _ _)

theorem foldr_max_le {b k : Nat} (hb : b ≤ k) : ∀ {l : List Nat}, (∀ n ∈ l, n ≤ k) → l.foldr Nat.max b ≤ k
  | [], _ => hb
  | n :: l, h => Nat.max_le.mpr ⟨h n (by simp), foldr_max_le hb fun m hm => h m (by simp [hm])⟩

theorem rankOf_le_of_subset {g : Productions} {a b : Expression} (h : ∀ n ∈ firstNames g a, n ∈ firstNames g b) : rankOf g a ≤ rankOf g b := by
  refine foldr_max_le (Nat.zero_le _) fun r hr => ?_
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hr
  exact le_foldr_max (List.mem_map.mpr ⟨n, h n hn, rfl⟩)

theorem rankOf_le (g : Productions) (e : Expression) : rankOf g e ≤ g.length := by
  refine foldr_max_le (Nat.zero_le _) fun r hr => ?_
  obtain ⟨n, -, rfl⟩ := List.mem_map.mp hr
  exact rankOver_le g g.length n

theorem mem_of_find? {n : Name} {e : Expression} : ∀ {g : Productions}, find? n g = some e → (n, e) ∈ g
  | (m, f) :: g, h => by
    unfold find? at h
    split at h
    · next hb => cases h; rw [Nat.eq_of_beq_eq_true hb]; simp
    · exact List.mem_cons_of_mem _ (mem_of_find? h)

theorem size_le_width {g : Productions} {n : Name} {e : Expression} (h : find? n g = some e) : size e ≤ width g :=
  le_foldr_max (List.mem_map.mpr ⟨(n, e), mem_of_find? h, rfl⟩)

/-- A right side begins with names of a lower rank than its own name has. -/
theorem rankOf_lt {g : Productions} (hg : isRanked g = true) {n : Name} {e : Expression} (h : find? n g = some e) : rankOf g e < rank g n := by
  obtain ⟨k, hk⟩ : ∃ k, g.length = k + 1 := ⟨g.length - 1, by have := List.length_pos_of_mem (mem_of_find? h); omega⟩
  have hpos : 0 < rank g n := by
    unfold rank
    rw [hk, rankOver, h]
    exact Nat.succ_pos _
  have hall := List.all_eq_true.mp (List.all_eq_true.mp hg _ (mem_of_find? h))
  refine Nat.lt_of_le_of_lt (foldr_max_le (k := rank g n - 1) (Nat.zero_le _) fun r hr => ?_) (Nat.sub_lt hpos Nat.one_pos)
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hr
  rcases Bool.or_eq_true_iff.mp (hall m hm) with hnone | hlt
  · have : rank g m = 0 := by
      unfold rank
      rw [hk, rankOver, Option.isNone_iff_eq_none.mp hnone]
    omega
  · have hlt : rank g m < rank g n := Nat.blt_eq.mp hlt
    omega

/-- One time of a repetition, and the others behind it. -/
theorem matches_repeated_iff {g : Productions} {a : Expression} {least : Nat} {most : Option Nat} (hbound : ∀ m, most = some m → least ≤ m) {p : List Nat} :
    Matches g (.repeated a least most) p ↔ (p = [] ∧ (least = 0 ∨ Matches g a [])) ∨
      (most ≠ some 0 ∧ ∃ q r, p = q ++ r ∧ q ≠ [] ∧ Matches g a q ∧
        ∃ k, (Matches g a [] ∨ k = least) ∧ (Matches g a [] → k = 0) ∧ Matches g (.repeated a (k - 1) (oneLess most)) r) := by
  constructor
  · intro h
    cases h with
    | @repeated _ _ _ parts hall hl hm =>
      -- Without the parts that have no character, if there are such.
      have key : ∃ own : List (List Nat), own.flatten = parts.flatten ∧ (∀ q ∈ own, Matches g a q ∧ q ≠ []) ∧ own.length ≤ parts.length ∧
          (¬ Matches g a [] → own.length = parts.length) := by
        refine ⟨parts.filter (!·.isEmpty), ?_, ?_, List.length_filter_le _ _, ?_⟩
        · clear hall hl hm
          induction parts with
          | nil => rfl
          | cons q parts ih => cases q <;> simp [List.filter, ih]
        · intro q hq
          have := List.mem_filter.mp hq
          exact ⟨hall q this.1, by rintro rfl; simp at this⟩
        · intro hne
          rw [List.filter_eq_self.mpr]
          intro q hq
          cases q with
          | nil => exact absurd (hall [] hq) hne
          | cons => rfl
      obtain ⟨own, hflat, hown, hlen, hsame⟩ := key
      rw [← hflat]
      cases own with
      | nil =>
        refine .inl ⟨rfl, ?_⟩
        by_cases hempty : Matches g a []
        · exact .inr hempty
        · have := hsame hempty
          simp only [List.length_nil] at this
          exact .inl (by omega)
      | cons q own =>
        have ⟨hq, hq'⟩ := hown q (by simp)
        simp only [List.length_cons] at hlen hsame
        refine .inr ⟨fun h => by have := hm 0 h; omega, q, own.flatten, rfl, hq', hq, ?_⟩
        have hrest : ∀ r ∈ own, Matches g a r := fun r hr => (hown r (by simp [hr])).1
        have hmost : ∀ m, oneLess most = some m → own.length ≤ m := by
          intro m hm'
          cases most with
          | none => cases hm'
          | some m' => cases hm'; have := hm m' rfl; omega
        by_cases hempty : Matches g a []
        · exact ⟨0, .inl hempty, fun _ => rfl, .repeated hrest (by omega) hmost⟩
        · have := hsame hempty
          exact ⟨least, .inr rfl, fun h => absurd h hempty, .repeated hrest (by omega) hmost⟩
  · rintro (⟨rfl, h⟩ | ⟨hne, q, r, rfl, -, hq, k, hk, -, hr⟩)
    · rcases h with rfl | hempty
      · exact .repeated (parts := []) (by simp) (Nat.le_refl 0) (by simp)
      · have := Matches.repeated (g := g) (a := a) (least := least) (most := most) (parts := List.replicate least [])
          (fun p hp => (List.mem_replicate.mp hp).2 ▸ hempty) (by simp) (by simpa using hbound)
        simpa using this
    · cases hr with
      | @repeated _ _ _ parts hall hl hm =>
        have hmost : ∀ m, most = some m → parts.length + 1 ≤ m := by
          rintro m rfl
          have := hm (m - 1) rfl
          have : m ≠ 0 := fun h => hne (h ▸ rfl)
          omega
        by_cases henough : least ≤ parts.length + 1
        · exact .repeated (parts := q :: parts) (by simpa using ⟨hq, hall⟩) (by simpa using henough) (by simpa using hmost)
        · have hempty : Matches g a [] := by
            rcases hk with h | rfl
            · exact h
            · omega
          have := Matches.repeated (g := g) (a := a) (least := least) (most := most)
            (parts := q :: (parts ++ List.replicate (least - (parts.length + 1)) []))
            (by
              intro p hp
              rcases List.mem_cons.mp hp with rfl | hp
              · exact hq
              · rcases List.mem_append.mp hp with hp | hp
                · exact hall p hp
                · exact (List.mem_replicate.mp hp).2 ▸ hempty)
            (by simp only [List.length_cons, List.length_append, List.length_replicate]; omega)
            (by
              intro m hm'
              have := hbound m hm'
              have := hmost m hm'
              simp only [List.length_cons, List.length_append, List.length_replicate]
              omega)
          simpa using this

/-- What the search finds is what stands behind a match, and all of it, if it goes deep enough. -/
theorem mem_restsWithin {g : Productions} (hg : isRanked g = true) (t : List Nat) : ∀ {fuel : Nat} {e : Expression} {s : List Nat}, size e ≤ width g →
    depth g e s.length ≤ fuel → (t ∈ restsWithin g fuel e s ↔ ∃ p, s = p ++ t ∧ Matches g e p) := by
  -- A character less is worth more than any name.
  have shorter {a b : Expression} (hb : size b ≤ width g) {s t : List Nat} (h : t.length < s.length) : depth g b t.length < depth g a s.length := by
    have h1 : (t.length + 1) * ((g.length + 1) * (width g + 1)) ≤ s.length * ((g.length + 1) * (width g + 1)) := Nat.mul_le_mul_right _ h
    have h2 : rankOf g b * (width g + 1) ≤ g.length * (width g + 1) := Nat.mul_le_mul_right _ (rankOf_le g b)
    unfold depth
    rw [Nat.succ_mul] at h1
    have h3 : (g.length + 1) * (width g + 1) = g.length * (width g + 1) + (width g + 1) := Nat.succ_mul _ _
    omega
  have smaller {a b : Expression} (hs : size b < size a) (hr : rankOf g b ≤ rankOf g a) (n : Nat) : depth g b n < depth g a n := by
    have := Nat.mul_le_mul_right (width g + 1) hr
    unfold depth
    omega
  intro fuel
  induction fuel generalizing t with
  | zero =>
    intro e s _ h
    have : 0 < size e := by cases e <;> simp [size]
    unfold depth at h
    omega
  | succ fuel ih =>
    intro e s hw hd
    cases e with
    | text units =>
      simp only [restsWithin, Option.mem_toList, behind_eq_some]
      constructor
      · intro h; exact ⟨units, h, .text units⟩
      · rintro ⟨p, h, hm⟩; cases hm; exact h
    | set ranges =>
      cases s with
      | nil =>
        simp only [restsWithin, List.not_mem_nil, false_iff]
        rintro ⟨p, hp, hm⟩
        cases hm
        simp at hp
      | cons c s =>
        simp only [restsWithin]
        split
        · next hc =>
          simp only [List.mem_singleton]
          constructor
          · rintro rfl; exact ⟨[c], rfl, .set hc⟩
          · rintro ⟨p, hp, hm⟩; cases hm; simp at hp; exact hp.2.symm
        · next hc =>
          simp only [List.not_mem_nil, false_iff]
          rintro ⟨p, hp, hm⟩
          cases hm with
          | set hc' => simp at hp; rw [hp.1] at hc; exact hc hc'
    | name n =>
      simp only [restsWithin]
      split
      · next e he =>
        have hr := rankOf_lt hg he
        have hn : rankOf g (.name n) = rank g n := by simp [rankOf, firstNames]
        have hsize := size_le_width he
        have hdeep : depth g e s.length < depth g (.name n) s.length := by
          have := Nat.mul_le_mul_right (width g + 1) (Nat.succ_le_of_lt hr)
          rw [Nat.succ_mul] at this
          unfold depth
          rw [hn]
          simp only [size]
          omega
        rw [ih t hsize (by omega)]
        constructor
        · rintro ⟨p, hp, hm⟩; exact ⟨p, hp, .name he hm⟩
        · rintro ⟨p, hp, hm⟩
          cases hm with
          | name he' hm => rw [he] at he'; cases he'; exact ⟨p, hp, hm⟩
      · next he =>
        simp only [List.not_mem_nil, false_iff]
        rintro ⟨p, hp, hm⟩
        cases hm with
        | name he' => rw [he] at he'; cases he'
    | sequence a b =>
      simp only [size] at hw
      have ha (u : List Nat) := ih u (e := a) (s := s) (by omega)
        (by have := smaller (a := .sequence a b) (b := a) (by simp [size]; omega) (rankOf_le_of_subset fun n hn => List.mem_append_left _ hn) s.length; omega)
      have hb (u : List Nat) (hu : u ∈ restsWithin g fuel a s) := ih t (e := b) (s := u) (by omega) (by
        obtain ⟨p, hp, hm⟩ := (ha u).mp hu
        cases p with
        | nil =>
          have hempty := hm.canBeEmpty g.length
          rw [show u.length = s.length by rw [hp]; rfl]
          have := smaller (a := .sequence a b) (b := b) (by simp [size]; omega)
            (rankOf_le_of_subset fun n hn => by simp only [firstNames, hempty, ite_true, List.mem_append]; exact .inr hn) s.length
          omega
        | cons c p =>
          have := shorter (a := .sequence a b) (b := b) (by omega) (s := s) (t := u) (by rw [hp]; simp; omega)
          omega)
      simp only [restsWithin, mem_forEach]
      constructor
      · rintro ⟨u, hu, ht⟩
        obtain ⟨p, rfl, hp⟩ := (ha u).mp hu
        obtain ⟨q, rfl, hq⟩ := (hb u hu).mp ht
        exact ⟨p ++ q, by simp, .sequence hp hq⟩
      · rintro ⟨p, hp, hm⟩
        cases hm with
        | @sequence _ _ p q hp' hq =>
          have hu : q ++ t ∈ restsWithin g fuel a s := (ha _).mpr ⟨p, by rw [hp]; simp, hp'⟩
          exact ⟨q ++ t, hu, (hb _ hu).mpr ⟨q, rfl, hq⟩⟩
    | choice a b =>
      simp only [size] at hw
      have ha := ih t (e := a) (s := s) (by omega)
        (by have := smaller (a := .choice a b) (b := a) (by simp [size]; omega) (rankOf_le_of_subset fun n hn => List.mem_append_left _ hn) s.length; omega)
      have hb := ih t (e := b) (s := s) (by omega)
        (by have := smaller (a := .choice a b) (b := b) (by simp [size]; omega) (rankOf_le_of_subset fun n hn => List.mem_append_right _ hn) s.length; omega)
      simp only [restsWithin, mem_merge, ha, hb]
      constructor
      · rintro (⟨p, hp, hm⟩ | ⟨p, hp, hm⟩)
        · exact ⟨p, hp, .left hm⟩
        · exact ⟨p, hp, .right hm⟩
      · rintro ⟨p, hp, hm⟩
        cases hm with
        | left hm => exact .inl ⟨p, hp, hm⟩
        | right hm => exact .inr ⟨p, hp, hm⟩
    | repeated a least most =>
      simp only [size] at hw
      have ha (u : List Nat) := ih u (e := a) (s := s) (by omega)
        (by have := smaller (a := .repeated a least most) (b := a) (by simp [size]) (rankOf_le_of_subset fun _ hn => hn) s.length; omega)
      have hempty : s ∈ restsWithin g fuel a s ↔ Matches g a [] := by
        rw [ha]
        constructor
        · rintro ⟨p, hp, hm⟩
          have : p = [] := by have := congrArg List.length hp; simp at this; exact this
          exact this ▸ hm
        · intro h; exact ⟨[], rfl, h⟩
      simp only [restsWithin]
      split
      · -- More are needed than there can be.
        next hless =>
        simp only [List.not_mem_nil, false_iff]
        rintro ⟨p, hp, hm⟩
        cases most with
        | none => cases hless
        | some m =>
          simp only [Option.any_some, Nat.blt_eq] at hless
          cases hm with
          | repeated _ hl hmost => have := hmost m rfl; omega
      · next hless =>
        have hbound : ∀ m, most = some m → least ≤ m := by
          rintro m rfl
          simp only [Option.any_some, Nat.blt_eq] at hless
          omega
        have hiff (p : List Nat) := matches_repeated_iff (g := g) (a := a) hbound (p := p)
        split
        · next hzero =>
          simp only [List.mem_singleton, hiff]
          constructor
          · rintro rfl; exact ⟨[], rfl, .inl ⟨rfl, .inl (by have := hbound 0 hzero; omega)⟩⟩
          · rintro ⟨p, hp, ⟨rfl, -⟩ | ⟨h, -⟩⟩
            · exact hp.symm
            · exact absurd hzero h
        · next hzero =>
          -- What is found behind the first time and those after it, with `k` times needed in all.
          have more (k : Nat) : t ∈ forEach (restsWithin g fuel (.repeated a (k - 1) (oneLess most)))
              ((restsWithin g fuel a s).filter fun u => Nat.blt u.length s.length) ↔
                ∃ q r, s = q ++ r ++ t ∧ q ≠ [] ∧ Matches g a q ∧ Matches g (.repeated a (k - 1) (oneLess most)) r := by
            simp only [mem_forEach, List.mem_filter, Nat.blt_eq]
            constructor
            · rintro ⟨u, ⟨hu, hlt⟩, ht⟩
              have := shorter (a := .repeated a least most) (b := .repeated a (k - 1) (oneLess most)) (by simp [size]; omega) hlt
              obtain ⟨q, hq, hmq⟩ := (ha u).mp hu
              obtain ⟨r, rfl, hr⟩ := (ih t (by simp [size]; omega) (by omega)).mp ht
              refine ⟨q, r, by rw [hq]; simp, ?_, hmq, hr⟩
              rintro rfl
              rw [hq] at hlt
              simp at hlt
            · rintro ⟨q, r, hs, hne, hmq, hr⟩
              have hlt : (r ++ t).length < s.length := by
                have := List.length_pos_iff.mpr hne
                rw [hs]
                simp
                omega
              have := shorter (a := .repeated a least most) (b := .repeated a (k - 1) (oneLess most)) (by simp [size]; omega) hlt
              exact ⟨r ++ t, ⟨(ha _).mpr ⟨q, by rw [hs]; simp, hmq⟩, hlt⟩, (ih t (by simp [size]; omega) (by omega)).mpr ⟨r, rfl, hr⟩⟩
          by_cases he : Matches g a []
          · have hc : (restsWithin g fuel a s).contains s = true := by simpa using hempty.mpr he
            simp only [hc, ite_true, mem_merge, List.mem_singleton, more, hiff]
            constructor
            · rintro (⟨q, r, hs, hne, hmq, hr⟩ | rfl)
              · exact ⟨q ++ r, hs, .inr ⟨hzero, q, r, rfl, hne, hmq, 0, .inl he, fun _ => rfl, hr⟩⟩
              · exact ⟨[], rfl, .inl ⟨rfl, .inr he⟩⟩
            · rintro ⟨p, hp, ⟨rfl, -⟩ | ⟨-, q, r, rfl, hne, hmq, k, -, hk, hr⟩⟩
              · exact .inr hp.symm
              · exact .inl ⟨q, r, hp, hne, hmq, hk he ▸ hr⟩
          · have hc : (restsWithin g fuel a s).contains s = false := by simpa using fun h => he (hempty.mp h)
            simp only [hc, Bool.false_eq_true, ite_false, hiff]
            by_cases hl : least = 0
            · subst hl
              simp only [ite_true, mem_merge, List.mem_singleton, more]
              constructor
              · rintro (⟨q, r, hs, hne, hmq, hr⟩ | rfl)
                · exact ⟨q ++ r, hs, .inr ⟨hzero, q, r, rfl, hne, hmq, 0, .inr rfl, fun h => absurd h he, hr⟩⟩
                · exact ⟨[], rfl, .inl ⟨rfl, .inl trivial⟩⟩
              · rintro ⟨p, hp, ⟨rfl, -⟩ | ⟨-, q, r, rfl, hne, hmq, k, hk, -, hr⟩⟩
                · exact .inr hp.symm
                · rcases hk with h | rfl
                  · exact absurd h he
                  · exact .inl ⟨q, r, hp, hne, hmq, hr⟩
            · rw [ite_eq_right hl, more]
              constructor
              · rintro ⟨q, r, hs, hne, hmq, hr⟩
                exact ⟨q ++ r, hs, .inr ⟨hzero, q, r, rfl, hne, hmq, least, .inr rfl, fun h => absurd h he, hr⟩⟩
              · rintro ⟨p, hp, ⟨-, h | h⟩ | ⟨-, q, r, rfl, hne, hmq, k, hk, -, hr⟩⟩
                · exact absurd h hl
                · exact absurd h he
                · rcases hk with h | rfl
                  · exact absurd h he
                  · exact ⟨q, r, hp, hne, hmq, hr⟩

namespace Grammar

variable (g : Grammar)

/-- Whether a production matches a text, all of it: `unicode_language_id` matches `en-US`. -/
def Accepts (n : Name) (s : List Nat) : Prop := Matches g.productions (.name n) s

theorem one_le_width (g : Productions) : 1 ≤ width g := by
  unfold width
  induction g with
  | nil => exact Nat.le_refl 1
  | cons p g ih => exact Nat.le_trans ih (Nat.le_max_right _ _)

/-- spec 017 FR3: the search finds what stands behind a match, and all of it. -/
theorem mem_rests {n : Name} {s t : List Nat} : t ∈ g.rests n s ↔ ∃ p, s = p ++ t ∧ g.Accepts n p :=
  mem_restsWithin g.isRanked t (one_le_width _) (Nat.le_refl _)

/-! ## Questions -/

/-- Does a production match a text, all of it? -/
def accepts (n : Name) (s : List Nat) : Bool := (g.rests n s).contains []

theorem accepts_iff {n : Name} {s : List Nat} : g.accepts n s = true ↔ g.Accepts n s := by
  rw [accepts, List.contains_iff_mem, mem_rests]
  constructor
  · rintro ⟨p, hp, hm⟩; simp only [List.append_nil] at hp; exact hp ▸ hm
  · intro hm; exact ⟨s, by simp, hm⟩

/-- The shortest of some texts. -/
def shortest : List (List Nat) → Option (List Nat)
  | [] => none
  | s :: ss => match shortest ss with
    | none => some s
    | some t => if Nat.blt t.length s.length then some t else some s

theorem shortest_eq_none : ∀ {ss : List (List Nat)}, shortest ss = none ↔ ss = []
  | [] => by simp [shortest]
  | s :: ss => by
    unfold shortest
    split
    · simp
    · split <;> simp

theorem shortest_spec : ∀ {ss : List (List Nat)} {s : List Nat}, shortest ss = some s → s ∈ ss ∧ ∀ t ∈ ss, s.length ≤ t.length
  | s :: ss, u, h => by
    unfold shortest at h
    split at h
    · next hn => cases h; rw [shortest_eq_none] at hn; subst hn; simp
    · next t ht =>
      have ⟨hm, hl⟩ := shortest_spec ht
      split at h
      · next hlt =>
        cases h
        rw [Nat.blt_eq] at hlt
        refine ⟨by simp [hm], fun v hv => ?_⟩
        rcases List.mem_cons.mp hv with rfl | hv
        · omega
        · exact hl v hv
      · next hge =>
        cases h
        rw [Nat.blt_eq] at hge
        refine ⟨by simp, fun v hv => ?_⟩
        rcases List.mem_cons.mp hv with rfl | hv
        · omega
        · have := hl v hv; omega

/-- The longest beginning of a text that a production matches, if it matches one. -/
def longestPrefix? (n : Name) (s : List Nat) : Option (List Nat) :=
  (shortest (g.rests n s)).map fun rest => s.take (s.length - rest.length)

/-- It is a match, and no beginning that matches is longer. -/
theorem longestPrefix?_eq_some {n : Name} {s p : List Nat} : g.longestPrefix? n s = some p ↔
    g.Accepts n p ∧ p <+: s ∧ ∀ q, q <+: s → g.Accepts n q → q.length ≤ p.length := by
  constructor
  · intro h
    obtain ⟨rest, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    have ⟨hm, hshort⟩ := shortest_spec hr
    obtain ⟨p, rfl, hmatch⟩ := g.mem_rests.mp hm
    have htake : (p ++ rest).take ((p ++ rest).length - rest.length) = p := by simp
    rw [htake]
    refine ⟨hmatch, ⟨rest, rfl⟩, ?_⟩
    rintro q ⟨t, ht⟩ hq
    have := hshort t (g.mem_rests.mpr ⟨q, ht.symm, hq⟩)
    have := congrArg List.length ht
    simp only [List.length_append] at this
    omega
  · rintro ⟨hm, ⟨t, rfl⟩, hmax⟩
    unfold longestPrefix?
    cases hr : shortest (g.rests n (p ++ t)) with
    | none =>
      have ht : t ∈ g.rests n (p ++ t) := g.mem_rests.mpr ⟨p, rfl, hm⟩
      rw [shortest_eq_none.mp hr] at ht
      cases ht
    | some rest =>
      have ⟨hmem, hshort⟩ := shortest_spec hr
      obtain ⟨q, hq, hmq⟩ := g.mem_rests.mp hmem
      have h1 := hshort t (g.mem_rests.mpr ⟨p, rfl, hm⟩)
      have h2 := hmax q ⟨rest, hq.symm⟩ hmq
      have h3 := congrArg List.length hq
      simp only [List.length_append] at h3
      simp only [Option.map_some, Option.some.injEq]
      rw [show (p ++ t).length - rest.length = p.length by simp; omega]
      simp

theorem longestPrefix?_eq_none {n : Name} {s : List Nat} : g.longestPrefix? n s = none ↔ ∀ q, q <+: s → ¬ g.Accepts n q := by
  unfold longestPrefix?
  rw [Option.map_eq_none_iff, shortest_eq_none]
  constructor
  · rintro h q ⟨t, ht⟩ hq
    have := g.mem_rests.mpr ⟨q, ht.symm, hq⟩
    rw [h] at this
    cases this
  · intro h
    refine List.eq_nil_iff_forall_not_mem.mpr fun t ht => ?_
    obtain ⟨p, hp, hm⟩ := g.mem_rests.mp ht
    exact h p ⟨t, hp.symm⟩ hm

/-- The longest part of a text that a production matches, the first of them where there are several. -/
def longestPart? (n : Name) : (s : List Nat) → Option (List Nat)
  | [] => g.longestPrefix? n []
  | c :: s => match g.longestPrefix? n (c :: s), longestPart? n s with
    | none, found => found
    | some a, none => some a
    | some a, some b => some (if Nat.blt a.length b.length then b else a)

theorem longestPart?_eq_none {n : Name} : ∀ {s : List Nat}, g.longestPart? n s = none ↔ ∀ q, q <:+: s → ¬ g.Accepts n q
  | [] => by simp [longestPart?, longestPrefix?_eq_none]
  | c :: s => by
    unfold longestPart?
    split
    · next ha =>
      rw [longestPart?_eq_none]
      rw [longestPrefix?_eq_none] at ha
      constructor
      · intro h q hq
        rcases List.infix_cons_iff.mp hq with hq | hq
        · exact ha q hq
        · exact h q hq
      · exact fun h q hq => h q (List.infix_cons_iff.mpr (.inr hq))
    all_goals
      next ha _ =>
      have ⟨hm, hp, _⟩ := g.longestPrefix?_eq_some.mp ha
      simp only [reduceCtorEq, false_iff]
      exact fun h => h _ hp.isInfix hm

/-- It is a match, and no part that matches is longer. -/
theorem longestPart?_spec {n : Name} : ∀ {s p : List Nat}, g.longestPart? n s = some p →
    g.Accepts n p ∧ p <:+: s ∧ ∀ q, q <:+: s → g.Accepts n q → q.length ≤ p.length
  | [], p, h => by
    have ⟨hm, hp, hl⟩ := g.longestPrefix?_eq_some.mp h
    exact ⟨hm, hp.isInfix, fun q hq => hl q (by simpa using hq)⟩
  | c :: s, p, h => by
    unfold longestPart? at h
    split at h
    · next ha =>
      have ⟨hm, hp, hl⟩ := longestPart?_spec h
      refine ⟨hm, List.infix_cons_iff.mpr (.inr hp), fun q hq hq' => ?_⟩
      rcases List.infix_cons_iff.mp hq with hq | hq
      · exact absurd hq' (g.longestPrefix?_eq_none.mp ha q hq)
      · exact hl q hq hq'
    · next a ha hb =>
      cases h
      have ⟨hm, hp, hl⟩ := g.longestPrefix?_eq_some.mp ha
      refine ⟨hm, List.infix_cons_iff.mpr (.inl hp), fun q hq hq' => ?_⟩
      rcases List.infix_cons_iff.mp hq with hq | hq
      · exact hl q hq hq'
      · exact absurd hq' (g.longestPart?_eq_none.mp hb q hq)
    · next a b ha hb =>
      cases h
      have ⟨hma, hpa, hla⟩ := g.longestPrefix?_eq_some.mp ha
      have ⟨hmb, hpb, hlb⟩ := longestPart?_spec hb
      split
      · next hlt =>
        rw [Nat.blt_eq] at hlt
        refine ⟨hmb, List.infix_cons_iff.mpr (.inr hpb), fun q hq hq' => ?_⟩
        rcases List.infix_cons_iff.mp hq with hq | hq
        · have := hla q hq hq'; omega
        · exact hlb q hq hq'
      · next hge =>
        rw [Nat.blt_eq] at hge
        refine ⟨hma, List.infix_cons_iff.mpr (.inl hpa), fun q hq hq' => ?_⟩
        rcases List.infix_cons_iff.mp hq with hq | hq
        · exact hla q hq hq'
        · have := hlb q hq hq'; omega

end Grammar

/-! ## Texts of Lean -/

/-- The code points of a text. The identifiers and the rules of UTS #35 are asked about by them. -/
def pointsOf (s : String) : List Nat := s.toList.map Char.toNat

/-- Does a production match a text, all of it? -/
def Grammar.matchesText (g : Grammar) (n : Name) (s : String) : Bool := g.accepts n (pointsOf s)

end Intl.Syntax
