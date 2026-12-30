import EcmaEngine.Calendars.Moon

/-!
# Years out of published tables

A calendar can have a table for some years, one after the other, and a rule for those before and behind them. `Table` puts the two together. What
has to be so of the table is a check that runs (`Table.fits`): each of its years begins where the one before ends, and the first and the last meet the
rule. -/

namespace EcmaEngine.Calendars

/-- Whether months are in the order of their codes. -/
def areInOrder : List Month → Bool
  | [] => true
  | m :: ms => ms.all (m.before ·) && areInOrder ms

theorem areInOrder_iff : ∀ {ms : List Month}, areInOrder ms = true → ms.Pairwise fun a b => a.before b = true
  | [], _ => .nil
  | m :: ms, h => by
    simp only [areInOrder, Bool.and_eq_true, List.all_eq_true] at h
    exact .cons h.1 (areInOrder_iff h.2)

/-- Whether some months can be those of a year with `common` months besides leap months. -/
def isYear (common : Nat) (ms : List Month) : Bool :=
  ms.all (fun m => Nat.blt 0 m.days && Nat.ble 1 m.number && Nat.ble m.number common) && areInOrder ms &&
    ((ms.filter fun m => !m.isLeap).map (·.number) == List.range' 1 common)

/-- Whether years can follow one another from a day on: each has the months of a year, and the last one ends on the day `last`. -/
def follow (common : Nat) : (day : Int) → List (List Month) → (last : Int) → Bool
  | d, [], last => d == last
  | d, ms :: rest, last => isYear common ms && follow common (d + total ms) rest last

/-- The day on which the year with a number begins, from the first year of a list on. -/
def dayAt : (day : Int) → List (List Month) → Nat → Int
  | d, _, 0 => d
  | d, [], _ + 1 => d
  | d, ms :: rest, n + 1 => dayAt (d + total ms) rest n

theorem follow_spec {common : Nat} : ∀ {d last : Int} {years : List (List Month)}, follow common d years last = true →
    dayAt d years years.length = last ∧ (∀ ms ∈ years, isYear common ms = true) ∧
      ∀ n ms, years[n]? = some ms → dayAt d years (n + 1) = dayAt d years n + total ms
  | d, last, [], h => ⟨by simpa [follow, dayAt] using h, by simp, by simp⟩
  | d, last, ms :: rest, h => by
    simp only [follow, Bool.and_eq_true] at h
    have ⟨h₁, h₂, h₃⟩ := follow_spec h.2
    refine ⟨h₁, fun ms' hm => ?_, fun n ms' hn => ?_⟩
    · rcases List.mem_cons.1 hm with rfl | hm
      · exact h.1
      · exact h₂ ms' hm
    · cases n with
      | zero => obtain rfl : ms = ms' := by simpa using hn
                cases rest <;> rfl
      | succ n => exact h₃ n ms' (by simpa using hn)

/-- Years by a table: the first of them, the day on which it begins, and the months of each. -/
structure Table where
  start : Int
  day : Int
  years : List (List Month)

namespace Table
variable (T : Table) (C : Rule)

/-- Which of the table's years a year is. -/
def index? (y : Int) : Option Nat := if T.start ≤ y ∧ y < T.start + T.years.length then some (y - T.start).toNat else none

/-- A rule for the years that a table does not have, with the table. `C` has the years before it, and `D` those behind. -/
def between (C D : Rule) : Rule where
  common := C.common
  hasLeapMonths := C.hasLeapMonths
  first y := match T.index? y with
    | some n => dayAt T.day T.years n
    | none => if y < T.start then C.first y else D.first y
  months y := match T.index? y with
    | some n => (T.years[n]?).getD []
    | none => if y < T.start then C.months y else D.months y
  yearOf d :=
    if d < T.day then C.yearOf d
    else if dayAt T.day T.years T.years.length ≤ d then D.yearOf d
    else T.start + within T.day T.years d
where
  /-- Which of some years a day is in, from the first one on. -/
  within : (day : Int) → List (List Month) → Int → Nat
    | _, [], _ => 0
    | day, ms :: rest, d => if d < day + total ms then 0 else within (day + total ms) rest d + 1

/-- What a check has to find: the table begins where the rule before it says that its first year does, its years follow each other, and it ends where
the rule behind it says that the next year begins. -/
def fits (C D : Rule) : Bool :=
  decide (C.first T.start = T.day) && follow C.common T.day T.years (D.first (T.start + T.years.length)) && Nat.beq C.common D.common &&
    decide (T.years ≠ [])

theorem within_spec : ∀ {day last d : Int} {years : List (List Month)} {common : Nat}, follow common day years last = true → day ≤ d → d < last →
    between.within day years d < years.length ∧ dayAt day years (between.within day years d) ≤ d ∧
      d < dayAt day years (between.within day years d + 1)
  | day, last, d, [], _, h, h₁, h₂ => by simp only [follow, beq_iff_eq] at h; omega
  | day, last, d, ms :: rest, _, h, h₁, h₂ => by
    simp only [follow, Bool.and_eq_true] at h
    unfold between.within
    split
    · next hlt => exact ⟨by simp, h₁, by cases rest <;> exact hlt⟩
    · next hge =>
      have ⟨w₁, w₂, w₃⟩ := within_spec (d := d) h.2 (by omega) h₂
      exact ⟨by simpa using w₁, w₂, w₃⟩

/-- spec 010 FR10: a table that passes the check makes one lawful calendar of two. -/
theorem between_lawful {T : Table} {C D : Rule} (hC : C.Lawful) (hD : D.Lawful) (h : T.fits C D = true) : (T.between C D).Lawful := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h₀, hf⟩, hc⟩, hn⟩ := h
  have hc := Nat.eq_of_beq_eq_true hc
  have ⟨f₁, f₂, f₃⟩ := follow_spec hf
  have hlen : 0 < T.years.length := List.length_pos_iff.2 hn
  have at_ (y : Int) : (T.index? y = none ∧ (y < T.start ∨ T.start + T.years.length ≤ y)) ∨
      ∃ n ms, T.index? y = some n ∧ y = T.start + n ∧ n < T.years.length ∧ T.years[n]? = some ms ∧ ms ∈ T.years := by
    unfold index?
    split
    · next hy =>
      have hn : (y - T.start).toNat < T.years.length := by omega
      exact .inr ⟨_, _, rfl, by omega, hn, List.getElem?_eq_getElem hn, List.getElem_mem hn⟩
    · next hy => exact .inl ⟨rfl, by omega⟩
  have months_ (y : Int) : (T.index? y = none ∧ (T.between C D).months y = if y < T.start then C.months y else D.months y) ∨
      isYear C.common ((T.between C D).months y) = true := by
    rcases at_ y with ⟨hi, _⟩ | ⟨n, ms, hi, _, _, hm, hmem⟩
    · exact .inl ⟨hi, by simp only [between, hi]⟩
    · exact .inr (by simp only [between, hi, hm, Option.getD_some]; exact f₂ ms hmem)
  have first_ (n : Nat) (hn : n ≤ T.years.length) : (T.between C D).first (T.start + n) = dayAt T.day T.years n := by
    simp only [between, index?]
    split
    · next m hm => split at hm
                   · obtain rfl := Option.some.inj hm
                     rw [show (T.start + (n : Int) - T.start).toNat = n by omega]
                   · cases hm
    · next hm => split at hm
                 · cases hm
                 · next hno =>
                   obtain rfl : n = T.years.length := by omega
                   rw [ite_eq_right (by omega), f₁]
  refine ⟨fun y => ?_, fun d => ?_, fun y m hm => ?_, fun y => ?_, fun y => ?_, fun y m hm => ?_⟩
  · rcases at_ y with ⟨hi, hy⟩ | ⟨n, ms, hi, rfl, hlt, hm, _⟩
    · have hm : (T.between C D).months y = if y < T.start then C.months y else D.months y := by simp only [between, hi]
      have hf' : (T.between C D).first y = if y < T.start then C.first y else D.first y := by simp only [between, hi]
      rw [hm, hf']
      split
      · next hlt =>
        by_cases he : y + 1 = T.start
        · have := first_ 0 (Nat.zero_le _)
          rw [show T.start + ((0 : Nat) : Int) = y + 1 by omega] at this
          rw [this, show dayAt T.day T.years 0 = T.day by cases T.years <;> rfl, ← h₀, ← he, hC.next]
        · have : (T.between C D).first (y + 1) = C.first (y + 1) := by
            rcases at_ (y + 1) with ⟨hi', _⟩ | ⟨n, _, _, h', _⟩
            · simp only [between, hi']; rw [ite_eq_left (by omega)]
            · omega
          rw [this, hC.next]
      · next hge =>
        have : (T.between C D).first (y + 1) = D.first (y + 1) := by
          rcases at_ (y + 1) with ⟨hi', _⟩ | ⟨n, _, _, h', h'', _⟩
          · simp only [between, hi']; rw [ite_eq_right (by omega)]
          · omega
        rw [this, hD.next]
    · rw [first_ n (by omega), show T.start + (n : Int) + 1 = T.start + ((n + 1 : Nat) : Int) by omega, first_ (n + 1) (by omega), f₃ n ms hm]
      simp only [between, hi, hm, Option.getD_some]
  · show (T.between C D).first ((T.between C D).yearOf d) ≤ d ∧ d < (T.between C D).first ((T.between C D).yearOf d + 1)
    have e : (T.between C D).yearOf d = if d < T.day then C.yearOf d else if dayAt T.day T.years T.years.length ≤ d then D.yearOf d else
      T.start + between.within T.day T.years d := rfl
    rw [e]
    split
    · next hlt =>
      have ⟨w₁, w₂⟩ := hC.within d
      have hy : C.yearOf d < T.start := by
        apply Int.not_le.1
        intro hle
        have := hC.first_le T.start (C.yearOf d - T.start).toNat
        rw [show T.start + ((C.yearOf d - T.start).toNat : Int) = C.yearOf d by omega] at this
        omega
      have g₁ : (T.between C D).first (C.yearOf d) = C.first (C.yearOf d) := by
        rcases at_ (C.yearOf d) with ⟨hi, _⟩ | ⟨n, _, _, h', _⟩
        · simp only [between, hi]; rw [ite_eq_left hy]
        · omega
      have g₂ : (T.between C D).first (C.yearOf d + 1) = C.first (C.yearOf d + 1) := by
        by_cases he : C.yearOf d + 1 = T.start
        · have := first_ 0 (Nat.zero_le _)
          rw [show T.start + ((0 : Nat) : Int) = C.yearOf d + 1 by omega] at this
          rw [this, show dayAt T.day T.years 0 = T.day by cases T.years <;> rfl, ← h₀, he]
        · rcases at_ (C.yearOf d + 1) with ⟨hi, _⟩ | ⟨n, _, _, h', _⟩
          · simp only [between, hi]; rw [ite_eq_left (by omega)]
          · omega
      rw [g₁, g₂]; exact ⟨w₁, w₂⟩
    · next hge =>
      split
      · next hle =>
        rw [f₁] at hle
        have ⟨w₁, w₂⟩ := hD.within d
        have hy : T.start + T.years.length ≤ D.yearOf d := by
          apply Int.not_lt.1
          intro hlt
          have := hD.first_le (D.yearOf d + 1) (T.start + T.years.length - (D.yearOf d + 1)).toNat
          rw [show D.yearOf d + 1 + ((T.start + T.years.length - (D.yearOf d + 1)).toNat : Int) = T.start + T.years.length by omega] at this
          omega
        have g (y : Int) (hy : T.start + T.years.length ≤ y) : (T.between C D).first y = D.first y := by
          rcases at_ y with ⟨hi, _⟩ | ⟨n, _, _, h', h'', _⟩
          · simp only [between, hi]; rw [ite_eq_right (by omega)]
          · omega
        rw [g _ hy, g _ (by omega)]; exact ⟨w₁, w₂⟩
      · next hlt =>
        rw [f₁] at hlt
        have ⟨w₁, w₂, w₃⟩ := within_spec (d := d) hf (by omega) (by omega)
        rw [first_ _ (by omega), show T.start + (between.within T.day T.years d : Int) + 1 =
          T.start + ((between.within T.day T.years d + 1 : Nat) : Int) by omega,
          first_ _ (by omega)]
        exact ⟨w₂, w₃⟩
  · rcases months_ y with ⟨_, he⟩ | he
    · rw [he] at hm
      split at hm
      · exact hC.has_days y m hm
      · exact hD.has_days y m hm
    · simp only [isYear, Bool.and_eq_true, List.all_eq_true] at he
      exact blt_iff.1 (he.1.1 m hm).1.1
  · rcases months_ y with ⟨_, he⟩ | he
    · rw [he]; split
      · exact hC.in_order y
      · exact hD.in_order y
    · simp only [isYear, Bool.and_eq_true] at he
      exact areInOrder_iff he.1.2
  · show _ = List.range' 1 C.common
    rcases months_ y with ⟨_, he⟩ | he
    · rw [he]; split
      · exact hC.has_common y
      · rw [hc]; exact hD.has_common y
    · simp only [isYear, Bool.and_eq_true, beq_iff_eq] at he
      exact he.2
  · show _ ∧ _ ≤ C.common
    rcases months_ y with ⟨_, he⟩ | he
    · rw [he] at hm
      split at hm
      · exact hC.leap_number y m hm
      · rw [hc]; exact hD.leap_number y m hm
    · simp only [isYear, Bool.and_eq_true, List.all_eq_true] at he
      exact ⟨Nat.le_of_ble_eq_true (he.1.1 m hm).1.2, Nat.le_of_ble_eq_true (he.1.1 m hm).2⟩

end Table

end EcmaEngine.Calendars
