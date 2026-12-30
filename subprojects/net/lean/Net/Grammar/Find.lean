import Net.Grammar.Places

/-!
# Finding the rules of a grammar in some bytes

`Abnf.find` gives the rules that are in some bytes, or nothing where the grammar does not give these bytes, and it is proved
that it does so for exactly those that it gives (`Abnf.find_isSome`) and that it finds nothing else (`Abnf.find_gives`).

A grammar can have several ways to read the same bytes, and ABNF does not say which one is meant. Here it is the one that RFC
3986, B, calls "first-match-wins": of several elements the first one that has all the bytes, and of elements one after the other
each has as many as it can.
-/

namespace Net.Abnf

variable {bytes : Bytes} {deep : Nat} {around : List Abnf}

/-! ## Where an element ends, and where it begins -/

/-- Which way one goes over the bytes: from where an element begins to where it ends, or back. -/
inductive Way where
  | on | back

/-- A relation when one goes this way. -/
def Way.of : Way → (Nat → Nat → Prop) → Nat → Nat → Prop
  | .on, R => R
  | .back, R => fun i k => R k i

/-- So many bytes further, where `places` are the positions from which there are so many of a set. -/
def Way.step (places far : Nat) : Way → Nat → Nat
  | .on, s => (s &&& places) <<< far
  | .back, s => (s >>> far) &&& places

/-- All positions that are reached over any number of bytes whose positions are in `places`: `far` of them at first, and twice
as many each time. -/
def over (way : Way) : (log places far s : Nat) → Nat
  | 0, _, _, s => s
  | log + 1, places, far, s =>
    over way log (places &&& (places >>> far)) (far + far) (s ||| way.step places far s)

/-- All positions where an element ends that begins at one of these; or where one begins that ends there. `mask` gives the
positions that have one of some bytes, and `more` does the same for a rule that stands in itself. -/
def runBy (mask : Nat → Nat) (size : Nat) (way : Way) (more : List Abnf → Nat → Nat) : Abnf → List Abnf → Nat → Nat
  | .byte allowed, _, s => way.step (mask allowed) 1 s
  | .nothing, _, s => s
  | .both a b, around, s => match way with
    | .on => runBy mask size way more b around (runBy mask size way more a around s)
    | .back => runBy mask size way more a around (runBy mask size way more b around s)
  | .either a b, around, s => runBy mask size way more a around s ||| runBy mask size way more b around s
  | .times least none (.byte allowed), _, s =>
    let places := mask allowed
    over way (size.log2 + 1) places 1 (iterate (way.step places 1) least s)
  | .times least most a, around, s =>
    if most.all (least ≤ ·) then
      let own := runBy mask size way more a around
      let first := iterate own least s
      reach own ((most.map (· - least)).getD size) first first
    else 0
  | .rule name a, around, s => runBy mask size way more a (.rule name a :: around) s
  | .again depth, around, s => more (around.drop depth) s

/-- The same where a rule can stand in itself `deep` times. -/
def run (mask : Nat → Nat) (size : Nat) (way : Way) : (deep : Nat) → Abnf → List Abnf → Nat → Nat
  | 0 => runBy mask size way fun _ _ => 0
  | deep + 1 => runBy mask size way fun
    | a :: outer, s => run mask size way deep a outer s
    | [], _ => 0

/-- What an element gives, with some rules in it. -/
def Rel (bytes : Bytes) (deep : Nat) (around : List Abnf) (e : Abnf) (i k : Nat) : Prop :=
  ∃ t, Gives bytes deep around e i k t

theorem times_iff {least most a i k} : Rel bytes deep around (.times least most a) i k ↔
    ∃ n, least ≤ n ∧ most.all (n ≤ ·) = true ∧ Steps (Rel bytes deep around a) n i k := by
  constructor
  · rintro ⟨t, h⟩
    generalize he : Abnf.times least most a = e at h
    induction h generalizing least most with
    | done =>
      cases he
      exact ⟨0, Nat.le_refl _, by rename_i most _; cases most <;> simp, rfl⟩
    | @more _ _ _ most _ _ _ _ _ _ room h h' _ ih =>
      cases he
      obtain ⟨n, le, all, steps⟩ := ih rfl
      refine ⟨n + 1, by omega, ?_, _, ⟨_, h⟩, steps⟩
      cases most with
      | none => rfl
      | some m =>
        have : m ≠ 0 := fun h => room (congrArg some h)
        simp only [Option.map_some, Option.all_some, decide_eq_true_eq] at all ⊢
        omega
    | _ => cases he
  · rintro ⟨n, le, all, steps⟩
    induction n generalizing least most i with
    | zero =>
      cases steps
      cases Nat.le_zero.mp le
      exact ⟨[], .done⟩
    | succ n ih =>
      obtain ⟨j, ⟨s, one⟩, rest⟩ := steps
      have room : most ≠ some 0 := by
        rintro rfl
        simp at all
      have all' : (most.map (· - 1)).all (n ≤ ·) = true := by
        cases most with
        | none => rfl
        | some m =>
          simp only [Option.map_some, Option.all_some, decide_eq_true_eq] at all ⊢
          omega
      obtain ⟨t, rest⟩ := ih (least := least - 1) (by omega) all' rest
      exact ⟨s ++ t, .more room one rest⟩

/-- Steps from one position to another one need not be more than there are bytes between them. -/
theorem Steps.short {R : Nat → Nat → Prop} (le : ∀ i k, R i k → i ≤ k) {n i k : Nat} (h : Steps R n i k) :
    i ≤ k ∧ ∃ m, m ≤ k - i ∧ Steps R m i k := by
  induction n generalizing i with
  | zero => cases h; exact ⟨Nat.le_refl _, 0, Nat.zero_le _, rfl⟩
  | succ n ih =>
    obtain ⟨j, one, rest⟩ := h
    obtain ⟨le', m, small, rest⟩ := ih rest
    have := le i j one
    refine ⟨by omega, ?_⟩
    by_cases same : i = j
    · cases same
      exact ⟨m, small, rest⟩
    · exact ⟨m + 1, by omega, j, one, rest⟩

theorem Steps.within {R : Nat → Nat → Prop} {size : Nat} (le : ∀ i k, R i k → i ≤ k) (within : ∀ i k, R i k → i < k → k ≤ size)
    {n i k : Nat} (h : Steps R n i k) : i < k → k ≤ size := by
  induction n generalizing i with
  | zero => cases h; omega
  | succ n ih =>
    obtain ⟨j, one, rest⟩ := h
    intro lt
    by_cases same : j = k
    · subst same
      exact within i j one lt
    · have := (Steps.short le rest).1
      exact ih rest (by omega)

theorem steps_of_gives {way : Way} {e n i k} (h : Steps (way.of (Rel bytes deep around e)) n i k) :
    ∃ m, m ≤ bytes.size ∧ Steps (way.of (Rel bytes deep around e)) m i k := by
  have le : ∀ i k, Rel bytes deep around e i k → i ≤ k := fun i k ⟨_, h⟩ => h.le
  have within : ∀ i k, Rel bytes deep around e i k → i < k → k ≤ bytes.size := fun i k ⟨_, h⟩ => h.within
  have on {n i k} (h : Steps (Rel bytes deep around e) n i k) :
      ∃ m, m ≤ bytes.size ∧ Steps (Rel bytes deep around e) m i k := by
    obtain ⟨le', m, small, steps⟩ := Steps.short le h
    have := Steps.within le within h
    exact ⟨m, by omega, steps⟩
  cases way with
  | on => exact on h
  | back =>
    obtain ⟨m, small, steps⟩ := on (Steps.back.mp h)
    exact ⟨m, small, Steps.back.mp steps⟩

theorem Leads.times {f : Nat → Nat} {R : Nat → Nat → Prop} (h : Leads f R) {size least : Nat} {most : Option Nat}
    (short : ∀ n i k, Steps R n i k → ∃ m, m ≤ size ∧ Steps R m i k) (room : most.all (least ≤ ·) = true) :
    Leads (fun s => Abnf.reach f ((most.map (· - least)).getD size) (Abnf.iterate f least s) (Abnf.iterate f least s))
      (fun i k => ∃ n, least ≤ n ∧ most.all (n ≤ ·) = true ∧ Steps R n i k) := by
  intro s k
  rw [h.reach _ (Abnf.iterate f least s) k]
  constructor
  · rintro ⟨j, hj, t, ht, rest⟩
    obtain ⟨i, hi, first⟩ := (h.iterate least s j).mp hj
    refine ⟨i, hi, least + t, by omega, ?_, Steps.add.mpr ⟨j, first, rest⟩⟩
    cases most with
    | none => rfl
    | some m =>
      simp only [Option.map_some, Option.getD_some, Option.all_some, decide_eq_true_eq] at ht room ⊢
      omega
  · rintro ⟨i, hi, n, le, all, steps⟩
    rw [show n = least + (n - least) by omega] at steps
    obtain ⟨j, first, rest⟩ := Steps.add.mp steps
    refine ⟨j, (h.iterate least s j).mpr ⟨i, hi, first⟩, ?_⟩
    cases most with
    | none => exact short _ _ _ rest
    | some m =>
      simp only [Option.all_some, decide_eq_true_eq] at all
      exact ⟨n - least, by simp only [Option.map_some, Option.getD_some]; omega, rest⟩

theorem again_iff {depth i k} : Rel bytes deep around (.again depth) i k ↔
    ∃ a outer less, around.drop depth = a :: outer ∧ deep = less + 1 ∧ Rel bytes less outer a i k := by
  constructor
  · rintro ⟨t, h⟩
    cases h with
    | again is h => exact ⟨_, _, _, is, rfl, t, h⟩
  · rintro ⟨a, outer, less, is, rfl, t, h⟩
    exact ⟨t, .again is h⟩

theorem byte_iff {mask : Nat → Nat}
    (hmask : ∀ allowed k, (mask allowed).testBit k = true ↔ ∃ h : k < bytes.size, allowed.testBit bytes[k].toNat = true)
    {allowed i k} : Rel bytes deep around (.byte allowed) i k ↔ k = i + 1 ∧ (mask allowed).testBit i = true := by
  constructor
  · rintro ⟨t, h⟩
    cases h with
    | byte h is => exact ⟨rfl, (hmask ..).mpr ⟨h, is⟩⟩
  · rintro ⟨rfl, is⟩
    obtain ⟨h, is⟩ := (hmask ..).mp is
    exact ⟨[], .byte h is⟩

theorem Steps.length {R : Nat → Nat → Prop} (h : ∀ i k, R i k → k = i + 1) {n i k : Nat} (steps : Steps R n i k) :
    k = i + n := by
  induction n generalizing i with
  | zero => exact steps.symm
  | succ n ih =>
    obtain ⟨j, one, rest⟩ := steps
    have := h _ _ one
    have := ih rest
    omega

theorem step_leads {R : Nat → Nat → Prop} (one : ∀ i k, R i k → k = i + 1) (way : Way) {places far : Nat}
    (h : ∀ k, places.testBit k = true ↔ Steps R far k (k + far)) : Leads (way.step places far) (Steps (way.of R) far) := by
  intro s k
  cases way with
  | on =>
    simp only [Way.step, Way.of, Nat.testBit_shiftLeft, Nat.testBit_and, Bool.and_eq_true, decide_eq_true_eq, h]
    constructor
    · rintro ⟨ge, hs, hp⟩
      exact ⟨k - far, hs, by rw [Nat.sub_add_cancel ge] at hp; exact hp⟩
    · rintro ⟨i, hs, hp⟩
      cases Steps.length one hp
      exact ⟨by omega, by rw [Nat.add_sub_cancel]; exact hs, by rw [Nat.add_sub_cancel]; exact hp⟩
  | back =>
    simp only [Way.step, Way.of, Nat.testBit_shiftRight, Nat.testBit_and, Bool.and_eq_true, h]
    constructor
    · rintro ⟨hs, hp⟩
      exact ⟨far + k, hs, Steps.back.mp (by rw [Nat.add_comm far k]; exact hp)⟩
    · rintro ⟨i, hs, hp⟩
      have hp := Steps.back.mpr hp
      cases Steps.length one hp
      exact ⟨by rw [Nat.add_comm]; exact hs, hp⟩

theorem over_leads {R : Nat → Nat → Prop} (one : ∀ i k, R i k → k = i + 1) (way : Way) (log : Nat) {places far : Nat}
    (h : ∀ k, places.testBit k = true ↔ Steps R far k (k + far)) :
    Leads (over way log places far) (fun i k => ∃ t, t < 2 ^ log ∧ Steps (way.of R) (t * far) i k) := by
  induction log generalizing places far with
  | zero =>
    intro s k
    rw [over]
    constructor
    · exact fun h => ⟨k, h, 0, Nat.one_pos, by rw [Nat.zero_mul]; rfl⟩
    · rintro ⟨i, hi, t, small, steps⟩
      cases Nat.lt_one_iff.mp small
      rw [Nat.zero_mul] at steps
      cases steps
      exact hi
  | succ log ih =>
    intro s k
    have far' : ∀ k, (places &&& (places >>> far)).testBit k = true ↔ Steps R (far + far) k (k + (far + far)) := by
      intro k
      rw [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true, h, h, Nat.add_comm far k, Steps.add]
      constructor
      · exact fun ⟨a, b⟩ => ⟨_, a, by rw [← Nat.add_assoc]; exact b⟩
      · rintro ⟨j, a, b⟩
        cases Steps.length one a
        exact ⟨a, by rw [Nat.add_assoc]; exact b⟩
    have next (j : Nat) := step_leads one way h s j
    rw [over, ih far']
    have twice : 2 ^ (log + 1) = 2 ^ log + 2 ^ log := by rw [Nat.pow_succ]; omega
    constructor
    · rintro ⟨j, hj, t, small, steps⟩
      rw [Nat.testBit_or, Bool.or_eq_true, next] at hj
      rcases hj with hj | ⟨i, hi, first⟩
      · refine ⟨j, hj, t + t, by omega, ?_⟩
        rw [Nat.add_mul, ← Nat.mul_add]
        exact steps
      · refine ⟨i, hi, 1 + (t + t), by omega, ?_⟩
        rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, ← Nat.mul_add]
        exact Steps.add.mpr ⟨j, first, steps⟩
    · rintro ⟨i, hi, t, small, steps⟩
      have split : t = t % 2 + (t / 2 + t / 2) := by omega
      rcases Nat.mod_two_eq_zero_or_one t with even | odd
      · refine ⟨i, by rw [Nat.testBit_or, hi]; rfl, t / 2, by omega, ?_⟩
        rw [split, even, Nat.zero_add, Nat.add_mul, ← Nat.mul_add] at steps
        exact steps
      · rw [split, odd, Nat.add_mul, Nat.one_mul, Nat.add_mul, ← Nat.mul_add] at steps
        obtain ⟨j, first, rest⟩ := Steps.add.mp steps
        exact ⟨j, by rw [Nat.testBit_or, Bool.or_eq_true, next]; exact .inr ⟨i, hi, first⟩, t / 2, by omega, rest⟩

section
variable {mask : Nat → Nat} {allowed : Nat}
  (hmask : ∀ allowed k, (mask allowed).testBit k = true ↔ ∃ h : k < bytes.size, allowed.testBit bytes[k].toNat = true)
include hmask

theorem byte_one (k : Nat) : (mask allowed).testBit k = true ↔ Steps (Rel bytes deep around (.byte allowed)) 1 k (k + 1) := by
  constructor
  · exact fun h => ⟨k + 1, (byte_iff hmask).mpr ⟨rfl, h⟩, rfl⟩
  · rintro ⟨j, h, _⟩
    exact ((byte_iff hmask).mp h).2

theorem byte_leads {way : Way} : Leads (way.step (mask allowed) 1) (way.of (Rel bytes deep around (.byte allowed))) := by
  intro s k
  rw [step_leads (fun i k h => ((byte_iff hmask).mp h).1) way (byte_one hmask) s k]
  constructor
  · rintro ⟨i, hi, _, h, rfl⟩
    exact ⟨i, hi, h⟩
  · exact fun ⟨i, hi, h⟩ => ⟨i, hi, k, h, rfl⟩

end

theorem runBy_leads {mask : Nat → Nat} {way : Way} {more : List Abnf → Nat → Nat}
    (hmask : ∀ allowed k, (mask allowed).testBit k = true ↔ ∃ h : k < bytes.size, allowed.testBit bytes[k].toNat = true)
    (hmore : ∀ around, Leads (more around) (way.of fun i k =>
      ∃ a outer less, around = a :: outer ∧ deep = less + 1 ∧ Rel bytes less outer a i k)) (e : Abnf) :
    ∀ around, Leads (runBy mask bytes.size way more e around) (way.of (Rel bytes deep around e)) := by
  induction e with
  | byte allowed => exact fun around => byte_leads hmask
  | nothing =>
    intro around s k
    have one {i k} : Rel bytes deep around .nothing i k ↔ i = k :=
      ⟨fun ⟨_, h⟩ => by cases h; rfl, fun h => by cases h; exact ⟨[], .nothing⟩⟩
    cases way with
    | on => simp [runBy, Way.of, one]
    | back => simp [runBy, Way.of, one]
  | both a b iha ihb =>
    intro around s k
    have one {i k} : Rel bytes deep around (.both a b) i k ↔
        ∃ j, Rel bytes deep around a i j ∧ Rel bytes deep around b j k := by
      constructor
      · rintro ⟨t, h⟩
        cases h with
        | both h h' => exact ⟨_, ⟨_, h⟩, _, h'⟩
      · rintro ⟨j, ⟨s, h⟩, t, h'⟩
        exact ⟨s ++ t, .both h h'⟩
    cases way with
    | on =>
      simp only [runBy, Way.of, one]
      rw [ihb around _ k]
      constructor
      · rintro ⟨j, hj, h'⟩
        obtain ⟨i, hi, h⟩ := (iha around s j).mp hj
        exact ⟨i, hi, j, h, h'⟩
      · rintro ⟨i, hi, j, h, h'⟩
        exact ⟨j, (iha around s j).mpr ⟨i, hi, h⟩, h'⟩
    | back =>
      simp only [runBy, Way.of, one]
      rw [iha around _ k]
      constructor
      · rintro ⟨j, hj, h⟩
        obtain ⟨i, hi, h'⟩ := (ihb around s j).mp hj
        exact ⟨i, hi, j, h, h'⟩
      · rintro ⟨i, hi, j, h, h'⟩
        exact ⟨j, (ihb around s j).mpr ⟨i, hi, h'⟩, h⟩
  | either a b iha ihb =>
    intro around s k
    have one {i k} : Rel bytes deep around (.either a b) i k ↔ Rel bytes deep around a i k ∨ Rel bytes deep around b i k := by
      constructor
      · rintro ⟨t, h⟩
        cases h with
        | first h => exact .inl ⟨t, h⟩
        | second h => exact .inr ⟨t, h⟩
      · rintro (⟨t, h⟩ | ⟨t, h⟩)
        · exact ⟨t, .first h⟩
        · exact ⟨t, .second h⟩
    have or {i k} : way.of (Rel bytes deep around (.either a b)) i k ↔
        way.of (Rel bytes deep around a) i k ∨ way.of (Rel bytes deep around b) i k := by cases way <;> exact one
    rw [runBy, Nat.testBit_or, Bool.or_eq_true, iha around s k, ihb around s k]
    simp only [or]
    constructor
    · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
      · exact ⟨i, hi, .inl h⟩
      · exact ⟨i, hi, .inr h⟩
    · rintro ⟨i, hi, h | h⟩
      · exact .inl ⟨i, hi, h⟩
      · exact .inr ⟨i, hi, h⟩
  | times least most a ih =>
    intro around s k
    have one {i k} : way.of (Rel bytes deep around (.times least most a)) i k ↔
        ∃ n, least ≤ n ∧ most.all (n ≤ ·) = true ∧ Steps (way.of (Rel bytes deep around a)) n i k := by
      cases way with
      | on => exact times_iff
      | back =>
        refine times_iff.trans ?_
        constructor
        · exact fun ⟨n, le, all, steps⟩ => ⟨n, le, all, Steps.back.mp steps⟩
        · exact fun ⟨n, le, all, steps⟩ => ⟨n, le, all, Steps.back.mp steps⟩
    simp only [one]
    -- A run over one set, and all the others.
    by_cases plain : most = none ∧ ∃ allowed, a = .byte allowed
    · obtain ⟨rfl, allowed, rfl⟩ := plain
      have hstep : Leads (way.step (mask allowed) 1) (way.of (Rel bytes deep around (.byte allowed))) := byte_leads hmask
      have hover := over_leads (R := Rel bytes deep around (.byte allowed)) (fun i k h => ((byte_iff hmask).mp h).1) way
        (bytes.size.log2 + 1) (byte_one hmask)
      rw [runBy]
      dsimp only
      rw [hover]
      constructor
      · rintro ⟨j, hj, t, _, rest⟩
        obtain ⟨i, hi, first⟩ := (hstep.iterate least s j).mp hj
        rw [Nat.mul_one] at rest
        exact ⟨i, hi, least + t, by omega, rfl, Steps.add.mpr ⟨j, first, rest⟩⟩
      · rintro ⟨i, hi, n, le, _, steps⟩
        rw [show n = least + (n - least) by omega] at steps
        obtain ⟨j, first, rest⟩ := Steps.add.mp steps
        obtain ⟨m, small, rest⟩ := steps_of_gives rest
        exact ⟨j, (hstep.iterate least s j).mpr ⟨i, hi, first⟩, m, Nat.lt_of_le_of_lt small Nat.lt_log2_self,
          by rw [Nat.mul_one]; exact rest⟩
    · rw [runBy]
      · split
        · rename_i room
          exact (ih around).times (fun n i k h => steps_of_gives h) room s k
        · rename_i room
          simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff, not_exists, not_and]
          intro i _ n le all
          cases most with
          | none => exact absurd rfl room
          | some m =>
            simp only [Option.all_some, decide_eq_true_eq] at all room
            omega
      · exact fun allowed is same => plain ⟨is, allowed, same⟩
  | rule name a ih =>
    intro around s k
    have one {i k} : Rel bytes deep around (.rule name a) i k ↔ Rel bytes deep (.rule name a :: around) a i k := by
      constructor
      · rintro ⟨t, h⟩
        cases h with
        | rule h => exact ⟨_, h⟩
      · exact fun ⟨t, h⟩ => ⟨_, .rule h⟩
    have one {i k} : way.of (Rel bytes deep around (.rule name a)) i k ↔
        way.of (Rel bytes deep (.rule name a :: around) a) i k := by
      cases way <;> exact one
    simp only [runBy, one]
    exact ih (.rule name a :: around) s k
  | again depth =>
    intro around s k
    rw [runBy, hmore (around.drop depth) s k]
    cases way with
    | on => simp only [Way.of, again_iff]
    | back => simp only [Way.of, again_iff]

theorem run_leads {mask : Nat → Nat} {way : Way}
    (hmask : ∀ allowed k, (mask allowed).testBit k = true ↔ ∃ h : k < bytes.size, allowed.testBit bytes[k].toNat = true)
    (deep : Nat) (e : Abnf) (around : List Abnf) :
    Leads (run mask bytes.size way deep e around) (way.of (Rel bytes deep around e)) := by
  induction deep generalizing e around with
  | zero =>
    refine runBy_leads hmask (fun around s k => ?_) e around
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro i _
    cases way <;> exact fun ⟨_, _, _, _, h, _⟩ => nomatch h
  | succ deep ih =>
    refine runBy_leads hmask (fun around s k => ?_) e around
    cases around with
    | nil =>
      simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro i _
      cases way <;> exact fun ⟨_, _, _, h, _⟩ => nomatch h
    | cons a outer =>
      rw [ih a outer s k]
      have one {i k} :
          (∃ a' outer' less, a :: outer = a' :: outer' ∧ deep + 1 = less + 1 ∧ Rel bytes less outer' a' i k) ↔
          Rel bytes deep outer a i k := by
        constructor
        · rintro ⟨_, _, _, same, less, h⟩
          cases same
          cases less
          exact h
        · exact fun h => ⟨a, outer, deep, rfl, rfl, h⟩
      cases way <;> simp only [Way.of, one]

/-! ## The rules in some bytes -/

/-- Whether no rule is in an element, so that there is nothing to find in it. -/
def isPlain : Abnf → Bool
  | .byte _ | .nothing => true
  | .both a b | .either a b => a.isPlain && b.isPlain
  | .times _ _ a => a.isPlain
  | .rule .. | .again _ => false

theorem Gives.plain {e i j t} (h : Gives bytes deep around e i j t) (plain : e.isPlain = true) : t = [] := by
  induction h with
  | both _ _ iha ihb =>
    simp only [isPlain, Bool.and_eq_true] at plain
    rw [iha plain.1, ihb plain.2]
    rfl
  | first _ ih =>
    simp only [isPlain, Bool.and_eq_true] at plain
    exact ih plain.1
  | second _ ih =>
    simp only [isPlain, Bool.and_eq_true] at plain
    exact ih plain.2
  | more _ _ _ iha ihb =>
    simp only [isPlain] at plain
    rw [iha plain, ihb plain]
    rfl
  | rule => cases plain
  | again => cases plain
  | _ => rfl

/-- The rules in what is repeated from `i` up to `stop`. Each time takes as many bytes as it can, so that the rest still goes to
the end: `ends` are the positions where one can end, and `rest` those from which so many more go up to `stop`. -/
def findMany (one : Nat → Nat → Option (List Found)) (ends : Nat → Nat) (rest : Nat → Option Nat → Nat) (stop : Nat) :
    (fuel least : Nat) → (most : Option Nat) → (i : Nat) → Option (List Found)
  | 0, _, _, _ => none
  | fuel + 1, least, most, i =>
    if least = 0 ∧ i = stop then some []
    else if most = some 0 then none
    else
      let next := ends (2 ^ i) &&& rest (least - 1) (most.map (· - 1))
      if next = 0 then none else do
        let found ← one i next.log2
        let others ← findMany one ends rest stop fuel (least - 1) (most.map (· - 1)) next.log2
        return found ++ others

/-- The rules in the bytes from `i` up to `j`, if they are a text of this element. Of two elements it is the first one that has
all of these bytes, and of two that stand one after the other the first one takes as many as it can. -/
def findBy (ends starts : Abnf → List Abnf → Nat → Nat) (more : List Abnf → Nat → Nat → Option (List Found)) :
    Abnf → List Abnf → (i j : Nat) → Option (List Found)
  | .byte allowed, around, i, j => if (ends (.byte allowed) around (2 ^ i)).testBit j then some [] else none
  | .nothing, _, i, j => if i = j then some [] else none
  | .both a b, around, i, j =>
    let middle := ends a around (2 ^ i) &&& starts b around (2 ^ j)
    if middle = 0 then none else do
      let first ← findBy ends starts more a around i middle.log2
      let second ← findBy ends starts more b around middle.log2 j
      return first ++ second
  | .either a b, around, i, j =>
    if (ends a around (2 ^ i)).testBit j then findBy ends starts more a around i j else findBy ends starts more b around i j
  | .times least most a, around, i, j =>
    if a.isPlain then if (ends (.times least most a) around (2 ^ i)).testBit j then some [] else none
    else
      let one := findBy ends starts more a around
      match most with
      | none =>
        -- From where any number goes up to the end is the same every time.
        let any := starts (.times 0 none a) around (2 ^ j)
        let rest least most := if least = 0 ∧ most = none then any else starts (.times least most a) around (2 ^ j)
        findMany one (ends a around) rest j (least + (j - i) + 1) least none i
      | some most =>
        let rest least most := starts (.times least most a) around (2 ^ j)
        findMany one (ends a around) rest j (least + (j - i) + 1) least (some most) i
  | .rule name a, around, i, j => do
    let parts ← findBy ends starts more a (.rule name a :: around) i j
    return [.mk name i j parts]
  | .again depth, around, i, j => more (around.drop depth) i j

theorem testBit_place {i k : Nat} : (2 ^ i).testBit k = true ↔ i = k := by
  rw [Nat.testBit_two_pow, decide_eq_true_eq]

theorem Leads.place {f R} (h : Leads f R) {i k : Nat} : (f (2 ^ i)).testBit k = true ↔ R i k := by
  rw [h]
  constructor
  · rintro ⟨j, hj, h⟩
    cases testBit_place.mp hj
    exact h
  · exact fun h => ⟨i, testBit_place.mpr rfl, h⟩

theorem testBit_le_log2 {n k : Nat} (h : n.testBit k = true) : k ≤ n.log2 := by
  have ge := Nat.ge_two_pow_of_testBit h
  exact (Nat.le_log2 (by have := Nat.two_pow_pos k; omega)).mpr ge

/-- What is repeated and has bytes goes on at a later one at some time. -/
theorem Steps.first {R : Nat → Nat → Prop} (le : ∀ i k, R i k → i ≤ k) {n i k : Nat} (h : Steps R n i k) (lt : i < k) :
    ∃ m j, m < n ∧ i < j ∧ R i j ∧ Steps R m j k := by
  induction n generalizing i with
  | zero => cases h; omega
  | succ n ih =>
    obtain ⟨j, one, rest⟩ := h
    have := le i j one
    by_cases same : i = j
    · subst same
      obtain ⟨m, j, small, lt, one, rest⟩ := ih rest lt
      exact ⟨m, j, by omega, lt, one, rest⟩
    · exact ⟨n, j, by omega, by omega, one, rest⟩

section
variable {a : Abnf} {one : Nat → Nat → Option (List Found)} {ends : Nat → Nat} {rest : Nat → Option Nat → Nat} {stop : Nat}

theorem findMany_gives (sound : ∀ i j t, one i j = some t → Gives bytes deep around a i j t) (fuel : Nat) {least most i t}
    (h : findMany one ends rest stop fuel least most i = some t) : Gives bytes deep around (.times least most a) i stop t := by
  induction fuel generalizing least most i t with
  | zero => cases h
  | succ fuel ih =>
    rw [findMany] at h
    split at h
    · rename_i here
      obtain ⟨rfl, rfl⟩ := here
      cases h
      exact .done
    · split at h
      · cases h
      · rename_i room
        dsimp only at h
        split at h
        · cases h
        · cases h' : one i (ends (2 ^ i) &&& rest (least - 1) (most.map (· - 1))).log2 with
          | none => simp [h'] at h
          | some found =>
            cases h'' : findMany one ends rest stop fuel (least - 1) (most.map (· - 1))
                (ends (2 ^ i) &&& rest (least - 1) (most.map (· - 1))).log2 with
            | none => simp [h', h''] at h
            | some others =>
              simp only [h', h'', Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
              subst h
              exact .more room (sound _ _ _ h') (ih h'')

theorem findMany_isSome (complete : ∀ i j, Rel bytes deep around a i j → (one i j).isSome = true)
    (hends : ∀ i k, (ends (2 ^ i)).testBit k = true ↔ Rel bytes deep around a i k)
    (hrest : ∀ least most k, (rest least most).testBit k = true ↔ Rel bytes deep around (.times least most a) k stop)
    (fuel : Nat) {least most i} (h : Rel bytes deep around (.times least most a) i stop) (enough : least + (stop - i) < fuel) :
    (findMany one ends rest stop fuel least most i).isSome = true := by
  induction fuel generalizing least most i with
  | zero => omega
  | succ fuel ih =>
    have le : ∀ i k, Rel bytes deep around a i k → i ≤ k := fun i k ⟨_, h⟩ => h.le
    have here : i ≤ stop := by obtain ⟨_, h⟩ := h; exact h.le
    rw [findMany]
    split
    · rfl
    · rename_i goes
      obtain ⟨n, hn, all, steps⟩ := times_iff.mp h
      -- One that is long enough, and the rest behind it.
      have : ∃ m j, m < n ∧ (least = 0 → i < j) ∧ Rel bytes deep around a i j ∧ least - 1 ≤ m ∧
          Steps (Rel bytes deep around a) m j stop := by
        by_cases zero : least = 0
        · have lt : i < stop := by
            have : i ≠ stop := fun h => goes ⟨zero, h⟩
            omega
          obtain ⟨m, j, small, lt, one, rest⟩ := Steps.first le steps lt
          exact ⟨m, j, small, fun _ => lt, one, by omega, rest⟩
        · cases n with
          | zero => omega
          | succ n =>
            obtain ⟨j, one, rest⟩ := steps
            exact ⟨n, j, by omega, fun h => absurd h zero, one, by omega, rest⟩
      obtain ⟨m, j, small, lt, first, le', steps⟩ := this
      have room : most ≠ some 0 := by
        rintro rfl
        simp only [Option.all_some, decide_eq_true_eq] at all
        omega
      rw [ite_eq_right room]
      have others : Rel bytes deep around (.times (least - 1) (most.map (· - 1)) a) j stop := by
        refine times_iff.mpr ⟨m, le', ?_, steps⟩
        cases most with
        | none => rfl
        | some most =>
          simp only [Option.map_some, Option.all_some, decide_eq_true_eq] at all ⊢
          omega
      have bit : (ends (2 ^ i) &&& rest (least - 1) (most.map (· - 1))).testBit j = true := by
        rw [Nat.testBit_and, Bool.and_eq_true]
        exact ⟨(hends i j).mpr first, (hrest ..).mpr others⟩
      have some' : ends (2 ^ i) &&& rest (least - 1) (most.map (· - 1)) ≠ 0 := by
        intro zero
        rw [zero] at bit
        simp at bit
      have large := testBit_le_log2 bit
      have last := Nat.testBit_log2 some'
      rw [Nat.testBit_and, Bool.and_eq_true] at last
      have first := (hends ..).mp last.1
      have others := (hrest ..).mp last.2
      have := le _ _ first
      have : (ends (2 ^ i) &&& rest (least - 1) (most.map (· - 1))).log2 ≤ stop := by
        obtain ⟨_, h⟩ := others
        exact h.le
      dsimp only
      rw [ite_eq_right some']
      obtain ⟨found, h⟩ := Option.isSome_iff_exists.mp (complete _ _ first)
      obtain ⟨more, h'⟩ := Option.isSome_iff_exists.mp (ih others (by omega))
      simp [h, h']

end

section
variable {ends starts : Abnf → List Abnf → Nat → Nat} {more : List Abnf → Nat → Nat → Option (List Found)}

theorem findBy_gives (hends : ∀ e around, Leads (ends e around) (Rel bytes deep around e))
    (hmore : ∀ around i j t, more around i j = some t →
      ∃ a outer less, around = a :: outer ∧ deep = less + 1 ∧ Gives bytes less outer a i j t) (e : Abnf) :
    ∀ around i j t, findBy ends starts more e around i j = some t → Gives bytes deep around e i j t := by
  induction e with
  | byte allowed =>
    intro around i j t h
    rw [findBy] at h
    split at h
    · rename_i bit
      cases h
      obtain ⟨t, h⟩ := (hends _ around).place.mp bit
      rw [h.plain rfl] at h
      exact h
    · cases h
  | nothing =>
    intro around i j t h
    rw [findBy] at h
    split at h
    · rename_i same
      cases h
      cases same
      exact .nothing
    · cases h
  | both a b iha ihb =>
    intro around i j t h
    rw [findBy] at h
    dsimp only at h
    split at h
    · cases h
    · cases h' : findBy ends starts more a around i (ends a around (2 ^ i) &&& starts b around (2 ^ j)).log2 with
      | none => simp [h'] at h
      | some first =>
        cases h'' : findBy ends starts more b around (ends a around (2 ^ i) &&& starts b around (2 ^ j)).log2 j with
        | none => simp [h', h''] at h
        | some second =>
          simp only [h', h'', Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
          subst h
          exact .both (iha _ _ _ _ h') (ihb _ _ _ _ h'')
  | either a b iha ihb =>
    intro around i j t h
    rw [findBy] at h
    split at h
    · exact .first (iha _ _ _ _ h)
    · exact .second (ihb _ _ _ _ h)
  | times least most a ih =>
    intro around i j t h
    have plain (plain : a.isPlain = true) (bit : (ends (.times least most a) around (2 ^ i)).testBit j = true) :
        Gives bytes deep around (.times least most a) i j [] := by
      obtain ⟨t, h⟩ := (hends _ around).place.mp bit
      rw [h.plain plain] at h
      exact h
    cases most with
    | none =>
      rw [findBy] at h
      split at h
      · split at h
        · cases h
          exact plain ‹_› ‹_›
        · cases h
      · exact findMany_gives (ih around) _ h
    | some most =>
      rw [findBy] at h
      split at h
      · split at h
        · cases h
          exact plain ‹_› ‹_›
        · cases h
      · exact findMany_gives (ih around) _ h
  | rule name a ih =>
    intro around i j t h
    rw [findBy] at h
    cases h' : findBy ends starts more a (.rule name a :: around) i j with
    | none => simp [h'] at h
    | some parts =>
      simp only [h', Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
      subst h
      exact .rule (ih _ _ _ _ h')
  | again depth =>
    intro around i j t h
    rw [findBy] at h
    obtain ⟨a, outer, less, is, rfl, h⟩ := hmore _ _ _ _ h
    exact .again is h

theorem findBy_isSome (hends : ∀ e around, Leads (ends e around) (Rel bytes deep around e))
    (hstarts : ∀ e around, Leads (starts e around) (Way.back.of (Rel bytes deep around e)))
    (hmore : ∀ around i j, (∃ a outer less, around = a :: outer ∧ deep = less + 1 ∧ Rel bytes less outer a i j) →
      (more around i j).isSome = true) (e : Abnf) :
    ∀ around i j, Rel bytes deep around e i j → (findBy ends starts more e around i j).isSome = true := by
  induction e with
  | byte allowed =>
    intro around i j h
    rw [findBy, ite_eq_left ((hends _ around).place.mpr h)]
    rfl
  | nothing =>
    intro around i j h
    obtain ⟨t, h⟩ := h
    cases h
    simp [findBy]
  | both a b iha ihb =>
    intro around i j h
    obtain ⟨t, h⟩ := h
    cases h with
    | @both _ _ _ _ _ m _ s t h h' =>
      have bit : (ends a around (2 ^ i) &&& starts b around (2 ^ j)).testBit m = true := by
        rw [Nat.testBit_and, Bool.and_eq_true]
        exact ⟨(hends _ around).place.mpr ⟨_, h⟩, (hstarts _ around).place.mpr ⟨_, h'⟩⟩
      have some' : ends a around (2 ^ i) &&& starts b around (2 ^ j) ≠ 0 := by
        intro zero
        rw [zero] at bit
        simp at bit
      have last := Nat.testBit_log2 some'
      rw [Nat.testBit_and, Bool.and_eq_true] at last
      obtain ⟨first, h⟩ := Option.isSome_iff_exists.mp (iha around _ _ ((hends _ around).place.mp last.1))
      obtain ⟨second, h'⟩ := Option.isSome_iff_exists.mp (ihb around _ _ ((hstarts _ around).place.mp last.2))
      rw [findBy]
      dsimp only
      rw [ite_eq_right some']
      simp [h, h']
  | either a b iha ihb =>
    intro around i j h
    rw [findBy]
    split
    · rename_i bit
      exact iha around _ _ ((hends _ around).place.mp bit)
    · rename_i bit
      obtain ⟨t, h⟩ := h
      cases h with
      | first h => exact absurd ((hends _ around).place.mpr ⟨_, h⟩) bit
      | second h => exact ihb around _ _ ⟨_, h⟩
  | times least most a ih =>
    intro around i j h
    cases most with
    | none =>
      rw [findBy]
      split
      · rw [ite_eq_left ((hends _ around).place.mpr h)]
        rfl
      · refine findMany_isSome (ih around) (fun _ _ => (hends _ around).place) (fun least most k => ?_) _ h (by omega)
        split
        · rename_i is
          obtain ⟨rfl, rfl⟩ := is
          exact (hstarts _ around).place
        · exact (hstarts _ around).place
    | some most =>
      rw [findBy]
      split
      · rw [ite_eq_left ((hends _ around).place.mpr h)]
        rfl
      · exact findMany_isSome (ih around) (fun _ _ => (hends _ around).place) (fun _ _ _ => (hstarts _ around).place) _ h
          (by omega)
  | rule name a ih =>
    intro around i j h
    obtain ⟨t, h⟩ := h
    cases h with
    | rule h =>
      obtain ⟨parts, h⟩ := Option.isSome_iff_exists.mp (ih _ _ _ ⟨_, h⟩)
      simp [findBy, h]
  | again depth =>
    intro around i j h
    rw [findBy]
    obtain ⟨a, outer, less, is, same, own⟩ := again_iff.mp h
    exact hmore _ _ _ ⟨a, outer, less, is, same, own⟩

end

/-- The rules in the bytes from `i` up to `j`, where a rule can stand in itself `deep` times. -/
def findIn (mask : Nat → Nat) (size : Nat) : (deep : Nat) → Abnf → List Abnf → (i j : Nat) → Option (List Found)
  | 0 => findBy (run mask size .on 0) (run mask size .back 0) fun _ _ _ => none
  | deep + 1 => findBy (run mask size .on (deep + 1)) (run mask size .back (deep + 1)) fun
    | a :: outer, i, j => findIn mask size deep a outer i j
    | [], _, _ => none

/-- The sets of bytes in a grammar behind those that are known, each once. -/
def sets : Abnf → List Nat → List Nat
  | .byte allowed, known => if known.contains allowed then known else allowed :: known
  | .both a b, known | .either a b, known => b.sets (a.sets known)
  | .times _ _ a, known | .rule _ a, known => a.sets known
  | .nothing, known | .again _, known => known

/-- The positions of a set from a table of them, so that they are computed once. -/
def placesIn (bytes : Bytes) (table : List (Nat × Nat)) (allowed : Nat) : Nat :=
  match table.find? (·.1 == allowed) with
  | some (_, places) => places
  | none => mask bytes allowed

theorem placesIn_iff {all : List Nat} {allowed k : Nat} :
    (placesIn bytes (all.map fun set => (set, mask bytes set)) allowed).testBit k = true ↔
    ∃ h : k < bytes.size, allowed.testBit bytes[k].toNat = true := by
  rw [placesIn]
  split
  · rename_i set places h
    have is := List.find?_some h
    obtain ⟨own, _, same⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    cases same
    cases eq_of_beq is
    exact mask_iff
  · exact mask_iff

/-- The rules in all of some bytes, if they are a text of this grammar. A rule can stand in itself `deep` times, as a comment
does. -/
def find (e : Abnf) (bytes : Bytes) (deep : Nat := 0) : Option (List Found) :=
  let table := (e.sets []).map fun set => (set, mask bytes set)
  findIn (placesIn bytes table) bytes.size deep e [] 0 bytes.size

section
variable {places : Nat → Nat} {i j : Nat}

theorem findIn_gives
    (h : ∀ allowed k, (places allowed).testBit k = true ↔ ∃ h : k < bytes.size, allowed.testBit bytes[k].toNat = true)
    {deep : Nat} {e : Abnf} {around : List Abnf} {t : List Found}
    (found : findIn places bytes.size deep e around i j = some t) : Gives bytes deep around e i j t := by
  induction deep generalizing e around i j t with
  | zero => exact findBy_gives (fun e around => run_leads h 0 e around) (fun _ _ _ _ h => by cases h) e _ _ _ _ found
  | succ deep ih =>
    refine findBy_gives (fun e around => run_leads h (deep + 1) e around) (fun around i j t h => ?_) e _ _ _ _ found
    cases around with
    | nil => cases h
    | cons a outer => exact ⟨a, outer, deep, rfl, rfl, ih h⟩

theorem findIn_isSome
    (h : ∀ allowed k, (places allowed).testBit k = true ↔ ∃ h : k < bytes.size, allowed.testBit bytes[k].toNat = true)
    {deep : Nat} {e : Abnf} {around : List Abnf} (given : Rel bytes deep around e i j) :
    (findIn places bytes.size deep e around i j).isSome = true := by
  induction deep generalizing e around i j with
  | zero =>
    refine findBy_isSome (fun e around => run_leads h 0 e around) (fun e around => run_leads h 0 e around)
      (fun around i j h => ?_) e _ _ _ given
    obtain ⟨_, _, _, _, h, _⟩ := h
    cases h
  | succ deep ih =>
    refine findBy_isSome (fun e around => run_leads h (deep + 1) e around)
      (fun e around => run_leads h (deep + 1) e around) (fun around i j h => ?_) e _ _ _ given
    obtain ⟨a, outer, less, rfl, same, h⟩ := h
    cases same
    exact ih h

end

/-- spec 069 FR2: what is found is what the grammar gives. -/
theorem find_gives {e : Abnf} {t : List Found} (h : e.find bytes deep = some t) : Gives bytes deep [] e 0 bytes.size t :=
  findIn_gives (fun _ _ => placesIn_iff) h

/-- spec 069 FR2: rules are found in some bytes exactly when the grammar gives these bytes. -/
theorem find_isSome {e : Abnf} : (e.find bytes deep).isSome = true ↔ ∃ t, Gives bytes deep [] e 0 bytes.size t := by
  constructor
  · intro h
    obtain ⟨t, h⟩ := Option.isSome_iff_exists.mp h
    exact ⟨t, find_gives h⟩
  · exact findIn_isSome fun _ _ => placesIn_iff

/-- Whether a grammar gives some bytes. -/
def accepts (e : Abnf) (bytes : Bytes) (deep : Nat := 0) : Bool :=
  let table := (e.sets []).map fun set => (set, mask bytes set)
  (run (placesIn bytes table) bytes.size .on deep e [] 1).testBit bytes.size

/-- spec 069 FR2: what is accepted is what the grammar gives. -/
theorem accepts_iff {e : Abnf} : e.accepts bytes deep = true ↔ ∃ t, Gives bytes deep [] e 0 bytes.size t :=
  (run_leads (way := .on) (fun _ _ => placesIn_iff) deep e []).place (i := 0)

end Net.Abnf
