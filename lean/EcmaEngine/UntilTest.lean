import EcmaEngine.ShortcutCorrect

/-!
# From one date to another, both ways

The kernel counts the years, months, weeks and days between dates of the ISO 8601 calendar (Temporal, `sec-temporal-calendardateuntil`): once with
`Ecma.Machine.IsoDate.countTo`, and once with the steps of the text alone.
-/

namespace EcmaEngine.UntilTest

open Ecma Ecma.Machine Ecma.Machine.IsoDate KernelTest

abbrev N : Model := model .v8

/-- An ISO Date Record in the store. -/
def record (d : IsoDate) (σ : N.Store) : Ref × N.Store :=
  N.alloc σ n%"ISO Date Record" [(n%"Year", .math (.int d.year)), (n%"Month", .math (.int d.month)), (n%"Day", .math (.int d.day))]

/-- An integer in a field. -/
def number (σ : N.Store) (r : Ref) (f : Name) : Option Int :=
  match N.field σ r f with
  | .math (.int n) => some n
  | _ => none

/-- What the steps of a program return for two dates and a unit, as four numbers, and how many steps they are. -/
def asked (P : Machine.Program) (unit : Name) (a b : IsoDate) : Option ((Option Int × Option Int × Option Int × Option Int) × Nat) :=
  match record a N.empty with
  | (r, σ) => match record b σ with
    | (s, σ) => match run 8000 P KernelTest.host
        ⟨[.alg n%"CalendarDateUntil" 0 (initialLocals [.str (N.strLit u%"iso8601"), .record r, .record s, .enum unit] 14) 0], [], 0, σ, (), 0⟩ [] with
      | .done (.record d) c _ => some ((number c.store d n%"Years", number c.store d n%"Months", number c.store d n%"Weeks", number c.store d n%"Days"), c.steps)
      | _ => none

/-- The four numbers of a count, forward or back. -/
def numbers (c : Count) : Option Int × Option Int × Option Int × Option Int :=
  (some (signed c.forward c.years), some (signed c.forward c.months), some (signed c.forward c.weeks), some (signed c.forward c.days))

/-- Two dates, a unit, and what is between them. -/
def dates : List (IsoDate × IsoDate × Name × Count) :=
  [ -- 31 January and a month is the end of February, and what comes behind it is counted from there
    (⟨2020, 1, 31⟩, ⟨2020, 3, 1⟩, n%"month", ⟨true, 0, 1, 0, 1⟩),
    -- back to 29 February from a year without one
    (⟨2021, 3, 1⟩, ⟨2020, 2, 29⟩, n%"year", ⟨false, 1, 0, 0, 1⟩),
    -- the same date twice
    (⟨2024, 2, 29⟩, ⟨2024, 2, 29⟩, n%"year", ⟨false, 0, 0, 0, 0⟩) ]

/-- spec 011 FR4, FR14 (Temporal, `sec-temporal-calendardateuntil`): the kernel counts the same both ways. The steps are many, also for a few days. -/
theorem dates_both_ways : dates.all (fun (a, b, unit, c) => match asked Later.plain unit a b with
    | some (counted, steps) => a.countTo unit b == c && counted == numbers c && (a == b || Nat.ble 300 steps)
    | none => false) = true := by decide +kernel

/-- spec 011 FR4, spec 005 FR13: what comes behind 31 January and a month is not counted from the 31st day of February. -/
theorem not_by_the_fields_alone : ∃ a b, (asked Later.plain n%"month" a b).map (·.1) ≠ some (numbers ⟨true, 0, 1, 0, (b.toDay - (a.addMonths 1).toDay).natAbs⟩) :=
  ⟨⟨2021, 1, 31⟩, ⟨2021, 3, 1⟩, by decide +kernel⟩

end EcmaEngine.UntilTest
