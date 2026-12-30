import Intl.Zones.Source
import Std.Data.HashSet

/-!
# The offsets of a time zone

What a clock in a zone shows at an instant: the transitions that the lines of the time zone database make, as its compiler `zic` works them out. All
instants are in seconds from the epoch.
-/

namespace Intl.Zones

/-! ## Days -/

/-- The number of days from the epoch to a day of the proleptic Gregorian calendar. -/
def daysFromCivil (year : Int) (month day : Nat) : Int :=
  -- Years that begin in March have their leap day at the end.
  let y := if month ≤ 2 then year - 1 else year
  let era := y.fdiv 400
  let yearOfEra := y - era * 400
  let dayOfYear : Int := (153 * ((month + 9) % 12) + 2) / 5 + (day : Int) - 1
  era * 146097 + (yearOfEra * 365 + yearOfEra / 4 - yearOfEra / 100 + dayOfYear) - 719468

/-- The year of a day. -/
def yearOfDay (days : Int) : Int :=
  let guess := (days * 400).fdiv 146097 + 1970
  if daysFromCivil (guess + 1) 1 1 ≤ days then guess + 1 else if days < daysFromCivil guess 1 1 then guess - 1 else guess

/-- The day of the week of a day, from 0 for Sunday. -/
def weekdayOf (days : Int) : Nat := ((days + 4).emod 7).toNat

def isLeap (year : Int) : Bool := year.emod 4 == 0 && (year.emod 100 != 0 || year.emod 400 == 0)

def daysInMonth (year : Int) (month : Nat) : Nat :=
  if month == 2 then (if isLeap year then 29 else 28) else if [4, 6, 9, 11].contains month then 30 else 31

/-- The day that a rule means in a month of a year. It can be one of the month before or after. -/
def Day.days (d : Day) (year : Int) (month : Nat) : Int :=
  match d with
  | .number n => daysFromCivil year month n
  | .last weekday =>
    let last := daysFromCivil year month (daysInMonth year month)
    last - ((weekdayOf last + 7 - weekday) % 7 : Nat)
  | .onOrAfter weekday n =>
    let first := daysFromCivil year month n
    first + ((weekday + 7 - weekdayOf first) % 7 : Nat)
  | .onOrBefore weekday n =>
    let last := daysFromCivil year month n
    last - ((weekdayOf last + 7 - weekday) % 7 : Nat)

/-- The instant that a day and a time are, where the standard offset is `offset` and the clocks are `save` ahead of it. -/
def instant (days : Int) (time : Time) (offset save : Int) : Int :=
  let clock := days * 86400 + time.seconds
  match time.clock with
  | .wall => clock - offset - save
  | .standard => clock - offset
  | .universal => clock

/-! ## Transitions -/

/-- From an instant on: how far the clocks are ahead of universal time, by how much they differ from standard time and whether that is daylight saving time, and what the time is called. -/
structure Transition where
  /-- `none` for the first one, which holds from the beginning. -/
  start : Option Int
  offset : Int
  save : Int
  isDaylight : Bool
  name : String
deriving Repr, Inhabited

def twoDigits (n : Nat) : String := (if n < 10 then "0" else "") ++ toString n

/-- What a FORMAT gives: letters for `%s`, the offset for `%z` in the shortest form that has all of it, and one of two names around a `/`. -/
def nameOf (format letters : String) (offset : Int) (isDaylight : Bool) : String :=
  match format.splitOn "/" with
  | [standard, daylight] => if isDaylight then daylight else standard
  | _ =>
    let n := offset.natAbs
    let digits := twoDigits (n / 3600) ++ (if n % 3600 == 0 then "" else twoDigits (n / 60 % 60) ++ if n % 60 == 0 then "" else twoDigits (n % 60))
    (format.replace "%s" letters).replace "%z" ((if offset < 0 then "-" else "+") ++ digits)

/-- Until which year the rules that go on are worked out. The calendar repeats itself after 400 years, and with it these rules. -/
def horizon : Int := 2440

/-- The rules that hold in a year, each with the day it means there. -/
def rulesIn (rules : List Rule) (year : Int) : List (Int × Rule) :=
  rules.filterMap fun r => if r.first ≤ year && (r.last.all (year ≤ ·)) then some (r.day.days year r.month, r) else none

/-- What is known while the rules of an era are applied one after the other. -/
structure Applied where
  /-- By how much the clocks are ahead of standard time. -/
  save : Int := 0
  /-- What the era begins with, as soon as that is known. -/
  opening : Option (Int × Bool × String) := none
  transitions : List Transition := []
  /-- Whether the era has ended. -/
  isOver : Bool := false

/-- When an era ends, with the clocks as they are then. -/
def Until.instant (u : Until) (offset save : Int) : Int := Zones.instant (u.day.days u.year u.month) u.time offset save

/-- Apply a rule on the day that it means. A rule before the era begins only says how the clocks are when it does. -/
def apply (era : Era) (start : Option Int) (a : Applied) (day : Int) (r : Rule) : Applied :=
  if a.isOver then a
  else
    let at_ := instant day r.time era.offset a.save
    if era.ends.any fun u => u.instant era.offset a.save ≤ at_ then { a with isOver := true }
    else
      let name := nameOf era.format r.letters (era.offset + r.save) r.isDaylight
      if start.any (at_ < ·) then { a with save := r.save, opening := some (r.save, r.isDaylight, name) }
      else
        let isOpening := start == some at_
        { a with save := r.save, opening := if isOpening then some (r.save, r.isDaylight, name) else a.opening
                 transitions := if isOpening then a.transitions
                   else { start := some at_, offset := era.offset + r.save, save := r.save, isDaylight := r.isDaylight, name } :: a.transitions }

/-- The rules of a list of years, in the order in which they come. -/
def inOrder (rules : List Rule) (years : List Int) : List (Int × Rule) :=
  years.flatMap fun year => (rulesIn rules year).mergeSort fun a b => a.1 * 86400 + a.2.time.seconds ≤ b.1 * 86400 + b.2.time.seconds

/-- The transitions of an era that begins at `start`, and when it ends. -/
def Era.transitions (era : Era) (rules : String → List Rule) (start : Option Int) : List Transition × Option Int :=
  let fixed (save : Int) (isDaylight : Bool) : List Transition × Option Int :=
    ([{ start, offset := era.offset + save, save, isDaylight, name := nameOf era.format "" (era.offset + save) isDaylight }], era.ends.map (·.instant era.offset save))
  match era.saving with
  | .none => fixed 0 false
  | .fixed save isDaylight => fixed save isDaylight
  | .rules name =>
    let own := rules name
    let first := own.foldl (fun y r => min y r.first) (own.head?.map (·.first) |>.getD 1970)
    let last := match era.ends with
      | some u => u.year
      | none => horizon
    -- A rule that goes on has long begun when an era begins: what holds then is the last one before it.
    let from_ := match start with
      | some t => max first (min (yearOfDay (t.fdiv 86400) - 1) last)
      | none => first
    -- Rules that stopped before that are looked for as far back as they are.
    let years := (List.range ((last - from_).toNat + 1)).map fun (i : Nat) => from_ + (i : Int)
    let before := match start with
      | some _ => (own.filter fun (r : Rule) => r.last.any (· < from_)).filterMap fun (r : Rule) => r.last.map fun y => (r.day.days y r.month, r)
      | none => []
    let before := before.mergeSort fun a b => a.1 ≤ b.1
    let result := (before ++ inOrder own years).foldl (init := ({} : Applied)) fun a (day, r) => apply era start a day r
    -- Without a rule before it an era begins with standard time, as the first rule for that has it.
    let standard := ((inOrder own years).find? fun (_, r) => !r.isDaylight).map (·.2)
    let usual := (standard.map (·.save)).getD 0
    let (save, isDaylight, name) := result.opening.getD (usual, false, nameOf era.format ((standard.map (·.letters)).getD "") (era.offset + usual) false)
    ({ start, offset := era.offset + save, save, isDaylight, name } :: result.transitions.reverse, era.ends.map (·.instant era.offset result.save))

/-- A transition behind others, of which the last one is the first here. Where the clocks do not show a later time than they did at the last transition, the two are
one: a rule that comes at the midnight at which an era begins. -/
def addTransition (t : Transition) : List Transition → List Transition
  | last :: before :: more => match t.start, last.start with
    | some at_, some previous =>
      if at_ + last.offset ≤ previous + before.offset then { t with start := some previous } :: before :: more
      else t :: last :: before :: more
    | _, _ => t :: last :: before :: more
  | all => t :: all

/-- All transitions of a zone, in their order. -/
def Zone.transitions (z : Zone) (rules : String → List Rule) : List Transition :=
  let (all, _) := z.eras.foldl (init := (([] : List Transition), (none : Option Int))) fun (all, start) era =>
    let (own, ends) := era.transitions rules start
    (own.foldl (fun all t => addTransition t all) all, ends)
  all.reverse

/-! ## Asking for an instant -/

/-- Seconds in 400 years of the Gregorian calendar. -/
def cycle : Int := 146097 * 86400

/-- An instant that the transitions speak of: later ones are moved back by whole cycles. -/
def moveBack (t : Int) : Int :=
  let limit := daysFromCivil (horizon - 1) 1 1 * 86400
  if t < limit then t else t - ((t - limit) / cycle + 1) * cycle

/-- The place of the transition that holds at an instant: the last one that is not after it. -/
def indexAt (all : Array Transition) (t : Int) : Nat :=
  let t := moveBack t
  let rec search : (fuel low high : Nat) → Nat
    | 0, low, _ => low
    | fuel + 1, low, high =>
      if high ≤ low + 1 then low
      else
        let middle := (low + high) / 2
        if (all[middle]?.bind (·.start)).all (· ≤ t) then search fuel middle high else search fuel low middle
  search 32 0 all.size

def transitionAt (all : Array Transition) (t : Int) : Transition := (all[indexAt all t]?).getD { start := none, offset := 0, save := 0, isDaylight := false, name := "UTC" }

/-- The instants at which a clock shows a local time, given in seconds as if it were universal time: none where the clocks jump over it, and two where they go
back. -/
def instantsOf (all : Array Transition) (clock : Int) : List Int :=
  let near := [clock - 86400 * 2, clock - 86400, clock, clock + 86400, clock + 86400 * 2]
  let offsets := (near.map fun t => (transitionAt all t).offset).eraseDups
  ((offsets.map (clock - ·)).filter fun t => t + (transitionAt all t).offset == clock).mergeSort (· ≤ ·)


/-! ## What the lines may not say -/

/-- The instants at which two rules of a line of a zone take effect together, and those at which two of its lines end. The manual calls both an error (FILES). -/
def Zone.clashes (z : Zone) (rules : String → List Rule) : List Int :=
  let twice (all : List Int) : List Int := all.eraseDups.filter fun t => 1 < all.count t
  let (ofRules, ends, _) := z.eras.foldl (init := (([] : List Int), ([] : List Int), (none : Option Int))) fun (ofRules, ends, start) era =>
    let (own, last) := era.transitions rules start
    (ofRules ++ twice (own.filterMap (·.start)), ends ++ last.toList, last)
  ofRules ++ twice ends

/-- Whether lines say something for every name that they have, and nothing twice: each is of one of the three kinds, a name is that of one zone or link, a link leads to a zone at last, the rules of a
zone are there, and no two of its changes come together. What the manual leaves open or calls an error is one of these. -/
def Lines.isSound (l : Lines) : Bool :=
  let zones := l.zones.foldl (init := (∅ : Std.HashSet String)) fun all z => all.insert z.name
  let links := l.links.foldl (init := (∅ : Std.HashMap String String)) fun all (name, target) => all.insert name target
  let rec leadsToZone : (fuel : Nat) → String → Bool
    | 0, _ => false
    | fuel + 1, name => zones.contains name || (links[name]?).any (leadsToZone fuel)
  let rules (name : String) : List Rule := (l.rules[name]?).getD []
  l.refused.isEmpty && !l.isOpen && zones.size == l.zones.length && links.size == l.links.length && l.links.all (fun (name, _) => !zones.contains name && leadsToZone l.links.length.succ name) &&
    l.zones.all fun z => z.eras.all (fun era => match era.saving with | .rules name => l.rules.contains name | _ => true) && (z.clashes rules).isEmpty
end Intl.Zones
