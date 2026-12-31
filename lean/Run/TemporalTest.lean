import Ecma.Lower.Table
import Ecma.Terms
import EcmaEngine.RealmTest
import Run.TemporalRunsTest

/-!
# What Temporal says beside its steps

Sentences of Temporal that no single list of steps makes true: what its constructors inherit from, which parameters are there for ECMA-402 only, and
what is said of Numbers. The kernel looks at all steps of the program with the texts that came after ES2026, or runs some of them. The sentences are
cited by the ids of their sections, since the terms of the text do not let us write them down. Its Records are in `TemporalRecordsTest`, its units, months
and calendars in `TemporalUnitsTest`, its rounding modes in `TemporalRoundingTest` and its grammar in `TemporalStringsTest`. -/

namespace Run.TemporalTest

open Ecma Ecma.Notation Machine EcmaEngine Everywhere EcmaEngine.Test EcmaEngine.StepsTest

/-! ## Constructors -/

/-- The eight constructors, each with the name of its object. -/
def constructors : List Name :=
    [n%"Temporal.PlainDate", n%"Temporal.PlainTime", n%"Temporal.PlainDateTime", n%"Temporal.ZonedDateTime", n%"Temporal.Duration",
  n%"Temporal.Instant", n%"Temporal.PlainYearMonth", n%"Temporal.PlainMonthDay"]

/-- spec 010 FR10, FR12 (Temporal, `sec-properties-of-the-temporal-plaindate-constructor` and the same section of the other seven): what a constructor
inherits from is %Function.prototype%. -/
theorem constructors_inherit : constructors.all (fun x => match later.intrinsics.find? x with
    | some i => i.prototype == some n%"Function.prototype" && match i.kind with | .function f => f.constructor | _ => false
    | none => false) = true := by decide +kernel

/-- The operation that makes the object of a constructor, with the intrinsic object that it takes the prototype of when no other one is asked for. -/
def makers : List (Name × Name) := [(n%"%Temporal.PlainDate%", n%"CreateTemporalDate"), (n%"%Temporal.PlainTime%", n%"CreateTemporalTime"),
  (n%"%Temporal.PlainDateTime%", n%"CreateTemporalDateTime"), (n%"%Temporal.ZonedDateTime%", n%"CreateTemporalZonedDateTime"),
  (n%"%Temporal.Duration%", n%"CreateTemporalDuration"), (n%"%Temporal.Instant%", n%"CreateTemporalInstant"),
  (n%"%Temporal.PlainYearMonth%", n%"CreateTemporalYearMonth"), (n%"%Temporal.PlainMonthDay%", n%"CreateTemporalMonthDay")]

/-- Whether an algorithm ends with `? make(…, NewTarget)`. -/
def passesNewTarget (make : Name) (a : Alg) : Bool := match (stepsOf a).getLast? with
  | some (.return_ _ (.returnIfAbrupt (.call f args))) => Nat.beq f make && match args.getLast? with | some .newTarget => true | _ => false
  | _ => false

/-- Whether an algorithm makes its only object with OrdinaryCreateFromConstructor, from its parameter _newTarget_. -/
def createsFrom (a : Alg) : Bool := (found { expr := fun
  | .call f args => if Nat.beq f n%"OrdinaryCreateFromConstructor" then [match args with | .var x :: _ => Nat.beq x n%"newTarget" | _ => false] else
    []
  | .prim .newObject _ => [false]
  | _ => [] } a) == [true]

/-- spec 010 FR10, FR12 (Temporal, `sec-temporal-plaindate-constructor` and the same section of the other seven): a class can have it in `extends`,
and what its `super` call returns has the slots: the constructor gives NewTarget to the operation that makes the object, and this one makes it with
OrdinaryCreateFromConstructor. That is where the slots come from, and nothing else in Temporal gives them to an object. A class can do without the
call, too (`temporal-descriptions`). -/
theorem constructors_can_be_extended : makers.all (fun (x, make) =>
    (later.algs.find? x).any (passesNewTarget make) && (later.algs.find? make).any createsFrom) = true := by decide +kernel

/-- The names that begin with `Temporal`. -/
def isTemporals (x : Name) : Bool := match Name.bytes x with
  | 0x54 :: 0x65 :: 0x6D :: 0x70 :: 0x6F :: 0x72 :: 0x61 :: 0x6C :: _ => true
  | _ => false

set_option maxRecDepth 4000 in
/-- spec 010 FR5, FR10, FR12 (Temporal, the sections of its objects): the 18 objects that it adds to a realm are what their entries say: their kind,
their internal slots, what they inherit from, and their properties with the values and attributes, as `EcmaEngine.RealmTest.objects_are_their_entries`
has it of those of ES2026. -/
theorem objects_are_their_entries :
    let ours := (RealmTest.entriesOf later).filter fun i => isTemporals i.id
    ours.length = 18 ∧ RealmTest.inRealm (model .v8) later (fun R => RealmTest.isAs R ours) = true := by decide +kernel

/-! ## Parameters for ECMA-402 -/

/-- The aliases in some steps. -/
def aliasesIn : Look Name := { expr := fun
  | .var x => [x]
  | .closure _ _ captured _ => captured
  | _ => [] }

/-- The methods that have parameters for ECMA-402. -/
def inLocale : List Name := [n%"%Temporal.PlainDate.prototype.toLocaleString%", n%"%Temporal.PlainTime.prototype.toLocaleString%",
  n%"%Temporal.PlainDateTime.prototype.toLocaleString%", n%"%Temporal.ZonedDateTime.prototype.toLocaleString%",
    n%"%Temporal.Duration.prototype.toLocaleString%",
  n%"%Temporal.Instant.prototype.toLocaleString%", n%"%Temporal.PlainYearMonth.prototype.toLocaleString%",
    n%"%Temporal.PlainMonthDay.prototype.toLocaleString%"]

/-- spec 010 FR10, FR12 (Temporal, `sec-temporal.plaindate.prototype.tolocalestring` and the same section of the others): the two parameters are
there, and no step uses them. -/
theorem reserved_parameters : inLocale.all (fun x => match later.algs.find? x with
    | some a => a.params.map (·.name) == [n%"locales", n%"options"] && a.params.all (·.mode == .optional) && (found aliasesIn a).all fun y =>
        !Nat.beq y n%"locales" && !Nat.beq y n%"options"
    | none => false) = true := by decide +kernel

/-! ## Numbers -/

/-- The bounds of a type that is an interval of integers. -/
def boundsOf : Ty → Option (Int × Int)
  | .interval (.kind .integer) (.math a 1) (.math b 1) => some (a, b)
  | _ => none

/-- spec 010 FR10, FR12 (Temporal, `sec-temporal-internal-duration-records`): a time duration is an integer with at most 2^53 seconds and less, in
nanoseconds: the type that the operations declare. `Ecma.Terms.inclusiveInterval` says what a run checks of it. -/
theorem time_durations :
    let most : Int := 2 ^ 53 * 10 ^ 9 - 1
    [(n%"CombineDateAndTimeDuration", n%"timeDuration"), (n%"AddTimeDuration", n%"one"), (n%"AddTimeDuration", n%"two"),
      (n%"TimeDurationSign", n%"d"),
      (n%"Add24HourDaysToTimeDuration", n%"d"), (n%"AddTimeDurationToEpochNanoseconds", n%"d")].all (fun (id, x) =>
        boundsOf (typeOf id x) == some (-most, most)) = true := by
  decide +kernel

/-- The value of a finite Number is neither 2^1024 nor -2^1024, which are beyond the largest one. -/
theorem finite_is_less {q : Rat} (h : IsFinite q) : q ≠ 2 ^ 1024 ∧ q ≠ -2 ^ 1024 := by
  rcases h with rfl | ⟨m, neg, e, hq, hm⟩
  · decide +kernel
  · obtain ⟨k, hk⟩ : ∃ k : Nat, (971 : Int) = e + k := ⟨(971 - e).toNat, by omega⟩
    have pos : (0 : Rat) < (2 : Rat) ^ e := Rat.zpow_pos (by decide)
    -- 2 ^ 971 is 2 ^ e times a power of 2 that is at least 1.
    have split : (2 : Rat) ^ (971 : Int) = (2 : Rat) ^ e * ((2 ^ k : Nat) : Rat) := by
      rw [hk, Rat.zpow_add (by decide), Rat.zpow_natCast, Rat.natCast_pow]; rfl
    have least : (2 : Rat) ^ e ≤ (2 : Rat) ^ (971 : Int) := by
      have h1 : ((1 : Nat) : Rat) ≤ ((2 ^ k : Nat) : Rat) := Rat.natCast_le_natCast.2 (Nat.one_le_two_pow)
      have := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt pos)
      rw [split]; simpa using this
    have hm' : (m : Rat) < ((2 ^ 53 : Nat) : Rat) := Rat.natCast_lt_natCast.2 (by omega)
    have h2 := Rat.mul_le_mul_of_nonneg_left least (Rat.natCast_nonneg (a := m))
    have h3 := Rat.mul_lt_mul_of_pos_right hm' (show (0 : Rat) < (2 : Rat) ^ (971 : Int) by decide +kernel)
    have h4 : ((2 ^ 53 : Nat) : Rat) * (2 : Rat) ^ (971 : Int) = 2 ^ 1024 := by decide +kernel
    rw [h4] at h3
    have big := Std.lt_of_le_of_lt h2 h3
    have low : 0 ≤ (m : Rat) * (2 : Rat) ^ e := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt pos)
    have large : (0 : Rat) < 2 ^ 1024 := by decide +kernel
    generalize (2 : Rat) ^ 1024 = b at *
    unfold scaled at hq
    generalize (m : Rat) * (2 : Rat) ^ e = a at *
    cases neg
    · rw [show q = a from hq]; exact ⟨by grind, by grind⟩
    · rw [show q = -a from hq]; exact ⟨by grind, by grind⟩

/-- spec 010 FR10, FR12 (Temporal, `sec-properties-of-temporal-duration-instances`): an integer that a Number has exactly is a float64-representable
one, and for each of them ℝ(𝔽(_x_)) is _x_: this holds of the integers whose value is that of a finite Number, and of no others. -/
theorem float64_representable {M : Model} (n : Int) : M.numMath (M.numOf (.int n)) = some (.int n) ↔ IsFinite n := by
  have ofInt : Math.ofRat (n : Rat) = .int n := Math.ofRat_of_rat? rfl
  rw [M.laws.numMath_eq]
  obtain ⟨q, hc, hv⟩ := M.laws.numView_of (.int n) n rfl
  constructor
  · intro h
    split at h
    · next q' hq =>
      have e : Math.ofRat q' = .int n := Option.some.inj h
      have : q' = n := by have := congrArg Math.rat? e; rw [Math.rat?_ofRat] at this; exact Option.some.inj this
      exact this ▸ M.laws.numView_finite _ _ hq
    · have e : (0 : Int) = n := by injection (Option.some.inj h)
      subst e; exact .inl rfl
    · cases h
  · intro h
    obtain rfl : q = n := by
      have := hc.closest n (.inl h)
      rw [Rat.sub_self, Rat.abs_zero] at this
      have := Rat.abs_eq_zero_iff.mp (Rat.le_antisymm this Rat.abs_nonneg)
      grind
    obtain ⟨h1, h2⟩ := finite_is_less h
    rw [hv, ite_eq_right h1, ite_eq_right h2]
    by_cases h0 : (n : Rat) = 0 ∧ (n : Rat) < 0
    · exact absurd h0.2 (by rw [h0.1]; exact Rat.lt_irrefl)
    · rw [ite_eq_right h0]; exact congrArg some ofInt

/-- spec 010 FR10, FR12 (Temporal, `sec-mathematical-operations`): the steps of remainder(_x_, _y_) are these, … -/
theorem remainder_steps : (later.algs.find? n%"RemainderOf").map stepsOf = some [
    .if_ 1 (.compare .lt (var n%"x") (math 0)) [.return_ 0x0100 (.prim .neg [.prim .modulo [.prim .abs [var n%"x"], var n%"y"]])] [],
    .return_ 2 (.prim .modulo [.prim .abs [var n%"x"], var n%"y"])] := by rfl

/-- … so what comes of them, for a positive _y_, has the sign of _x_, and its absolute value is abs(_x_) modulo _y_: _x_ less a multiple of _y_ that
is no further from zero than _x_. -/
theorem remainder_spec {x y : Math} {p q : Rat} (hx : x.rat? = some p) (hy : y.rat? = some q) (h : 0 < q) :
    ∃ k : Rat, ((if x.lt 0 then (x.abs.modulo y).map Math.neg else x.abs.modulo y).bind Math.rat?) = some k ∧
      (x.abs.modulo y).bind Math.rat? = some k.abs ∧ k.abs < q ∧ (p < 0 → k ≤ 0) ∧ (0 ≤ p → 0 ≤ k) ∧ ∃ n : Int, p - k = n * q := by
  have hlt : x.lt 0 = decide (p < 0) := by
    have := Math.lt_iff hx (y := 0) (q := 0) rfl
    rw [Bool.eq_iff_iff, this, decide_eq_true_iff]
  have ha : x.abs.rat? = some p.abs := by
    rw [Math.abs_spec, hlt]
    by_cases hp : p < 0
    · simp only [hp, decide_true, ite_true]; rw [Math.rat?_neg hx, Rat.abs_of_nonpos (Rat.le_of_lt hp)]
    · simp only [hp, decide_false]; rw [Rat.abs_of_nonneg (Rat.not_lt.mp hp)]; exact hx
  obtain ⟨k, hk, h1, _, n, hn⟩ := Math.modulo_spec ha hy (Rat.ne_of_gt h)
  obtain ⟨h0, hl⟩ := h1 h
  obtain ⟨m, hm⟩ : ∃ m, x.abs.modulo y = some m := by
    cases hm : x.abs.modulo y with
    | none => rw [hm] at hk; cases hk
    | some m => exact ⟨m, rfl⟩
  have hkm : m.rat? = some k := by rw [hm] at hk; exact hk
  rw [hm, hlt]
  by_cases hp : p < 0
  · refine ⟨-k, ?_, ?_, ?_, ?_, ?_, -n, ?_⟩
    · simp only [hp, decide_true, ite_true, Option.map_some, Option.bind_some]; exact Math.rat?_neg hkm
    · rw [Rat.abs_neg, Rat.abs_of_nonneg h0]; exact hkm
    · rw [Rat.abs_neg, Rat.abs_of_nonneg h0]; exact hl
    · intro _; grind
    · intro hp'; exact absurd hp (Rat.not_lt.mpr hp')
    · rw [Rat.abs_of_nonpos (Rat.le_of_lt hp)] at hn; rw [Rat.intCast_neg]; grind
  · have hp' := Rat.not_lt.mp hp
    refine ⟨k, ?_, ?_, ?_, ?_, ?_, n, ?_⟩
    · simp only [hp, decide_false]; exact hkm
    · rw [Rat.abs_of_nonneg h0]; exact hkm
    · rw [Rat.abs_of_nonneg h0]; exact hl
    · intro h'; exact absurd h' hp
    · intro _; exact h0
    · rw [Rat.abs_of_nonneg hp'] at hn; exact hn

/-- Whether a run of an expression stops, and not because it had too few steps. -/
def isRefused (e : Expr) : Bool :=
  let main := alg n%"Main" [] [.return_ 0xFFFF e]
  let P := lower { algs := .ofEntries (withCalled 400 (found callsIn main) [(main.id, main)]), tables := later.tables } PrimTest.parser
  match start P (host .test262) n%"Main" [] (0 : Nat) with
  | .error _ => false
  | .ok c => run 1000 P (host .test262) c [] matches .stop ..

/-- spec 010 FR10, FR12 (Temporal, `sec-mathematical-operations`): remainder is a function of mathematical values, and stops at a Number and at a
BigInt, as `Ecma.Terms.functionsOfNumbers` says of the others. -/
theorem remainder_of_numbers : isRefused (.call n%"RemainderOf" [math 7, math 2]) = false ∧
    [Lit.number (.rational 7 1), .bigint 7].all (fun n => isRefused (.call n%"RemainderOf" [.lit n, math 2]) &&
      isRefused (.call n%"RemainderOf" [math 7, .lit n]) &&
      isRefused (.call n%"RemainderOf" [.lit n, .lit n])) = true := by decide +kernel

end Run.TemporalTest
