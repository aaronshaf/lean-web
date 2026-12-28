import Ecma.Machine.Prim.Run
import EcmaEngine.PrimResult

/-!
# The operations that make a BigInt

"The BigInt type represents an integer value. The value may be any size and is not limited to a particular bit-width" (§6.1.6.2), but an
implementation has a limit (spec 011 FR8). These theorems say what the primitives give for every BigInt: the integer that the text says, and the limit exactly where that integer has
more bits than a BigInt can have. These are all the primitives that make one; the constants of the text are the only other BigInts.

After each statement come implementations that it refuses (spec 005 FR13).
-/

namespace EcmaEngine.BigIntCorrect

open Ecma Ecma.Machine Ecma.Machine.Prim

variable {M : Model}

/-- What evaluates a primitive (`Ecma.Machine.Prim.run`). -/
abbrev Primitive (M : Model) := Env M → List (Value M) → M.Store → Res M (Value M)

/-- For these arguments `f` gives the BigInt `r`, or the limit if `r` has more bits than a BigInt can have. -/
def Gives (f : Primitive M) (args : List (Value M)) (r : Int) : Prop :=
  ∀ (E : Env M) (σ : M.Store),
    if r.natAbs < 2 ^ M.limits.bigIntBits then ∃ b, f E args σ = .ok (.big b) σ ∧ M.bigInt b = r
    else f E args σ = .fail (.limit n%"BigInt size") σ

/-- A primitive that never answers. -/
def givesUp : Primitive M := fun _ _ σ => badArgs σ

/-- `Gives` refuses what gives something else than a BigInt or the limit, and a BigInt that is too large. -/
theorem Gives.small {f : Primitive M} {args : List (Value M)} {r : Int} (h : Gives f args r) (hr : r.natAbs < 2 ^ M.limits.bigIntBits)
    (E : Env M) (σ : M.Store) : ∃ b, f E args σ = .ok (.big b) σ ∧ M.bigInt b = r := by
  have := h E σ
  simp only [hr, ite_true] at this
  exact this

theorem Gives.large {f : Primitive M} {args : List (Value M)} {r : Int} (h : Gives f args r) (hr : 2 ^ M.limits.bigIntBits ≤ r.natAbs)
    (E : Env M) (σ : M.Store) : f E args σ = .fail (.limit n%"BigInt size") σ := by
  have := h E σ
  simp only [Nat.not_lt.2 hr, ite_false] at this
  exact this

theorem natAbs_two_pow (n : Nat) : (2 ^ n : Int).natAbs = 2 ^ n := by rw [Int.natAbs_pow]; rfl

theorem log2_lt_iff {bits : Nat} (hb : 0 < bits) (m : Nat) : log2 m < bits ↔ m < 2 ^ bits := by
  rw [log2_eq]
  by_cases h : m = 0
  · subst h; exact ⟨fun _ => Nat.two_pow_pos bits, fun _ => hb⟩
  · exact Nat.log2_lt h

theorem log2_mul_two_pow {m : Nat} (h : m ≠ 0) (n : Nat) : log2 (m * 2 ^ n) = log2 m + n := by
  rw [log2_eq, log2_eq, Nat.log2_eq_iff (Nat.mul_ne_zero h (Nat.ne_of_gt (Nat.two_pow_pos n)))]
  have h1 := Nat.log2_self_le h
  have h2 : m < 2 ^ (m.log2 + 1) := Nat.lt_log2_self
  rw [Nat.pow_add, show m.log2 + n + 1 = m.log2 + 1 + n by omega, Nat.pow_add (m := m.log2 + 1)]
  exact ⟨Nat.mul_le_mul_right _ h1, Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos n)⟩

theorem natAbs_mul_two_pow (x : Int) (n : Nat) : (x * 2 ^ n).natAbs = x.natAbs * 2 ^ n := by
  rw [Int.natAbs_mul, Int.natAbs_pow]; rfl

/-- What `bigOf` gives: the BigInt, or the limit. -/
theorem bigOf_gives (hb : 0 < M.limits.bigIntBits) (args : List (Value M)) (r : Int) : Gives (fun _ _ => bigOf r) args r := by
  intro _ σ
  have h : Nat.blt (log2 r.natAbs) M.limits.bigIntBits = decide (r.natAbs < 2 ^ M.limits.bigIntBits) := by
    rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_iff, log2_lt_iff hb]
  show if _ then ∃ b, bigOf r σ = _ ∧ _ else bigOf r σ = _
  unfold bigOf
  rw [h]
  split
  · next hr => rw [decide_eq_true hr]; exact ⟨M.bigOf r, rfl, M.laws.bigInt_of r⟩
  · next hr => rw [decide_eq_false hr]

/-! ## From an integer -/

/-- "ℤ(_x_)", for an integer: that of a text (§7.1.14), of a literal (§12.9.3.3) or of a Number (§21.2.1.1.1). -/
def Converts (f : Primitive M) : Prop := ∀ n, Gives f [.math (.int n)] n

/-- spec 012 FR7, spec 011 FR8 (§6.1.6.2, §7.1.14): an integer becomes the BigInt that has its value, or the run stops at the limit. -/
theorem converts (hb : 0 < M.limits.bigIntBits) : Converts (run (M := M) .toBigInt) :=
  fun n E σ => bigOf_gives hb [] n E σ

/-- What there was before: a text could give a BigInt of any size. -/
def withoutLimit : Primitive M := fun _ args σ =>
  match args with
  | [.math (.int n)] => .ok (.big (M.bigOf n)) σ
  | _ => badArgs σ

/-- spec 005 FR13, spec 012 FR7: `Converts` refuses a primitive that knows no limit, and one that never answers. -/
theorem not_converts : ¬ Converts (withoutLimit (M := M)) ∧ ¬ Converts (givesUp (M := M)) :=
  ⟨fun h => (nomatch (h (2 ^ M.limits.bigIntBits)).large (by rw [natAbs_two_pow]; exact Nat.le_refl _) PrimResult.env M.empty),
    fun h => (nomatch (h 0).small (Nat.two_pow_pos _) PrimResult.env M.empty)⟩

/-! ## Arithmetic (§6.1.6.2.1 to §6.1.6.2.8) -/

/-- For these arguments `f` gives the BigInt `r`, or the limit, as `Gives` says; but in a step of an operator the implementation can know before
it computes that it has no room for `r`, and then it is the limit too. -/
def GivesWithRoom (f : Primitive M) (args : List (Value M)) (op : BigIntOperator) (x y r : Int) : Prop :=
  ∀ (E : Env M) (σ : M.Store),
    if isOperator E = true ∧ M.hasRoom op x y = false then f E args σ = .fail (.limit n%"BigInt size") σ
    else if r.natAbs < 2 ^ M.limits.bigIntBits then ∃ b, f E args σ = .ok (.big b) σ ∧ M.bigInt b = r
    else f E args σ = .fail (.limit n%"BigInt size") σ

theorem withRoom_gives {f : Primitive M} {args : List (Value M)} {op : BigIntOperator} {x y r : Int}
    (hf : ∀ E σ, f E args σ = withRoom E op x y (fun σ => bigOf r σ) σ) (hb : 0 < M.limits.bigIntBits) :
    GivesWithRoom f args op x y r := by
  intro E σ
  rw [hf]
  unfold withRoom
  cases h : isOperator E <;> cases h' : M.hasRoom op x y
  · simp only [Bool.false_eq_true, false_and, ite_false]; exact bigOf_gives hb [] r E σ
  · simp only [Bool.false_eq_true, false_and, ite_false]; exact bigOf_gives hb [] r E σ
  · simp only [and_self, ite_true]
  · simp only [Bool.true_eq_false, and_false, ite_false]; exact bigOf_gives hb [] r E σ

/-- An operation on two BigInts that says "_x_ `op` _y_"; `second` is what the operator adds or multiplies with. -/
def Computes (f : Primitive M) (kind : BigIntOperator) (op : Int → Int → Int) (second : Int → Int := id) : Prop :=
  ∀ x y : M.BigInt, GivesWithRoom f [.big x, .big y] kind (M.bigInt x) (second (M.bigInt y)) (op (M.bigInt x) (M.bigInt y))

/-- spec 012 FR7, spec 011 FR8 (§6.1.6.2.4, §6.1.6.2.7, §6.1.6.2.8): products, sums and differences of BigInts. -/
theorem computes (hb : 0 < M.limits.bigIntBits) :
    Computes (run (M := M) .mul) .product (· * ·) ∧ Computes (run (M := M) .add) .sum (· + ·) ∧
    Computes (run (M := M) .sub) .sum (· - ·) (- ·) :=
  ⟨fun _ _ => withRoom_gives (fun _ _ => rfl) hb, fun _ _ => withRoom_gives (fun _ _ => rfl) hb, fun _ _ => withRoom_gives (fun _ _ => rfl) hb⟩

/-- "-_x_" (§6.1.6.2.1): the negative of a BigInt has as many bits, so there is no limit to reach. -/
theorem negates (E : Env M) (σ : M.Store) (x : M.BigInt) :
    ∃ b, run .neg E [.big x] σ = .ok (.big b) σ ∧ M.bigInt b = -(M.bigInt x) ∧ (M.bigInt b).natAbs = (M.bigInt x).natAbs :=
  ⟨M.bigOf (-(M.bigInt x)), rfl, M.laws.bigInt_of _, by rw [M.laws.bigInt_of, Int.natAbs_neg]⟩

/-- "_base_ raised to the power _exponent_" (§6.1.6.2.3), for an exponent that is not negative. -/
def Raises (f : Primitive M) : Prop :=
  ∀ (x y : M.BigInt) (n : Nat), M.bigInt y = n → GivesWithRoom f [.big x, .big y] .power (M.bigInt x) n (M.bigInt x ^ n)

theorem small_power {a : Int} (h : a.natAbs ≤ 1) (n : Nat) : a ^ (n % 2 + 1) = a ^ (n + 1) := by
  have h2 : ∀ m, a ^ (m + 3) = a ^ (m + 1) := by
    intro m
    have : a * a * a = a := by
      have : a = 0 ∨ a = 1 ∨ a = -1 := by omega
      rcases this with rfl | rfl | rfl <;> rfl
    rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc a a a, this, ← Int.pow_succ]
  have : ∀ k, a ^ (n % 2 + 1 + 2 * k) = a ^ (n % 2 + 1) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show n % 2 + 1 + 2 * (k + 1) = n % 2 + 2 * k + 3 by omega, h2, ← ih, show n % 2 + 1 + 2 * k = n % 2 + 2 * k + 1 by omega]
  rw [← this (n / 2)]
  congr 1
  omega

theorem bigPow_eq (hb : 0 < M.limits.bigIntBits) (a : Int) (n : Nat) (σ : M.Store) : (bigPow a n σ : Res M (Value M)) = bigOf (a ^ n) σ := by
  unfold bigPow
  cases ha : Nat.ble a.natAbs 1 with
  | true => cases n with
    | zero => simp
    | succ n =>
      show bigOf (a ^ (n % 2 + 1)) σ = _
      rw [small_power (Nat.le_of_ble_eq_true ha)]
  | false =>
    have h : 2 ≤ a.natAbs := by rw [← Bool.not_eq_true, Nat.ble_eq] at ha; omega
    cases hp : Nat.ble (powerBits (.int a) (.ofNat n)) (2 * M.limits.bigIntBits) with
    | true => cases n <;> simp only [hp]
    | false =>
      have hp' : 2 * M.limits.bigIntBits < (log2 a.natAbs + 1) * n := by
        rw [← Bool.not_eq_true, Nat.ble_eq, Nat.not_le] at hp; exact hp
      have h0 : a.natAbs ≠ 0 := by omega
      have h1 : 1 ≤ log2 a.natAbs := by rw [log2_eq]; exact (Nat.le_log2 h0).2 h
      have hn : M.limits.bigIntBits ≤ log2 a.natAbs * n := by
        have : (log2 a.natAbs + 1) * n ≤ 2 * (log2 a.natAbs * n) := by
          rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right n (by omega)
        omega
      have large : 2 ^ M.limits.bigIntBits ≤ (a ^ n).natAbs := by
        rw [Int.natAbs_pow]
        have : 2 ^ log2 a.natAbs ≤ a.natAbs := by rw [log2_eq]; exact Nat.log2_self_le h0
        calc 2 ^ M.limits.bigIntBits ≤ 2 ^ (log2 a.natAbs * n) := Nat.pow_le_pow_right (by decide) hn
          _ = (2 ^ log2 a.natAbs) ^ n := Nat.pow_mul _ _ _
          _ ≤ _ := Nat.pow_le_pow_left this n
      have := (bigOf_gives hb [] (a ^ n)).large large PrimResult.env σ
      cases n <;> (simp only [hp]; exact this.symm)

/-- spec 012 FR7, spec 011 FR8 (§6.1.6.2.3): a power of a BigInt is the power, and the run stops before it is computed only if it has
more bits than a BigInt can have. -/
theorem raises (hb : 0 < M.limits.bigIntBits) : Raises (run (M := M) .pow) := by
  intro x y n hy
  refine withRoom_gives (fun E σ => ?_) hb
  have hy : M.bigInt y = Int.ofNat n := hy
  suffices h : Prim.pow E [.big x, .big y] σ = withRoom E .power (M.bigInt x) n (fun σ => bigOf (M.bigInt x ^ n) σ) σ from h
  unfold Prim.pow
  simp only [hy, bigPow_eq hb]
  rfl

/-- spec 005 FR13, spec 012 FR7: `Computes` and `Raises` refuse a primitive that never answers, and `Raises` one that stops for every
large exponent: 0 has all its powers. -/
theorem not_raises : ¬ Computes (givesUp (M := M)) .product (· * ·) ∧ ¬ Raises (givesUp (M := M)) ∧
    ¬ Raises (fun E args σ => match args with
      | [_, .big y] => if M.limits.bigIntBits ≤ (M.bigInt y).toNat then .fail (.limit n%"BigInt size") σ else run (M := M) .pow E args σ
      | _ => badArgs σ) := by
  -- outside of an operator there is room for everything within the limit
  have small : ∀ {f : Primitive M} {args op x y r}, GivesWithRoom f args op x y r → r.natAbs < 2 ^ M.limits.bigIntBits →
      ∃ b, f PrimResult.env args M.empty = .ok (.big b) M.empty ∧ M.bigInt b = r := fun h hr => by
    have := h PrimResult.env M.empty
    rw [ite_eq_right (fun h => nomatch h.1), ite_eq_left hr] at this
    exact this
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨b, hb, _⟩ := small (h (M.bigOf 0) (M.bigOf 0)) (by rw [M.laws.bigInt_of]; exact Nat.two_pow_pos _)
    cases hb
  · obtain ⟨b, hb, _⟩ := small (h (M.bigOf 0) (M.bigOf 1) 1 (M.laws.bigInt_of _)) (by rw [M.laws.bigInt_of]; exact Nat.two_pow_pos _)
    cases hb
  · obtain ⟨b, hb, _⟩ := small (h (M.bigOf 0) (M.bigOf (M.limits.bigIntBits + 1 : Nat)) (M.limits.bigIntBits + 1) (M.laws.bigInt_of _))
      (by rw [M.laws.bigInt_of, Int.zero_pow (Nat.succ_ne_zero _)]; exact Nat.two_pow_pos _)
    simp only [M.laws.bigInt_of, Int.toNat_natCast, Nat.le_succ, ite_true] at hb
    cases hb

/-! ## Shifts (§6.1.6.2.9)

BigInt::leftShift multiplies by a power of 2, or divides by one and rounds down. That power can have more bits than any BigInt, and is
not written out then. -/

/-- "_x_ × 2ℤ ^ _y_", for a _y_ that is not negative. -/
def ShiftsLeft (f : Primitive M) : Prop := ∀ (x y : M.BigInt) (n : Nat), M.bigInt y = n → Gives f [.big x, .big y] (M.bigInt x * 2 ^ n)

/-- "floor(ℝ(_x_) / 2 ^ -ℝ(_y_))", three primitives one after the other: the integer it says, for every _x_ and every number of
bits. -/
def ShiftsRight (pow div floor : Primitive M) : Prop :=
  ∀ (E : Env M) (σ : M.Store) (x : Int) (n : Nat), ∃ p q,
    pow E [.math (.int 2), .math (.int n)] σ = .ok p σ ∧ div E [.math (.int x), p] σ = .ok q σ ∧
      floor E [q] σ = .ok (.math (.int ((x : Rat) / ((2 ^ n : Nat) : Rat)).floor)) σ

theorem shiftLeftBigInt_eq (hb : 0 < M.limits.bigIntBits) (E : Env M) (σ : M.Store) {x y : M.BigInt} {n : Nat}
    (hy : M.bigInt y = Int.ofNat n) : shiftLeftBigInt E [.big x, .big y] σ = bigOf (M.bigInt x * 2 ^ n) σ := by
  unfold shiftLeftBigInt
  simp only [hy]
  split
  · next h0 _ => rw [h0]; simp
  · next h1 h0 =>
    cases h1
    have hx : (M.bigInt x).natAbs ≠ 0 := fun h => h0 (Int.natAbs_eq_zero.1 h)
    split
    · rfl
    · next h2 =>
      have h2 : ¬ log2 (M.bigInt x).natAbs + n < M.limits.bigIntBits := by
        intro h; rw [← Nat.blt_eq] at h; rw [h] at h2; cases h2
      have hn : 2 ^ M.limits.bigIntBits ≤ (M.bigInt x * 2 ^ n).natAbs := by
        rwa [← log2_mul_two_pow hx, log2_lt_iff hb, ← natAbs_mul_two_pow, Nat.not_lt] at h2
      exact ((bigOf_gives hb [] (M.bigInt x * 2 ^ n)).large hn E σ).symm
  · next h1 => cases h1

/-- spec 012 FR7, spec 011 FR8 (§6.1.6.2.9): a shift to the left gives the product, and stops at the limit only if the product has
more bits than a BigInt can have. -/
theorem shifts_left (hb : 0 < M.limits.bigIntBits) : ShiftsLeft (run (M := M) .shiftLeftBigInt) := by
  intro x y n hy E σ
  have same : run .shiftLeftBigInt E [.big x, .big y] σ = bigOf (M.bigInt x * 2 ^ n) σ := shiftLeftBigInt_eq hb E σ hy
  rw [same]
  exact bigOf_gives hb [] _ E σ

/-- spec 012 FR7, spec 011 FR8 (§6.1.6.2.9): a shift to the right gives the quotient rounded down, for every integer and however large
the power of 2 is. -/
theorem shifts_right : ShiftsRight (run (M := M) .pow) (run .div) (run .floor) := by
  intro E σ x n
  suffices h : ∃ p q, Prim.pow E [.math (.int 2), .math (.int n)] σ = .ok p σ ∧ Prim.div E [.math (.int x), p] σ = .ok q σ ∧
      Prim.floor E [q] σ = .ok (.math (.int ((x : Rat) / ((2 ^ n : Nat) : Rat)).floor)) σ from h
  cases hble : Nat.ble (powerBits (.int 2) (n : Int)) (2 * M.limits.bigIntBits) with
  | true =>
    have h0 : ((2 ^ n : Int) : Rat) ≠ 0 := by
      rw [Rat.intCast_pow]; exact Rat.ne_of_gt (Rat.pow_pos (by decide))
    have hd := Math.rat?_div (x := .int x) (y := .int (2 ^ n)) rfl rfl h0
    obtain ⟨q, hq⟩ : ∃ q, Math.div (.int x) (.int (2 ^ n)) = some q := by
      cases h : Math.div (.int x) (.int (2 ^ n)) with
      | none => rw [h] at hd; cases hd
      | some q => exact ⟨q, rfl⟩
    rw [hq] at hd
    refine ⟨.math (.int (2 ^ n)), .math q, ?_, ?_, ?_⟩
    · unfold Prim.pow
      simp only [hble]
      rfl
    · unfold Prim.div
      simp only [hq, defined]
    · unfold Prim.floor
      simp only [Math.floor_eq hd, Option.map_some, defined]
      rw [show ((2 ^ n : Nat) : Rat) = ((2 ^ n : Int) : Rat) by rw [Rat.intCast_pow, Rat.natCast_pow]; rfl]
  | false =>
    refine ⟨.real (.nearPower n 0), .real (.div (.rational x) (.nearPower n 0)), ?_, rfl, ?_⟩
    · unfold Prim.pow
      simp only [hble]
      rfl
    · rw [NearPower.floor_div_two_pow]; rfl

/-- More bits than a BigInt can have. -/
def many (M : Model) : Nat := 2 * M.limits.bigIntBits + 1

/-- The product by way of the power: before there was a primitive for both, 0 shifted by many bits stopped at the limit. -/
def powerFirst : Primitive M := fun E args σ =>
  match args with
  | [x, y] => match run .pow E [.big (M.bigOf 2), y] σ with
    | .ok p σ => run .mul E [x, p] σ
    | .fail why σ => .fail why σ
  | _ => badArgs σ

theorem powerBits_many : Nat.ble (powerBits (.int 2) (many M : Int)) (2 * M.limits.bigIntBits) = false := by
  rw [show powerBits (.int 2) (many M : Int) = 2 * many M from rfl, ← Bool.not_eq_true, Nat.ble_eq]; unfold many; omega

/-- spec 005 FR13, spec 012 FR7: `ShiftsLeft` refuses the way through the power, which stops for 0, and a primitive that never
answers. -/
theorem not_shifts_left : ¬ ShiftsLeft (powerFirst (M := M)) ∧ ¬ ShiftsLeft (givesUp (M := M)) := by
  have zero : ∀ {f : Primitive M}, ShiftsLeft f → ∃ b, f PrimResult.env [.big (M.bigOf 0), .big (M.bigOf (many M))] M.empty =
      .ok (.big b) M.empty := fun h => by
    have := (h (M.bigOf 0) (M.bigOf (many M)) (many M) (M.laws.bigInt_of _)).small
      (by rw [M.laws.bigInt_of, Int.zero_mul]; exact Nat.two_pow_pos _) PrimResult.env M.empty
    exact ⟨_, this.choose_spec.1⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨b, hb⟩ := zero h
    have : run (M := M) .pow PrimResult.env [.big (M.bigOf 2), .big (M.bigOf (many M))] M.empty =
        .fail (.limit n%"BigInt size") M.empty := by
      suffices h : Prim.pow PrimResult.env [.big (M.bigOf 2), .big (M.bigOf (many M))] M.empty =
        .fail (.limit n%"BigInt size") M.empty from h
      unfold Prim.pow
      simp only [M.laws.bigInt_of]
      show bigPow 2 (many M) M.empty = _
      unfold bigPow
      simp only [show Nat.ble (2 : Int).natAbs 1 = false from rfl]
      show (match Nat.ble (powerBits (.int 2) (many M : Int)) (2 * M.limits.bigIntBits) with | true => _ | false => _) = _
      rw [powerBits_many]
    unfold powerFirst at hb
    simp only [this] at hb
    cases hb
  · obtain ⟨b, hb⟩ := zero h
    cases hb

/-- `floor` as it was: of a mathematical value only. -/
def floorOfWrittenOut : Primitive M := fun _ args σ =>
  match args with
  | [.math a] => defined (a.floor.map .int) σ
  | _ => badArgs σ

/-- `floor` that rounds towards 0 what is divided by a power that is not written out. -/
def floorTowardsZero : Primitive M := fun E args σ =>
  match args with
  | [.real _] => .ok (.math (.int 0)) σ
  | args => run .floor E args σ

/-- spec 005 FR13, spec 012 FR7: `ShiftsRight` refuses the `floor` that there was, which stopped for a power that is not written out, and
one that rounds towards 0: -1 shifted by any number of bits is -1. -/
theorem not_shifts_right : ¬ ShiftsRight (run (M := M) .pow) (run .div) floorOfWrittenOut ∧
    ¬ ShiftsRight (run (M := M) .pow) (run .div) floorTowardsZero := by
  have last : ∀ {floor : Primitive M}, ShiftsRight (run .pow) (run .div) floor →
      floor PrimResult.env [.real (.div (.rational ((-1 : Int) : Rat)) (.nearPower (many M) 0))] M.empty = .ok (.math (.int (-1))) M.empty := by
    intro floor h
    obtain ⟨p, q, hp, hq, hr⟩ := h PrimResult.env M.empty (-1) (many M)
    have hp' : run .pow PrimResult.env [.math (.int 2), .math (.int (many M))] M.empty = .ok (.real (.nearPower (many M) 0)) M.empty := by
      suffices h : Prim.pow PrimResult.env [.math (.int 2), .math (.int (many M))] M.empty =
        .ok (.real (.nearPower (many M) 0)) M.empty from h
      unfold Prim.pow
      simp only [powerBits_many]
      rfl
    rw [hp'] at hp
    cases hp
    cases hq
    rw [NearPower.floor_div_two_pow] at hr
    have : ((-1 : Int) : Rat).floor >>> many M = -1 := by
      rw [show ((-1 : Int) : Rat).floor = Int.negSucc 0 from rfl]
      show Int.negSucc (0 >>> many M) = _
      rw [Nat.zero_shiftRight]; rfl
    rwa [this] at hr
  exact ⟨fun h => (nomatch last h), fun h => (nomatch last h)⟩

/-- spec 011 FR8: every profile's BigInts have as many bits as the theorems about them ask for. -/
theorem profiles_have_large_bigints : ∀ p ∈ Profile.all, 0 < p.2.limits.bigIntBits := by decide

end EcmaEngine.BigIntCorrect
