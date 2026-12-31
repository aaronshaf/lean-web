import Wasm.Tried
import Wasm.Gen.DocumentNumerics

/-!
The functions whose clauses have conditions, clause by clause: `Spec.<f>_tried` is what becomes of each of them, in the order of
the source, and the function is what the first one gives that applies. Generated from the WebAssembly specification. Do not edit.
-/

set_option linter.unusedVariables false

namespace Wasm

/-- What becomes of the clauses of `$aligned`. -/
def Spec.aligned_tried (i : Nat) (N : Nat) : List (Tried Bool) :=
  [
    if N ≠ 0 then if (8 * i) % N = 0 then .taken (some true) else .no else .undefined,
    .taken (some false)]

/-- `$aligned` is what the first clause gives that applies. -/
theorem Spec.aligned_eq_first (nat : Nat) (N : Nat) : some (Spec.aligned nat N) = firstTaken (Spec.aligned_tried nat N) := by
  tried Spec.aligned Spec.aligned_tried

/-- What becomes of the clauses of `$bitand`. -/
def Spec.bitand_tried (bit : Bit) (bit' : Bit) : List (Tried Bit) :=
  [
    if bit.toNat = 1 then if bit'.toNat = 1 then .taken (some (BitVec.ofNat 1 1)) else .no else .no,
    .taken (some (BitVec.ofNat 1 0))]

/-- `$bitand` is what the first clause gives that applies. -/
theorem Spec.bitand_eq_first (bit : Bit) (bit_1 : Bit) : some (Spec.bitand bit bit_1) = firstTaken (Spec.bitand_tried bit bit_1) := by
  tried Spec.bitand Spec.bitand_tried

/-- What becomes of the clauses of `$bitor`. -/
def Spec.bitor_tried (bit : Bit) (bit' : Bit) : List (Tried Bit) :=
  [
    if bit.toNat = 0 then if bit'.toNat = 0 then .taken (some (BitVec.ofNat 1 0)) else .no else .no,
    .taken (some (BitVec.ofNat 1 1))]

/-- `$bitor` is what the first clause gives that applies. -/
theorem Spec.bitor_eq_first (bit : Bit) (bit_1 : Bit) : some (Spec.bitor bit bit_1) = firstTaken (Spec.bitor_tried bit bit_1) := by
  tried Spec.bitor Spec.bitor_tried

/-- What becomes of the clauses of `$bitxor`. -/
def Spec.bitxor_tried (bit : Bit) (bit' : Bit) : List (Tried Bit) :=
  [
    if bit = bit' then .taken (some (BitVec.ofNat 1 0)) else .no,
    .taken (some (BitVec.ofNat 1 1))]

/-- `$bitxor` is what the first clause gives that applies. -/
theorem Spec.bitxor_eq_first (bit : Bit) (bit_1 : Bit) : some (Spec.bitxor bit bit_1) = firstTaken (Spec.bitxor_tried bit bit_1) := by
  tried Spec.bitxor Spec.bitxor_tried

/-- What becomes of the clauses of `$demote__`. -/
def Spec.demote___tried (P : Choices) : (N : Nat) → (N' : Nat) → fN N → List (Tried (List (fN N')))
  | N, N', fN.POS (FNMag.NAN n h) =>
    [
      (match Spec.canon_ N with | some n_1 => if n = n_1 then .taken (Spec.nans_ P N' []) else .no | none => .undefined),
      .taken (if h_1 : FNMag.NAN_ok N' 1 then Spec.nans_ P N' [fN.POS (FNMag.NAN 1 h_1)] else none)]
  | N, N', fN.NEG (FNMag.NAN n h) =>
    [
      (match Spec.canon_ N with | some n_1 => if n = n_1 then .taken (Spec.nans_ P N' []) else .no | none => .undefined),
      .taken (if h_1 : FNMag.NAN_ok N' 1 then Spec.nans_ P N' [fN.POS (FNMag.NAN 1 h_1)] else none)]
  | N, N', fN.POS FNMag.INF =>
    [
      .taken (some [fN.POS FNMag.INF])]
  | N, N', fN.NEG FNMag.INF =>
    [
      .taken (some [fN.NEG FNMag.INF])]
  | N, N', fN.POS (FNMag.SUBNORM 0 h) =>
    [
      .taken (if h_1 : FNMag.SUBNORM_ok N' 0 then some [fN.POS (FNMag.SUBNORM 0 h_1)] else none)]
  | N, N', fN.NEG (FNMag.SUBNORM 0 h) =>
    [
      .taken (if h_1 : FNMag.SUBNORM_ok N' 0 then some [fN.NEG (FNMag.SUBNORM 0 h_1)] else none)]
  | N, N', fN.POS p =>
    [
      .taken (do let n ← Spec.fmag_ N p; let f ← Spec.float_ N' n; some [f])]
  | N, N', fN.NEG p =>
    [
      .taken (do let n ← Spec.fmag_ N p; let f ← Spec.float_ N' (-n); some [f])]

/-- `$demote__` is what the first clause gives that applies. -/
theorem Spec.demote___eq_first (P : Choices) (N : Nat) (N' : Nat) (f : fN N) : Spec.demote__ P N N' f = firstTaken (Spec.demote___tried P N N' f) := by
  tried Spec.demote__ Spec.demote___tried

/-- What becomes of the clauses of `$fadd_`. -/
def Spec.fadd__tried (P : Choices) : (N : Nat) → fN N → fN N → List (Tried (List (fN N)))
  | N, fN.POS (FNMag.NAN n h), f_2 =>
    [
      .taken (Spec.nans_ P N [fN.POS (FNMag.NAN n h), f_2])]
  | N, fN.NEG (FNMag.NAN n h), f_2 =>
    [
      .taken (Spec.nans_ P N [fN.NEG (FNMag.NAN n h), f_2])]
  | N, f_1, fN.POS (FNMag.NAN n h) =>
    [
      .taken (Spec.nans_ P N [fN.POS (FNMag.NAN n h), f_1])]
  | N, f_1, fN.NEG (FNMag.NAN n h) =>
    [
      .taken (Spec.nans_ P N [fN.NEG (FNMag.NAN n h), f_1])]
  | N, fN.POS FNMag.INF, fN.NEG FNMag.INF =>
    [
      .taken (Spec.nans_ P N [])]
  | N, fN.NEG FNMag.INF, fN.POS FNMag.INF =>
    [
      .taken (Spec.nans_ P N [])]
  | N, fN.POS FNMag.INF, fN.POS FNMag.INF =>
    [
      .taken (some [fN.POS FNMag.INF])]
  | N, fN.NEG FNMag.INF, fN.NEG FNMag.INF =>
    [
      .taken (some [fN.NEG FNMag.INF])]
  | N, f_1, fN.POS FNMag.INF =>
    [
      .taken (some [fN.POS FNMag.INF])]
  | N, f_1, fN.NEG FNMag.INF =>
    [
      .taken (some [fN.NEG FNMag.INF])]
  | N, fN.POS FNMag.INF, f_2 =>
    [
      .taken (some [fN.POS FNMag.INF])]
  | N, fN.NEG FNMag.INF, f_2 =>
    [
      .taken (some [fN.NEG FNMag.INF])]
  | N, fN.POS (FNMag.SUBNORM 0 h), fN.NEG (FNMag.SUBNORM 0 h_1) =>
    [
      .taken (some [fN.POS (FNMag.SUBNORM 0 h)])]
  | N, fN.NEG (FNMag.SUBNORM 0 h), fN.POS (FNMag.SUBNORM 0 h_1) =>
    [
      .taken (some [fN.POS (FNMag.SUBNORM 0 h)])]
  | N, fN.POS (FNMag.SUBNORM 0 h), fN.POS (FNMag.SUBNORM 0 h_1) =>
    [
      .taken (some [fN.POS (FNMag.SUBNORM 0 h)])]
  | N, fN.NEG (FNMag.SUBNORM 0 h), fN.NEG (FNMag.SUBNORM 0 h_1) =>
    [
      .taken (some [fN.NEG (FNMag.SUBNORM 0 h)])]
  | N, f_1, fN.POS (FNMag.SUBNORM 0 h) =>
    [
      .taken (some [f_1])]
  | N, f_1, fN.NEG (FNMag.SUBNORM 0 h) =>
    [
      .taken (some [f_1])]
  | N, fN.POS (FNMag.SUBNORM 0 h), f_2 =>
    [
      .taken (some [f_2])]
  | N, fN.NEG (FNMag.SUBNORM 0 h), f_2 =>
    [
      .taken (some [f_2])]
  | N, fN.POS p, fN.NEG p' =>
    [
      if p = p' then .taken (if h : FNMag.SUBNORM_ok N 0 then some [fN.POS (FNMag.SUBNORM 0 h)] else none) else .no,
      .taken (do let n ← Spec.fval_ N (fN.POS p); let n_1 ← Spec.fval_ N (fN.NEG p'); let f ← Spec.float_ N (n + n_1); some [f])]
  | N, fN.NEG p, fN.POS p' =>
    [
      if p = p' then .taken (if h : FNMag.SUBNORM_ok N 0 then some [fN.POS (FNMag.SUBNORM 0 h)] else none) else .no,
      .taken (do let n ← Spec.fval_ N (fN.NEG p); let n_1 ← Spec.fval_ N (fN.POS p'); let f ← Spec.float_ N (n + n_1); some [f])]
  | N, f_1, f_2 =>
    [
      .taken (do let n ← Spec.fval_ N f_1; let n_1 ← Spec.fval_ N f_2; let f ← Spec.float_ N (n + n_1); some [f])]

/-- `$fadd_` is what the first clause gives that applies. -/
theorem Spec.fadd__eq_first (P : Choices) (N : Nat) (f : fN N) (f_1 : fN N) : Spec.fadd_ P N f f_1 = firstTaken (Spec.fadd__tried P N f f_1) := by
  tried Spec.fadd_ Spec.fadd__tried

/-- What becomes of the clauses of `$fceil_`. -/
def Spec.fceil__tried (P : Choices) : (N : Nat) → fN N → List (Tried (List (fN N)))
  | N, fN.POS (FNMag.NAN n h) =>
    [
      .taken (Spec.nans_ P N [fN.POS (FNMag.NAN n h)])]
  | N, fN.NEG (FNMag.NAN n h) =>
    [
      .taken (Spec.nans_ P N [fN.NEG (FNMag.NAN n h)])]
  | N, fN.POS FNMag.INF =>
    [
      .taken (some [fN.POS FNMag.INF])]
  | N, fN.NEG FNMag.INF =>
    [
      .taken (some [fN.NEG FNMag.INF])]
  | N, fN.POS (FNMag.SUBNORM 0 h) =>
    [
      .taken (some [fN.POS (FNMag.SUBNORM 0 h)])]
  | N, fN.NEG (FNMag.SUBNORM 0 h) =>
    [
      .taken (some [fN.NEG (FNMag.SUBNORM 0 h)])]
  | N, fN.NEG p =>
    [
      (match Spec.fmag_ N p with | some n => if ((-1) : Rat) < -n then if -n < (0 : Rat) then .taken (if h : FNMag.SUBNORM_ok N 0 then some [fN.NEG (FNMag.SUBNORM 0 h)] else none) else .no else .no | none => .undefined),
      (match Spec.fmag_ N p with | some n => .taken (do let f ← Spec.float_ N (Spec.ceilz (-n) : Rat); some [f]) | none => .undefined)]
  | N, fN.POS p =>
    [
      (match Spec.fmag_ N p with | some n => .taken (do let f ← Spec.float_ N (Spec.ceilz n : Rat); some [f]) | none => .undefined)]

/-- `$fceil_` is what the first clause gives that applies. -/
theorem Spec.fceil__eq_first (P : Choices) (N : Nat) (f : fN N) : Spec.fceil_ P N f = firstTaken (Spec.fceil__tried P N f) := by
  tried Spec.fceil_ Spec.fceil__tried

/-- What becomes of the clauses of `$fexp_`. -/
def Spec.fexp__tried (N : Nat) (q : Rat) : List (Tried Int) :=
  [
    if q > (0 : Rat) then (match Spec.log2z q with | some n => (match Spec.fbias N with | some n_1 => if n ≥ (1 : Int) - (n_1 : Int) then .taken (some n) else .no | none => .undefined) | none => .undefined) else .no,
    .taken (do let n ← Spec.fbias N; some ((1 : Int) - (n : Int)))]

/-- `$fexp_` is what the first clause gives that applies. -/
theorem Spec.fexp__eq_first (N : Nat) (rat : Rat) : Spec.fexp_ N rat = firstTaken (Spec.fexp__tried N rat) := by
  tried Spec.fexp_ Spec.fexp__tried

/-- What becomes of the clauses of `$ffloor_`. -/
def Spec.ffloor__tried (P : Choices) : (N : Nat) → fN N → List (Tried (List (fN N)))
  | N, fN.POS (FNMag.NAN n h) =>
    [
      .taken (Spec.nans_ P N [fN.POS (FNMag.NAN n h)])]
  | N, fN.NEG (FNMag.NAN n h) =>
    [
      .taken (Spec.nans_ P N [fN.NEG (FNMag.NAN n h)])]
  | N, fN.POS FNMag.INF =>
    [
      .taken (some [fN.POS FNMag.INF])]
  | N, fN.NEG FNMag.INF =>
    [
      .taken (some [fN.NEG FNMag.INF])]
  | N, fN.POS (FNMag.SUBNORM 0 h) =>
    [
      .taken (some [fN.POS (FNMag.SUBNORM 0 h)])]
  | N, fN.NEG (FNMag.SUBNORM 0 h) =>
    [
      .taken (some [fN.NEG (FNMag.SUBNORM 0 h)])]
  | N, fN.POS p =>
    [
      (match Spec.fmag_ N p with | some n => if (0 : Rat) < n then if n < (1 : Rat) then .taken (if h : FNMag.SUBNORM_ok N 0 then some [fN.POS (FNMag.SUBNORM 0 h)] else none) else .no else .no | none => .undefined),
      (match Spec.fmag_ N p with | some n => .taken (do let f ← Spec.float_ N (Spec.floorz n : Rat); some [f]) | none => .undefined)]
  | N, fN.NEG p =>
    [
      (match Spec.fmag_ N p with | some n => .taken (do let f ← Spec.float_ N (Spec.floorz (-n) : Rat); some [f]) | none => .undefined)]

/-- `$ffloor_` is what the first clause gives that applies. -/
theorem Spec.ffloor__eq_first (P : Choices) (N : Nat) (f : fN N) : Spec.ffloor_ P N f = firstTaken (Spec.ffloor__tried P N f) := by
  tried Spec.ffloor_ Spec.ffloor__tried

/-- What becomes of the clauses of `$fge_`. -/
def Spec.fge__tried : (N : Nat) → fN N → fN N → List (Tried U32)
  | N, fN.POS (FNMag.NAN n h), f_2 =>
    [
      .taken (some (BitVec.ofNat 32 0))]
  | N, fN.NEG (FNMag.NAN n h), f_2 =>
    [
      .taken (some (BitVec.ofNat 32 0))]
  | N, f_1, fN.POS (FNMag.NAN n h) =>
    [
      .taken (some (BitVec.ofNat 32 0))]
  | N, f_1, fN.NEG (FNMag.NAN n h) =>
    [
      .taken (some (BitVec.ofNat 32 0))]
  | N, fN.POS FNMag.INF, v =>
    [
      if v = (fN.POS FNMag.INF) then .taken (some (BitVec.ofNat 32 1)) else .no,
      .taken (some (BitVec.ofNat 32 1))]
  | N, fN.NEG FNMag.INF, v =>
    [
      if v = (fN.NEG FNMag.INF) then .taken (some (BitVec.ofNat 32 1)) else .no,
      .taken (some (BitVec.ofNat 32 0))]
  | N, f, fN.POS FNMag.INF =>
    [
      if (fN.POS FNMag.INF) = f then .taken (some (BitVec.ofNat 32 1)) else .no,
      .taken (some (BitVec.ofNat 32 0))]
  | N, f, fN.NEG FNMag.INF =>
    [
      if (fN.NEG FNMag.INF) = f then .taken (some (BitVec.ofNat 32 1)) else .no,
      .taken (some (BitVec.ofNat 32 1))]
  | N, fN.POS (FNMag.SUBNORM 0 h), fN.NEG (FNMag.SUBNORM 0 h_1) =>
    [
      if (fN.NEG (FNMag.SUBNORM 0 h_1)) = (fN.POS (FNMag.SUBNORM 0 h)) then .taken (some (BitVec.ofNat 32 1)) else .no,
      .taken (some (BitVec.ofNat 32 1))]
  | N, fN.NEG (FNMag.SUBNORM 0 h), fN.POS (FNMag.SUBNORM 0 h_1) =>
    [
      if (fN.POS (FNMag.SUBNORM 0 h_1)) = (fN.NEG (FNMag.SUBNORM 0 h)) then .taken (some (BitVec.ofNat 32 1)) else .no,
      .taken (some (BitVec.ofNat 32 1))]
  | N, f, v =>
    [
      if v = f then .taken (some (BitVec.ofNat 32 1)) else .no,
      .taken (do let n ← Spec.fval_ N f; let n_1 ← Spec.fval_ N v; some (BitVec.ofNat 32 (Spec.bool (decide (n ≥ n_1)))))]

/-- `$fge_` is what the first clause gives that applies. -/
theorem Spec.fge__eq_first (N : Nat) (f : fN N) (f_1 : fN N) : Spec.fge_ N f f_1 = firstTaken (Spec.fge__tried N f f_1) := by
  tried Spec.fge_ Spec.fge__tried

/-- What becomes of the clauses of `$fgt_`. -/
def Spec.fgt__tried : (N : Nat) → fN N → fN N → List (Tried U32)
  | N, fN.POS (FNMag.NAN n h), f_2 =>
    [
      .taken (some (BitVec.ofNat 32 0))]
  | N, fN.NEG (FNMag.NAN n h), f_2 =>
    [
      .taken (some (BitVec.ofNat 32 0))]
  | N, f_1, fN.POS (FNMag.NAN n h) =>
    [
      .taken (some (BitVec.ofNat 32 0))]
  | N, f_1, fN.NEG (FNMag.NAN n h) =>
    [
      .taken (some (BitVec.ofNat 32 0))]
  | N, fN.POS FNMag.INF, v =>
    [
      if v = (fN.POS FNMag.INF) then .taken (some (BitVec.ofNat 32 0)) else .no,
      .taken (some (BitVec.ofNat 32 1))]
  | N, fN.NEG FNMag.INF, v =>
    [
      if v = (fN.NEG FNMag.INF) then .taken (some (BitVec.ofNat 32 0)) else .no,
      .taken (some (BitVec.ofNat 32 0))]
  | N, f, fN.POS FNMag.INF =>
    [
      if (fN.POS FNMag.INF) = f then .taken (some (BitVec.ofNat 32 0)) else .no,
      .taken (some (BitVec.ofNat 32 0))]
  | N, f, fN.NEG FNMag.INF =>
    [
      if (fN.NEG FNMag.INF) = f then .taken (some (BitVec.ofNat 32 0)) else .no,
      .taken (some (BitVec.ofNat 32 1))]
  | N, fN.POS (FNMag.SUBNORM 0 h), fN.NEG (FNMag.SUBNORM 0 h_1) =>
    [
      if (fN.NEG (FNMag.SUBNORM 0 h_1)) = (fN.POS (FNMag.SUBNORM 0 h)) then .taken (some (BitVec.ofNat 32 0)) else .no,
      .taken (some (BitVec.ofNat 32 0))]
  | N, fN.NEG (FNMag.SUBNORM 0 h), fN.POS (FNMag.SUBNORM 0 h_1) =>
    [
      if (fN.POS (FNMag.SUBNORM 0 h_1)) = (fN.NEG (FNMag.SUBNORM 0 h)) then .taken (some (BitVec.ofNat 32 0)) else .no,
      .taken (some (BitVec.ofNat 32 0))]
  | N, f, v =>
    [
      if v = f then .taken (some (BitVec.ofNat 32 0)) else .no,
      .taken (do let n ← Spec.fval_ N f; let n_1 ← Spec.fval_ N v; some (BitVec.ofNat 32 (Spec.bool (decide (n > n_1)))))]

/-- `$fgt_` is what the first clause gives that applies. -/
theorem Spec.fgt__eq_first (N : Nat) (f : fN N) (f_1 : fN N) : Spec.fgt_ N f f_1 = firstTaken (Spec.fgt__tried N f f_1) := by
  tried Spec.fgt_ Spec.fgt__tried

/-- What becomes of the clauses of `$fle_`. -/
def Spec.fle__tried : (N : Nat) → fN N → fN N → List (Tried U32)
  | N, fN.POS (FNMag.NAN n h), f_2 =>
    [
      .taken (some (BitVec.ofNat 32 0))]
  | N, fN.NEG (FNMag.NAN n h), f_2 =>
    [
      .taken (some (BitVec.ofNat 32 0))]
  | N, f_1, fN.POS (FNMag.NAN n h) =>
    [
      .taken (some (BitVec.ofNat 32 0))]
  | N, f_1, fN.NEG (FNMag.NAN n h) =>
    [
      .taken (some (BitVec.ofNat 32 0))]
  | N, fN.POS FNMag.INF, v =>
    [
      if v = (fN.POS FNMag.INF) then .taken (some (BitVec.ofNat 32 1)) else .no,
      .taken (some (BitVec.ofNat 32 0))]
  | N, fN.NEG FNMag.INF, v =>
    [
      if v = (fN.NEG FNMag.INF) then .taken (some (BitVec.ofNat 32 1)) else .no,
      .taken (some (BitVec.ofNat 32 1))]
  | N, f, fN.POS FNMag.INF =>
    [
      if (fN.POS FNMag.INF) = f then .taken (some (BitVec.ofNat 32 1)) else .no,
      .taken (some (BitVec.ofNat 32 1))]
  | N, f, fN.NEG FNMag.INF =>
    [
      if (fN.NEG FNMag.INF) = f then .taken (some (BitVec.ofNat 32 1)) else .no,
      .taken (some (BitVec.ofNat 32 0))]
  | N, fN.POS (FNMag.SUBNORM 0 h), fN.NEG (FNMag.SUBNORM 0 h_1) =>
    [
      if (fN.NEG (FNMag.SUBNORM 0 h_1)) = (fN.POS (FNMag.SUBNORM 0 h)) then .taken (some (BitVec.ofNat 32 1)) else .no,
      .taken (some (BitVec.ofNat 32 1))]
  | N, fN.NEG (FNMag.SUBNORM 0 h), fN.POS (FNMag.SUBNORM 0 h_1) =>
    [
      if (fN.POS (FNMag.SUBNORM 0 h_1)) = (fN.NEG (FNMag.SUBNORM 0 h)) then .taken (some (BitVec.ofNat 32 1)) else .no,
      .taken (some (BitVec.ofNat 32 1))]
  | N, f, v =>
    [
      if v = f then .taken (some (BitVec.ofNat 32 1)) else .no,
      .taken (do let n ← Spec.fval_ N f; let n_1 ← Spec.fval_ N v; some (BitVec.ofNat 32 (Spec.bool (decide (n ≤ n_1)))))]

/-- `$fle_` is what the first clause gives that applies. -/
theorem Spec.fle__eq_first (N : Nat) (f : fN N) (f_1 : fN N) : Spec.fle_ N f f_1 = firstTaken (Spec.fle__tried N f f_1) := by
  tried Spec.fle_ Spec.fle__tried

/-- What becomes of the clauses of `$float_`. -/
def Spec.float__tried (N : Nat) (q : Rat) : List (Tried (fN N)) :=
  [
    if q ≥ (0 : Rat) then .taken (do let fNmag ← Spec.ieee_ N q; some (fN.POS fNmag)) else .no,
    .taken (do let fNmag ← Spec.ieee_ N (-q); some (fN.NEG fNmag))]

/-- `$float_` is what the first clause gives that applies. -/
theorem Spec.float__eq_first (N : Nat) (rat : Rat) : Spec.float_ N rat = firstTaken (Spec.float__tried N rat) := by
  tried Spec.float_ Spec.float__tried

/-- What becomes of the clauses of `$flt_`. -/
def Spec.flt__tried : (N : Nat) → fN N → fN N → List (Tried U32)
  | N, fN.POS (FNMag.NAN n h), f_2 =>
    [
      .taken (some (BitVec.ofNat 32 0))]
  | N, fN.NEG (FNMag.NAN n h), f_2 =>
    [
      .taken (some (BitVec.ofNat 32 0))]
  | N, f_1, fN.POS (FNMag.NAN n h) =>
    [
      .taken (some (BitVec.ofNat 32 0))]
  | N, f_1, fN.NEG (FNMag.NAN n h) =>
    [
      .taken (some (BitVec.ofNat 32 0))]
  | N, fN.POS FNMag.INF, v =>
    [
      if v = (fN.POS FNMag.INF) then .taken (some (BitVec.ofNat 32 0)) else .no,
      .taken (some (BitVec.ofNat 32 0))]
  | N, fN.NEG FNMag.INF, v =>
    [
      if v = (fN.NEG FNMag.INF) then .taken (some (BitVec.ofNat 32 0)) else .no,
      .taken (some (BitVec.ofNat 32 1))]
  | N, f, fN.POS FNMag.INF =>
    [
      if (fN.POS FNMag.INF) = f then .taken (some (BitVec.ofNat 32 0)) else .no,
      .taken (some (BitVec.ofNat 32 1))]
  | N, f, fN.NEG FNMag.INF =>
    [
      if (fN.NEG FNMag.INF) = f then .taken (some (BitVec.ofNat 32 0)) else .no,
      .taken (some (BitVec.ofNat 32 0))]
  | N, fN.POS (FNMag.SUBNORM 0 h), fN.NEG (FNMag.SUBNORM 0 h_1) =>
    [
      if (fN.NEG (FNMag.SUBNORM 0 h_1)) = (fN.POS (FNMag.SUBNORM 0 h)) then .taken (some (BitVec.ofNat 32 0)) else .no,
      .taken (some (BitVec.ofNat 32 0))]
  | N, fN.NEG (FNMag.SUBNORM 0 h), fN.POS (FNMag.SUBNORM 0 h_1) =>
    [
      if (fN.POS (FNMag.SUBNORM 0 h_1)) = (fN.NEG (FNMag.SUBNORM 0 h)) then .taken (some (BitVec.ofNat 32 0)) else .no,
      .taken (some (BitVec.ofNat 32 0))]
  | N, f, v =>
    [
      if v = f then .taken (some (BitVec.ofNat 32 0)) else .no,
      .taken (do let n ← Spec.fval_ N f; let n_1 ← Spec.fval_ N v; some (BitVec.ofNat 32 (Spec.bool (decide (n < n_1)))))]

/-- `$flt_` is what the first clause gives that applies. -/
theorem Spec.flt__eq_first (N : Nat) (f : fN N) (f_1 : fN N) : Spec.flt_ N f f_1 = firstTaken (Spec.flt__tried N f f_1) := by
  tried Spec.flt_ Spec.flt__tried

/-- What becomes of the clauses of `$fmax_`. -/
def Spec.fmax__tried (P : Choices) : (N : Nat) → fN N → fN N → List (Tried (List (fN N)))
  | N, fN.POS (FNMag.NAN n h), f_2 =>
    [
      .taken (Spec.nans_ P N [fN.POS (FNMag.NAN n h), f_2])]
  | N, fN.NEG (FNMag.NAN n h), f_2 =>
    [
      .taken (Spec.nans_ P N [fN.NEG (FNMag.NAN n h), f_2])]
  | N, f_1, fN.POS (FNMag.NAN n h) =>
    [
      .taken (Spec.nans_ P N [fN.POS (FNMag.NAN n h), f_1])]
  | N, f_1, fN.NEG (FNMag.NAN n h) =>
    [
      .taken (Spec.nans_ P N [fN.NEG (FNMag.NAN n h), f_1])]
  | N, fN.POS FNMag.INF, f_2 =>
    [
      .taken (some [fN.POS FNMag.INF])]
  | N, fN.NEG FNMag.INF, f_2 =>
    [
      .taken (some [f_2])]
  | N, f_1, fN.POS FNMag.INF =>
    [
      .taken (some [fN.POS FNMag.INF])]
  | N, f_1, fN.NEG FNMag.INF =>
    [
      .taken (some [f_1])]
  | N, fN.POS (FNMag.SUBNORM 0 h), fN.NEG (FNMag.SUBNORM 0 h_1) =>
    [
      .taken (some [fN.POS (FNMag.SUBNORM 0 h)])]
  | N, fN.NEG (FNMag.SUBNORM 0 h), fN.POS (FNMag.SUBNORM 0 h_1) =>
    [
      .taken (some [fN.POS (FNMag.SUBNORM 0 h)])]
  | N, f_1, f_2 =>
    [
      (match Spec.fval_ N f_1 with | some n => (match Spec.fval_ N f_2 with | some n_1 => if n ≥ n_1 then .taken (some [f_1]) else .no | none => .undefined) | none => .undefined),
      (match Spec.fval_ N f_2 with | some n => (match Spec.fval_ N f_1 with | some n_1 => if n ≥ n_1 then .taken (some [f_2]) else .no | none => .undefined) | none => .undefined)]

/-- `$fmax_` is what the first clause gives that applies. -/
theorem Spec.fmax__eq_first (P : Choices) (N : Nat) (f : fN N) (f_1 : fN N) : Spec.fmax_ P N f f_1 = firstTaken (Spec.fmax__tried P N f f_1) := by
  tried Spec.fmax_ Spec.fmax__tried

/-- What becomes of the clauses of `$fmin_`. -/
def Spec.fmin__tried (P : Choices) : (N : Nat) → fN N → fN N → List (Tried (List (fN N)))
  | N, fN.POS (FNMag.NAN n h), f_2 =>
    [
      .taken (Spec.nans_ P N [fN.POS (FNMag.NAN n h), f_2])]
  | N, fN.NEG (FNMag.NAN n h), f_2 =>
    [
      .taken (Spec.nans_ P N [fN.NEG (FNMag.NAN n h), f_2])]
  | N, f_1, fN.POS (FNMag.NAN n h) =>
    [
      .taken (Spec.nans_ P N [fN.POS (FNMag.NAN n h), f_1])]
  | N, f_1, fN.NEG (FNMag.NAN n h) =>
    [
      .taken (Spec.nans_ P N [fN.NEG (FNMag.NAN n h), f_1])]
  | N, fN.POS FNMag.INF, f_2 =>
    [
      .taken (some [f_2])]
  | N, fN.NEG FNMag.INF, f_2 =>
    [
      .taken (some [fN.NEG FNMag.INF])]
  | N, f_1, fN.POS FNMag.INF =>
    [
      .taken (some [f_1])]
  | N, f_1, fN.NEG FNMag.INF =>
    [
      .taken (some [fN.NEG FNMag.INF])]
  | N, fN.POS (FNMag.SUBNORM 0 h), fN.NEG (FNMag.SUBNORM 0 h_1) =>
    [
      .taken (some [fN.NEG (FNMag.SUBNORM 0 h)])]
  | N, fN.NEG (FNMag.SUBNORM 0 h), fN.POS (FNMag.SUBNORM 0 h_1) =>
    [
      .taken (some [fN.NEG (FNMag.SUBNORM 0 h)])]
  | N, f_1, f_2 =>
    [
      (match Spec.fval_ N f_1 with | some n => (match Spec.fval_ N f_2 with | some n_1 => if n ≤ n_1 then .taken (some [f_1]) else .no | none => .undefined) | none => .undefined),
      (match Spec.fval_ N f_2 with | some n => (match Spec.fval_ N f_1 with | some n_1 => if n ≤ n_1 then .taken (some [f_2]) else .no | none => .undefined) | none => .undefined)]

/-- `$fmin_` is what the first clause gives that applies. -/
theorem Spec.fmin__eq_first (P : Choices) (N : Nat) (f : fN N) (f_1 : fN N) : Spec.fmin_ P N f f_1 = firstTaken (Spec.fmin__tried P N f f_1) := by
  tried Spec.fmin_ Spec.fmin__tried

/-- What becomes of the clauses of `$fnearest_`. -/
def Spec.fnearest__tried (P : Choices) : (N : Nat) → fN N → List (Tried (List (fN N)))
  | N, fN.POS (FNMag.NAN n h) =>
    [
      .taken (Spec.nans_ P N [fN.POS (FNMag.NAN n h)])]
  | N, fN.NEG (FNMag.NAN n h) =>
    [
      .taken (Spec.nans_ P N [fN.NEG (FNMag.NAN n h)])]
  | N, fN.POS FNMag.INF =>
    [
      .taken (some [fN.POS FNMag.INF])]
  | N, fN.NEG FNMag.INF =>
    [
      .taken (some [fN.NEG FNMag.INF])]
  | N, fN.POS (FNMag.SUBNORM 0 h) =>
    [
      .taken (some [fN.POS (FNMag.SUBNORM 0 h)])]
  | N, fN.NEG (FNMag.SUBNORM 0 h) =>
    [
      .taken (some [fN.NEG (FNMag.SUBNORM 0 h)])]
  | N, fN.POS p =>
    [
      (match Spec.fmag_ N p with | some n => if (0 : Rat) < n then if n ≤ (1 : Rat) / (2 : Rat) then .taken (if h : FNMag.SUBNORM_ok N 0 then some [fN.POS (FNMag.SUBNORM 0 h)] else none) else .no else .no | none => .undefined),
      (match Spec.fmag_ N p with | some n => .taken (do let f ← Spec.float_ N (Spec.nearz n : Rat); some [f]) | none => .undefined)]
  | N, fN.NEG p =>
    [
      (match Spec.fmag_ N p with | some n => if -((1 : Rat) / (2 : Rat)) ≤ -n then if -n < (0 : Rat) then .taken (if h : FNMag.SUBNORM_ok N 0 then some [fN.NEG (FNMag.SUBNORM 0 h)] else none) else .no else .no | none => .undefined),
      (match Spec.fmag_ N p with | some n => .taken (do let f ← Spec.float_ N (-Spec.nearz n : Rat); some [f]) | none => .undefined)]

/-- `$fnearest_` is what the first clause gives that applies. -/
theorem Spec.fnearest__eq_first (P : Choices) (N : Nat) (f : fN N) : Spec.fnearest_ P N f = firstTaken (Spec.fnearest__tried P N f) := by
  tried Spec.fnearest_ Spec.fnearest__tried

/-- What becomes of the clauses of `$fpmax_`. -/
def Spec.fpmax__tried (N : Nat) (f_1 : fN N) (f_2 : fN N) : List (Tried (List (fN N))) :=
  [
    (match Spec.flt_ N f_1 f_2 with | some u32 => if u32.toNat = 1 then .taken (some [f_2]) else .no | none => .undefined),
    .taken (some [f_1])]

/-- `$fpmax_` is what the first clause gives that applies. -/
theorem Spec.fpmax__eq_first (N : Nat) (f : fN N) (f_1 : fN N) : Spec.fpmax_ N f f_1 = firstTaken (Spec.fpmax__tried N f f_1) := by
  tried Spec.fpmax_ Spec.fpmax__tried

/-- What becomes of the clauses of `$fpmin_`. -/
def Spec.fpmin__tried (N : Nat) (f_1 : fN N) (f_2 : fN N) : List (Tried (List (fN N))) :=
  [
    (match Spec.flt_ N f_2 f_1 with | some u32 => if u32.toNat = 1 then .taken (some [f_2]) else .no | none => .undefined),
    .taken (some [f_1])]

/-- `$fpmin_` is what the first clause gives that applies. -/
theorem Spec.fpmin__eq_first (N : Nat) (f : fN N) (f_1 : fN N) : Spec.fpmin_ N f f_1 = firstTaken (Spec.fpmin__tried N f f_1) := by
  tried Spec.fpmin_ Spec.fpmin__tried

/-- What becomes of the clauses of `$fround_`. -/
def Spec.fround__tried (N : Nat) (n : Nat) (exp : Int) : List (Tried (FNMag N)) :=
  [
    (match Spec.M N with | some n_1 => if n < 2 ^ n_1 then .taken (if h : FNMag.SUBNORM_ok N n then some (FNMag.SUBNORM n h) else none) else .no | none => .undefined),
    (match Spec.M N with | some n_1 => if n < 2 ^ (n_1 + 1) then (match Spec.fbias N with | some n_2 => if exp ≤ (n_2 : Int) then .taken (if 2 ^ n_1 ≤ n then if h : FNMag.NORM_ok N (n - 2 ^ n_1) exp then some (FNMag.NORM (n - 2 ^ n_1) exp h) else none else none) else .no | none => .undefined) else .no | none => .undefined),
    (match Spec.fbias N with | some n_1 => if exp < (n_1 : Int) then .taken (if h : FNMag.NORM_ok N 0 (exp + (1 : Int)) then some (FNMag.NORM 0 (exp + (1 : Int)) h) else none) else .no | none => .undefined),
    .taken (some FNMag.INF)]

/-- `$fround_` is what the first clause gives that applies. -/
theorem Spec.fround__eq_first (N : Nat) (nat : Nat) (int : Int) : Spec.fround_ N nat int = firstTaken (Spec.fround__tried N nat int) := by
  tried Spec.fround_ Spec.fround__tried

/-- What becomes of the clauses of `$fsqrt_near_`. -/
def Spec.fsqrt_near__tried (N : Nat) (q : Rat) (i : Int) (n : Nat) : List (Tried Rat) :=
  [
    (match Spec.pow2 (i * (2 : Int)) with | some n_1 => if ((n * n : Nat) : Rat) = q * n_1 then .taken (do let n_2 ← Spec.pow2 (-i); some (n_2 * (n : Rat))) else .no | none => .undefined),
    .taken (do let n_1 ← Spec.pow2 (-i); some (n_1 * ((1 : Rat) / (2 : Rat) + (n : Rat))))]

/-- `$fsqrt_near_` is what the first clause gives that applies. -/
theorem Spec.fsqrt_near__eq_first (N : Nat) (rat : Rat) (int : Int) (nat : Nat) : Spec.fsqrt_near_ N rat int nat = firstTaken (Spec.fsqrt_near__tried N rat int nat) := by
  tried Spec.fsqrt_near_ Spec.fsqrt_near__tried

/-- What becomes of the clauses of `$fsub_`. -/
def Spec.fsub__tried (P : Choices) : (N : Nat) → fN N → fN N → List (Tried (List (fN N)))
  | N, fN.POS (FNMag.NAN n h), f_2 =>
    [
      .taken (Spec.nans_ P N [fN.POS (FNMag.NAN n h), f_2])]
  | N, fN.NEG (FNMag.NAN n h), f_2 =>
    [
      .taken (Spec.nans_ P N [fN.NEG (FNMag.NAN n h), f_2])]
  | N, f_1, fN.POS (FNMag.NAN n h) =>
    [
      .taken (Spec.nans_ P N [fN.POS (FNMag.NAN n h), f_1])]
  | N, f_1, fN.NEG (FNMag.NAN n h) =>
    [
      .taken (Spec.nans_ P N [fN.NEG (FNMag.NAN n h), f_1])]
  | N, fN.POS FNMag.INF, fN.POS FNMag.INF =>
    [
      .taken (Spec.nans_ P N [])]
  | N, fN.NEG FNMag.INF, fN.NEG FNMag.INF =>
    [
      .taken (Spec.nans_ P N [])]
  | N, fN.POS FNMag.INF, fN.NEG FNMag.INF =>
    [
      .taken (some [fN.POS FNMag.INF])]
  | N, fN.NEG FNMag.INF, fN.POS FNMag.INF =>
    [
      .taken (some [fN.NEG FNMag.INF])]
  | N, f_1, fN.POS FNMag.INF =>
    [
      .taken (some [fN.NEG FNMag.INF])]
  | N, f_1, fN.NEG FNMag.INF =>
    [
      .taken (some [fN.POS FNMag.INF])]
  | N, fN.POS FNMag.INF, f_2 =>
    [
      .taken (some [fN.POS FNMag.INF])]
  | N, fN.NEG FNMag.INF, f_2 =>
    [
      .taken (some [fN.NEG FNMag.INF])]
  | N, fN.POS (FNMag.SUBNORM 0 h), fN.POS (FNMag.SUBNORM 0 h_1) =>
    [
      .taken (some [fN.POS (FNMag.SUBNORM 0 h)])]
  | N, fN.NEG (FNMag.SUBNORM 0 h), fN.NEG (FNMag.SUBNORM 0 h_1) =>
    [
      .taken (some [fN.POS (FNMag.SUBNORM 0 h)])]
  | N, fN.POS (FNMag.SUBNORM 0 h), fN.NEG (FNMag.SUBNORM 0 h_1) =>
    [
      .taken (some [fN.POS (FNMag.SUBNORM 0 h)])]
  | N, fN.NEG (FNMag.SUBNORM 0 h), fN.POS (FNMag.SUBNORM 0 h_1) =>
    [
      .taken (some [fN.NEG (FNMag.SUBNORM 0 h)])]
  | N, f_1, fN.POS (FNMag.SUBNORM 0 h) =>
    [
      .taken (some [f_1])]
  | N, f_1, fN.NEG (FNMag.SUBNORM 0 h) =>
    [
      .taken (some [f_1])]
  | N, fN.POS (FNMag.SUBNORM 0 h), fN.POS p_2 =>
    [
      .taken (some [fN.NEG p_2])]
  | N, fN.NEG (FNMag.SUBNORM 0 h), fN.NEG p_2 =>
    [
      .taken (some [fN.POS p_2])]
  | N, fN.POS p, fN.POS p' =>
    [
      if p = p' then .taken (if h : FNMag.SUBNORM_ok N 0 then some [fN.POS (FNMag.SUBNORM 0 h)] else none) else .no,
      .taken (do let n ← Spec.fval_ N (fN.POS p); let n_1 ← Spec.fval_ N (fN.POS p'); let f ← Spec.float_ N (n - n_1); some [f])]
  | N, fN.NEG p, fN.NEG p' =>
    [
      if p = p' then .taken (if h : FNMag.SUBNORM_ok N 0 then some [fN.POS (FNMag.SUBNORM 0 h)] else none) else .no,
      .taken (do let n ← Spec.fval_ N (fN.NEG p); let n_1 ← Spec.fval_ N (fN.NEG p'); let f ← Spec.float_ N (n - n_1); some [f])]
  | N, f_1, f_2 =>
    [
      .taken (do let n ← Spec.fval_ N f_1; let n_1 ← Spec.fval_ N f_2; let f ← Spec.float_ N (n - n_1); some [f])]

/-- `$fsub_` is what the first clause gives that applies. -/
theorem Spec.fsub__eq_first (P : Choices) (N : Nat) (f : fN N) (f_1 : fN N) : Spec.fsub_ P N f f_1 = firstTaken (Spec.fsub__tried P N f f_1) := by
  tried Spec.fsub_ Spec.fsub__tried

/-- What becomes of the clauses of `$ftrunc_`. -/
def Spec.ftrunc__tried (P : Choices) : (N : Nat) → fN N → List (Tried (List (fN N)))
  | N, fN.POS (FNMag.NAN n h) =>
    [
      .taken (Spec.nans_ P N [fN.POS (FNMag.NAN n h)])]
  | N, fN.NEG (FNMag.NAN n h) =>
    [
      .taken (Spec.nans_ P N [fN.NEG (FNMag.NAN n h)])]
  | N, fN.POS FNMag.INF =>
    [
      .taken (some [fN.POS FNMag.INF])]
  | N, fN.NEG FNMag.INF =>
    [
      .taken (some [fN.NEG FNMag.INF])]
  | N, fN.POS (FNMag.SUBNORM 0 h) =>
    [
      .taken (some [fN.POS (FNMag.SUBNORM 0 h)])]
  | N, fN.NEG (FNMag.SUBNORM 0 h) =>
    [
      .taken (some [fN.NEG (FNMag.SUBNORM 0 h)])]
  | N, fN.POS p =>
    [
      (match Spec.fmag_ N p with | some n => if (0 : Rat) < n then if n < (1 : Rat) then .taken (if h : FNMag.SUBNORM_ok N 0 then some [fN.POS (FNMag.SUBNORM 0 h)] else none) else .no else .no | none => .undefined),
      (match Spec.fmag_ N p with | some n => .taken (do let f ← Spec.float_ N (Spec.floorz n : Rat); some [f]) | none => .undefined)]
  | N, fN.NEG p =>
    [
      (match Spec.fmag_ N p with | some n => if ((-1) : Rat) < -n then if -n < (0 : Rat) then .taken (if h : FNMag.SUBNORM_ok N 0 then some [fN.NEG (FNMag.SUBNORM 0 h)] else none) else .no else .no | none => .undefined),
      (match Spec.fmag_ N p with | some n => .taken (do let f ← Spec.float_ N (-Spec.floorz n : Rat); some [f]) | none => .undefined)]

/-- `$ftrunc_` is what the first clause gives that applies. -/
theorem Spec.ftrunc__eq_first (P : Choices) (N : Nat) (f : fN N) : Spec.ftrunc_ P N f = firstTaken (Spec.ftrunc__tried P N f) := by
  tried Spec.ftrunc_ Spec.ftrunc__tried

/-- What becomes of the clauses of `$iabs_`. -/
def Spec.iabs__tried (N : Nat) (i_1 : iN N) : List (Tried (iN N)) :=
  [
    (match Spec.signed_ N i_1.toNat with | some n => if n ≥ (0 : Int) then .taken (some i_1) else .no | none => .undefined),
    .taken (Spec.ineg_ N i_1)]

/-- `$iabs_` is what the first clause gives that applies. -/
theorem Spec.iabs__eq_first (N : Nat) (i : iN N) : Spec.iabs_ N i = firstTaken (Spec.iabs__tried N i) := by
  tried Spec.iabs_ Spec.iabs__tried

/-- What becomes of the clauses of `$idiv_`. -/
def Spec.idiv__tried : (N : Nat) → Sx → iN N → iN N → List (Tried (Option (iN N)))
  | N, Sx.U, i_1, i =>
    [
      if i.toNat = 0 then .taken (some none) else .no,
      .taken (if i.toNat ≠ 0 then (do let n ← Int.toNat? (Spec.truncz ((i_1.toNat : Rat) / (i.toNat : Rat))); let c ← uN.mk? N n; some (some c)) else none)]
  | N, Sx.S, i_1, i =>
    [
      if i.toNat = 0 then .taken (some none) else .no,
      (match Spec.signed_ N i_1.toNat with | some n => (match Spec.signed_ N i.toNat with | some n_1 => if n_1 ≠ 0 then if 1 ≤ N then if (n : Rat) / (n_1 : Rat) = ((2 ^ (N - 1) : Nat) : Rat) then .taken (some none) else .no else .undefined else .undefined | none => .undefined) | none => .undefined),
      .taken (do let n ← Spec.signed_ N i_1.toNat; let n_1 ← Spec.signed_ N i.toNat; if n_1 ≠ 0 then (do let n_2 ← Spec.inv_signed_ N (Spec.truncz ((n : Rat) / (n_1 : Rat))); let c ← uN.mk? N n_2; some (some c)) else none)]

/-- `$idiv_` is what the first clause gives that applies. -/
theorem Spec.idiv__eq_first (N : Nat) (sx : Sx) (i : iN N) (i_1 : iN N) : Spec.idiv_ N sx i i_1 = firstTaken (Spec.idiv__tried N sx i i_1) := by
  tried Spec.idiv_ Spec.idiv__tried

/-- What becomes of the clauses of `$ieee_`. -/
def Spec.ieee__tried (N : Nat) (q : Rat) : List (Tried (FNMag N)) :=
  [
    if q = (0 : Rat) then .taken (if h : FNMag.SUBNORM_ok N 0 then some (FNMag.SUBNORM 0 h) else none) else .no,
    (match Spec.fexp_ N q with | some n => .taken (do let n_1 ← Spec.M N; let n_2 ← Spec.pow2 ((n_1 : Int) - n); let n_3 ← Int.toNat? (Spec.nearz (q * n_2)); Spec.fround_ N n_3 n) | none => .undefined)]

/-- `$ieee_` is what the first clause gives that applies. -/
theorem Spec.ieee__eq_first (N : Nat) (rat : Rat) : Spec.ieee_ N rat = firstTaken (Spec.ieee__tried N rat) := by
  tried Spec.ieee_ Spec.ieee__tried

/-- What becomes of the clauses of `$imax_`. -/
def Spec.imax__tried : (N : Nat) → Sx → iN N → iN N → List (Tried (iN N))
  | N, Sx.U, i_1, i_2 =>
    [
      if i_1.toNat ≥ i_2.toNat then .taken (some i_1) else .no,
      if i_1.toNat < i_2.toNat then .taken (some i_2) else .no]
  | N, Sx.S, i_1, i_2 =>
    [
      (match Spec.signed_ N i_1.toNat with | some n => (match Spec.signed_ N i_2.toNat with | some n_1 => if n ≥ n_1 then .taken (some i_1) else .no | none => .undefined) | none => .undefined),
      .taken (some i_2)]

/-- `$imax_` is what the first clause gives that applies. -/
theorem Spec.imax__eq_first (N : Nat) (sx : Sx) (i : iN N) (i_1 : iN N) : Spec.imax_ N sx i i_1 = firstTaken (Spec.imax__tried N sx i i_1) := by
  tried Spec.imax_ Spec.imax__tried

/-- What becomes of the clauses of `$imin_`. -/
def Spec.imin__tried : (N : Nat) → Sx → iN N → iN N → List (Tried (iN N))
  | N, Sx.U, i_1, i_2 =>
    [
      if i_1.toNat ≤ i_2.toNat then .taken (some i_1) else .no,
      if i_1.toNat > i_2.toNat then .taken (some i_2) else .no]
  | N, Sx.S, i_1, i_2 =>
    [
      (match Spec.signed_ N i_1.toNat with | some n => (match Spec.signed_ N i_2.toNat with | some n_1 => if n ≤ n_1 then .taken (some i_1) else .no | none => .undefined) | none => .undefined),
      .taken (some i_2)]

/-- `$imin_` is what the first clause gives that applies. -/
theorem Spec.imin__eq_first (N : Nat) (sx : Sx) (i : iN N) (i_1 : iN N) : Spec.imin_ N sx i i_1 = firstTaken (Spec.imin__tried N sx i i_1) := by
  tried Spec.imin_ Spec.imin__tried

/-- What becomes of the clauses of `$inv_fmagbits_`. -/
def Spec.inv_fmagbits__tried (N : Nat) (n : Nat) (m : Nat) : List (Tried (FNMag N)) :=
  [
    if n = 0 then .taken (if h : FNMag.SUBNORM_ok N m then some (FNMag.SUBNORM m h) else none) else .no,
    (match Spec.E N with | some n_1 => if (n : Int) = ((2 ^ n_1 : Nat) : Int) - (1 : Int) then if m = 0 then .taken (some FNMag.INF) else .no else .no | none => .undefined),
    (match Spec.E N with | some n_1 => if (n : Int) = ((2 ^ n_1 : Nat) : Int) - (1 : Int) then .taken (if h : FNMag.NAN_ok N m then some (FNMag.NAN m h) else none) else .no | none => .undefined),
    .taken (do let n_1 ← Spec.fbias N; if h : FNMag.NORM_ok N m ((n : Int) - (n_1 : Int)) then some (FNMag.NORM m ((n : Int) - (n_1 : Int)) h) else none)]

/-- `$inv_fmagbits_` is what the first clause gives that applies. -/
theorem Spec.inv_fmagbits__eq_first (N : Nat) (nat : Nat) (nat_1 : Nat) : Spec.inv_fmagbits_ N nat nat_1 = firstTaken (Spec.inv_fmagbits__tried N nat nat_1) := by
  tried Spec.inv_fmagbits_ Spec.inv_fmagbits__tried

/-- What becomes of the clauses of `$inv_signed_`. -/
def Spec.inv_signed__tried (N : Nat) (i : Int) : List (Tried Nat) :=
  [
    if (0 : Int) ≤ i then if 1 ≤ N then if i < ((2 ^ (N - 1) : Nat) : Int) then .taken (Int.toNat? i) else .no else .undefined else .no,
    if 1 ≤ N then if -((2 ^ (N - 1) : Nat) : Int) ≤ i then if i < (0 : Int) then .taken (Int.toNat? (i + ((2 ^ N : Nat) : Int))) else .no else .no else .undefined]

/-- `$inv_signed_` is what the first clause gives that applies. -/
theorem Spec.inv_signed__eq_first (N : Nat) (int : Int) : Spec.inv_signed_ N int = firstTaken (Spec.inv_signed__tried N int) := by
  tried Spec.inv_signed_ Spec.inv_signed__tried

/-- What becomes of the clauses of `$irelaxed_q15mulr_`. -/
def Spec.irelaxed_q15mulr__tried (P : Choices) : (N : Nat) → Sx → iN N → iN N → List (Tried (List (iN N)))
  | N, Sx.S, i_1, i_2 =>
    [
      if 1 ≤ N then (match Spec.inv_signed_ N (-((2 ^ (N - 1) : Nat) : Int)) with | some n => if i_1.toNat = n then if i_2.toNat = n then .taken (if 1 ≤ 2 ^ (N - 1) then (do let c ← uN.mk? N (2 ^ (N - 1) - 1); let c_1 ← uN.mk? N n; let i ← Spec.relaxed2 P P.R_iq15mulr c c_1; some [i]) else none) else .no else .no | none => .undefined) else .undefined,
      .taken (do let i ← Spec.iq15mulr_sat_ N Sx.S i_1 i_2; some [i])]
  | _, _, _, _ => []

/-- `$irelaxed_q15mulr_` is what the first clause gives that applies. -/
theorem Spec.irelaxed_q15mulr__eq_first (P : Choices) (N : Nat) (sx : Sx) (i : iN N) (i_1 : iN N) : Spec.irelaxed_q15mulr_ P N sx i i_1 = firstTaken (Spec.irelaxed_q15mulr__tried P N sx i i_1) := by
  tried Spec.irelaxed_q15mulr_ Spec.irelaxed_q15mulr__tried

/-- What becomes of the clauses of `$irelaxed_swizzle_lane_`. -/
def Spec.irelaxed_swizzle_lane__tried (P : Choices) (N : Nat) (cs : List (iN N)) (i : iN N) : List (Tried (iN N)) :=
  [
    if i.toNat < cs.length then .taken cs[i.toNat]? else .no,
    (match Spec.signed_ N i.toNat with | some n => if n < (0 : Int) then .taken (uN.mk? N 0) else .no | none => .undefined),
    .taken (do let c ← uN.mk? N 0; if cs.length ≠ 0 then (do let i_1 ← cs[i.toNat % cs.length]?; Spec.relaxed2 P P.R_swizzle c i_1) else none)]

/-- `$irelaxed_swizzle_lane_` is what the first clause gives that applies. -/
theorem Spec.irelaxed_swizzle_lane__eq_first (P : Choices) (N : Nat) (x : List (iN N)) (i : iN N) : Spec.irelaxed_swizzle_lane_ P N x i = firstTaken (Spec.irelaxed_swizzle_lane__tried P N x i) := by
  tried Spec.irelaxed_swizzle_lane_ Spec.irelaxed_swizzle_lane__tried

/-- What becomes of the clauses of `$irem_`. -/
def Spec.irem__tried : (N : Nat) → Sx → iN N → iN N → List (Tried (Option (iN N)))
  | N, Sx.U, i_1, i =>
    [
      if i.toNat = 0 then .taken (some none) else .no,
      .taken (if i.toNat ≠ 0 then (do let n ← Int.toNat? ((i_1.toNat : Int) - (i.toNat : Int) * Spec.truncz ((i_1.toNat : Rat) / (i.toNat : Rat))); let c ← uN.mk? N n; some (some c)) else none)]
  | N, Sx.S, i_1, i =>
    [
      if i.toNat = 0 then .taken (some none) else .no,
      (match Spec.signed_ N i_1.toNat with | some n => (match Spec.signed_ N i.toNat with | some n_1 => .taken (if n_1 ≠ 0 then (do let n_2 ← Spec.inv_signed_ N (n - n_1 * Spec.truncz ((n : Rat) / (n_1 : Rat))); let c ← uN.mk? N n_2; some (some c)) else none) | none => .undefined) | none => .undefined)]

/-- `$irem_` is what the first clause gives that applies. -/
theorem Spec.irem__eq_first (N : Nat) (sx : Sx) (i : iN N) (i_1 : iN N) : Spec.irem_ N sx i i_1 = firstTaken (Spec.irem__tried N sx i i_1) := by
  tried Spec.irem_ Spec.irem__tried

/-- What becomes of the clauses of `$is_shared`. -/
def Spec.is_shared_tried (z : State) (x : MemIdx) : List (Tried Bool) :=
  [
    (match (Spec.fof z).MODULE.MEMS[x.toNat]? with | some memaddr => (match (Spec.sof z).MEMS[memaddr]? with | some meminst => if meminst.TYPE.share? = some Share.SHARED then .taken (some true) else .no | none => .undefined) | none => .undefined),
    .taken (some false)]

/-- `$is_shared` is what the first clause gives that applies. -/
theorem Spec.is_shared_eq_first (state : State) (memidx : MemIdx) : Spec.is_shared state memidx = firstTaken (Spec.is_shared_tried state memidx) := by
  tried Spec.is_shared Spec.is_shared_tried

/-- What becomes of the clauses of `$iswizzle_lane_`. -/
def Spec.iswizzle_lane__tried (N : Nat) (cs : List (iN N)) (i : iN N) : List (Tried (iN N)) :=
  [
    if i.toNat < cs.length then .taken cs[i.toNat]? else .no,
    .taken (uN.mk? N 0)]

/-- `$iswizzle_lane_` is what the first clause gives that applies. -/
theorem Spec.iswizzle_lane__eq_first (N : Nat) (x : List (iN N)) (i : iN N) : Spec.iswizzle_lane_ N x i = firstTaken (Spec.iswizzle_lane__tried N x i) := by
  tried Spec.iswizzle_lane_ Spec.iswizzle_lane__tried

/-- What becomes of the clauses of `$min`. -/
def Spec.min_tried (i : Nat) (j : Nat) : List (Tried Nat) :=
  [
    if i ≤ j then .taken (some i) else .no,
    .taken (some j)]

/-- `$min` is what the first clause gives that applies. -/
theorem Spec.min_eq_first (nat : Nat) (nat_1 : Nat) : some (Spec.min nat nat_1) = firstTaken (Spec.min_tried nat nat_1) := by
  tried Spec.min Spec.min_tried

/-- What becomes of the clauses of `$minat`. -/
def Spec.minat_tried (at_1 : AddrType) (at_2 : AddrType) : List (Tried AddrType) :=
  [
    if Spec.size at_1.toNumType ≤ Spec.size at_2.toNumType then .taken (some at_1) else .no,
    .taken (some at_2)]

/-- `$minat` is what the first clause gives that applies. -/
theorem Spec.minat_eq_first (addrtype : AddrType) (addrtype_1 : AddrType) : some (Spec.minat addrtype addrtype_1) = firstTaken (Spec.minat_tried addrtype addrtype_1) := by
  tried Spec.minat Spec.minat_tried

/-- What becomes of the clauses of `$nans_`. -/
def Spec.nans__tried (P : Choices) (N : Nat) (fs : List (fN N)) : List (Tried (List (fN N))) :=
  [
    if P.ND = true then if ∀ f ∈ fs, ∃ b ∈ Spec.canonical N f, b = true then .taken (do let n ← Spec.canon_ N; if h : FNMag.NAN_ok N n then some [fN.POS (FNMag.NAN n h), fN.NEG (FNMag.NAN n h)] else none) else .no else .no,
    if P.ND = true then .taken (do let n ← Spec.canon_ N; let fs_1 ← ((List.range n).mapM fun n => do let n_1 ← Spec.canon_ N; if h : FNMag.NAN_ok N (n_1 + n) then some (fN.POS (FNMag.NAN (n_1 + n) h)) else none); let fs_2 ← (List.range n).mapM fun n_2 => if h_1 : FNMag.NAN_ok N (n + n_2) then some (fN.NEG (FNMag.NAN (n + n_2) h_1)) else none; some (fs_1 ++ fs_2)) else .no,
    .taken (do let n ← Spec.canon_ N; if h : FNMag.NAN_ok N n then some [fN.POS (FNMag.NAN n h)] else none)]

/-- `$nans_` is what the first clause gives that applies. -/
theorem Spec.nans__eq_first (P : Choices) (N : Nat) (x : List (fN N)) : Spec.nans_ P N x = firstTaken (Spec.nans__tried P N x) := by
  tried Spec.nans_ Spec.nans__tried

/-- What becomes of the clauses of `$nearz`. -/
def Spec.nearz_tried (q : Rat) : List (Tried Int) :=
  [
    if q - (Spec.floorz q : Rat) < (1 : Rat) / (2 : Rat) then .taken (some (Spec.floorz q)) else .no,
    if q - (Spec.floorz q : Rat) > (1 : Rat) / (2 : Rat) then .taken (some (Spec.floorz q + (1 : Int))) else .no,
    .taken (some (Spec.floorz ((Spec.floorz q : Rat) / (2 : Rat) + (1 : Rat) / (2 : Rat)) * (2 : Int)))]

/-- `$nearz` is what the first clause gives that applies. -/
theorem Spec.nearz_eq_first (rat : Rat) : some (Spec.nearz rat) = firstTaken (Spec.nearz_tried rat) := by
  tried Spec.nearz Spec.nearz_tried

/-- What becomes of the clauses of `$ordered`. -/
def Spec.ordered_tried : List Decl → List (Tried Bool)
  | (Decl.IMPORT name_import name_2_import externtype_import) :: decls =>
    [
      if Spec.importsd ((Decl.IMPORT name_import name_2_import externtype_import) :: decls) = [] then .taken (some true) else .no,
      .taken (some (Spec.ordered decls))]
  | (Decl.TYPE rectype_type) :: decls =>
    [
      if Spec.importsd ((Decl.TYPE rectype_type) :: decls) = [] then .taken (some true) else .no,
      .taken (some (Spec.ordered decls))]
  | (Decl.DATA bytes_data datamode_data) :: decls =>
    [
      if Spec.importsd ((Decl.DATA bytes_data datamode_data) :: decls) = [] then .taken (some true) else .no,
      .taken (some (Spec.ordered decls))]
  | (Decl.ELEM reftype_elem exprs_elem elemmode_elem) :: decls =>
    [
      if Spec.importsd ((Decl.ELEM reftype_elem exprs_elem elemmode_elem) :: decls) = [] then .taken (some true) else .no,
      .taken (some (Spec.ordered decls))]
  | (Decl.START funcidx_start) :: decls =>
    [
      if Spec.importsd ((Decl.START funcidx_start) :: decls) = [] then .taken (some true) else .no,
      .taken (some (Spec.ordered decls))]
  | (Decl.EXPORT name_export externidx_export) :: decls =>
    [
      if Spec.importsd ((Decl.EXPORT name_export externidx_export) :: decls) = [] then .taken (some true) else .no,
      .taken (some (Spec.ordered decls))]
  | decls =>
    [
      if Spec.importsd decls = [] then .taken (some true) else .no,
      .taken (some false)]

/-- `$ordered` is what the first clause gives that applies. -/
theorem Spec.ordered_eq_first (x : List Decl) : some (Spec.ordered x) = firstTaken (Spec.ordered_tried x) := by
  tried Spec.ordered Spec.ordered_tried

/-- What becomes of the clauses of `$pow2`. -/
def Spec.pow2_tried (i : Int) : List (Tried Rat) :=
  [
    if i ≥ (0 : Int) then .taken (do let n ← Int.toNat? i; some ((2 ^ n : Nat) : Rat)) else .no,
    .taken (do let n ← Int.toNat? (-i); if 2 ^ n ≠ 0 then some ((1 : Rat) / ((2 ^ n : Nat) : Rat)) else none)]

/-- `$pow2` is what the first clause gives that applies. -/
theorem Spec.pow2_eq_first (int : Int) : Spec.pow2 int = firstTaken (Spec.pow2_tried int) := by
  tried Spec.pow2 Spec.pow2_tried

/-- What becomes of the clauses of `$promote__`. -/
def Spec.promote___tried (P : Choices) : (N : Nat) → (N' : Nat) → fN N → List (Tried (List (fN N')))
  | N, N', fN.POS (FNMag.NAN n h) =>
    [
      (match Spec.canon_ N with | some n_1 => if n = n_1 then .taken (Spec.nans_ P N' []) else .no | none => .undefined),
      .taken (if h_1 : FNMag.NAN_ok N' 1 then Spec.nans_ P N' [fN.POS (FNMag.NAN 1 h_1)] else none)]
  | N, N', fN.NEG (FNMag.NAN n h) =>
    [
      (match Spec.canon_ N with | some n_1 => if n = n_1 then .taken (Spec.nans_ P N' []) else .no | none => .undefined),
      .taken (if h_1 : FNMag.NAN_ok N' 1 then Spec.nans_ P N' [fN.POS (FNMag.NAN 1 h_1)] else none)]
  | N, N', f =>
    [
      .taken (do let f_1 ← Spec.fsame__ N N' f; some [f_1])]

/-- `$promote__` is what the first clause gives that applies. -/
theorem Spec.promote___eq_first (P : Choices) (N : Nat) (N' : Nat) (f : fN N) : Spec.promote__ P N N' f = firstTaken (Spec.promote___tried P N N' f) := by
  tried Spec.promote__ Spec.promote___tried

/-- What becomes of the clauses of `$relaxed2`. -/
def Spec.relaxed2_tried (P : Choices) {X : Type} (i : Relaxed2) (X_1 : X) (X_2 : X) : List (Tried X) :=
  [
    if P.ND = true then .taken [X_1, X_2][i.i]? else .no,
    .taken [X_1, X_2][0]?]

/-- `$relaxed2` is what the first clause gives that applies. -/
theorem Spec.relaxed2_eq_first (P : Choices) {X : Type} (relaxed2 : Relaxed2) (X_1 : X) (X_2 : X) : Spec.relaxed2 P relaxed2 X_1 X_2 = firstTaken (Spec.relaxed2_tried P relaxed2 X_1 X_2) := by
  tried Spec.relaxed2 Spec.relaxed2_tried

/-- What becomes of the clauses of `$relaxed4`. -/
def Spec.relaxed4_tried (P : Choices) {X : Type} (i : Relaxed4) (X_1 : X) (X_2 : X) (X_3 : X) (X_4 : X) : List (Tried X) :=
  [
    if P.ND = true then .taken [X_1, X_2, X_3, X_4][i.i]? else .no,
    .taken [X_1, X_2, X_3, X_4][0]?]

/-- `$relaxed4` is what the first clause gives that applies. -/
theorem Spec.relaxed4_eq_first (P : Choices) {X : Type} (relaxed4 : Relaxed4) (X_1 : X) (X_2 : X) (X_3 : X) (X_4 : X) : Spec.relaxed4 P relaxed4 X_1 X_2 X_3 X_4 = firstTaken (Spec.relaxed4_tried P relaxed4 X_1 X_2 X_3 X_4) := by
  tried Spec.relaxed4 Spec.relaxed4_tried

/-- What becomes of the clauses of `$relaxed_trunc__`. -/
def Spec.relaxed_trunc___tried (P : Choices) : (N : Nat) → (N' : Nat) → Sx → fN N → List (Tried (List (iN N')))
  | N, N', Sx.U, fN.POS p =>
    [
      if Spec.rational N p = true then (match Spec.fmag_ N p with | some n => if (0 : Int) ≤ Spec.truncz n then if Spec.truncz n < ((2 ^ N' : Nat) : Int) then .taken (do let i? ← Spec.trunc__ N N' Sx.U (fN.POS p); some i?.toList) else .no else .no | none => .undefined) else .no,
      .taken (do let i? ← Spec.trunc_sat__ N N' Sx.U (fN.POS p); let us ← (List.range (2 ^ N')).mapM fun i => uN.mk? N' i; Spec.relaxed2 P P.R_trunc_u i?.toList us)]
  | N, N', Sx.U, fN.NEG p =>
    [
      if Spec.rational N p = true then (match Spec.fmag_ N p with | some n => if (0 : Int) ≤ Spec.truncz (-n) then if Spec.truncz (-n) < ((2 ^ N' : Nat) : Int) then .taken (do let i? ← Spec.trunc__ N N' Sx.U (fN.NEG p); some i?.toList) else .no else .no | none => .undefined) else .no,
      .taken (do let i? ← Spec.trunc_sat__ N N' Sx.U (fN.NEG p); let us ← (List.range (2 ^ N')).mapM fun i => uN.mk? N' i; Spec.relaxed2 P P.R_trunc_u i?.toList us)]
  | N, N', Sx.S, fN.POS p =>
    [
      if Spec.rational N p = true then if 1 ≤ N' then (match Spec.fmag_ N p with | some n => if -((2 ^ (N' - 1) : Nat) : Int) ≤ Spec.truncz n then if Spec.truncz n < ((2 ^ (N' - 1) : Nat) : Int) then .taken (do let i? ← Spec.trunc__ N N' Sx.S (fN.POS p); some i?.toList) else .no else .no | none => .undefined) else .undefined else .no,
      .taken (do let i? ← Spec.trunc_sat__ N N' Sx.S (fN.POS p); let us ← (List.range (2 ^ N')).mapM fun i => uN.mk? N' i; Spec.relaxed2 P P.R_trunc_s i?.toList us)]
  | N, N', Sx.S, fN.NEG p =>
    [
      if Spec.rational N p = true then if 1 ≤ N' then (match Spec.fmag_ N p with | some n => if -((2 ^ (N' - 1) : Nat) : Int) ≤ Spec.truncz (-n) then if Spec.truncz (-n) < ((2 ^ (N' - 1) : Nat) : Int) then .taken (do let i? ← Spec.trunc__ N N' Sx.S (fN.NEG p); some i?.toList) else .no else .no | none => .undefined) else .undefined else .no,
      .taken (do let i? ← Spec.trunc_sat__ N N' Sx.S (fN.NEG p); let us ← (List.range (2 ^ N')).mapM fun i => uN.mk? N' i; Spec.relaxed2 P P.R_trunc_s i?.toList us)]

/-- `$relaxed_trunc__` is what the first clause gives that applies. -/
theorem Spec.relaxed_trunc___eq_first (P : Choices) (N : Nat) (N' : Nat) (sx : Sx) (f : fN N) : Spec.relaxed_trunc__ P N N' sx f = firstTaken (Spec.relaxed_trunc___tried P N N' sx f) := by
  tried Spec.relaxed_trunc__ Spec.relaxed_trunc___tried

/-- What becomes of the clauses of `$sat_s_`. -/
def Spec.sat_s__tried (N : Nat) (i : Int) : List (Tried Int) :=
  [
    if 1 ≤ N then if i < -((2 ^ (N - 1) : Nat) : Int) then .taken (some (-((2 ^ (N - 1) : Nat) : Int))) else .no else .undefined,
    if 1 ≤ N then if i > ((2 ^ (N - 1) : Nat) : Int) - (1 : Int) then .taken (some (((2 ^ (N - 1) : Nat) : Int) - (1 : Int))) else .no else .undefined,
    .taken (some i)]

/-- `$sat_s_` is what the first clause gives that applies. -/
theorem Spec.sat_s__eq_first (N : Nat) (int : Int) : some (Spec.sat_s_ N int) = firstTaken (Spec.sat_s__tried N int) := by
  tried Spec.sat_s_ Spec.sat_s__tried

/-- What becomes of the clauses of `$sat_u_`. -/
def Spec.sat_u__tried (N : Nat) (i : Int) : List (Tried Nat) :=
  [
    if i < (0 : Int) then .taken (some 0) else .no,
    if i > ((2 ^ N : Nat) : Int) - (1 : Int) then .taken (if 1 ≤ 2 ^ N then some (2 ^ N - 1) else none) else .no,
    .taken (Int.toNat? i)]

/-- `$sat_u_` is what the first clause gives that applies. -/
theorem Spec.sat_u__eq_first (N : Nat) (int : Int) : Spec.sat_u_ N int = firstTaken (Spec.sat_u__tried N int) := by
  tried Spec.sat_u_ Spec.sat_u__tried

/-- What becomes of the clauses of `$setminus1_`. -/
def Spec.setminus1__tried {X : Type} [DecidableEq X] : X → List X → List (Tried (List X))
  | w, [] =>
    [
      .taken (some [w])]
  | w, w_1 :: w's =>
    [
      if w = w_1 then .taken (some []) else .no,
      .taken (some (Spec.setminus1_ w w's))]

/-- `$setminus1_` is what the first clause gives that applies. -/
theorem Spec.setminus1__eq_first {X : Type} [DecidableEq X] (X_1 : X) (x : List X) : some (Spec.setminus1_ X_1 x) = firstTaken (Spec.setminus1__tried X_1 x) := by
  tried Spec.setminus1_ Spec.setminus1__tried

/-- What becomes of the clauses of `$shift_labelidxs`. -/
def Spec.shift_labelidxs_tried : List LabelIdx → List (Tried (List LabelIdx))
  | [] =>
    [
      .taken (some [])]
  | i :: labelidx's =>
    [
      if i.toNat = 0 then .taken (Spec.shift_labelidxs labelidx's) else .no,
      .taken (if 1 ≤ i.toNat then (do let c ← uN.mk? 32 (i.toNat - 1); let labelidxs ← Spec.shift_labelidxs labelidx's; some ([c] ++ labelidxs)) else none)]

/-- `$shift_labelidxs` is what the first clause gives that applies. -/
theorem Spec.shift_labelidxs_eq_first (x : List LabelIdx) : Spec.shift_labelidxs x = firstTaken (Spec.shift_labelidxs_tried x) := by
  tried Spec.shift_labelidxs Spec.shift_labelidxs_tried

/-- What becomes of the clauses of `$signed_`. -/
def Spec.signed__tried (N : Nat) (i : Nat) : List (Tried Int) :=
  [
    if 1 ≤ N then if i < 2 ^ (N - 1) then .taken (some (i : Int)) else .no else .undefined,
    if 1 ≤ N then if 2 ^ (N - 1) ≤ i then if i < 2 ^ N then .taken (some ((i : Int) - ((2 ^ N : Nat) : Int))) else .no else .no else .undefined]

/-- `$signed_` is what the first clause gives that applies. -/
theorem Spec.signed__eq_first (N : Nat) (nat : Nat) : Spec.signed_ N nat = firstTaken (Spec.signed__tried N nat) := by
  tried Spec.signed_ Spec.signed__tried

/-- What becomes of the clauses of `$signed_float_`. -/
def Spec.signed_float__tried (N : Nat) (bit : Bit) (p : FNMag N) : List (Tried (fN N)) :=
  [
    if bit.toNat = 0 then .taken (some (fN.POS p)) else .no,
    .taken (some (fN.NEG p))]

/-- `$signed_float_` is what the first clause gives that applies. -/
theorem Spec.signed_float__eq_first (N : Nat) (bit : Bit) (fNmag : FNMag N) : some (Spec.signed_float_ N bit fNmag) = firstTaken (Spec.signed_float__tried N bit fNmag) := by
  tried Spec.signed_float_ Spec.signed_float__tried

/-- What becomes of the clauses of `$subst_typevar`. -/
def Spec.subst_typevar_tried : TypeVar → List TypeVar → List TypeUse → List (Tried TypeUse)
  | tv, [], [] =>
    [
      .taken (some tv.toTypeUse)]
  | tv, tv_1 :: tv's, tu_1 :: tu's =>
    [
      if tv = tv_1 then .taken (some tu_1) else .no,
      .taken (Spec.subst_typevar tv tv's tu's)]
  | _, _, _ => []

/-- `$subst_typevar` is what the first clause gives that applies. -/
theorem Spec.subst_typevar_eq_first (typevar : TypeVar) (x : List TypeVar) (x_1 : List TypeUse) : Spec.subst_typevar typevar x x_1 = firstTaken (Spec.subst_typevar_tried typevar x x_1) := by
  tried Spec.subst_typevar Spec.subst_typevar_tried

/-- What becomes of the clauses of `$tearing`. -/
def Spec.tearing_tried : NumType → Nat → Nat → List (Tried (Option Notears))
  | NumType.I32, N, i =>
    [
      if N ≠ 0 then if (8 * i) % N = 0 then if N ≤ 32 then .taken (some (some Notears.NOTEARS)) else .no else .no else .undefined,
      .taken (some none)]
  | NumType.I64, N, i =>
    [
      if N ≠ 0 then if (8 * i) % N = 0 then if N ≤ 32 then .taken (some (some Notears.NOTEARS)) else .no else .no else .undefined,
      .taken (some none)]
  | nt, N, i =>
    [
      .taken (some none)]

/-- `$tearing` is what the first clause gives that applies. -/
theorem Spec.tearing_eq_first (numtype : NumType) (N : Nat) (nat : Nat) : some (Spec.tearing numtype N nat) = firstTaken (Spec.tearing_tried numtype N nat) := by
  tried Spec.tearing Spec.tearing_tried

/-- What becomes of the clauses of `$trunc__`. -/
def Spec.trunc___tried : (N : Nat) → (N' : Nat) → Sx → fN N → List (Tried (Option (iN N')))
  | N, N', Sx.U, fN.POS (FNMag.NAN n h) =>
    [
      .taken (some none)]
  | N, N', Sx.U, fN.NEG (FNMag.NAN n h) =>
    [
      .taken (some none)]
  | N, N', Sx.U, fN.POS FNMag.INF =>
    [
      .taken (some none)]
  | N, N', Sx.U, fN.NEG FNMag.INF =>
    [
      .taken (some none)]
  | N, N', Sx.U, fN.POS p =>
    [
      (match Spec.fmag_ N p with | some n => if (-1) < Spec.truncz n then if Spec.truncz n < ((2 ^ N' : Nat) : Int) then .taken (do let n_1 ← Int.toNat? (Spec.truncz n); let c ← uN.mk? N' n_1; some (some c)) else .no else .no | none => .undefined),
      .taken (some none)]
  | N, N', Sx.U, fN.NEG p =>
    [
      (match Spec.fmag_ N p with | some n => if (-1) < Spec.truncz (-n) then if Spec.truncz (-n) < ((2 ^ N' : Nat) : Int) then .taken (do let n_1 ← Int.toNat? (Spec.truncz (-n)); let c ← uN.mk? N' n_1; some (some c)) else .no else .no | none => .undefined),
      .taken (some none)]
  | N, N', Sx.S, fN.POS (FNMag.NAN n h) =>
    [
      .taken (some none)]
  | N, N', Sx.S, fN.NEG (FNMag.NAN n h) =>
    [
      .taken (some none)]
  | N, N', Sx.S, fN.POS FNMag.INF =>
    [
      .taken (some none)]
  | N, N', Sx.S, fN.NEG FNMag.INF =>
    [
      .taken (some none)]
  | N, N', Sx.S, fN.POS p =>
    [
      if 1 ≤ N' then (match Spec.fmag_ N p with | some n => if -((2 ^ (N' - 1) : Nat) : Int) - (1 : Int) < Spec.truncz n then if Spec.truncz n < ((2 ^ (N' - 1) : Nat) : Int) then .taken (do let n_1 ← Spec.inv_signed_ N' (Spec.truncz n); let c ← uN.mk? N' n_1; some (some c)) else .no else .no | none => .undefined) else .undefined,
      .taken (some none)]
  | N, N', Sx.S, fN.NEG p =>
    [
      if 1 ≤ N' then (match Spec.fmag_ N p with | some n => if -((2 ^ (N' - 1) : Nat) : Int) - (1 : Int) < Spec.truncz (-n) then if Spec.truncz (-n) < ((2 ^ (N' - 1) : Nat) : Int) then .taken (do let n_1 ← Spec.inv_signed_ N' (Spec.truncz (-n)); let c ← uN.mk? N' n_1; some (some c)) else .no else .no | none => .undefined) else .undefined,
      .taken (some none)]

/-- `$trunc__` is what the first clause gives that applies. -/
theorem Spec.trunc___eq_first (N : Nat) (N' : Nat) (sx : Sx) (f : fN N) : Spec.trunc__ N N' sx f = firstTaken (Spec.trunc___tried N N' sx f) := by
  tried Spec.trunc__ Spec.trunc___tried

/-- What becomes of the clauses of `$truncz`. -/
def Spec.truncz_tried (q : Rat) : List (Tried Int) :=
  [
    if q ≥ (0 : Rat) then .taken (some (Spec.floorz q)) else .no,
    .taken (some (-Spec.floorz (-q)))]

/-- `$truncz` is what the first clause gives that applies. -/
theorem Spec.truncz_eq_first (rat : Rat) : some (Spec.truncz rat) = firstTaken (Spec.truncz_tried rat) := by
  tried Spec.truncz Spec.truncz_tried

/-- What becomes of the clauses of `$zeroes`. -/
def Spec.zeroes_tried : List Bit → List (Tried Nat)
  | [] =>
    [
      .taken (some 0)]
  | bit :: bit's =>
    [
      if bit.toNat = 0 then .taken (some (1 + Spec.zeroes bit's)) else .no,
      .taken (some 0)]

/-- `$zeroes` is what the first clause gives that applies. -/
theorem Spec.zeroes_eq_first (x : List Bit) : some (Spec.zeroes x) = firstTaken (Spec.zeroes_tried x) := by
  tried Spec.zeroes Spec.zeroes_tried

/-- The functions where an undefined premise leads from one clause to another, each with the functions, relations and grammars
that use it. -/
def Spec.withUndefinedPremises : List (String × List String) :=
  [("aligned", ["Step", "Step_pure", "Step_read", "Step_shared"]),
   ("demote__", ["cvtop__", "lcvtop__"]),
   ("fceil_", ["unop_", "vunop_"]),
   ("fexp_", ["ieee_"]),
   ("ffloor_", ["unop_", "vunop_"]),
   ("fmax_", ["binop_", "frelaxed_max_", "vbinop_"]),
   ("fmin_", ["binop_", "frelaxed_min_", "vbinop_"]),
   ("fnearest_", ["unop_", "vunop_"]),
   ("fpmax_", ["vbinop_"]),
   ("fpmin_", ["vbinop_"]),
   ("fround_", ["ieee_"]),
   ("fsqrt_near_", ["fsqrt_float_"]),
   ("ftrunc_", ["unop_", "vunop_"]),
   ("iabs_", ["vunop_"]),
   ("idiv_", ["binop_"]),
   ("imax_", ["vbinop_"]),
   ("imin_", ["vbinop_"]),
   ("inv_fmagbits_", ["inv_fbits_"]),
   ("inv_signed_", ["BiN", "Step", "Step_shared", "TiN", "extend__", "iadd_sat_", "idiv_", "iextend_", "iq15mulr_sat_", "irelaxed_q15mulr_", "irem_", "isub_sat_", "narrow__", "trunc__", "trunc_sat__"]),
   ("irelaxed_q15mulr_", ["vbinop_"]),
   ("irelaxed_swizzle_lane_", ["vswizzlop_"]),
   ("is_shared", ["Step", "Step_read", "Step_shared", "mem", "sharedmem", "with_mem"]),
   ("promote__", ["cvtop__", "lcvtop__"]),
   ("relaxed_trunc__", ["lcvtop__"]),
   ("sat_s_", ["iadd_sat_", "iq15mulr_sat_", "isub_sat_", "narrow__", "trunc_sat__"]),
   ("signed_", ["Step_shared", "convert__", "extend__", "iabs_", "iadd_sat_", "idiv_", "iextend_", "ige_", "igt_", "ile_", "ilt_", "imax_", "imin_", "iq15mulr_sat_", "irelaxed_swizzle_lane_", "irem_", "isub_sat_", "narrow__"]),
   ("tearing", ["Step_shared"]),
   ("trunc__", ["cvtop__", "relaxed_trunc__"])]

end Wasm
