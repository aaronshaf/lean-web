import Ecma.Machine.Prim.Basic

/-!
# Dates

The primitives of Date objects (§21.4). What there is of time zones besides UTC says the model (`Ecma.Ops.implementation`). One that says nothing has UTC alone, which
the standard allows: "ECMAScript implementations must support an available named time zone with the identifier *"UTC"*" (§21.4.1.19).
-/

namespace Ecma.Machine.Prim

open Notation

variable {M : Model}

/-- The integer that a finite integral Number is. -/
def integral? (x : M.Number) : Option Int :=
  match M.numMath x with
  | some (.int n) => some n
  | _ => none

/-- An integral Number. -/
def number (n : Int) : Value M := .num (M.numOf (.int n))

def yearOfTime (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.num t] => match integral? t with
    | some t => pure (number (Calendar.yearOfDay (Int.fdiv t Calendar.msPerDay))) σ
    | none => badArgs σ
  | _ => badArgs σ

/-- Whether a Number is at most `n` on either side of 0. -/
def isUpTo (n : Nat) (x : M.Number) : Bool :=
  match M.numMath x with
  | some x => match x.lt (.int (-(n : Int))), (Math.int n).lt x with
    | false, false => true
    | _, _ => false
  | none => false

/-- Lowering adds what MakeDay was given, _year_, _month_ and _date_: where an argument is "out of range" is up to the
implementation. -/
def monthStart (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | .num ym :: .num mn :: given => match integral? ym, integral? mn with
    | some y, some (.ofNat m) =>
      let isInRange := match M.dayLimits, given with
        | some (years, months), [.num year, .num month, _] => isUpTo years year && isUpTo months month
        | _, _ => true
      match isInRange with
      | false => pure empty σ
      | true =>
        let t := M.numOf (.int (Calendar.monthStart y m * Calendar.msPerDay))
        match integral? t with
        | some n => match decide (n = Calendar.monthStart y m * Calendar.msPerDay) with
          | true => pure (.num t) σ
          -- The day is so far away that no Number is its time.
          | false => pure empty σ
        | none => pure empty σ
    | _, _ => badArgs σ
  | _ => badArgs σ

/-- A Record of the date and time that a String describes, or *NaN*. Lowering goes on from there: a local time takes the
operation UTC. -/
def parseDate (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.str s] =>
    let found := match Calendar.parse (M.strUnits s) with
      | some d => some (some d)
      | none => M.otherDate s
    match found with
    | none => .fail (.unsupported n%"other date formats") σ
    | some none => pure (.num M.numNaN) σ
    | some (some d) =>
      let (time, isLocal) := match d.offset with
        | some o => (d.time - o, false)
        | none => (d.time, true)
      match M.alloc σ n%"date" [(n%"Time", number time), (n%"IsLocal", .bool isLocal)] with
      | (r, σ) => .ok (.record r) σ
  | _ => badArgs σ

def dateTimeString (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.num t] => match integral? t with
    | some t => pure (.str (M.strOfUnits (Calendar.format t))) σ
    | none => badArgs σ
  | _ => badArgs σ

/-- Whether the year of a time has four digits, or six with a sign. -/
def hasDateTimeString (t : M.Number) : Bool :=
  match integral? t with
  | some t => Nat.ble (Calendar.yearOfDay (Int.fdiv t Calendar.msPerDay)).natAbs 999999
  | none => false

/-- An implementation with other zones than UTC says what it writes for the one of the environment. -/
def timeZoneName (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [] => match M.implementation n%"timeZoneName" [] σ with
    | some (.ok (v, σ)) => .ok v σ
    | some (.error what) => .fail (.unsupported what) σ
    | none => pure (.str (M.strLit M.utcName)) σ
  | _ => badArgs σ

end Ecma.Machine.Prim
