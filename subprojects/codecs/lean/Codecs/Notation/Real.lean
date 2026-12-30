import Codecs.Notation.Program
import Init.Data.Rat.Lemmas

/-!
# The notation with fractions

The model of a decoder calculates with times, which are quotients (AV1, Annex E): `÷` is the division that is not cut to a whole number (§4.2). Its functions and
formulas are run here with exact fractions, by their names, for they are few and run once for a frame. What nobody wrote is `none`, and a run ends where it is asked.
-/

namespace Codecs.Notation.Real

/-- What a run has: each variable, or place of an array, by its name and its indices. -/
structure Store where
  all : List ((String × List Int) × Rat) := []
  /-- What the functions said that a stream does wrong, and the times when frames were decoded or shown, in their order. -/
  said : List String := []
deriving Inhabited

namespace Store

def get? (s : Store) (name : String) (place : List Int := []) : Option Rat := s.all.lookup (name, place)

def set (s : Store) (name : String) (place : List Int) (value : Rat) : Store :=
  { s with all := ((name, place), value) :: s.all.filter fun own => own.1 != (name, place) }

/-- Many at once. -/
def put (s : Store) (all : List (String × Rat)) : Store := all.foldl (init := s) fun s (name, value) => s.set name [] value

end Store

/-- How a run goes on. -/
inductive Next where
  | on
  | left
  | given (value : Option Rat)
  /-- Something is asked that is not there, or that this has no meaning for. -/
  | stopped (why : String)
deriving Inhabited

/-- A run keeps what it has where it ends. -/
abbrev Run := EStateM String Store

/-- What a run has beside its own functions: `read_frame_header` and what depends on it. -/
abbrev Others := String → List Rat → Option (Run Rat)

def truth (b : Bool) : Rat := if b then 1 else 0

/-- A whole number, for places and bits. -/
def whole (a : Rat) : Run Int := if a.den = 1 then pure a.num else throw s!"{a.num}/{a.den} is no whole number"

/-- The marks between two numbers (§4.2 to §4.5). -/
def between (mark : Between) (a b : Rat) : Run Rat := do
  let ints (f : Int → Int → Int) : Run Rat := return f (← whole a) (← whole b)
  match mark with
  | .times => return a * b
  | .real => if b = 0 then throw "a quotient by zero" else return a / b
  | .over => if b = 0 then throw "a quotient by zero" else ints Int.tdiv
  | .mod => if b = 0 then throw "a quotient by zero" else ints Int.tmod
  | .plus => return a + b
  | .minus => return a - b
  | .left => ints fun a b => a * 2 ^ b.toNat
  | .right => ints fun a b => a / 2 ^ b.toNat
  | .lt => return truth (a < b)
  | .le => return truth (a ≤ b)
  | .gt => return truth (a > b)
  | .ge => return truth (a ≥ b)
  | .eq => return truth (a == b)
  | .ne => return truth (a != b)
  | .bitAnd => ints fun a b => ((a.toNat &&& b.toNat : Nat) : Int)
  | .bitOr => ints fun a b => ((a.toNat ||| b.toNat : Nat) : Int)
  | .bitXor => ints fun a b => ((a.toNat ^^^ b.toNat : Nat) : Int)
  | .and => return truth (a != 0 && b != 0)
  | .or => return truth (a != 0 || b != 0)

def assign (mark : Assign) (old new : Rat) : Run Rat := match mark with
  | .is => pure new
  | .plus => pure (old + new)
  | .minus => pure (old - new)
  | .times => pure (old * new)
  | _ => throw "an assignment that no model has"

/-- The numbers of a program that have names, and its functions. -/
structure Program where
  constants : List (String × Rat)
  functions : List Function
  others : Others := fun _ _ => none

/-- How often a loop turns at most, and how deep functions call each other: more than any stream needs. -/
def turns : Nat := 100000

mutual
/-- What an expression is. `depth` is how much deeper it can go: each level of an expression, a statement and a function takes one. -/
def eval (p : Program) : (depth : Nat) → Expr → Run Rat
  | 0, _ => throw "too deep"
  | depth + 1, e => match e with
    | .num n => return n
    | .decimal digits places => return (digits : Rat) / (10 ^ places : Nat)
    | .paren e => eval p depth e
    | .name x => do
      if let some value := (← get).get? x then return value
      if let some value := p.constants.lookup x then return value
      throw s!"nobody wrote {x}"
    | .at .. => do
      let (x, place) ← place p depth e
      match (← get).get? x place with
      | some value => return value
      | none => throw s!"nobody wrote {x} at {place}"
    | .before .minus e => return - (← eval p depth e)
    | .before .not e => return truth ((← eval p depth e) == 0)
    | .before .flip _ => throw "bits that are turned"
    | .between .and a b => do if (← eval p depth a) == 0 then return 0 else return truth ((← eval p depth b) != 0)
    | .between .or a b => do if (← eval p depth a) != 0 then return 1 else return truth ((← eval p depth b) != 0)
    | .between mark a b => do between mark (← eval p depth a) (← eval p depth b)
    | .choice c a b => do if (← eval p depth c) != 0 then eval p depth a else eval p depth b
    | .after e up => do
      let (x, at_) ← place p depth e
      let some old := (← get).get? x at_ | throw s!"nobody wrote {x}"
      modify (·.set x at_ (if up then old + 1 else old - 1))
      return old
    | .set to e => do
      let value ← eval p depth e
      let (x, at_) ← place p depth to
      modify (·.set x at_ value)
      return value
    | .call f all => do
      -- An error of the model is known by its name (§E.5.2).
      if let ("bitstream_non_conformant", [.name why]) := (f, all) then
        modify fun s => { s with said := why :: s.said }
        return 0
      let given ← evalAll p depth all
      match f, given with
      | "ceil", [a] => return a.ceil
      | "floor", [a] => return a.floor
      | "Max", [a, b] | "max", [a, b] => return if a ≥ b then a else b
      | "Min", [a, b] => return if a ≤ b then a else b
      | _, _ => call p depth f given
    | .list _ | .there _ | .every _ => throw "a list, or words, in a formula"
def evalAll (p : Program) : (depth : Nat) → List Expr → Run (List Rat)
  | 0, _ => throw "too deep"
  | _, [] => return []
  | depth + 1, e :: all => return (← eval p depth e) :: (← evalAll p depth all)
def place (p : Program) : (depth : Nat) → Expr → Run (String × List Int)
  | 0, _ => throw "too deep"
  | depth + 1, e => match e with
    | .name x => return (x, [])
    | .at a i => do
      let (x, at_) ← place p depth a
      return (x, at_ ++ [← whole (← eval p depth i)])
    | _ => throw "a value in the place of a variable"
/-- A function by its name, with its arguments. Its parameters hide what has their names, and are gone behind it. -/
def call (p : Program) : (depth : Nat) → (f : String) → List Rat → Run Rat
  | 0, _, _ => throw "too deep"
  | depth + 1, f, given => match p.others f given with
    | some own => own
    | none => match p.functions.find? (·.name == f) with
      | none => throw s!"there is no {f}"
      | some own => do
        let hidden := (← get).all.filter fun one => own.parameters.contains one.1.1 && one.1.2.isEmpty
        modify (·.put (own.parameters.zip given))
        let next ← steps p depth own.body
        modify fun s => { s with all := hidden ++ s.all.filter fun one => !(own.parameters.contains one.1.1 && one.1.2.isEmpty) }
        match next with
        | .given (some value) => return value
        | .stopped why => throw why
        | _ => return 0
def step (p : Program) : (depth : Nat) → Stmt → Run Next
  | 0, _ => throw "too deep"
  | depth + 1, one => match one with
    | .skip => return .on
    | .step e => do
      let _ ← eval p depth e
      return .on
    | .assign to mark e => do
      let value ← eval p depth e
      let (x, at_) ← place p depth to
      let value ← if mark = .is then pure value else do
        let some old := (← get).get? x at_ | throw s!"nobody wrote {x}"
        assign mark old value
      modify (·.set x at_ value)
      return .on
    | .block all | .said _ all => steps p depth all
    | .branch c yes no => do if (← eval p depth c) != 0 then step p depth yes else step p depth no
    | .whileLoop c body => loop p depth c .skip body
    | .doLoop body c => do
      match ← step p depth body with
      | .on => loop p depth c .skip body
      | .left => return .on
      | other => return other
    | .forLoop first c more body => do
      let _ ← step p depth first
      loop p depth c more body
    | .give none => return .given none
    | .give (some e) => return .given (some (← eval p depth e))
    | .leave => return .left
    | _ => throw "a statement that no model has"
def steps (p : Program) : (depth : Nat) → List Stmt → Run Next
  | 0, _ => throw "too deep"
  | _, [] => return .on
  | depth + 1, one :: all => do
    match ← step p depth one with
    | .on => steps p depth all
    | other => return other
/-- A loop: each turn takes one from the depth, for that is what ends it. -/
def loop (p : Program) : (depth : Nat) → (c : Expr) → (more body : Stmt) → Run Next
  | 0, _, _, _ => throw "a loop that does not end"
  | depth + 1, c, more, body => do
    if (← eval p depth c) == 0 then return .on
    match ← step p depth body with
    | .on =>
      let _ ← step p depth more
      loop p depth c more body
    | .left => return .on
    | other => return other
end

/-- Run a function from this state: what it leaves, or why it does not go on. -/
def Program.run (p : Program) (name : String) (s : Store := {}) (all : List Rat := []) : Except String (Rat × Store) := match (call p turns name all).run s with
  | .ok value s => .ok (value, s)
  | .error why _ => .error why

/-- What a function without arguments leaves, also where it does not go on, and then why. -/
def Program.reached (p : Program) (name : String) (s : Store) : Store × Option String := match (call p turns name []).run s with
  | .ok _ s => (s, none)
  | .error why s => (s, some why)

/-- Do some steps. -/
def Program.does (p : Program) (all : List Stmt) (s : Store) : Except String (Next × Store) := match (steps p turns all).run s with
  | .ok next s => .ok (next, s)
  | .error why _ => .error why

end Codecs.Notation.Real
