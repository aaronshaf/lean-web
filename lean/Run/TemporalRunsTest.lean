import Ecma.Gen.Es2026.AnnexB.Next.Later.Program
import EcmaEngine.CalendarsTest
import EcmaEngine.Everywhere
import EcmaEngine.PrimTest
import EcmaEngine.StepsTest
import EcmaParse.Es2026.AnnexB.Next.Later.Parser

/-!
# Temporal in the kernel

How the tests of Temporal run its steps, and those of the proposal "Intl era and monthCode": the program with the texts that came after ES2026, and what
comes of an expression with the operations that it calls. The tests are in several modules, so that they are checked side by side. -/

namespace Run.TemporalTest

open Ecma Ecma.Notation Machine EcmaEngine Everywhere EcmaEngine.Test EcmaEngine.StepsTest

/-- The program with Temporal. -/
def later : Notation.Program := Ecma.Gen.Es2026.AnnexB.Next.Later.program

/-- The names of the functions that a list of steps calls. -/
def callsIn : Look Name := { expr := fun | .call f _ => [f] | _ => [] }

/-! ## Runs -/

/-- An algorithm of the program with everything that it calls. -/
def withCalled : (fuel : Nat) → List Name → List (Name × Alg) → List (Name × Alg)
  | 0, _, done => done
  | _, [], done => done
  | fuel + 1, x :: xs, done => match done.any (·.1 == x), later.algs.find? x with
    | false, some a => withCalled fuel (found callsIn a ++ xs) ((x, a) :: done)
    | _, _ => withCalled fuel xs done

/-- A host that has what an implementation answers, and nothing else. -/
def onlyAnswers : HostOps (model .test262) where
  State := Unit
  Choice := Empty
  op := fun alg args _ σ s => match (model .test262).implementation alg args σ with
    | some (.ok (v, σ)) => .value v σ s
    | _ => .stop (.unsupported alg)

/-- What comes of an expression, after some steps, with the operations of the program that these need. -/
def valueOf (steps : List Notation.Step) (e : Expr) : Option (Value (model .test262) × (model .test262).Store) :=
  let main := alg n%"Main" [] (steps ++ [.return_ 0xFFFF e])
  let P := lower { algs := .ofEntries (withCalled 400 (found callsIn main) [(main.id, main)]), tables := later.tables } PrimTest.parser
  match start P onlyAnswers n%"Main" [] () with
  | .error _ => none
  | .ok c => match run 100000 P onlyAnswers c [] with
    | .done v c _ => some (v, c.store)
    | _ => none

/-- An integer, a String, and an enum that come of an expression. -/
def integerOf (e : Expr) (steps : List Notation.Step := []) : Option Int := (valueOf steps e).bind fun | (.math (.int n), _) => some n | _ => none
def unitsOf (e : Expr) : Option (List Nat) := (valueOf [] e).bind fun | (.str s, _) => some ((model .test262).strUnits s) | _ => none
def enumOf (e : Expr) : Option Name := (valueOf [] e).bind fun | (.enum x, _) => some x | _ => none
def boolOf (e : Expr) : Option Bool := (valueOf [] e).bind fun | (.bool b, _) => some b | _ => none

def enum (x : Name) : Expr := .lit (.enum x)
def math (n : Int) (d : Nat := 1) : Expr := .lit (.math n d)

/-! ## The program -/

/-- The calendars that an implementation has here. -/
def calendars : List (List Nat) := match (later.algs.find? n%"AvailableCalendars").map stepsOf with
  | some [.return_ _ (.list es)] => es.map fun | .lit (.string s) => s.units | _ => []
  | _ => []

/-- What the parser with Temporal says of a text: whether it is one of a goal symbol. -/
def isText (goal : Name) (args : Nat) (s : List Nat) : Bool := EcmaParse.Es2026.AnnexB.Next.Later.edition.parse goal args false s matches .ok _

/-- Whether it says that it is none. -/
def isNone (goal : Name) (args : Nat) (s : List Nat) : Bool :=
    EcmaParse.Es2026.AnnexB.Next.Later.edition.parse goal args false s matches .error (.syntaxError _)

/-- The enums that a type has. -/
def enumsOf : Ty → List Name
  | .lit (.enum x) => [x]
  | .either ts => all ts
  | _ => []
where all : List Ty → List Name
  | [] => []
  | t :: ts => enumsOf t ++ all ts

/-- The first column of a table, as enums. -/
def column (table : Name) : List Name := ((later.tables.find? table).getD []).filterMap fun | (.enum x, _) => some x | _ => none

/-- The type of a parameter of an operation. -/
def typeOf (id x : Name) : Ty :=
    (((later.algs.find? id).map (·.params)).getD []).findSome? (fun p => if p.name == x then some p.type else none) |>.getD .any

end Run.TemporalTest
