import Codecs.Notation.Link

/-!
# What is read of a stream

A program that also shows every syntax element that it reads, with its value: for whoever looks into the headers of a stream, or compares them with those that
another program prints.
-/

namespace Codecs.Notation

/-- The indices of an element, from the left to the right. -/
def Expr.indices : Expr → List Expr
  | .at a i => a.indices ++ [i]
  | _ => []

/-- Whether looking at an expression again changes nothing. -/
def Expr.isStill : Expr → Bool
  | .after .. | .call .. | .set .. => false
  | .at a b | .between _ a b => a.isStill && b.isStill
  | .paren a | .before _ a => a.isStill
  | .choice a b c => a.isStill && b.isStill && c.isStill
  | _ => true

mutual
/-- A statement that shows what it reads: the number of the element among all names, its indices and its value. One whose index counts on is not shown. -/
def Stmt.traced : Stmt → StateM (Array String) Stmt
  | .read e how => do
    let names ← get
    let some name := e.base? | return .read e how
    if !e.isStill then return .read e how
    set (names.push name)
    return .block [.read e how, .step (.call "show" (.num names.size :: e.indices ++ [e]))]
  | .block all => return .block (← Stmt.tracedAll all)
  | .branch c yes no => return .branch c (← yes.traced) (← no.traced)
  | .whileLoop c body => return .whileLoop c (← body.traced)
  | .doLoop body c => return .doLoop (← body.traced) c
  | .forLoop first c next body => return .forLoop first c next (← body.traced)
  | .said place all => return .said place (← Stmt.tracedAll all)
  | other => return other
def Stmt.tracedAll : List Stmt → StateM (Array String) (List Stmt)
  | [] => return []
  | one :: rest => return (← one.traced) :: (← Stmt.tracedAll rest)
end

/-- The program with that, and the names by their numbers. -/
def Program.traced (p : Program) : Program × Array String :=
  let (routines, names) := (p.routines.mapM (m := StateM (Array String)) fun r => do
    return { r with function := { r.function with body := ← Stmt.tracedAll r.function.body } }).run #[]
  ({ p with routines }, names)

/-- What was shown, as elements with their values. -/
def elements (names : Array String) (s : State) : List (String × Int) := s.shown.toList.filterMap fun (numbers, _) => match numbers with
  | number :: rest => do
    let value ← rest.getLast?
    return ((rest.dropLast.foldl (init := names.getD number.toNat "") fun out i => s!"{out}[{i}]"), value)
  | [] => none

end Codecs.Notation
