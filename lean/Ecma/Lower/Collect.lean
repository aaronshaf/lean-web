import Ecma.Machine.Code

/-!
# The locals of an algorithm

An algorithm's locals are its parameters and the aliases its steps declare. "Once declared, an alias may be
referenced in any subsequent steps" (§5.2), wherever it was declared, so one name is one local. The Parse
Node of a syntax-directed operation and the children its steps refer to are locals too, and so are the *this*
value and NewTarget of a built-in function.
-/

namespace Ecma.Lower

open Notation

/-- What a local holds. -/
inductive Local where
  /-- An alias or a parameter. -/
  | alias (x : Name)
  /-- "this |X|": the Parse Node a syntax-directed operation is applied to. -/
  | node
  /-- "the second |X|": occurrence `n`, from 0, of a nonterminal among its children. -/
  | child (nt : Name) (n : Nat)
  /-- The *this* value of a built-in function. -/
  | this
  /-- NewTarget. -/
  | newTarget
  /-- "the List of arguments that was passed to this function by [[Call]] or [[Construct]]" (§15.7.14). -/
  | arguments
  /-- What was passed for the parameter `x` of a built-in function, if anything: a missing argument is
  *undefined*, but it is also "not present" (§18). -/
  | passed (x : Name)
deriving DecidableEq, Repr, Inhabited

/-- Whether two locals are the same. -/
def Local.same : Local → Local → Bool
  | .alias x, .alias y => Nat.beq x y
  | .node, .node => true
  | .child nt n, .child nt' n' => Nat.beq nt nt' && Nat.beq n n'
  | .this, .this => true
  | .newTarget, .newTarget => true
  | .arguments, .arguments => true
  | .passed x, .passed y => Nat.beq x y
  | _, _ => false

/-- The position of a local, counted from `i`. -/
def position? (x : Local) : List Local → (i : Nat) → Option Nat
  | [], _ => none
  | y :: ys, i => match x.same y with
    | true => some i
    | false => position? x ys (i + 1)

/-- Adds the locals of `xs` that are not in `acc` yet, at its end. -/
def union (acc : List Local) : List Local → List Local
  | [] => acc
  | x :: xs => match acc.any x.same with
    | true => union acc xs
    | false => union (acc ++ [x]) xs

/-! ## What an algorithm refers to

`expr`, `cond` and `steps` give the locals in the order they appear. The steps of an Abstract Closure have
aliases of their own: of them, only what lies outside every closure counts (`outer`), the children and other
locals that are not aliases. -/

/-- The locals that are not aliases. -/
def outer : List Local → List Local
  | [] => []
  | .alias _ :: xs => outer xs
  | x :: xs => x :: outer xs

mutual
def expr : Expr → List Local
  | .var _ | .lit _ => []
  | .thisValue => [.this]
  | .newTarget => [.newTarget]
  | .thisNode => [.node]
  | .child nt n => [.child nt n]
  | .list items => exprs items
  | .record _ _ values => exprs values
  | .field e _ => expr e
  | .index e i => expr e ++ expr i
  | .call _ args => exprs args
  | .method r _ args => expr r ++ exprs args
  | .internalMethod o _ args => expr o ++ exprs args
  | .apply f args => expr f ++ exprs args
  | .sdo _ n args => expr n ++ exprs args
  | .prim p args => match p with
    | .passedArguments => [.arguments]
    | _ => exprs args
  | .find x xs c => .alias x :: expr xs ++ cond c
  | .returnIfAbrupt e => expr e
  | .mustBeNormal e => expr e
  | .closure _ _ _ body => outer (steps body)
def exprs : List Expr → List Local
  | [] => []
  | e :: es => expr e ++ exprs es
def cond : Cond → List Local
  | .is a b => expr a ++ expr b
  | .isOneOf a bs => expr a ++ exprs bs
  | .isA a _ => expr a
  | .compare _ a b => expr a ++ expr b
  | .not c => cond c
  | .and cs => conds cs
  | .or cs => conds cs
  | .implies c d => cond c ++ cond d
  | .isPresent (.var x) => [.passed x]
  | .isPresent e => expr e
  | .hasField e _ => expr e
  | .hasSlot e _ => expr e
  | .hasInternalMethod e _ => expr e
  | .contains xs x => expr xs ++ expr x
  | .exists_ x xs c => .alias x :: expr xs ++ cond c
  | .forall_ x xs c => .alias x :: expr xs ++ cond c
  | .existsOne x xs c => .alias x :: expr xs ++ cond c
  | .isInstanceOf n _ => expr n
  | .pred _ args => exprs args
def conds : List Cond → List Local
  | [] => []
  | c :: cs => cond c ++ conds cs
def step : Step → List Local
  | .let_ _ x e => .alias x :: expr e
  | .lets _ xs e => xs.map .alias ++ expr e
  | .set _ t e => expr t ++ expr e
  | .if_ _ c yes no => cond c ++ steps yes ++ steps no
  | .while_ _ c body => cond c ++ steps body
  | .until_ _ c body => cond c ++ steps body
  | .repeat_ _ body => steps body
  | .forEach _ x xs body => .alias x :: expr xs ++ steps body
  | .return_ _ e => expr e
  | .throw_ _ _ => []
  | .assert _ c => cond c
  | .perform _ e => expr e
  | .act _ _ args => exprs args
  | .break_ _ | .continue_ _ | .claim _ | .note _ => []
def steps : List Step → List Local
  | [] => []
  | s :: ss => step s ++ steps ss
end

/-- The children among some locals: the arguments a rule passes to the algorithm. -/
def children : List Local → List (Name × Nat)
  | [] => []
  | .child nt n :: xs => (nt, n) :: children xs
  | _ :: xs => children xs

end Ecma.Lower
