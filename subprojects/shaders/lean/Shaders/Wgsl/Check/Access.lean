import Shaders.Wgsl.Term

/-!
# Which memory a function uses

The parts of a function's statements, the variable or the parameter that an expression gets its memory from (WGSL §11.4.1.1), what a function reads and
writes, and calls that could reach the same memory in two ways (§11.4.1.2).
-/

namespace Shaders.Wgsl

mutual
/-- An expression and all in it. -/
def Term.parts (t : Term) : List Term := t :: match t with
  | .constant _ _ | .override _ _ | .variable _ _ | .value _ _ => []
  | .load a _ | .convert a _ | .unary _ a _ | .component a _ _ | .swizzle a _ _ | .member a _ _ | .address a _ | .content a _ => a.parts
  | .binary _ a b _ | .index a b _ => a.parts ++ b.parts
  | .call _ _ arguments _ => partsOfAll arguments

def partsOfAll : List Term → List Term
  | [] => []
  | t :: rest => t.parts ++ partsOfAll rest
end

/-- The expressions that a statement itself has. -/
def Command.terms : Command → List Term
  | .declare _ _ e | .«return» e => e.toList
  | .bind _ e | .phony e | .call e => [e]
  | .assign a b | .update a _ b _ => [a, b]
  | .«if» e _ _ | .switch e _ => [e]
  | .loop _ _ e => e.toList
  | _ => []

mutual
/-- A statement and all in it. -/
def Command.parts (c : Command) : List Command := c :: match c with
  | .«if» _ yes no => commandsOf yes ++ commandsOf no
  | .switch _ cases => commandsOfCases cases
  | .loop body continuing _ => commandsOf body ++ commandsOf continuing
  | .block body => commandsOf body
  | _ => []

def commandsOf : List Command → List Command
  | [] => []
  | c :: rest => c.parts ++ commandsOf rest

def commandsOfCases : List Case → List Command
  | [] => []
  | .mk _ body :: rest => commandsOf body ++ commandsOfCases rest
end

/-- All expressions of a function. -/
def Routine.terms (f : Routine) : List Term := partsOfAll ((commandsOf f.body).flatMap Command.terms)

/-! ## Root identifiers (§11.4.1.1) -/

/-- “each memory view has a particular root identifier, which names the variable or formal parameter that first provides access to that memory in that
function.” -/
inductive RootIdentifier where
  | variable (is : VariableId)
  | parameter (number : Nat)
deriving DecidableEq, Repr

/-- “the root identifier is the originating variable or formal parameter of pointer type found as follows”. `names` has the root of each let-declaration of
the function; a number that is not among them is that of a parameter. -/
def Term.root (names : List (Nat × Option RootIdentifier)) : Term → Option RootIdentifier
  | .variable is _ => some (.variable is)
  | .value n (.ptr _ _ _) => match names.lookup n with
    | some root => root
    | none => some (.parameter n)
  | .address e _ | .content e _ | .component e _ _ | .swizzle e _ _ | .member e _ _ | .index e _ _ => e.root names
  | .call _ (.builtin name _) (p :: _) _ => if name = "bufferView" ∨ name = "bufferArrayView" then p.root names else none
  | _ => none

/-- The roots of what the let-declarations of a function declare. -/
def Routine.roots (f : Routine) : List (Nat × Option RootIdentifier) :=
  (commandsOf f.body).foldl (fun names c => match c with
    | .bind n e => (n, e.root names) :: names
    | _ => names) []

/-- Whether a memory view is all of what its root identifier names. §4.1.2: “no vector, matrix, array, or structure access expressions can be applied to produce a memory view
into the root identifier when traced from the argument back through all the let-declarations.” -/
def Term.isWhole (names : List (Nat × Bool)) : Term → Bool
  | .variable _ _ => true
  | .value n _ => (names.lookup n).getD true
  | .address e _ | .content e _ => e.isWhole names
  | _ => false

/-- The first call of a function of the module that gets a pointer to a part of a variable. Where `unrestricted_pointer_parameters` is not supported, “Each argument of
pointer type to a user-defined function must have the same memory view as its root identifier.” -/
def partPassed (functions : List Routine) : Option Site := functions.findSome? fun f =>
  let names := (commandsOf f.body).foldl (fun names c => match c with
    | .bind n e => (n, e.isWhole names) :: names
    | _ => names) []
  let isPart (e : Term) : Bool := match e.type? with
    | some (.ptr _ _ _) => !e.isWhole names
    | _ => false
  f.terms.findSome? fun
    | .call site (.function _) arguments _ => if arguments.any isPart then some site else none
    | _ => none

/-! ## Reading and writing (§11.4.1.2, §14.5.1) -/

/-- “For each function the analysis records the following sets”. -/
structure Accesses where
  reads : List RootIdentifier := []
  writes : List RootIdentifier := []
deriving Repr, Inhabited

/-- What a built-in function does with the memory of a pointer. §14.5.1: “A read access occurs when an invocation executes one of the following: […] Any
atomic built-in function except atomicStore; A workgroupUniformLoad built-in function”, “A write access occurs when an invocation executes one of the
following: […] Any atomic built-in function except atomicLoad”. The two of §17.8.6 read and write as well. -/
def builtinAccess (name : String) : Bool × Bool :=
  if name.startsWith "atomic" then (name ≠ "atomicStore", name ≠ "atomicLoad") else (name = "workgroupUniformLoad", false)

/-- What a function reads and writes, from what the functions do that it calls. -/
def Routine.accesses (f : Routine) (others : List (String × Accesses)) : Accesses :=
  let names := f.roots
  let of (e : Term) : List RootIdentifier := (e.root names).toList
  let ofTerm : Term → Accesses
    | .load e _ => { reads := of e }
    | .call _ (.builtin name _) (p :: _) _ => match p.type? with
      | some (.ptr _ _ _) =>
        let (reads, writes) := builtinAccess name
        { reads := if reads then of p else [], writes := if writes then of p else [] }
      | _ => {}
    | .call _ (.function name) arguments _ => match others.lookup name with
      | none => {}
      | some a =>
        let here : RootIdentifier → List RootIdentifier
          | .parameter i => (arguments[i]?.map of).getD []
          | root => [root]
        { reads := a.reads.flatMap here, writes := a.writes.flatMap here }
    | _ => {}
  let ofCommand : Command → Accesses
    | .assign a _ => match a.type? with
      -- “A swizzle assignment statement (for the left-hand side expression)” reads and writes.
      | some (.swizzle ..) => { reads := of a, writes := of a }
      | _ => { writes := of a }
    | .update a _ _ _ => { reads := of a, writes := of a }
    | _ => {}
  let all := f.terms.map ofTerm ++ (commandsOf f.body).map ofCommand
  let isShared : RootIdentifier → Bool
    | .variable (.«local» _) => false
    | _ => true
  { reads := (all.flatMap (·.reads)).eraseDups.filter isShared, writes := (all.flatMap (·.writes)).eraseDups.filter isShared }

/-- “At each call site of a function, it is a shader-creation error if any of the following occur”. -/
def isAliased (names : List (Nat × Option RootIdentifier)) (callee : Accesses) (arguments : List Term) : Bool :=
  let pointers := arguments.zipIdx.filterMap fun (e, i) => match e.type? with
    | some (.ptr _ _ _) => (e.root names).map (i, ·)
    | _ => none
  let isWritten (i : Nat) : Bool := callee.writes.contains (.parameter i)
  let isRead (i : Nat) : Bool := callee.reads.contains (.parameter i)
  -- “Two arguments of pointer type have the same root identifier and either corresponding parameter is in the written parameter set.”
  (pointers.any fun (i, a) => pointers.any fun (j, b) => i < j && a = b && (isWritten i || isWritten j)) ||
  -- “An argument of pointer type whose root identifier is a module-scope variable where” one of the two is written, and the other is read or written.
  pointers.any fun (i, a) => match a with
    | .variable (.global _) =>
      isWritten i && (callee.reads.contains a || callee.writes.contains a) || isRead i && callee.writes.contains a
    | _ => false

/-- The accesses of all functions, of which each comes after those that it calls; and the first call where memory is aliased. -/
def accessesOf (functions : List Routine) : List (String × Accesses) × Option (Site × String) :=
  functions.foldl (init := ([], none)) fun (all, found) f =>
    let names := f.roots
    let bad := f.terms.findSome? fun
      | .call site (.function name) arguments _ => match all.lookup name with
        | some a => if isAliased names a arguments then some (site, name) else none
        | none => none
      | _ => none
    ((f.name, f.accesses all) :: all, found.or bad)

end Shaders.Wgsl
