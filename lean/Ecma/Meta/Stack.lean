import Lean
import Std.Data.HashSet

/-!
# The `stack_grows_only_in` command

`stack_grows_only_in f g from run within Ecma EcmaEngine` goes through the compiled code that `run` reaches. It fails when a function of these
libraries calls itself, also through others, in another place than at its very end, and is neither `f` nor `g`. Such a function takes a stack frame
for each time, so the stack grows with what it goes through. That is right where this is an expression, a tree of the source text or an algorithm. For
a List or a String of a program it is not: these can have millions of elements (spec 011 FR17). Nothing else says so, since the program works until
its stack ends.

A name can be a namespace, for all functions in it. It fails too when there is no such function under a name, so the names are what there is.
-/

namespace Ecma.Meta

open Lean Elab Command IR

/-- What a function calls, and whether that is the last thing that it does; and what it only names, for a call later. -/
def callsOf (body : FnBody) : List (Lean.Name × Bool) := Id.run do
  let mut found := []
  let mut todo := [body]
  while !todo.isEmpty do
    let b := todo.head!
    todo := todo.tail!
    match b with
    | .vdecl x _ e rest =>
      match e with
      | .fap f _ => found := (f, match rest with | .ret (.var y) => x == y | _ => false) :: found
      | .pap f _ => found := (f, false) :: found
      | _ => pure ()
      todo := rest :: todo
    | .jdecl _ _ v rest => todo := v :: rest :: todo
    | .set _ _ _ rest | .setTag _ _ rest | .uset _ _ _ rest | .sset _ _ _ _ _ rest | .inc _ _ _ _ rest | .dec _ _ _ _ rest | .del _ rest =>
      todo := rest :: todo
    | .case _ _ _ alts => todo := (alts.toList.map fun | .ctor _ b => b | .default b => b) ++ todo
    | _ => pure ()
  return found

/-- The function that a compiled one was made of. The compiler makes several of one, with suffixes of its own, and one with `_at_` for the function that
it was made for: `List.foldl._at_.f.spec_0` is a part of `f`. -/
def sourceOf (f : Lean.Name) : Lean.Name :=
  let isMade (c : Lean.Name) := ["_redArg", "_boxed", "_at_"].contains c.toString || c.toString.startsWith "_lam" || c.toString.startsWith "spec_"
  let parts := (privateToUserName f).components
  let parts := match parts.span (·.toString != "_at_") with
    | (parts, []) => parts
    | (_, _ :: later) => later
  (parts.takeWhile (!isMade ·)).foldl (fun n c => match c with | .str _ s => .str n s | .num _ k => .num n k | .anonymous => n) .anonymous

/-- The functions of these libraries that some reach, and that call themselves otherwise than at their end. -/
def growing (env : Environment) (roots libraries : List Lean.Name) : NameSet := Id.run do
  let mut calls : Std.HashMap Lean.Name (List (Lean.Name × Bool)) := {}
  for i in [0:env.header.moduleNames.size] do
    unless libraries.contains (env.header.moduleNames[i]!).getRoot do continue
    for d in declMapExt.getModuleEntries env i do
      if let .fdecl f _ _ b _ := d then calls := calls.insert f (callsOf b)
  -- the functions of this module
  for d in getDecls env do
    if let .fdecl f _ _ b _ := d then calls := calls.insert f (callsOf b)
  -- all that they reach, each behind everything that it reaches and that was not there yet; and who calls it
  let mut reached : Std.HashSet Lean.Name := {}
  let mut callers : Std.HashMap Lean.Name (List Lean.Name) := {}
  let mut order : List Lean.Name := []
  let mut todo := roots.map (·, false)
  while !todo.isEmpty do
    let (f, isDone) := todo.head!
    todo := todo.tail!
    if isDone then
      order := f :: order
      continue
    if reached.contains f then continue
    reached := reached.insert f
    let own := ((calls.getD f []).map (·.1)).filter calls.contains
    for g in own do callers := callers.insert g (f :: callers.getD g [])
    todo := own.map (·, false) ++ (f, true) :: todo
  -- The functions that call each other in a ring, a number for each ring: backwards from the first one in this order, only what the rings before it do not have. Within a ring there is a way from
  -- each to each, so where one call in it is not at the end, all of it calls itself so, and no call from one ring to another is on a way back.
  let mut ring : Std.HashMap Lean.Name Nat := {}
  for f in order do
    let mut next := [f]
    let own := ring.size
    while !next.isEmpty do
      let g := next.head!
      next := next.tail!
      if ring.contains g then continue
      ring := ring.insert g own
      next := callers.getD g [] ++ next
  let mut growing : Std.HashSet Nat := {}
  for (f, own) in ring do
    if (calls.getD f []).any fun (g, isLast) => !isLast && ring[g]? == some own then growing := growing.insert own
  let mut found : NameSet := {}
  for (f, own) in ring do
    if growing.contains own then found := found.insert (sourceOf f)
  return found

elab "stack_grows_only_in " named:ident* " from " roots:ident* " within " libraries:ident* : command => do
  let env ← getEnv
  let roots := roots.toList.map (·.getId)
  if let some f := roots.find? fun f => (findEnvDecl env f).isNone then throwError "there is no compiled function `{f}`"
  let found := (growing env roots (libraries.toList.map (·.getId))).toList
  let named := named.toList.map (·.getId)
  let more := found.filter fun f => !named.any (·.isPrefixOf f)
  let less := named.filter fun n => !found.any n.isPrefixOf
  unless more.isEmpty do
    logError m!"the stack grows with what these go through (a loop with a `@[csimp]` theorem doesn't have that, or they are named here): {more}"
  unless less.isEmpty do
    logError m!"these are named, and the stack does not grow in them: {less}"

end Ecma.Meta
