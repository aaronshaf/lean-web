import Ecma.Gen.Es2026.AnnexB.Program
import EcmaEngine.Everywhere

/-!
# Aliases are declared before they are used

"Once declared, an alias may be referenced in any subsequent steps and must not be referenced from steps prior to the alias's declaration."
(§5.2). The kernel looks through every step of ES2026: what an expression names is a parameter, or a step before it declares it, or the words
around it do, as "for each element _x_ of _xs_" and "if _xs_ contains an element _x_ such that" declare theirs. An Abstract Closure uses its
parameters, what it captures and what its own steps declare (§6.2.8), and what it captures has been declared where it is created.
-/

namespace EcmaEngine.AliasTest

open Ecma Ecma.Notation Everywhere

/-- What was declared before `x` was a name for each item, once it is none any more. -/
def without (x : Name) (before after : List Name) : List Name :=
  match before.contains x with
  | true => after
  | false => after.filter (!Nat.beq x ·)

/-- The aliases that a condition names for the steps under it, when it holds: "If _xs_ contains an element _x_ such that …, then". -/
def named : Cond → List Name
  | .exists_ x _ _ => [x]
  | .and cs => cs.flatMap fun | .exists_ x _ _ => [x] | _ => []
  | _ => []

mutual
/-- Whether an expression only uses the aliases in `k`. -/
def expr (k : List Name) : Expr → Bool
  | .var x => k.contains x
  | .lit _ | .thisValue | .newTarget | .thisNode | .child _ _ => true
  | .list es | .record _ _ es | .call _ es | .prim _ es => exprs k es
  | .field e _ | .returnIfAbrupt e | .mustBeNormal e => expr k e
  | .index e i => expr k e && expr k i
  | .method e _ es | .internalMethod e _ es | .apply e es | .sdo _ e es => expr k e && exprs k es
  | .find x xs c => expr k xs && cond (x :: k) c
  | .closure _ ps cs body => cs.all k.contains && (steps (ps.map (·.name) ++ cs) body).isSome
def exprs (k : List Name) : List Expr → Bool
  | [] => true
  | e :: es => expr k e && exprs k es
def cond (k : List Name) : Cond → Bool
  | .is a b | .compare _ a b | .contains a b => expr k a && expr k b
  | .isOneOf a bs => expr k a && exprs k bs
  | .isA e _ | .isPresent e | .hasField e _ | .hasSlot e _ | .hasInternalMethod e _ | .isInstanceOf e _ => expr k e
  | .not c => cond k c
  | .and cs | .or cs => conds k cs
  | .implies c d => cond k c && cond k d
  | .exists_ x xs c | .forall_ x xs c | .existsOne x xs c => expr k xs && cond (x :: k) c
  | .pred _ args => exprs k args
def conds (k : List Name) : List Cond → Bool
  | [] => true
  | c :: cs => cond k c && conds k cs
/-- The aliases that are declared after a step, when it only uses those in `k`. -/
def step (k : List Name) : Step → Option (List Name)
  | .let_ _ x e => if expr k e then some (x :: k) else none
  | .lets _ xs e => if expr k e then some (xs ++ k) else none
  | .set _ to e => if expr k to && expr k e then some k else none
  | .act _ _ args => if exprs k args then some k else none
  | .perform _ e | .return_ _ e => if expr k e then some k else none
  | .if_ _ c yes no => match cond k c, steps (named c ++ k) yes with
    | true, some k' => steps ((named c).foldl (fun k' x => without x k k') k') no
    | _, _ => none
  | .while_ _ c body | .until_ _ c body => if cond k c then steps k body else none
  | .repeat_ _ body => steps k body
  | .forEach _ x xs body => match expr k xs with
    | true => (steps (x :: k) body).map (without x k)
    | false => none
  | .assert _ c => if cond k c then some k else none
  | .throw_ _ _ | .break_ _ | .continue_ _ | .claim _ | .note _ => some k
def steps (k : List Name) : List Step → Option (List Name)
  | [] => some k
  | s :: ss => match step k s with
    | some k' => steps k' ss
    | none => none
end

/-- Whether the steps of an algorithm only use its parameters and what they have declared. -/
def declares (a : Alg) : Bool :=
  match a.body with
  | .steps ss | .hostDefault ss => (steps (a.receiver.toList ++ a.params.map (·.name)) ss).isSome
  | .hostDefined | .untranscribed => true

/-- The aliases of ES2026 are. -/
theorem es2026 : ∀ a ∈ algs Ecma.Gen.Es2026.program, declares a = true := by
  refine forall_algs (of_parts declares 3 _ (by decide +kernel) ?_) (by decide +kernel)
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> · change all _ _ = true; decide +kernel

/-- So are those of ES2026 with Annex B. -/
theorem annexB : ∀ a ∈ algs Ecma.Gen.Es2026.AnnexB.program, declares a = true := by
  refine forall_algs (of_parts declares 3 _ (by decide +kernel) ?_) (by decide +kernel)
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> · change all _ _ = true; decide +kernel

/-- spec 010 FR1, FR12 (§5.2): every alias of every algorithm is declared before a step uses it, with Annex B or without. -/
theorem aliases_are_declared : (∀ a ∈ algs Ecma.Gen.Es2026.program, declares a = true) ∧
    ∀ a ∈ algs Ecma.Gen.Es2026.AnnexB.program, declares a = true :=
  ⟨es2026, annexB⟩

/-- An algorithm of the parameter _x_ with these steps. -/
def alg (body : List Notation.Step) : Alg := { id := n%"A", clause := n%"test", params := [{ name := n%"x" }], body := .steps body }

/-- spec 010 FR1, spec 005 FR13: steps that use one too early are refused: before "Let", in what "Let" gives it, after the loop or the condition that names
it, in the branch where the condition does not hold, and by a closure that does not capture it. -/
theorem uses_that_are_too_early :
    let x : Expr := .var n%"x"; let y : Expr := .var n%"y"
    let has : Cond := .exists_ n%"y" x (.is y x)
    [[.perform 1 y, .let_ 2 n%"y" x], [.let_ 1 n%"y" y], [.forEach 1 n%"y" x [], .return_ 2 y], [.if_ 1 has [] [], .return_ 2 y],
      [.if_ 1 has [] [.return_ 2 y]], [.return_ 1 (.closure false [] [] [.return_ 1 x])], [.return_ 1 (.closure false [] [n%"y"] [])],
      [.assert 1 (.pred .hasBinding [y, x])]].all (fun body => !declares (alg body)) = true ∧
    [[.let_ 1 n%"y" x, .perform 2 y], [.forEach 1 n%"y" x [.perform 2 y]], [.if_ 1 has [.return_ 2 y] []],
      [.if_ 1 has [.let_ 2 n%"z" y] [.let_ 3 n%"z" x], .return_ 4 (.var n%"z")],
      [.let_ 1 n%"y" x, .return_ 2 (.closure false [{ name := n%"z" }] [n%"y"] [.return_ 1 (.list [y, .var n%"z"])])]].all
      (fun body => declares (alg body)) = true := by decide +kernel

end EcmaEngine.AliasTest
