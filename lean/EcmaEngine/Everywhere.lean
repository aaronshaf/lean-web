import Ecma.Notation.Program

/-!
# What holds of every algorithm of a program

The kernel can go through all steps of the standard, but it keeps what it computes for a theorem until the theorem is done: in one go, a walk over
the 2,900 algorithms of ES2026 takes stock Lean's `leanchecker` more than 2 GB. So a claim about all of them is proved for the parts of the
table, each in a theorem of its own, and `of_parts` puts them together. `by_parts` does it, and `ids_eq` and `flatMap_eq` make such a claim of one that
says which algorithms have something.
-/

namespace EcmaEngine.Everywhere

open Ecma Ecma.Notation

variable {α : Type}

/-- Whether something holds of every value in a table. -/
def all (p : α → Bool) : NameMap α → Bool
  | .leaf => true
  | .node _ v l r => p v && all p l && all p r

/-- `all` in the words of lists. -/
theorem all_entries (p : α → Bool) : ∀ (m : NameMap α) (rest : List (Name × α)),
    (m.entries rest).all (fun e => p e.2) = (all p m && rest.all fun e => p e.2)
  | .leaf, _ => by simp [NameMap.entries, all]
  | .node k v l r, rest => by
    simp only [NameMap.entries, all, all_entries p l, List.all_cons, all_entries p r]
    cases p v <;> simp [Bool.and_assoc]

/-- What `all` says, entry by entry. -/
theorem all_iff {p : α → Bool} {m : NameMap α} : all p m = true ↔ ∀ e ∈ m.toList, p e.2 = true := by
  rw [← List.all_eq_true, NameMap.toList, all_entries]; simp

/-- The table on the left of a table's root. -/
def left : NameMap α → NameMap α
  | .leaf => .leaf
  | .node _ _ l _ => l

/-- The table on its right. -/
def right : NameMap α → NameMap α
  | .leaf => .leaf
  | .node _ _ _ r => r

/-- The nodes less than `n` steps from the root. -/
def above (p : α → Bool) : (n : Nat) → NameMap α → Bool
  | 0, _ => true
  | _ + 1, .leaf => true
  | n + 1, .node _ v l r => p v && above p n l && above p n r

/-- That something holds of the parts of a table that are `n` steps from its root, each a claim of its own. -/
def InParts (p : α → Bool) : (n : Nat) → NameMap α → Prop
  | 0, m => all p m = true
  | n + 1, m => InParts p n (left m) ∧ InParts p n (right m)

/-- What holds of the nodes above and of every part holds everywhere. -/
theorem of_parts (p : α → Bool) : ∀ (n : Nat) (m : NameMap α), above p n m = true → InParts p n m → all p m = true
  | 0, _, _, h => h
  | _ + 1, .leaf, _, _ => rfl
  | n + 1, .node _ _ l r, h, ⟨hl, hr⟩ => by
    simp only [above, Bool.and_eq_true] at h
    simp only [all, Bool.and_eq_true]
    exact ⟨⟨h.1.1, of_parts p n l h.1.2 hl⟩, of_parts p n r h.2 hr⟩

/-! ## The algorithms -/

/-- The algorithms of a syntax-directed operation: one for each case of its rules, and the default definition. -/
def algsOf (op : Sdo) : List Alg :=
  (op.rules.toList.flatMap fun (_, cases) => cases.map (·.alg)) ++ op.otherwise.toList

/-- Every algorithm of a program: the operations, functions and methods, and the rules of the syntax-directed operations. -/
def algs (p : Notation.Program) : List Alg :=
  p.algs.toList.map (·.2) ++ p.sdos.toList.flatMap fun (_, op) => algsOf op

/-- Something holds of every algorithm of a program when it holds in its two tables. -/
theorem forall_algs {p : Notation.Program} {holds : Alg → Bool} (h₁ : all holds p.algs = true)
    (h₂ : all (fun op => (algsOf op).all holds) p.sdos = true) : ∀ a ∈ algs p, holds a = true := by
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    exact all_iff.mp h₁ e he
  · obtain ⟨e, he, ha⟩ := List.mem_flatMap.mp ha
    exact List.all_eq_true.mp (all_iff.mp h₂ e he) a ha

/-- `∀ a ∈ algs p, holds a = true` by the kernel, with a theorem of its own for each part of the two tables. Even a walk that looks for nothing takes the kernel ten
seconds, and stock Lean gives one theorem the heartbeats for two of them: whatever asks several things asks them in one walk, or has a theorem for each. -/
macro "by_parts" : tactic => `(tactic|
  (refine forall_algs (of_parts _ 3 _ (by decide +kernel) ?_) (of_parts _ 2 _ (by decide +kernel) ?_)
   · refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> · change all _ _ = true; decide +kernel
   · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> · change all _ _ = true; decide +kernel))

/-- What `f` finds in the algorithms of a program, each thing with the id of the algorithm that has it: it is a list when each algorithm has what is there under its id, and
the list has the order of the program. Only the first looks at steps, and it can be asked by parts. -/
theorem flatMap_eq {β : Type} [DecidableEq β] {p : Notation.Program} {f : Alg → List β} {out : List β} (of : β → Name)
    (h₁ : ∀ a ∈ algs p, decide (f a = out.filter fun x => Nat.beq (of x) a.id) = true)
    (h₂ : ((algs p).flatMap fun a => out.filter fun x => Nat.beq (of x) a.id) = out) : (algs p).flatMap f = out := by
  have same : ∀ as : List Alg, (∀ a ∈ as, a ∈ algs p) → as.flatMap f = as.flatMap fun a => out.filter fun x => Nat.beq (of x) a.id := by
    intro as
    induction as with
    | nil => intro _; rfl
    | cons a as ih =>
      intro h
      rw [List.flatMap_cons, List.flatMap_cons, ih fun b hb => h b (List.mem_cons_of_mem _ hb), of_decide_eq_true (h₁ a (h a List.mem_cons_self))]
  rw [same _ fun _ h => h, h₂]

/-- The same for what a condition chooses and `g` shows of it. -/
theorem filter_map_eq {β : Type} [DecidableEq β] {p : Notation.Program} {c : Alg → Bool} {g : Alg → β} {out : List β} (of : β → Name)
    (h₁ : ∀ a ∈ algs p, decide ((if c a then [g a] else []) = out.filter fun x => Nat.beq (of x) a.id) = true)
    (h₂ : ((algs p).flatMap fun a => out.filter fun x => Nat.beq (of x) a.id) = out) : ((algs p).filter c).map g = out := by
  rw [← flatMap_eq of h₁ h₂]
  generalize algs p = as
  induction as with
  | nil => rfl
  | cons a as ih => cases h : c a <;> simp [h, ih]

/-- Which algorithms have something, by their ids: those that a list has, in the order of the program. -/
theorem ids_eq {p : Notation.Program} {c : Alg → Bool} {out : List Name} (h₁ : ∀ a ∈ algs p, (c a == out.contains a.id) = true)
    (h₂ : ((algs p).filter fun a => out.contains a.id).map (·.id) = out) : ((algs p).filter c).map (·.id) = out := by
  rw [← h₂, List.filter_congr fun a ha => (LawfulBEq.eq_of_beq (h₁ a ha))]

/-! ## What stands in an algorithm -/

/-- What is looked for in steps: in each expression, condition and step, wherever it stands. -/
structure Look (α : Type) where
  expr : Expr → List α := fun _ => []
  cond : Cond → List α := fun _ => []
  step : Step → List α := fun _ => []

mutual
/-- What `f` finds in an expression and in all that it is made of, the steps of closures as well. -/
def inExpr (f : Look α) (e : Expr) : List α :=
  f.expr e ++ match e with
  | .closure _ _ _ body => inSteps f body
  | .list es | .record _ _ es | .call _ es | .prim _ es => inExprs f es
  | .field e _ | .returnIfAbrupt e | .mustBeNormal e => inExpr f e
  | .index e i => inExpr f e ++ inExpr f i
  | .method e _ es | .internalMethod e _ es | .apply e es | .sdo _ e es => inExpr f e ++ inExprs f es
  | .find _ xs c => inExpr f xs ++ inCond f c
  | .var _ | .lit _ | .thisValue | .newTarget | .thisNode | .child _ _ => []
def inExprs (f : Look α) : List Expr → List α
  | [] => []
  | e :: es => inExpr f e ++ inExprs f es
def inCond (f : Look α) (c : Cond) : List α :=
  f.cond c ++ match c with
  | .is a b | .compare _ a b | .contains a b => inExpr f a ++ inExpr f b
  | .isOneOf a bs => inExpr f a ++ inExprs f bs
  | .isA e _ | .isPresent e | .hasField e _ | .hasSlot e _ | .hasInternalMethod e _ | .isInstanceOf e _ => inExpr f e
  | .not c => inCond f c
  | .and cs | .or cs => inConds f cs
  | .implies c d => inCond f c ++ inCond f d
  | .exists_ _ xs c | .forall_ _ xs c | .existsOne _ xs c => inExpr f xs ++ inCond f c
  | .pred _ args => inExprs f args
def inConds (f : Look α) : List Cond → List α
  | [] => []
  | c :: cs => inCond f c ++ inConds f cs
def inStep (f : Look α) (s : Step) : List α :=
  f.step s ++ match s with
  | .set _ to e => inExpr f to ++ inExpr f e
  | .act _ _ args => inExprs f args
  | .let_ _ _ e | .lets _ _ e | .return_ _ e | .perform _ e => inExpr f e
  | .if_ _ c yes no => inCond f c ++ inSteps f yes ++ inSteps f no
  | .while_ _ c body | .until_ _ c body => inCond f c ++ inSteps f body
  | .repeat_ _ body => inSteps f body
  | .forEach _ _ xs body => inExpr f xs ++ inSteps f body
  | .assert _ c => inCond f c
  | .throw_ _ _ | .break_ _ | .continue_ _ | .claim _ | .note _ => []
def inSteps (f : Look α) : List Step → List α
  | [] => []
  | s :: ss => inStep f s ++ inSteps f ss
end

/-- The steps of an algorithm: none where a host or somebody else has them. -/
def stepsOf (a : Alg) : List Step :=
  match a.body with
  | .steps ss | .hostDefault ss => ss
  | .hostDefined | .untranscribed => []

/-- What `f` finds in an algorithm. -/
def found (f : Look α) (a : Alg) : List α := inSteps f (stepsOf a)

end EcmaEngine.Everywhere
