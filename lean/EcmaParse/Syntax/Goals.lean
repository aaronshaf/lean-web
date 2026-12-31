import Ecma.Notation.Program
import EcmaParse.Grammar.Every

/-!
# The goal symbols that a program parses with

An algorithm hands a text to the parser in four ways: “ParseText(_text_, |N|)” (§11.1.6), “_cp_ is matched by |N|”, “… is a
valid JSON text” (§25.5.2.1), and by asking for the text of a function that is not written in the program, whose name has to be a |PropertyName| (§20.2.3.5). `Goals.All known P` finds the nonterminals of all of them in a whole program, with their
parameters, and asks whether `known` holds of them, so that an edition can be checked to know them all (`Edition.isGoal`). One that
it does not know stops a run as unsupported.
-/

namespace EcmaParse.Goals
open Ecma Ecma.Notation

variable (known : Name → Nat → Bool)

/-- Whether `known` holds of the nonterminals among some expressions, as goal symbols without parameters. -/
def symbols : List Expr → Bool
  | [] => true
  | .lit (.nonterminal nt) :: es => known nt 0 && symbols es
  | _ :: es => symbols es

/-- The same for those in the Lists among the arguments of a call: an operation can pass them on to ParseText (Temporal's
ParseISODateTime). -/
def lists : List Expr → Bool
  | [] => true
  | .list ns :: es => symbols known ns && lists es
  | _ :: es => lists es

mutual
/-- Whether `known` holds of the goal symbols in an expression. One with parameters is a literal of its own; a
nonterminal is one where it is an argument of ParseText. -/
def expr : Expr → Bool
  | .lit (.goal nt args) => known nt args
  | .var _ | .lit _ | .thisValue | .newTarget | .thisNode | .child _ _ => true
  | .prim .nativeFunctionSource es => known n%"PropertyName" 0 && exprs es
  | .list es | .record _ _ es | .prim _ es => exprs es
  | .field e _ | .returnIfAbrupt e | .mustBeNormal e => expr e
  | .index e i => expr e && expr i
  | .call f es => match Nat.beq f n%"ParseText" with
    | true => symbols known es && exprs es
    | false => lists known es && exprs es
  | .method e _ es | .internalMethod e _ es | .apply e es | .sdo _ e es => expr e && exprs es
  | .find _ e c => expr e && cond c
  | .closure _ _ _ ss => steps ss
def exprs : List Expr → Bool
  | [] => true
  | e :: es => expr e && exprs es
/-- The same for a condition. -/
def cond : Cond → Bool
  | .is a b | .compare _ a b | .contains a b => expr a && expr b
  | .isOneOf a bs => expr a && exprs bs
  | .isA e _ | .isPresent e | .hasField e _ | .hasSlot e _ | .hasInternalMethod e _ | .isInstanceOf e _ => expr e
  | .not c => cond c
  | .and cs | .or cs => conds cs
  | .implies c d => cond c && cond d
  | .exists_ _ e c | .forall_ _ e c | .existsOne _ e c => expr e && cond c
  | .pred .isMatchedBy es => symbols known es && exprs es
  | .pred .isJsonText es => known n%"JSONText" 0 && exprs es
  | .pred _ es => exprs es
def conds : List Cond → Bool
  | [] => true
  | c :: cs => cond c && conds cs
/-- The same for a step. A nonterminal that an alias stands for may be passed on to ParseText. -/
def step : Step → Bool
  | .let_ _ _ e | .set _ _ e => symbols known [e] && expr e
  | .lets _ _ e | .return_ _ e | .perform _ e => expr e
  | .if_ _ c yes no => cond c && steps yes && steps no
  | .while_ _ c body | .until_ _ c body => cond c && steps body
  | .repeat_ _ body => steps body
  | .forEach _ _ e body => expr e && steps body
  | .assert _ c => cond c
  | .act _ _ es => exprs es
  | .throw_ _ _ | .break_ _ | .continue_ _ | .claim _ | .note _ => true
def steps : List Step → Bool
  | [] => true
  | s :: ss => step s && steps ss
end

/-- The same for an algorithm. -/
def alg (a : Alg) : Bool :=
  match a.body with
  | .steps ss | .hostDefault ss => steps known ss
  | .hostDefined | .untranscribed => true

/-- The same for an early error rule. -/
def rule : EarlyRule → Bool
  | .syntaxErrorIf c => cond known c
  | .mustCover e _ => expr known e
  | .when c r => cond known c && rule r
  | .untranscribed => true

/-- The same for the algorithms of a program … -/
def algs (P : Program) : Bool := every (fun _ a => alg known a) P.algs && P.fills.all (alg known)

/-- … for its syntax-directed operations … -/
def sdos (P : Program) : Bool :=
  every (fun _ o => every (fun _ cs => cs.all fun c => alg known c.alg) o.rules &&
    match o.otherwise with
    | some a => alg known a
    | none => true) P.sdos

/-- … and for its early error rules. -/
def rules (P : Program) : Bool :=
  every (fun _ cs => cs.all fun c => c.rules.all (rule known)) P.earlyErrors

/-- Whether `known` holds of every goal symbol, with its parameters, that a program parses with. -/
def All (P : Program) : Prop := algs known P = true ∧ sdos known P = true ∧ rules known P = true

/-! ## Which they are

A text that a program parses and that is not source text has a grammar that is compiled for the goal symbols that the program has. -/

/-- The nonterminals among some expressions, as goal symbols without parameters. -/
def inSymbols : List Expr → List (Name × Nat)
  | [] => []
  | .lit (.nonterminal nt) :: es => (nt, 0) :: inSymbols es
  | _ :: es => inSymbols es

/-- Those in the Lists among the arguments of a call. -/
def inLists : List Expr → List (Name × Nat)
  | [] => []
  | .list ns :: es => inSymbols ns ++ inLists es
  | _ :: es => inLists es

mutual
/-- The goal symbols that `All` asks about, in an expression. -/
def inExpr : Expr → List (Name × Nat)
  | .lit (.goal nt args) => [(nt, args)]
  | .var _ | .lit _ | .thisValue | .newTarget | .thisNode | .child _ _ => []
  | .prim .nativeFunctionSource es => (n%"PropertyName", 0) :: inExprs es
  | .list es | .record _ _ es | .prim _ es => inExprs es
  | .field e _ | .returnIfAbrupt e | .mustBeNormal e => inExpr e
  | .index e i => inExpr e ++ inExpr i
  | .call f es => match Nat.beq f n%"ParseText" with
    | true => inSymbols es ++ inExprs es
    | false => inLists es ++ inExprs es
  | .method e _ es | .internalMethod e _ es | .apply e es | .sdo _ e es => inExpr e ++ inExprs es
  | .find _ e c => inExpr e ++ inCond c
  | .closure _ _ _ ss => inSteps ss
def inExprs : List Expr → List (Name × Nat)
  | [] => []
  | e :: es => inExpr e ++ inExprs es
/-- The same in a condition. -/
def inCond : Cond → List (Name × Nat)
  | .is a b | .compare _ a b | .contains a b => inExpr a ++ inExpr b
  | .isOneOf a bs => inExpr a ++ inExprs bs
  | .isA e _ | .isPresent e | .hasField e _ | .hasSlot e _ | .hasInternalMethod e _ | .isInstanceOf e _ => inExpr e
  | .not c => inCond c
  | .and cs | .or cs => inConds cs
  | .implies c d => inCond c ++ inCond d
  | .exists_ _ e c | .forall_ _ e c | .existsOne _ e c => inExpr e ++ inCond c
  | .pred .isMatchedBy es => inSymbols es ++ inExprs es
  | .pred _ es => inExprs es
def inConds : List Cond → List (Name × Nat)
  | [] => []
  | c :: cs => inCond c ++ inConds cs
/-- The same in a step. -/
def inStep : Step → List (Name × Nat)
  | .let_ _ _ e | .set _ _ e => inSymbols [e] ++ inExpr e
  | .lets _ _ e | .return_ _ e | .perform _ e => inExpr e
  | .if_ _ c yes no => inCond c ++ inSteps yes ++ inSteps no
  | .while_ _ c body | .until_ _ c body => inCond c ++ inSteps body
  | .repeat_ _ body => inSteps body
  | .forEach _ _ e body => inExpr e ++ inSteps body
  | .assert _ c => inCond c
  | .act _ _ es => inExprs es
  | .throw_ _ _ | .break_ _ | .continue_ _ | .claim _ | .note _ => []
def inSteps : List Step → List (Name × Nat)
  | [] => []
  | s :: ss => inStep s ++ inSteps ss
end

/-- The same in an algorithm, … -/
def inAlg (a : Alg) : List (Name × Nat) :=
  match a.body with
  | .steps ss | .hostDefault ss => inSteps ss
  | .hostDefined | .untranscribed => []

/-- … in an early error rule, … -/
def inRule : EarlyRule → List (Name × Nat)
  | .syntaxErrorIf c => inCond c
  | .mustCover e _ => inExpr e
  | .when c r => inCond c ++ inRule r
  | .untranscribed => []

/-- … and in a syntax-directed operation. -/
def inSdo (o : Sdo) : List (Name × Nat) :=
  (o.rules.toList.flatMap fun (_, cs) => cs.flatMap fun c => inAlg c.alg) ++
    match o.otherwise with
    | some a => inAlg a
    | none => []

/-- The goal symbols that a program parses with, wherever `All` looks, and that are not among `known`. |JSONText|, about which `All` asks at
IsMatchedBy, is not among them: JSON has a parser of its own. -/
def others (known : List (Name × Nat)) (P : Program) : List (Name × Nat) :=
  let all := (P.algs.toList.flatMap fun (_, a) => inAlg a) ++ P.fills.flatMap inAlg ++ (P.sdos.toList.flatMap fun (_, o) => inSdo o) ++
    P.earlyErrors.toList.flatMap fun (_, cs) => cs.flatMap fun c => c.rules.flatMap inRule
  (all.filter fun g => !known.contains g).eraseDups

/-- One half of a map: the root with what is on its left, or what is on its right. -/
def half {α : Type} (left : Bool) : NameMap α → NameMap α
  | .leaf => .leaf
  | .node k v l r => match left with
    | true => .node k v l .leaf
    | false => r

/-- `All`, from an answer for each half of the algorithms: the kernel forgets what it computed for the first before it
computes the second. -/
theorem All.of_halves {P : Program} {known : Name → Nat → Bool}
    (h₁ : algs known { P with algs := half true P.algs } = true)
    (h₂ : algs known { P with algs := half false P.algs } = true)
    (h₃ : sdos known P = true) (h₄ : rules known P = true) : All known P := by
  refine ⟨?_, h₃, h₄⟩
  simp only [algs, Bool.and_eq_true] at h₁ h₂ ⊢
  refine ⟨?_, h₁.2⟩
  cases h : P.algs with
  | leaf => rfl
  | node k v l r =>
    simp only [h, half, every, Bool.and_eq_true] at h₁ h₂ ⊢
    exact ⟨h₁.1.1, h₂.1⟩

end EcmaParse.Goals
