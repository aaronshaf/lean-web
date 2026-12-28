import Ecma.Notation.Program
import EcmaParse.Grammar.Every

/-!
# The goal symbols that a program parses with

An algorithm hands a text to the parser in three ways: “ParseText(_text_, |N|)” (§11.1.6), “_cp_ is matched by |N|”, and “… is a
valid JSON text” (§25.5.2.1). `Goals.All known P` finds the nonterminals of all of them in a whole program, with their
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

mutual
/-- Whether `known` holds of the goal symbols in an expression. One with parameters is a literal of its own; a
nonterminal is one where it is an argument of ParseText. -/
def expr : Expr → Bool
  | .lit (.goal nt args) => known nt args
  | .var _ | .lit _ | .thisValue | .newTarget | .thisNode | .child _ _ => true
  | .list es | .record _ _ es | .prim _ es => exprs es
  | .field e _ | .returnIfAbrupt e | .mustBeNormal e => expr e
  | .index e i => expr e && expr i
  | .call f es => match Nat.beq f n%"ParseText" with
    | true => symbols known es && exprs es
    | false => exprs es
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
