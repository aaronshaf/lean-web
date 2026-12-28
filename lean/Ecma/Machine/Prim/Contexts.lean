import Ecma.Machine.Prim.Reals
import Ecma.Machine.Prim.Text

/-!
# Records, environments and execution contexts

The primitives on Records and environments (§6.2.2, §9.1), and on execution contexts and agents (§9.4, §9.6).
-/

namespace Ecma.Machine.Prim

open Notation

variable {M : Model}

/-! ## Records and environments (§6.2.2, §9.1) -/

def newRecord (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.enum schema] => match M.alloc σ schema [] with
    | (r, σ) => .ok (.record r) σ
  | _ => badArgs σ

def boundValue (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.record env, .str n] => match M.binding σ env n with
    | some (.direct .absent _ _ _) => .fail (.stuck n%"uninitialized binding") σ
    | some (.direct v _ _ _) => pure v σ
    | _ => .fail (.stuck n%"no such binding") σ
  | _ => badArgs σ

def indirection (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.record env, .str n] => match M.binding σ env n with
    | some (.indirect m n2) => newList [m, .str n2] σ
    | _ => .fail (.stuck n%"no such binding") σ
  | _ => badArgs σ

def newPrivateName (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.str s] => match M.alloc σ n%"Private Name" [(n%"Description", .str s)] with
    | (r, σ) => .ok (.record r) σ
  | _ => badArgs σ

/-! ## Execution contexts and agents (§9.4, §9.6) -/

def runningContext (E : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args, E.context with
  | [], c :: _ => pure (.record c) σ
  | [], [] => .fail (.stuck n%"no running context") σ
  | _, _ => badArgs σ

def secondContext (E : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args, E.context with
  | [], _ :: c :: _ => pure (.record c) σ
  | _, _ => .fail (.stuck n%"execution context stack") σ

def newContext (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [] => match M.alloc σ n%"execution context" [] with
    | (r, σ) => .ok (.record r) σ
  | _ => badArgs σ

/-- The PrivateEnvironment of a context for ECMAScript code is “*null* if there is no containing class”
(§9.4), whether a step says so or not. -/
def newCodeContext (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [] => match M.alloc σ n%"execution context" [(n%"PrivateEnvironment", .null)] with
    | (r, σ) => .ok (.record r) σ
  | _ => badArgs σ

/-- A field that must be there. -/
def fieldOf (σ : M.Store) (r : Ref) (f : Name) : Res M (Value M) :=
  match M.field σ r f with
  | .absent => .fail (.stuck f) σ
  | v => .ok v σ

def component (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.record c, .enum f] => fieldOf σ c f
  | _ => badArgs σ

/-- The first context of a stack whose ScriptOrModule is not *null*. -/
def scriptContext (σ : M.Store) : List Ref → Value M
  | [] => empty
  | c :: cs => match M.field σ c n%"ScriptOrModule" with
    | .null => scriptContext σ cs
    | .absent => scriptContext σ cs
    | _ => .record c

def topScriptContext (E : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [] => pure (scriptContext σ E.context) σ
  | _ => badArgs σ

def currentRealm (E : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args, E.context with
  | [], c :: _ => fieldOf σ c n%"Realm"
  | [], [] => .fail (.stuck n%"no running context") σ
  | _, _ => badArgs σ

def activeFunction (E : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args, E.context with
  | [], c :: _ => fieldOf σ c n%"Function"
  | [], [] => .fail (.stuck n%"no running context") σ
  | _, _ => badArgs σ

def agentRecord (E : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [] => pure (.record E.agent) σ
  | _ => badArgs σ

/-! ## Garbage (§9.9) -/

def garbage (E : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.list held] => match M.field σ E.agent n%"Signifier" with
    | .enum home =>
      match Garbage.garbage home σ (Garbage.roots E.callers E.context E.agent ++ Val.refsOfList (M.elems σ held)) with
      | some vs => newList vs σ
      | none => .fail (.limit n%"garbage") σ
    | _ => .fail (.stuck n%"no signifier") σ
  | _ => badArgs σ

/-- The first cell without a target. -/
def emptyCell (σ : M.Store) : List (Value M) → Option (Value M)
  | [] => none
  | .record c :: cs => match M.field σ c n%"WeakRefTarget" with
    | .enum e => match Nat.beq e n%"empty" with
      | true => some (.record c)
      | false => emptyCell σ cs
    | _ => emptyCell σ cs
  | _ :: cs => emptyCell σ cs

/-- The one that was registered first. -/
def anyEmptyCell (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.list r] => match emptyCell σ (M.elems σ r) with
    | some c => pure c σ
    | none => badArgs σ
  | _ => badArgs σ

/-- 𝔽 of a finite mathematical value that is rational. -/
def finite? : Value M → Option M.Number
  | .math a => some (M.numOf a)
  | .real (.decimal q e) => some (numOfDecimal q e)
  | _ => none

/-- A choice the standard leaves open can depend on all that its algorithm was given, so lowering adds the
algorithm's parameters to the two answers. In RoundMVResult (§7.1.4.1.3) they are the two neighbours of
_n_ with 20 digits, and every profile takes the one that rounds as _n_ itself: "the Number value for
_n_". -/
def implementationChoice (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [a, b, n] => match finite? a, finite? n with
    | some x, some y => match M.numIs x y with
      | true => pure a σ
      | false => pure b σ
    | _, _ => badArgs σ
  | _ => .fail (.unsupported n%"implementation-defined choice") σ

end Ecma.Machine.Prim
