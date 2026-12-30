import Ecma.Machine.Prim.Lists
import Ecma.Machine.Prim.Numbers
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
    | some (.uninitialized ..) => .fail (.stuck n%"uninitialized binding") σ
    | some (.direct v _ _ _) => pure v.val σ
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

/-- The contexts that no call in tail position took the place of (`Act.discardResources`). -/
def keptContexts (σ : M.Store) (cs : List Ref) : List Ref :=
  cs.filter fun c => match M.field σ c n%"discarded" with
    | .bool true => false
    | _ => true

def executionContexts (E : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [] => newList ((keptContexts σ E.context).map .record) σ
  | _ => badArgs σ

/-- A built-in function is known by its algorithm. -/
def seenAsCaller (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  let answer (what : Name) (itself : Value M) : Res M (Value M) := match M.seenAsCaller what with
    | .itself => pure itself σ
    | .past => pure (.enum n%"past") σ
    | .nobody => pure .null σ
  match args with
  | [.enum kind] => answer kind (.enum n%"itself")
  | [.obj f] => match M.field σ f n%"Behaviour" with
    | .alg a | .closure a _ => answer a (.obj f)
    | _ => badArgs σ
  | _ => badArgs σ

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

/-- What the implementation has for a field that is not in the Record itself. -/
def askedField (record f : Name) (σ : M.Store) : Res M (Value M) :=
  match M.implementation record [.enum f] σ with
  | some (.ok (v, σ)) => .ok v σ
  | some (.error what) => .fail (.unsupported what) σ
  | none => .fail (.unsupported record) σ

/-- A field that must be there. -/
def fieldOf (σ : M.Store) (r : Ref) (f : Name) : Res M (Value M) :=
  match M.field σ r f with
  | .absent => .fail (.stuck f) σ
  | v => .ok v σ

def component (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.record c, .enum f] => fieldOf σ c f
  | _ => badArgs σ

/-- The name that an integer is in decimal, with `-` in front of a negative one: a step can call a field by a number (ECMA-402 §16.5.13). -/
def nameOfInteger : Int → Option Name
  | .ofNat n => nameOfText (digitUnits 10 n) 0
  | .negSucc n => nameOfText (0x2D :: digitUnits 10 (n + 1)) 0

/-- The name of the field that a value names. -/
def fieldName : Value M → Option Name
  | .enum f => some f
  | .str s => nameOfText (M.strUnits s) 0
  | .math (.int n) => nameOfInteger n
  | _ => none

/-- The Record or the object `v`, and the name of the field `n` of it. -/
def fieldNameOf (v n : Value M) : Option (Ref × Name) :=
  match v, fieldName n with
  | .record r, some f => some (r, f)
  | .obj r, some f => some (r, f)
  | _, _ => none

/-- Whether the implementation has such a field. The answer about one that it has not is ~empty~. -/
def hasAskedField (record f : Name) (σ : M.Store) : Except Fault Bool :=
  match M.implementation record [.enum f] σ with
  | some (.ok (.enum v, _)) => .ok (!Nat.beq v n%"empty")
  | some (.ok _) => .ok true
  | some (.error what) => .error (.unsupported what)
  | none => .error (.unsupported record)

def fieldNamed (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [v, n] => match fieldNameOf v n with
    | some (r, f) => match M.field σ r f, M.field σ r askedBy with
      | .absent, .enum record => askedField record f σ
      | .absent, _ => .fail (.stuck f) σ
      | v, _ => .ok v σ
    | none => badArgs σ
  | _ => badArgs σ

def hasFieldNamed (σ : M.Store) (r : Ref) (n : Value M) : Except Fault Bool :=
  match fieldName n with
  | some f => match M.field σ r f, M.field σ r askedBy with
    | .absent, .enum record => hasAskedField record f σ
    | v, _ => .ok (!v.isAbsent)
  | none => .ok false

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
