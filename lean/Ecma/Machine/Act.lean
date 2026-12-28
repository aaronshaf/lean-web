import Ecma.Machine.Bind
import Ecma.Machine.Realm

/-!
# Primitives that are steps

The meaning of each `Ecma.Notation.Action` (spec 011 FR2): what it does to the store and to the
execution context stack. A constructor quotes the sentence of the specification it stands for, with its
clause; the function here is named after it.
-/

namespace Ecma.Machine

open Notation

/-- What a step gives: the store and the execution context stack after it, or a fault. -/
inductive Acted (M : Model) where
  | ok (σ : M.Store) (context : List Ref)
  | fail (why : Fault) (σ : M.Store)

namespace Act

variable {M : Model}

/-- The arguments are not what the sentence speaks of. -/
def badArgs (σ : M.Store) : Acted M := .fail (.stuck n%"argument types") σ

/-! ## Lists (§6.2.2) -/

def append (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [v, .list r] => .ok (M.push σ r v) cx
  | _ => badArgs σ

def appendAll (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.list s, .list r] => .ok (M.setElems σ r (M.elems σ r ++ M.elems σ s)) cx
  | _ => badArgs σ

def prepend (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [v, .list r] => .ok (M.setElems σ r (v :: M.elems σ r)) cx
  | _ => badArgs σ

/-- The elements without the first one that is `v`. -/
def without (v : Value M) : List (Value M) → List (Value M)
  | [] => []
  | w :: ws => match isSame v w with
    | true => ws
    | false => w :: without v ws

def remove (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [v, .list r] => .ok (M.setElems σ r (without v (M.elems σ r))) cx
  | _ => badArgs σ

def removeFirst (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.list r] => match M.elems σ r with
    | _ :: vs => .ok (M.setElems σ r vs) cx
    | [] => .fail (.stuck n%"empty List") σ
  | _ => badArgs σ

/-- The elements with the first one that is `v` replaced by `w`. -/
def replaced (v w : Value M) : List (Value M) → List (Value M)
  | [] => []
  | x :: xs => match isSame v x with
    | true => w :: xs
    | false => x :: replaced v w xs

def replace (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [v, .list r, w] => .ok (M.setElems σ r (replaced v w (M.elems σ r))) cx
  | _ => badArgs σ

/-- The elements with `v` before position `i`; `none` when there are fewer than `i`. -/
def inserted (v : Value M) : (i : Nat) → List (Value M) → Option (List (Value M))
  | 0, ws => some (v :: ws)
  | _ + 1, [] => none
  | i + 1, w :: ws => match inserted v i ws with
    | some ws => some (w :: ws)
    | none => none

def insertAt (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [v, .list r, .math (.int (.ofNat i))] => match inserted v i (M.elems σ r) with
    | some vs => .ok (M.setElems σ r vs) cx
    | none => .fail (.stuck n%"List index") σ
  | _ => badArgs σ

/-! ## Objects (§10.1) -/

/-- An object without internal methods of its own has the ordinary ones (`internalMethodOf`), so there is
nothing to write. -/
def setOrdinaryMethods (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.obj _] => .ok σ cx
  | _ => badArgs σ

def setInternalMethod (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.obj o, .enum m, .alg a] => .ok (M.setField σ o m (.alg a)) cx
  | _ => badArgs σ

/-- The field of a Property Descriptor if it has it, and otherwise the attribute's default value
(§6.1.7.1, Table 3). -/
def fieldOr (σ : M.Store) (desc : Ref) (f : Name) (dflt : Value M) : Value M :=
  match M.field σ desc f with
  | .absent => dflt
  | v => v

/-- `fieldOr` for an attribute that is a Boolean; the default is *false*. -/
def flag (σ : M.Store) (desc : Ref) (f : Name) : Bool :=
  match M.field σ desc f with
  | .bool b => b
  | _ => false

def createDataProperty (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [k, .obj o, .record d] => match k.key? with
    | some k => .ok (M.setProp σ o k (.data (fieldOr σ d n%"Value" .undefined)
        (flag σ d n%"Writable") (flag σ d n%"Enumerable") (flag σ d n%"Configurable"))) cx
    | none => badArgs σ
  | _ => badArgs σ

def createAccessorProperty (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [k, .obj o, .record d] => match k.key? with
    | some k => .ok (M.setProp σ o k (.accessor (fieldOr σ d n%"Get" .undefined)
        (fieldOr σ d n%"Set" .undefined) (flag σ d n%"Enumerable") (flag σ d n%"Configurable"))) cx
    | none => badArgs σ
  | _ => badArgs σ

def replaceWithAccessor (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [k, .obj o, .bool configurable, .bool enumerable, .record d] => match k.key? with
    | some k => .ok (M.setProp σ o k (.accessor (fieldOr σ d n%"Get" .undefined)
        (fieldOr σ d n%"Set" .undefined) enumerable configurable)) cx
    | none => badArgs σ
  | _ => badArgs σ

def replaceWithData (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [k, .obj o, .bool configurable, .bool enumerable, .record d] => match k.key? with
    | some k => .ok (M.setProp σ o k (.data (fieldOr σ d n%"Value" .undefined)
        (flag σ d n%"Writable") enumerable configurable)) cx
    | none => badArgs σ
  | _ => badArgs σ

/-- A property with the fields of a Property Descriptor written over its attributes; `none` when the
descriptor has a field the property has no attribute for. -/
def written (σ : M.Store) (d : Ref) : Property M.toSorts → Option (Property M.toSorts)
  | .data v w e c => match M.field σ d n%"Get", M.field σ d n%"Set" with
    | .absent, .absent => some (.data (fieldOr σ d n%"Value" v)
        (match M.field σ d n%"Writable" with | .bool b => b | _ => w)
        (match M.field σ d n%"Enumerable" with | .bool b => b | _ => e)
        (match M.field σ d n%"Configurable" with | .bool b => b | _ => c))
    | _, _ => none
  | .accessor g s e c => match M.field σ d n%"Value", M.field σ d n%"Writable" with
    | .absent, .absent => some (.accessor (fieldOr σ d n%"Get" g) (fieldOr σ d n%"Set" s)
        (match M.field σ d n%"Enumerable" with | .bool b => b | _ => e)
        (match M.field σ d n%"Configurable" with | .bool b => b | _ => c))
    | _, _ => none

def setAttributes (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [k, .obj o, .record d] => match k.key? with
    | some k => match M.prop σ o k with
      | some p => match written σ d p with
        | some p => .ok (M.setProp σ o k p) cx
        | none => .fail (.stuck n%"no such attribute") σ
      | none => .fail (.stuck n%"no such property") σ
    | none => badArgs σ
  | _ => badArgs σ

def removeOwnProperty (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [k, .obj o] => match k.key? with
    | some k => .ok (M.removeProp σ o k) cx
    | none => badArgs σ
  | _ => badArgs σ

def setFieldNamed (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.obj o, .enum f, v] => .ok (M.setField σ o f v) cx
  | [.record r, .enum f, v] => .ok (M.setField σ r f v) cx
  | _ => badArgs σ

/-! ## Environments (§9.1.1) -/

def createMutable (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.record env, .str n, .bool deletable] =>
    .ok (M.setBinding σ env n (.direct .absent true false deletable)) cx
  | _ => badArgs σ

def createImmutable (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.record env, .str n, .bool strict] =>
    .ok (M.setBinding σ env n (.direct .absent false strict false)) cx
  | _ => badArgs σ

def setBoundValue (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.record env, .str n, v] => match M.binding σ env n with
    | some (.direct _ m s d) => .ok (M.setBinding σ env n (.direct v m s d)) cx
    | _ => .fail (.stuck n%"no such binding") σ
  | _ => badArgs σ

/-- A binding with a value is initialized: there is nothing more to record. -/
def recordInitialized (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.record env, .str n] => match M.binding σ env n with
    | some (.direct .absent _ _ _) => .fail (.stuck n%"uninitialized binding") σ
    | some _ => .ok σ cx
    | none => .fail (.stuck n%"no such binding") σ
  | _ => badArgs σ

def removeBinding (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.record env, .str n] => .ok (M.removeBinding σ env n) cx
  | _ => badArgs σ

def createIndirect (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.record env, .str n, m, .str n2] => .ok (M.setBinding σ env n (.indirect m n2)) cx
  | _ => badArgs σ

/-! ## Execution contexts (§9.4) -/

def pushContext (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.record c] => .ok σ (c :: cx)
  | _ => badArgs σ

def restoreContext (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args, cx with
  | [.record a, .record b], c :: d :: cx => match Nat.beq a c && Nat.beq b d with
    | true => .ok σ (d :: cx)
    | false => .fail (.stuck n%"execution context stack") σ
  | _, _ => badArgs σ

def removeContext (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args, cx with
  | [.record a], c :: cx => match Nat.beq a c with
    | true => .ok σ cx
    | false => .fail (.stuck n%"execution context stack") σ
  | _, _ => badArgs σ

/-- The machine only evaluates the running execution context, so the others are suspended already. -/
def suspend (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.record _] => .ok σ cx
  | _ => badArgs σ

def setComponent (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.record c, .enum f, v] => .ok (M.setField σ c f v) cx
  | _ => badArgs σ

/-- There is none: no profile has more state in an execution context than the standard gives it. -/
def initializeContext (_ : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.record _] => .ok σ cx
  | _ => badArgs σ

/-- The code evaluation state of a context that starts with a closure: one activation, at its first
instruction. -/
def startOf (q : Proc) (c : Ref) (cx : List Ref) : Res M (List (Value M)) → Acted M
  | .ok vs σ => .ok (M.setSuspended σ c [.alg q.id 0 (initialLocals vs q.size) 0]) cx
  | .fail why σ => .fail why σ

def setResumption (E : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.record c, .closure a captured] => match E.prog.defs.find? a with
    | some (.proc q) => startOf q c cx (bindArgs false q.params captured σ)
    | _ => .fail (.stuck a) σ
  | _ => badArgs σ

/-- Not implemented yet (Annex B.3.2). -/
def replaceEvaluation (_ : Env M) (_ : List (Value M)) (σ : M.Store) (_ : List Ref) : Acted M :=
  .fail (.unsupported n%"Annex B.3.2") σ

/-! ## Realms (§9.3) -/

def createIntrinsics (E : Env M) (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.record realm] => match M.field σ realm n%"Intrinsics" with
    | .record is => match Realm.createIntrinsics E realm is σ with
      | .ok _ σ => .ok σ cx
      | .fail why σ => .fail why σ
    | _ => badArgs σ
  | _ => badArgs σ

/-- An action that a transcribed clause uses and the machine does not implement yet. -/
def notYet (name : Name) (_ : Env M) (_ : List (Value M)) (σ : M.Store) (_ : List Ref) : Acted M :=
  .fail (.unsupported name) σ

/-- The meaning of a step primitive. -/
def run : Action → Env M → List (Value M) → M.Store → List Ref → Acted M
  | .append => append
  | .appendAll => appendAll
  | .prepend => prepend
  | .remove => remove
  | .removeFirst => removeFirst
  | .replace => replace
  | .insertAt => insertAt
  | .setOrdinaryMethods => setOrdinaryMethods
  | .setInternalMethod => setInternalMethod
  | .createDataProperty => createDataProperty
  | .createAccessorProperty => createAccessorProperty
  | .replaceWithAccessor => replaceWithAccessor
  | .replaceWithData => replaceWithData
  | .setAttributes => setAttributes
  | .removeOwnProperty => removeOwnProperty
  | .setFieldNamed => setFieldNamed
  | .createMutable => createMutable
  | .createImmutable => createImmutable
  | .setBoundValue => setBoundValue
  | .recordInitialized => recordInitialized
  | .removeBinding => removeBinding
  | .createIndirect => createIndirect
  | .pushContext => pushContext
  | .restoreContext => restoreContext
  | .removeContext => removeContext
  | .suspend => suspend
  | .setComponent => setComponent
  | .initializeContext => initializeContext
  | .setResumption => setResumption
  | .replaceEvaluation => replaceEvaluation
  | .createIntrinsics => createIntrinsics
  | .removeLast => notYet n%"removeLast"
  | .setMethodsOf => notYet n%"setMethodsOf"
  | .zeroBytes => notYet n%"zeroBytes"
  | .sortByKey => notYet n%"sortByKey"
  | .resumeTopContext => notYet n%"resumeTopContext"
  | .discardResources => notYet n%"discardResources"

end Act

end Ecma.Machine
