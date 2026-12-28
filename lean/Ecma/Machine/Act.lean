import Ecma.Machine.Eval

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
  | fail (why : Fault)

namespace Act

variable {M : Model}

/-- The arguments are not what the sentence speaks of. -/
def badArgs : Acted M := .fail (.stuck n%"argument types")

/-! ## Lists (§6.2.2) -/

def append (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [v, .list r] => .ok (M.push σ r v) cx
  | _ => badArgs

def prepend (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [v, .list r] => .ok (M.setElems σ r (v :: M.elems σ r)) cx
  | _ => badArgs

/-- The elements without the first one that is `v`. -/
def without (v : Value M) : List (Value M) → List (Value M)
  | [] => []
  | w :: ws => match isSame v w with
    | true => ws
    | false => w :: without v ws

def remove (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [v, .list r] => .ok (M.setElems σ r (without v (M.elems σ r))) cx
  | _ => badArgs

def removeFirst (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.list r] => match M.elems σ r with
    | _ :: vs => .ok (M.setElems σ r vs) cx
    | [] => .fail (.stuck n%"empty List")
  | _ => badArgs

/-- The elements with the first one that is `v` replaced by `w`. -/
def replaced (v w : Value M) : List (Value M) → List (Value M)
  | [] => []
  | x :: xs => match isSame v x with
    | true => w :: xs
    | false => x :: replaced v w xs

def replace (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [v, .list r, w] => .ok (M.setElems σ r (replaced v w (M.elems σ r))) cx
  | _ => badArgs

/-! ## Objects (§10.1) -/

/-- An object without internal methods of its own has the ordinary ones (`internalMethodOf`), so there is
nothing to write. -/
def setOrdinaryMethods (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.obj _] => .ok σ cx
  | _ => badArgs

def setInternalMethod (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.obj o, .enum m, .alg a] => .ok (M.setField σ o m (.alg a)) cx
  | _ => badArgs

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

def createDataProperty (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [k, .obj o, .record d] => match k.key? with
    | some k => .ok (M.setProp σ o k (.data (fieldOr σ d n%"Value" .undefined)
        (flag σ d n%"Writable") (flag σ d n%"Enumerable") (flag σ d n%"Configurable"))) cx
    | none => badArgs
  | _ => badArgs

def createAccessorProperty (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [k, .obj o, .record d] => match k.key? with
    | some k => .ok (M.setProp σ o k (.accessor (fieldOr σ d n%"Get" .undefined)
        (fieldOr σ d n%"Set" .undefined) (flag σ d n%"Enumerable") (flag σ d n%"Configurable"))) cx
    | none => badArgs
  | _ => badArgs

def replaceWithAccessor (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [k, .obj o, .bool configurable, .bool enumerable, .record d] => match k.key? with
    | some k => .ok (M.setProp σ o k (.accessor (fieldOr σ d n%"Get" .undefined)
        (fieldOr σ d n%"Set" .undefined) enumerable configurable)) cx
    | none => badArgs
  | _ => badArgs

def replaceWithData (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [k, .obj o, .bool configurable, .bool enumerable, .record d] => match k.key? with
    | some k => .ok (M.setProp σ o k (.data (fieldOr σ d n%"Value" .undefined)
        (flag σ d n%"Writable") enumerable configurable)) cx
    | none => badArgs
  | _ => badArgs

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

def setAttributes (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [k, .obj o, .record d] => match k.key? with
    | some k => match M.prop σ o k with
      | some p => match written σ d p with
        | some p => .ok (M.setProp σ o k p) cx
        | none => .fail (.stuck n%"no such attribute")
      | none => .fail (.stuck n%"no such property")
    | none => badArgs
  | _ => badArgs

def removeOwnProperty (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [k, .obj o] => match k.key? with
    | some k => .ok (M.removeProp σ o k) cx
    | none => badArgs
  | _ => badArgs

/-! ## Environments (§9.1.1) -/

def createMutable (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.record env, .str n, .bool deletable] =>
    .ok (M.setBinding σ env n (.direct .absent true false deletable)) cx
  | _ => badArgs

def createImmutable (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.record env, .str n, .bool strict] =>
    .ok (M.setBinding σ env n (.direct .absent false strict false)) cx
  | _ => badArgs

def setBoundValue (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.record env, .str n, v] => match M.binding σ env n with
    | some (.direct _ m s d) => .ok (M.setBinding σ env n (.direct v m s d)) cx
    | _ => .fail (.stuck n%"no such binding")
  | _ => badArgs

/-- A binding with a value is initialized: there is nothing more to record. -/
def recordInitialized (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.record env, .str n] => match M.binding σ env n with
    | some (.direct .absent _ _ _) => .fail (.stuck n%"uninitialized binding")
    | some _ => .ok σ cx
    | none => .fail (.stuck n%"no such binding")
  | _ => badArgs

def removeBinding (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.record env, .str n] => .ok (M.removeBinding σ env n) cx
  | _ => badArgs

def createIndirect (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.record env, .str n, m, .str n2] => .ok (M.setBinding σ env n (.indirect m n2)) cx
  | _ => badArgs

/-! ## Execution contexts (§9.4) -/

def pushContext (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.record c] => .ok σ (c :: cx)
  | _ => badArgs

def restoreContext (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args, cx with
  | [.record a, .record b], c :: d :: cx => match Nat.beq a c && Nat.beq b d with
    | true => .ok σ (d :: cx)
    | false => .fail (.stuck n%"execution context stack")
  | _, _ => badArgs

def removeContext (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args, cx with
  | [.record a], c :: cx => match Nat.beq a c with
    | true => .ok σ cx
    | false => .fail (.stuck n%"execution context stack")
  | _, _ => badArgs

/-- The machine only evaluates the running execution context, so the others are suspended already. -/
def suspend (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.record _] => .ok σ cx
  | _ => badArgs

def setComponent (args : List (Value M)) (σ : M.Store) (cx : List Ref) : Acted M :=
  match args with
  | [.record c, .enum f, v] => .ok (M.setField σ c f v) cx
  | _ => badArgs

/-- Lowering turns the steps that create a realm's objects into calls; they are never run as one step. -/
def lowered (_ : List (Value M)) (_ : M.Store) (_ : List Ref) : Acted M :=
  .fail (.unsupported n%"realm setup")

/-- The meaning of a step primitive. -/
def run : Action → List (Value M) → M.Store → List Ref → Acted M
  | .append => append
  | .prepend => prepend
  | .remove => remove
  | .removeFirst => removeFirst
  | .replace => replace
  | .setOrdinaryMethods => setOrdinaryMethods
  | .setInternalMethod => setInternalMethod
  | .createDataProperty => createDataProperty
  | .createAccessorProperty => createAccessorProperty
  | .replaceWithAccessor => replaceWithAccessor
  | .replaceWithData => replaceWithData
  | .setAttributes => setAttributes
  | .removeOwnProperty => removeOwnProperty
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
  | .createIntrinsics => lowered
  | .defineGlobalProperties => lowered

end Act

end Ecma.Machine
