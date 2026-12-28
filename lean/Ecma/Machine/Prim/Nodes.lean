import Ecma.Machine.Prim.Text

/-!
# Parse Nodes

The primitives on Parse Nodes and what they match (§5.1.4).
-/

namespace Ecma.Machine.Prim

open Notation

variable {M : Model}

def covered (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.enum nt, .node t n] => match n.covered? nt with
    | some n => pure (.node t n) σ
    | none => .fail (.stuck n%"nothing covered") σ
  | _ => badArgs σ

def childOf (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.enum nt, .node t n] => match n.child? nt with
    | some k => pure (.node t k) σ
    | none => .fail (.stuck n%"no such child") σ
  | _ => badArgs σ

def itemsIn (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.enum nt, .node t n] => newList ((n.items nt []).map (.node t)) σ
  | [.enum _, .enum _] => newList [] σ
  | [.enum _, .absent] => newList [] σ
  | _ => badArgs σ

/-- The children that are there. -/
def presentKids (t : Ref) : List ParseNode → List (Value M)
  | [] => []
  | k :: ks => match k.present with
    | true => .node t k :: presentKids t ks
    | false => presentKids t ks

def children (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.node t n] => newList (presentKids t n.kids) σ
  | _ => badArgs σ

/-- The nodes around a Parse Node, the closest first. -/
def around (σ : M.Store) (tree : Ref) (n : ParseNode) : Option (List ParseNode) :=
  match M.field σ tree n%"Root" with
  | .node _ root => root.enclosing? n
  | _ => none

/-- The closest instance of one of the nonterminals around a Parse Node. -/
def closestOf (nts : List Name) (t : Ref) (n : ParseNode) (σ : M.Store) : Res M (Value M) :=
  match around σ t n with
  | some ns => match ns.find? (·.isInstanceOfAny nts) with
    | some k => pure (.node t k) σ
    | none => .fail (.stuck n%"nothing around") σ
  | none => badArgs σ

def enclosing (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.enum nt, .node t n] => closestOf [nt] t n σ
  | _ => badArgs σ

def parent (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.node t n] => match around σ t n with
    | some (p :: _) => pure (.node t p) σ
    | some [] => pure empty σ
    | none => badArgs σ
  | _ => badArgs σ

/-- The names that the elements of a List are. -/
def names : List (Value M) → Option (List Name)
  | [] => some []
  | .enum x :: vs => match names vs with
    | some xs => some (x :: xs)
    | none => none
  | _ => none

def closest (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.list r, .node t n] => match names (M.elems σ r) with
    | some nts => closestOf nts t n σ
    | none => badArgs σ
  | _ => badArgs σ

/-- The goal symbol of the text that a Parse Node is part of. Lowering gives it the node. -/
def goalSymbol (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.node t _] => match M.field σ t n%"Root" with
    | .node _ root => pure (.enum root.nonterminal) σ
    | _ => badArgs σ
  | _ => badArgs σ

/-- A new Parse Node of an empty text. Lowering gives it the alternative whose right-hand side is empty. -/
def emptyNode (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.enum alt] => match M.alloc σ n%"Source Text" [(n%"Text", .text (M.strOfUnits []))] with
    | (tree, σ) => .ok (.node tree (.node 0 alt 0 false 0 0 [] []))
        (M.setField σ tree n%"Root" (.node tree (.node 0 alt 0 false 0 0 [] [])))
  | _ => badArgs σ

/-- The Parse Node of the innermost activation of a syntax-directed operation. -/
def nodeOfFrames (P : Program) : List (Frame M.toSorts) → Option (Value M)
  | [] => none
  | .resumed .. :: fs => nodeOfFrames P fs
  | .alg id _ locals _ :: fs => match P.def? id with
    | some (.proc p) => match p.node with
      | some slot => some (locals.toList.getD slot .absent)
      | none => nodeOfFrames P fs
    | _ => nodeOfFrames P fs

def evaluatedNode (E : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [] => match nodeOfFrames E.prog E.callers with
    | some v => pure v σ
    | none => .fail (.stuck n%"nothing evaluated") σ
  | _ => badArgs σ

end Ecma.Machine.Prim
