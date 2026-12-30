import Pdf.Check
import Pdf.Fault
import Pdf.Gen.Tables
import Std.Data.HashSet

/-!
# Trees (ISO 32000-2, 7.7.3, 7.9.6 and 7.9.7)

The pages of a document are the ends of a tree, and what has names or numbers is in trees too (0x0f789832). Here is the walk over any of
them, and what the standard asks of one as a whole. Reading takes every tree that has each of its nodes once, whatever its form is
(0x8fa9eadb), and does without what is asked of its order and its limits, for these only make it faster to find something (0xcd7e74c3).
-/

namespace Pdf

/-- A node of a tree. -/
structure Node where
  /-- The number and the generation of its object; nothing for a root that stands where it is used. -/
  identifier : Option (Nat × Nat)
  entries : Dictionary
  /-- Those above it, the nearest first. -/
  above : List Dictionary
deriving Inhabited

/-- The nodes of a tree, each before those below it, and these in their order. `below` gives those below one, or nothing where it is none.
`rest` has what is still to be looked at, each with those above it. A node is an object by itself, for what leads to it is a reference
(tables 30, 36 and 37, 0x2db4529c, 0x1931a651), and none is there twice (0xca6a04ef, 0xe94589ab), so there are no more steps than
objects. -/
def Place.nodesFrom (place : Place) (below : Dictionary → Option (List Object)) :
    (fuel : Nat) → (rest : List (Object × List Dictionary)) → (seen : Std.HashSet (Nat × Nat)) → Except Fault (List Node)
  | _, [], _ => .ok []
  | 0, _, _ => .error ⟨0, .node⟩
  | fuel + 1, (object, above) :: rest, seen =>
    let identifier := place.identifier? object
    let isOne := !identifier.any seen.contains && (identifier.isSome || above.isEmpty)
    match place.follow object with
    | .dictionary entries =>
      match below entries, isOne with
      | some kids, true => do
        let seen := identifier.elim seen seen.insert
        let others ← place.nodesFrom below fuel (kids.map (·, entries :: above) ++ rest) seen
        return ⟨identifier, entries, above⟩ :: others
      | _, _ => wrong identifier
    | _ => wrong identifier
where
  /-- What is no node here, by its number if it has one. -/
  wrong (identifier : Option (Nat × Nat)) : Except Fault (List Node) :=
    .error ⟨0, identifier.elim .node fun (number, _) => .inObject number .node⟩

/-- All nodes of the tree below a root. -/
def Place.nodes (place : Place) (below : Dictionary → Option (List Object)) (root : Object) : Except Fault (List Node) :=
  place.nodesFrom below (place.objects.size + 2) [(root, [])] {}

/-- What is wrong with a tree as a whole. -/
inductive TreeProblem where
  /-- Its table refuses the node. -/
  | table (key : Key) (problem : Problem)
  /-- A key of another type, or one without a value. -/
  | key
  /-- A key that is not behind the one before it. -/
  | order
  /-- Limits that are not the first and the last key below the node. -/
  | limits
  /-- `Parent` leads to another node than the one above it. -/
  | parent
  /-- `Count` is another number than that of the pages below the node. -/
  | count
  /-- A node without any below it that has to have some. -/
  | noKids
deriving DecidableEq, Repr

/-- What is around a node, for its table: whether it is the root, an end or neither. -/
def Node.place (node : Node) (place : Place) (isEnd : Bool) : Place :=
  let isSo : Fact → Option Bool := fun
    | .isRoot => some node.above.isEmpty
    | .isLeaf => some (!node.above.isEmpty && isEnd)
    | .isIntermediate => some (!node.above.isEmpty && !isEnd)
    | fact => place.isSo fact
  { place with above := some node.above, isSo }

/-! ## Trees with names and numbers (7.9.6, 7.9.7) -/

/-- The keys and the values of an array that has them in turn (0x91b617ba, 0x51759cde, 0x69fd846f). -/
def turns : List Object → List (Object × Object)
  | key :: value :: rest => (key, value) :: turns rest
  | _ => []

/-- One of the two kinds of trees. -/
structure TreeKind (α : Type) where
  table : Table
  /-- The entry of its ends that has the pairs (0xf17190eb). -/
  pairs : String
  key? : Object → Option α
  /-- The order of its keys. -/
  compare : α → α → Ordering

/-- The keys are strings, and nothing but their bytes counts, in their order and with a shorter one before one that goes on (0xb659b24d,
0x7dd32e6a; table 36, 0x9bcfd1fb). -/
def TreeKind.names : TreeKind ByteArray where
  table := Gen.NameTreeNode
  pairs := "Names"
  key? := fun
    | .string bytes => some bytes
    | _ => none
  compare a b := Ord.compare a.toList b.toList

/-- The keys are integers (0xccbbb4df; table 37, 0x1b4d7ee1, 0x290de841). -/
def TreeKind.numbers : TreeKind Int where
  table := Gen.NumberTreeNode
  pairs := "Nums"
  key? := fun
    | .integer number => some number
    | _ => none
  compare a b := Ord.compare a b

section

variable {α : Type}

/-- The nodes below one: `Kids` has them (0x1f4ff177). -/
def Place.kids (place : Place) (entries : Dictionary) : Option (List Object) :=
  match (place.find? entries "Kids").map place.follow with
  | some (.array kids) => some kids
  | some _ => none
  | none => some []

/-- What a node has itself: each key, if it is one, with its value. -/
def Node.pairs (node : Node) (kind : TreeKind α) (place : Place) : List (Option α × Object) :=
  match (place.find? node.entries kind.pairs).map place.follow with
  | some (.array items) => (turns items).map fun (key, value) => (kind.key? (place.follow key), value)
  | _ => []

/-- All pairs of a tree, in its order (0x3ed6d888, 0x3e1447b9, 0xb484b16b, 0xf10b350b). The values are of any type (0xfa86240f). -/
def Place.tree (place : Place) (kind : TreeKind α) (root : Object) : Except Fault (List (α × Object)) := do
  let nodes ← place.nodes place.kids root
  return nodes.flatMap fun node => (node.pairs kind place).filterMap fun (key, value) => key.map (·, value)

/-- What is wrong with a tree of names or numbers, each with its node.

- The keys of the whole tree are in ascending order, so that no two ends have parts of one range (0x30c5574a, 0x73123b07; tables 36 and
  37, 0xe0643991, 0x6a197d00).
- `Limits` has the first and the last key below its node (0xb35a654c, 0xc390bb52; tables 36 and 37, 0x7d2ed0f8, 0xc180ae2c).
- A root that has pairs itself is the only node (0xf034879c), as its table says too. -/
def Place.treeProblems (place : Place) (kind : TreeKind α) (root : Object) : Except Fault (List (Option (Nat × Nat) × TreeProblem)) := do
  return ((← place.nodes place.kids root).foldr one ([], [])).1
where
  isBefore (a b : α) : Bool := kind.compare a b == .lt
  isSame (a b : α) : Bool := kind.compare a b == .eq
  /-- Whether each part ends before the next one begins. -/
  areInOrder : List (α × α) → Bool
    | a :: b :: rest => isBefore a.2 b.1 && areInOrder (b :: rest)
    | _ => true
  /-- From the last node to the first. `parts` has the first and the last key of each part of the tree behind this one that no node has
  taken yet, with how deep it is: those that are deeper than a node are below it. -/
  one (node : Node) (state : List (Option (Nat × Nat) × TreeProblem) × List (Nat × α × α)) :
      List (Option (Nat × Nat) × TreeProblem) × List (Nat × α × α) :=
    let (found, parts) := state
    let depth := node.above.length
    let (below, others) := parts.span (·.1 > depth)
    let kids := (place.find? node.entries "Kids").isSome
    let pairs := node.pairs kind place
    let keys := pairs.filterMap (·.1)
    let ranges := keys.map (fun key => (key, key)) ++ below.map (·.2)
    let range := match ranges.head?, ranges.getLast? with
      | some first, some last => some (first.1, last.2)
      | _, _ => none
    let isOdd : Bool := match (place.find? node.entries kind.pairs).map place.follow with
      | some (.array items) => items.length % 2 == 1
      | _ => false
    let limits : Bool := match (place.find? node.entries "Limits").map place.follow, range with
      | some (.array [a, b]), some (first, last) =>
        (kind.key? (place.follow a)).any (isSame first) && (kind.key? (place.follow b)).any (isSame last)
      | none, _ => true
      | _, _ => false
    let wrong := (kind.table.check (node.place place !kids) node.entries).map (fun (key, problem) => .table key problem)
      ++ (if isOdd || pairs.any (·.1.isNone) then [.key] else [])
      ++ (if areInOrder ranges then [] else [.order]) ++ (if limits then [] else [.limits])
    (wrong.map (node.identifier, ·) ++ found, (range.map (depth, ·)).toList ++ others)

end

/-- The pairs of a name tree. -/
def Place.nameTree (place : Place) (root : Object) : Except Fault (List (ByteArray × Object)) := place.tree .names root

/-- The pairs of a number tree. -/
def Place.numberTree (place : Place) (root : Object) : Except Fault (List (Int × Object)) := place.tree .numbers root

/-- The pairs of the tree of names that an entry has, or none where the entry is not there. -/
def Place.namesIn (place : Place) (entries : Dictionary) (key : String) : Except Fault (List (ByteArray × Object)) :=
  match place.find? entries key with
  | some root => place.nameTree root
  | none => .ok []

/-- The same for a tree of numbers. -/
def Place.numbersIn (place : Place) (entries : Dictionary) (key : String) : Except Fault (List (Int × Object)) :=
  match place.find? entries key with
  | some root => place.numberTree root
  | none => .ok []

/-! ## The tree of pages (7.7.3) -/

/-- What is below a node of the tree of pages, which is a page or a node with others (table 30, 0xc9108e40). -/
def Place.pageKids (place : Place) (entries : Dictionary) : Option (List Object) :=
  match (entries.lookup "Type").map place.follow with
  | some (.name "Page") => some []
  | some (.name "Pages") =>
    match (place.find? entries "Kids").map place.follow with
    | some (.array kids) => some kids
    | _ => none
  | _ => none

/-- Whether a node of the tree of pages is a page. -/
def Node.isPage (node : Node) (place : Place) : Bool := (node.entries.lookup "Type").map place.follow == some (.name "Page")

/-- What is wrong with a tree of pages, each with its node: what the tables 30 and 31 refuse, a `Parent` that is not the node above
(0x3e95462a), a `Count` that is not the number of pages below (0x06e62ad2, 0x15153465), and a node without any (0x3221452f). -/
def Place.pageProblems (place : Place) (root : Object) : Except Fault (List (Option (Nat × Nat) × TreeProblem)) := do
  return ((← place.nodes place.pageKids root).foldr one ([], [])).1
where
  /-- From the last node to the first. `parts` has how many pages each part of the tree has that no node has taken yet, with how deep it
  is. -/
  one (node : Node) (state : List (Option (Nat × Nat) × TreeProblem) × List (Nat × Nat)) :
      List (Option (Nat × Nat) × TreeProblem) × List (Nat × Nat) :=
    let (found, parts) := state
    let depth := node.above.length
    let (below, others) := parts.span (·.1 > depth)
    let isPage := node.isPage place
    let around := node.place place isPage
    let count : Nat := if isPage then 1 else below.foldl (fun sum (_, own) => sum + own) 0
    let table := if isPage then Gen.Page else Gen.PageTreeNode
    let isBelow := match node.above.head?, (place.find? node.entries "Parent").map place.follow with
      | some above, some (.dictionary parent) => above == parent
      | _, _ => true
    let wrong := (table.check around node.entries).map (fun (key, problem) => .table key problem)
      ++ (if isBelow then [] else [.parent])
      ++ (if isPage || Gen.PageTreeNode.get around node.entries Gen.PageTreeNode.Count == some (.integer count) then [] else [.count])
      ++ (if isPage || !below.isEmpty then [] else [.noKids])
    (wrong.map (node.identifier, ·) ++ found, (depth, count) :: others)

end Pdf
