import Fonts.Link

/-!
# Structures as trees

A structure of a font as what every structure is: names with numbers, tags, lists and other structures, in the order of the
standard's table, each number with how many bytes it has. With it whole tables can be walked over without knowing them, where
every field is follows from what is before it, and what is read can be compared with what somebody else reads.
-/

namespace Fonts

set_option genSizeOfSpec false in
inductive Tree where
  /-- A number of a data type, by the standard's name of the type, with its size in bytes. -/
  | number (type : String) (size : Nat) (n : Int)
  | tag (t : Tag)
  /-- An array: how many elements it has, and how many bytes after each other they begin, which is 0 when each says itself how
  long it is. -/
  | list (count stride : Nat) (get : Nat → Except Fault Tree)
  | fields (name : String) (all : List (String × Tree))
  /-- An offset of a type, the position in the file that it counts from, and the name and the tree of what is there. -/
  | link (type : String) (size offset start : Nat) (to : String) (get : Unit → Except Fault Tree)
  /-- An offset to something that no one structure describes, in the standard's words. -/
  | place (type : String) (size : Nat) (p : Place) (to : String)
  /-- A field that is not there. -/
  | absent
deriving Inhabited

namespace Tree

variable {α : Type}

def ofElems (f : α → Tree) (a : Elems α) : Tree := .list a.count a.shape.size fun k => f <$> a.get k

def ofArray (f : α → Tree) (a : Array α) : Tree :=
  .list a.size 0 fun k => match a[k]? with
    | some x => .ok (f x)
    | none => throw "an index beyond the end of an array"

def ofOption (f : α → Tree) : Option α → Tree
  | some x => f x
  | none => .absent

def ofPlace (type : String) (size : Nat) (to : String) (p : Place) : Tree := .place type size p to

def ofLink (type : String) (size : Nat) (to : String) (f : α → Tree) (l : Link α) : Tree :=
  .link type size l.offset l.base.start to fun _ => f <$> (l.bytes >>= l.target)

end Tree

end Fonts
