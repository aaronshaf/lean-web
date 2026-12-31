import Std.Data.HashMap

/-!
# Unicode's locale data

A release of the locale data as Lean values (spec 017 FR3): its XML files as trees of elements. `crates/cldr` reads the XML and writes
them in one file, a line for each element, and `Release.read` reads that file, each document when it is asked for. Nothing is
resolved here: what an element inherits is for `Intl.Data.Lookup`.
-/

namespace Intl.Data

/-- An element of a document. -/
inductive Element where
  /-- Its name; the attributes that tell it from others of the same name; the other attributes that have a value; its text; the elements in it. -/
  | mk (name : String) (key values : List (String × String)) (text : String) (children : List Element)
deriving Inhabited, Repr

namespace Element

def name : Element → String
  | .mk name _ _ _ _ => name

/-- The attributes that tell an element from others of the same name (UTS #35 Part 1, `#Definitions`: distinguishing attributes). -/
def key : Element → List (String × String)
  | .mk _ key _ _ _ => key

def values : Element → List (String × String)
  | .mk _ _ values _ _ => values

def text : Element → String
  | .mk _ _ _ text _ => text

def children : Element → List Element
  | .mk _ _ _ _ children => children

/-- The value of an attribute, whichever kind it is. -/
def attribute? (e : Element) (name : String) : Option String :=
  match e.key.lookup name with
  | some value => some value
  | none => e.values.lookup name

/-- The elements of a name in an element, in their order. -/
def all (e : Element) (name : String) : List Element := e.children.filter fun child => child.name == name

/-- The elements that a path of names leads to. -/
def path (e : Element) : (names : List String) → List Element
  | [] => [e]
  | name :: names => (e.all name).flatMap fun child => child.path names
termination_by names => names.length

end Element

/-! ## Reading -/

/-- A line of the file: how deep the element is, and the element without those in it. -/
structure Line where
  depth : Nat
  element : Element

/-- The elements whose lines are read from the last to the first: an element has all that follow it and are one deeper. -/
def addLine (line : Line) (later : List Line) : List Line :=
  let own := later.takeWhile fun other => other.depth == line.depth + 1
  let rest := later.dropWhile fun other => other.depth == line.depth + 1
  match line.element with
  | .mk name key values text _ => ⟨line.depth, .mk name key values text (own.map (·.element))⟩ :: rest

/-- The text of a field, without the `\` that stands in front of a tab, a line break or itself. -/
def unescape (s : String) : String :=
  if s.contains '\\' then
    let rec go : List Char → List Char
      | '\\' :: 't' :: cs => '\t' :: go cs
      | '\\' :: 'n' :: cs => '\n' :: go cs
      | '\\' :: 'r' :: cs => '\r' :: go cs
      | '\\' :: '\\' :: cs => '\\' :: go cs
      | c :: cs => c :: go cs
      | [] => []
    String.ofList (go s.toList)
  else s

/-- The bytes from one place to another as text. -/
def textOf (bytes : ByteArray) (first last : Nat) : String :=
  (String.fromUTF8? (bytes.extract first last)).getD ""

/-- Where a byte is, from the last of `n` places in front of `to` back; and `to - n` if it is in none of them. -/
def findBack (bytes : ByteArray) (byte : UInt8) (to : Nat) : (n : Nat) → Nat
  | 0 => to
  | n + 1 => if bytes[to - 1]! == byte then to else findBack bytes byte (to - 1) n

/-- An attribute, `name=value`. -/
def readAttribute (bytes : ByteArray) (first last : Nat) : String × String :=
  let rec find : (n at_ : Nat) → Nat
    | 0, i => i
    | n + 1, i => if bytes[i]! == '='.toUInt8 then i else find n (i + 1)
  let middle := find (last - first) first
  (textOf bytes first middle, unescape (textOf bytes (middle + 1) last))

/-- The fields of a line, from the last to the first: `last` is where the one ends that is read next. -/
def readFields (bytes : ByteArray) (first : Nat) : (fuel last : Nat) → (key values : List (String × String)) → (text : String) → Line
  | 0, _, key, values, text => ⟨0, .mk "" key values text []⟩
  | fuel + 1, last, key, values, text =>
    let begin := findBack bytes '\t'.toUInt8 last (last - first)
    match bytes[begin]! with
    | 34 => readFields bytes first fuel (begin - 1) key values (unescape (textOf bytes (begin + 1) last))
    | 64 => readFields bytes first fuel (begin - 1) (readAttribute bytes (begin + 1) last :: key) values text
    | 37 => readFields bytes first fuel (begin - 1) key (readAttribute bytes (begin + 1) last :: values) text
    | _ =>
      -- What is left are the depth and the name.
      ⟨((textOf bytes first (begin - 1)).toNat?).getD 0, .mk (textOf bytes begin last) key values text []⟩

/-- The elements of the lines between two places, the outermost ones; `last` is behind the end of the line that is read next. -/
def readLines (bytes : ByteArray) (first : Nat) : (fuel last : Nat) → List Line → List Line
  | 0, _, later => later
  | fuel + 1, last, later =>
    if last ≤ first then later
    else
      let begin := findBack bytes '\n'.toUInt8 (last - 1) (last - 1 - first)
      readLines bytes first fuel begin (addLine (readFields bytes begin 64 (last - 1) [] [] "") later)

/-- The document between two places: its outermost element. -/
def readDocument (bytes : ByteArray) (first length : Nat) : Element :=
  match readLines bytes first length (first + length) [] with
  | line :: _ => line.element
  | [] => .mk "" [] [] "" []

/-- How far a value has been confirmed (`#Attribute_draft`). -/
inductive Draft where
  | approved
  | contributed
  | provisional
  | unconfirmed
deriving DecidableEq, Repr, Inhabited

/-- What the attribute `draft` says. -/
def Draft.read : String → Draft
  | "contributed" => .contributed
  | "provisional" => .provisional
  | "unconfirmed" | "true" => .unconfirmed
  | _ => .approved

/-- Which values a program takes: ICU, whose data the engines have, takes those that have been approved or contributed. -/
def Draft.isTaken : Draft → Bool
  | .approved | .contributed => true
  | .provisional | .unconfirmed => false

mutual

/-- An element with those values in it that a program takes; nothing where it has none. What is said of an element holds for all that is in it, but for an element that says something else of itself; `outer` is what is
said around it. -/
def Element.confirmed (outer : Draft) : Element → Option Element
  | .mk name key values text children =>
    let own := ((values.lookup "draft").map Draft.read).getD outer
    if children.isEmpty then if own.isTaken then some (.mk name key values text children) else none
    else match confirmedOf own children with
      | [] => none
      | taken => some (.mk name key values text taken)

def confirmedOf (outer : Draft) : List Element → List Element
  | [] => []
  | e :: es => (e.confirmed outer).toList ++ confirmedOf outer es

end

/-- A release: its version, and its documents by their paths, such as `main/en_GB`. -/
structure Release where
  version : String
  document : String → Option Element
  /-- The paths of all documents. -/
  paths : List String

/-- The file that `cldr data` writes. Its index has a line for each document: the path, where it begins behind the index, and how long it is. -/
def Release.read (bytes : ByteArray) : Except String Release := do
  let line (first : Nat) : Nat := bytes.findIdx? (· == '\n'.toUInt8) first |>.getD bytes.size
  let ["cldr", version, count] := (textOf bytes 0 (line 0)).splitOn "\t" | throw "this is no locale data"
  let some count := count.toNat? | throw "the number of documents is missing"
  let mut index : Array (String × Nat × Nat) := #[]
  let mut first := line 0 + 1
  for _ in [0:count] do
    let last := line first
    let [path, begin, length] := (textOf bytes first last).splitOn "\t" | throw "a line of the index is no line of it"
    let (some begin, some length) := (begin.toNat?, length.toNat?) | throw s!"{path} is nowhere"
    index := index.push (path, begin, length)
    first := last + 1
  let documents := index.foldl (init := (∅ : Std.HashMap String (Thunk Element))) fun all (path, begin, length) =>
    all.insert path (Thunk.mk fun _ => ((readDocument bytes (first + begin) length).confirmed .approved).getD (.mk "" [] [] "" []))
  return { version, document := fun path => documents[path]?.map (·.get), paths := index.toList.map (·.1) }

end Intl.Data
