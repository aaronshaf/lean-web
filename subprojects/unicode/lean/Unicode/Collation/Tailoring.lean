import Std.Data.HashMap
import Unicode.Collation.Options
import Unicode.Collation.Root
import Unicode.Collation.TailoredElements

/-!
# Tailorings

UTS #35 Part 5, `#Orderings` to `#Special_Purpose_Commands`: rules change the root collation one after the other, each on what
the ones before it made.

A weight of the root stays a number below 10000. One that a rule makes has the number 10000 + n while rules are read, and
stands in a chain: the chain of a root weight has all that were put behind it and in front of the next one, in order. So there
is always room for another one. At the end every weight becomes a number that says where it stands, `place`.
-/

namespace Unicode.Collation

/-- The number that every new weight is above. -/
def tailored : Nat := 0x40000

/-- What a chain hangs on: a level, the weights at the levels before it, and a weight of the root. -/
structure Chain where
  level : Strength
  above : List Nat
  root : Nat
deriving DecidableEq, Hashable, Repr

/-- A new weight: its chain, and the ones before and after it there. -/
structure Link where
  chain : Chain
  before : Option Nat
  after : Option Nat
deriving Repr

/-- What the rules so far made of the root collation. -/
structure Tailored where
  root : RootData
  db : Database
  isByRadical : Bool := false
  options : Options := {}
  links : Array Link := #[]
  /-- The first weight of each chain, and the last one. -/
  ends : Std.HashMap Chain (Nat × Nat) := {}
  /-- What strings are mapped to behind a prefix, both in NFD. -/
  own : Std.HashMap (List Nat × List Nat) (List TailoredElement) := {}
  /-- The characters whose contractions in the root are turned off. -/
  suppressed : List Nat := []
  longest : Nat := 3
  longestPrefix : Nat := 0
  /-- The elements that the next relation begins with. -/
  current : List TailoredElement := []

namespace Tailored

/-- The case of an element of the root, by its third weight (`#Case_Untailored`). -/
def caseOf (tertiary : Nat) : Nat :=
  if (Nat.ble 8 tertiary && Nat.ble tertiary 0xC) || [0xE, 0x11, 0x12, 0x1D].contains tertiary then 2 else 0

/-- An element of the root with its weights doubled, and with its case. -/
def doubled (e : CollationElement) : TailoredElement :=
  { isVariable := e.isVariable, primary := 2 * e.primary, secondary := 2 * e.secondary, tertiary := 2 * e.tertiary, letterCase := caseOf e.tertiary }

/-- The table so far. Its new weights are only told apart here, and not ordered yet. -/
def table (t : Tailored) : TailoredTable :=
  let root := t.root.table t.db t.isByRadical
  { db := t.db
    longest := t.longest
    longestPrefix := t.longestPrefix
    separator := root.separator
    implicit := fun c => (root.implicit c).map doubled
    find? := fun before string => match t.own[(before, string)]?, before, string with
      | some elements, _, _ => some elements
      | none, _ :: _, _ => none
      | none, [], c :: _ :: _ => if t.suppressed.contains c then none else (root.find? string).map (·.map doubled)
      | none, [], _ => (root.find? string).map (·.map doubled) }

/-! ## Weights -/

/-- How strong an element is: the first level at which it counts. -/
def strengthOf (e : TailoredElement) : Strength := match e.primary, e.secondary, e.tertiary with
  | 0, 0, 0 => .identical
  | 0, 0, _ => .tertiary
  | 0, _, _ => .secondary
  | _, _, _ => .primary

def rank : Strength → Nat
  | .primary => 1
  | .secondary => 2
  | .tertiary => 3
  | .quaternary => 4
  | .identical => 5

/-- Whether an element is the second one of derived weights, which has a first weight and no other (UTS #10 §10.1.3). It goes
with the one before it, which has the other weights of both. -/
def isSecondHalf (e : TailoredElement) : Bool := e.primary != 0 && e.secondary == 0 && e.tertiary == 0

/-- What a relation changes: the elements before the last one that is as strong as it is, and that one, with the half before
it if it is a second one. What is behind it does not count any more. -/
def lastOf (level : Strength) (elements : List TailoredElement) : List TailoredElement × List TailoredElement :=
  match elements.reverse.dropWhile fun e => rank level < rank (strengthOf e) with
  | [] => ([], [⟨false, 0, 0, 0, 0, 0⟩])
  | e :: rest => match isSecondHalf e, rest with
    | true, first :: rest => (rest.reverse, [first, e])
    | _, _ => (rest.reverse, [e])

/-- The weight at a level of one element or of two halves, and the weights of the levels before. -/
def weightAt (level : Strength) (own : List TailoredElement) : Nat × List Nat :=
  let (primaries, e) := match own with
    | [first, second] => ([first.primary, second.primary], first)
    | e :: _ => ([e.primary], e)
    | [] => ([], ⟨false, 0, 0, 0, 0, 0⟩)
  match level with
  | .primary => (primaries.getLast?.getD 0, primaries.dropLast)
  | .secondary => (e.secondary, primaries)
  | .tertiary => (e.tertiary, primaries ++ [e.secondary])
  | _ => (e.quaternary, primaries ++ [e.secondary, e.tertiary])

/-- The same with another weight there. The levels below have what is usual, 20 and 2, doubled here. -/
def withWeight (level : Strength) (weight : Nat) : List TailoredElement → List TailoredElement
  | [] => []
  | e :: rest => match level, rest with
    | .primary, second :: _ => [{ e with secondary := 0x40, tertiary := 4, quaternary := 0 }, { second with primary := weight }]
    | .primary, [] => [⟨false, weight, 0x40, 4, 0, 0⟩]
    | .secondary, _ => { e with secondary := weight, tertiary := 4, quaternary := 0 } :: rest
    | .tertiary, _ => { e with tertiary := weight, quaternary := 0 } :: rest
    | _, _ => { e with quaternary := weight } :: rest

/-- A new weight right behind a weight of the root, in front of all others of its chain. -/
def insertFirst (t : Tailored) (chain : Chain) : Tailored × Nat :=
  let links := t.links
  let t := { t with links := #[] }
  let new := tailored + links.size
  match t.ends[chain]? with
  | some (after, last) =>
    let links := links.modify (after - tailored) ({ · with before := some new })
    ({ t with links := links.push { chain, before := none, after := some after }, ends := t.ends.insert chain (new, last) }, new)
  | none =>
    ({ t with links := links.push { chain, before := none, after := none }, ends := t.ends.insert chain (new, new) }, new)

/-- A new weight right behind another one of the same level. -/
def insertAfter (t : Tailored) (level : Strength) (above : List Nat) (weight : Nat) : Tailored × Nat :=
  match if weight < tailored then none else t.links[weight - tailored]? with
  | none => t.insertFirst { level, above, root := weight }
  | some link =>
    let links := t.links
    let t := { t with links := #[] }
    let new := tailored + links.size
    let links := links.modify (weight - tailored) ({ · with after := some new })
    let links := match link.after with
      | some after => links.modify (after - tailored) ({ · with before := some new })
      | none => links
    let ends := match link.after, t.ends[link.chain]? with
      | none, some (first, _) => t.ends.insert link.chain (first, new)
      | _, _ => t.ends
    ({ t with links := links.push { chain := link.chain, before := some weight, after := link.after }, ends }, new)

/-- The weight that is right in front of another one: the one before it in its chain, the root weight of the chain, or the
last one behind the root weight below. -/
def weightBefore (t : Tailored) (level : Strength) (above : List Nat) (weight : Nat) : Nat :=
  match if weight < tailored then none else t.links[weight - tailored]? with
  | some link => link.before.getD link.chain.root
  | none => match t.ends[({ level, above, root := weight - 1 } : Chain)]? with
    | some (_, last) => last
    | none => weight - 1

/-! ## Rules -/

/-- What a position stands for, with what the rules before put there. -/
def positionElement (t : Tailored) (isLast : Bool) (position : Position) : Except String (List TailoredElement) :=
  -- The last weight behind one of the root, or the first one in front of it.
  let around (level : Strength) (above : List Nat) (weight : Nat) : Nat := match isLast with
    | true => ((t.ends[({ level, above, root := weight } : Chain)]?).map (·.2)).getD weight
    | false => ((t.ends[({ level, above, root := weight - 1 } : Chain)]?).map (·.1)).getD weight
  let primary (weight : Nat) : Except String (List TailoredElement) := .ok [⟨false, around .primary [] weight, 0x40, 4, 0, 0⟩]
  let beginningOf (c : Nat) : Except String Nat := match t.root.groups.find? (·.1 == c) with
    | some (_, weight) => .ok (2 * weight)
    | none => .error "a group has no beginning"
  match position, isLast with
  | .tertiaryIgnorable, _ => .ok [⟨false, 0, 0, 0, 0, 0⟩]
  -- No element of the root has only a third weight. One that has is above the third weights of all others (WF2).
  | .secondaryIgnorable, _ => .ok [⟨false, 0, 0, around .tertiary [0, 0] 0x40, 0, 0⟩]
  | .primaryIgnorable, _ => .ok [⟨false, 0, around .secondary [0] (2 * if isLast then t.root.marks.2 else t.root.marks.1), 4, 0, 0⟩]
  | .variable, true => primary (2 * t.root.lastVariable)
  | .variable, false => do primary (← beginningOf 0xA0)
  | .regular, false => do primary (← beginningOf 0x263A)
  -- The place in front of the ideographs, where long lists of them are put.
  | .regular, true => do primary ((← beginningOf 0x5B57) - 1)
  | .implicit, false => .ok (t.table.elements [0x4E00])
  | .implicit, true => .error "nothing can be put behind code points that are not assigned"
  | .trailing, _ => .error "nothing can be put beside U+FFFD and U+FFFF"

/-- `&`: what the next relation begins with. -/
def reset (t : Tailored) (before : Option Strength) (anchor : Anchor) : Except String Tailored := do
  let elements ← match anchor with
    | .text string => pure (t.table.elements string)
    | .position isLast position => t.positionElement isLast position
  match before with
  | none => return { t with current := elements }
  | some level =>
    let (front, own) := lastOf level elements
    let (weight, above) := weightAt level own
    if weight == 0 then throw "nothing is in front of what is ignored"
    return { t with current := front ++ withWeight level (t.weightBefore level above weight) own }

/-- `#Case_Tailored`: the cases of the elements that a string is mapped to, by those that it has in the root. Each element
with a first weight gets that of the one at its place; the last of them stands for all that are left, and has both cases when
these differ. -/
def withCases (roots elements : List TailoredElement) : List TailoredElement :=
  let isLetter (e : TailoredElement) : Bool := e.primary != 0 && !isSecondHalf e
  let cases := (roots.filter isLetter).map (·.letterCase)
  let count := (elements.filter isLetter).length
  (elements.foldl (init := ([], 0)) fun (found, i) e => match isLetter e with
    | false => ({ e with letterCase := if strengthOf e = .tertiary then 2 else 0 } :: found, i)
    | true =>
      let rest := cases.drop i
      let own := match rest with
        | [] => 0
        | own :: others => if i + 1 < count || others.all (· == own) then own else 1
      ({ e with letterCase := own } :: found, i + 1)).1.reverse

/-- A relation: its string gets the elements so far, with one weight more. -/
def relation (t : Tailored) (strength : Strength) (before string extension : List Nat) : Except String Tailored := do
  let t ← match strength with
    | .identical => pure t
    | level =>
      let (front, own) := lastOf level t.current
      let (weight, above) := weightAt level own
      let isIgnored := own.all (strengthOf · == .identical)
      if weight == 0 && level == .primary then throw "a letter cannot be put behind what is ignored"
      if isIgnored && level == .quaternary then throw "a fourth weight cannot be put behind what is ignored"
      let (t, new) := t.insertAfter level above weight
      pure { t with current := front ++ withWeight level new own }
  let own := withCases (((t.root.table t.db t.isByRadical).elements string).map doubled) t.current
  let elements := match extension with
    | [] => own
    | _ => own ++ t.table.elements extension
  let key := (t.db.normalize .nfd before, t.db.normalize .nfd string)
  return { t with
    own := t.own.insert key elements
    longest := max t.longest key.2.length
    longestPrefix := max t.longestPrefix key.1.length }

/-- The characters of a set in a command, when it is a list of characters and ranges and nothing else. -/
def charactersOf : (fuel : Nat) → (last : Option Nat) → List Nat → Option (List Nat)
  | 0, _, _ | _, _, [] => some []
  | fuel + 1, last, c :: rest => match c, last, rest with
    | 0x5B, _, _ | 0x5D, _, _ | 0x20, _, _ => charactersOf fuel last rest
    | 0x2D, some low, high :: rest => (charactersOf fuel none rest).map ((List.range (high - low)).map (low + 1 + ·) ++ ·)
    | 0x2D, _, _ | 0x26, _, _ | 0x5E, _, _ | 0x3A, _, _ | 0x7B, _, _ => none
    | c, _, rest => (charactersOf fuel (some c) rest).map (c :: ·)

/-- One rule after the others. `rulesOf` gives the rules that a language tag names, for `[import …]`. -/
def apply (rulesOf : String → Except String (List Rule)) : (depth : Nat) → Tailored → List Rule → Except String Tailored
  | _, t, [] => .ok t
  | depth, t, rule :: rest => do
    let t ← match rule, depth with
      | .reset before anchor, _ => t.reset before anchor
      | .relation strength before string extension, _ => t.relation strength before string extension
      | .setting words, _ => match t.options.set? words with
        | some options => pure { t with options }
        | none => throw s!"no setting `{" ".intercalate words}`"
      | .importing tag, depth + 1 => apply rulesOf depth t (← rulesOf tag)
      | .importing tag, 0 => throw s!"`{tag}` is imported too deep"
      | .suppressContractions set, _ => match charactersOf set.length none set with
        | some own => pure { t with
          suppressed := own ++ t.suppressed
          own := t.own.filter fun (before, string) _ => !((string.head?.any own.contains) && (string.length > 1 || !before.isEmpty)) }
        | none => throw "a set with more than characters and ranges"
      | .optimize _, _ => pure t
    apply rulesOf depth t rest
termination_by depth _ rules => (depth, rules.length)

/-! ## Reordering (`#Script_Reordering`) -/

/-- The four letters of the script that a character is in, in small ones. -/
def scriptCode (db : Database) (c : Nat) : String :=
  let names := match property? "sc" with
    | some p => (p.values[(db.script c).ctorIdx]?).getD []
    | none => []
  ((names.head?).getD "").toLower

/-- The first weights of the groups that can be moved, the last of which is that of code points that are not assigned, and
where they end: U+FFFD and what is behind it stay. -/
def beginnings (t : Tailored) : List Nat := (t.root.groups.map (·.2)).eraseDups ++ [0xFBC0]

/-- The beginning of the group that a code of a list names. Scripts that sort alike have one together, so that they are moved
together; those of Han and of Kana have more codes than one. -/
def beginning? (t : Tailored) (code : ReorderCode) : Option Nat :=
  let of (c : Nat) : Option Nat := t.root.groups.lookup c
  match code with
  | .group .space => of 0xA0
  | .group .punctuation => of 0x201C
  | .group .symbol => of 0x263A
  | .group .currency => of 0x20AC
  | .group .digit => of 0x34
  | .others => none
  | .script own =>
    let own := match own with
      | "hans" | "hant" => "hani"
      | "hrkt" => "hira"
      | own => own
    (t.root.groups.find? fun (c, _) => scriptCode t.db c == own).map (·.2)

/-- `#Interpretation_reordering`: the beginnings of all groups in the new order. The core groups that are not named come
first, in their own order, and all else that is not named where `others` stands, or at the end. -/
def newOrder (t : Tailored) (codes : List ReorderCode) : List Nat :=
  let core : List ReorderCode := [.group .space, .group .punctuation, .group .symbol, .group .currency, .group .digit]
  let codes := core.filter (!codes.contains ·) ++ codes
  let codes := if codes.contains .others then codes else codes ++ [.others]
  let named := codes.filterMap t.beginning?
  let rest := t.beginnings.filter (!named.contains ·)
  (codes.flatMap fun
    | .others => rest
    | code => (t.beginning? code).toList).eraseDups

/-! ## The finished table -/

/-- Where each new weight stands in its chain, counted from 1. -/
def places (t : Tailored) : Array Nat := t.ends.fold (init := Array.replicate t.links.size 0) fun found _ (first, _) => Id.run do
  let mut found := found
  let mut next := some first
  let mut n := 0
  for _ in [0:t.links.size] do
    let some own := next | break
    n := n + 1
    found := found.set! (own - tailored) n
    next := (t.links[own - tailored]?).bind (·.after)
  return found

/-- The table with weights that are ordered: that of a root weight, and right behind it those of its chain. -/
def finished (t : Tailored) : TailoredTable :=
  let places := t.places
  let step := t.links.size + 1
  let place (weight : Nat) : Nat := match if weight < tailored then none else t.links[weight - tailored]? with
    | some link => link.chain.root * step + (places[weight - tailored]?.getD 0)
    | none => weight * step
  -- What is variable ends where the group behind the last variable one begins.
  let representative : Nat := match t.options.lastVariable with
    | .space => 0x201C
    | .punctuation => 0x263A
    | .symbol => 0x20AC
    | _ => 0x34
  let limit := (t.root.groups.lookup representative).map fun weight => place (2 * weight - 1)
  let separator := place (2 * t.root.separator t.db)
  -- Where each group begins now, and how far it is moved. The place in front of a weight belongs to the group that begins
  -- with it.
  let edge (weight : Nat) : Nat := place (2 * weight - 1)
  let last := edge 0xFFFD
  let sizeOf (weight : Nat) : Nat := edge ((t.beginnings.find? (weight < ·)).getD 0xFFFD) - edge weight
  let moved : List (Nat × Nat) := match t.options.reorder with
    | [] => []
    | codes => ((t.newOrder codes).foldl (init := (edge (t.beginnings.headD 0), [])) fun (next, found) weight =>
      (next + sizeOf weight, (edge weight, next) :: found)).2
  let ends := t.beginnings.map edge
  let move (own : Nat) : Nat := match moved, Nat.blt own (ends.headD 0) || Nat.ble last own with
    | [], _ | _, true => own
    | _, false => match (ends.filter (· ≤ own)).getLast? with
      | some begin => (moved.lookup begin).getD begin + (own - begin)
      | none => own
  let ordered (e : TailoredElement) : TailoredElement :=
    let primary := place e.primary
    { primary := if isSecondHalf e then primary else move primary
      secondary := place e.secondary
      tertiary := place e.tertiary
      quaternary := place e.quaternary
      letterCase := e.letterCase
      isVariable := Nat.blt separator primary && limit.any (Nat.blt primary ·) }
  let table := t.table
  { table with
    find? := fun before string => (table.find? before string).map (·.map ordered)
    implicit := fun c => (table.implicit c).map ordered
    separator := some separator
    numbers := match t.options.isNumeric, t.root.groups.lookup 0x34 with
      | true, some weight => some (ordered ⟨false, 2 * weight - 1, 0x40, 4, 0, 0⟩)
      | _, _ => none }

end Tailored

/-- The table of a rule text on top of a root collation, with its settings. -/
def tailoring (root : RootData) (rulesOf : String → Except String (List Rule)) (rules : List Rule) (isByRadical : Bool := false) :
    Except String (TailoredTable × Options) := do
  let some db := root.database? | throw s!"no Unicode {root.unicode}"
  let t ← Tailored.apply rulesOf 8 { root, db, isByRadical } rules
  return (t.finished, t.options)

end Unicode.Collation
