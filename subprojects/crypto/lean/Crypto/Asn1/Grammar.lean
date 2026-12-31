/-!
# The notation in which ASN.1's grammar is written

X.680, 5 says what a production is, and X.681, X.682 and X.683 use the same notation (see 5 of each). The productions themselves are in
`Crypto.Gen.Asn1`, read from the four texts: here is only what they are made of, and what stands for them without shorthands.

A comment names a sentence of these texts by its place and says in other words what it asks for: the texts' own may not be here (spec 003
FR14).
-/

namespace Crypto.Asn1

/-- One thing that an alternative of a production asks for. -/
inductive Symbol where
  /-- What another production gives, or a lexical item, by its name (X.680, 5.3.1, 5.8 and 5.9). -/
  | name (name : String)
  /-- A lexical item that is just these characters, as `{` (X.680, 5.9 and 12.37). -/
  | sign (characters : String)
  /-- A reserved word (X.680, 12.38). -/
  | word (word : String)
  /-- `&`: the items beside it stand without white space between them (X.680, 5.4). -/
  | near
  /-- `A B *`: none, or some of the first with one of the second between two of them (X.680, 5.10 a). -/
  | many (item between : Symbol)
  /-- `A B +`: the same, but at least one (X.680, 5.10 b). -/
  | some (item between : Symbol)
  /-- `A ?`: one or none (X.680, 5.10 c). -/
  | optional (item : Symbol)
deriving Repr, DecidableEq, Inhabited

/-- A name for sequences of lexical items, and the alternatives that say which these are (X.680, 5.2.2 to 5.3.2): a sequence is one of them
where one of the alternatives gives it, and an alternative gives what its symbols give one behind the other. -/
structure Production where
  name : String
  alternatives : List (List Symbol)
deriving Repr, DecidableEq, Inhabited

/-! ## Without shorthands -/

/-- How a symbol is written, for the names of what stands for shorthands. -/
def Symbol.show : Symbol → String
  | .name own | .word own => own
  | .sign characters => s!"\"{characters}\""
  | .near => "&"
  | .many item between => s!"{item.show} {between.show} *"
  | .some item between => s!"{item.show} {between.show} +"
  | .optional item => s!"{item.show} ?"

/-- The lexical item without characters (X.680, 12.7). -/
def empty : Symbol := .name "empty"

/-- A symbol without shorthands, with the productions that stand for them. Their names have a space in them, which no other name has: they are
names that appear nowhere else (X.680, 5.10 a). -/
def Symbol.plain (own : Symbol) : Symbol × List Production :=
  match own with
  | .many item between =>
    let (item, more) := item.plain
    let (between, others) := between.plain
    let list := s!"{item.show} {between.show} +"
    (.name own.show, ⟨own.show, [[.name list], [empty]]⟩ :: ⟨list, [[item], [item, between, .name list]]⟩ :: more ++ others)
  | .some item between =>
    let (item, more) := item.plain
    let (between, others) := between.plain
    (.name own.show, ⟨own.show, [[item], [item, between, .name own.show]]⟩ :: more ++ others)
  | .optional item =>
    let (item, more) := item.plain
    (.name own.show, ⟨own.show, [[empty], [item]]⟩ :: more)
  | _ => (own, [])

/-- A production without shorthands, and what it needs for that. -/
def Production.plain (own : Production) : List Production :=
  let alternatives := own.alternatives.map fun symbols => symbols.map Symbol.plain
  { own with alternatives := alternatives.map fun symbols => symbols.map (·.1) } :: alternatives.flatten.flatMap (·.2)

end Crypto.Asn1
