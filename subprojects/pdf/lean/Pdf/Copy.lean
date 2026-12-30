import Pdf.Check

/-!
# Objects that go from one file into another

The numbers of references mean something only in their own file. When something of a document goes into the data of a form, or back, whatever
it refers to goes with it, and each object gets a number that is free there (ISO 32000-2, 7.3.10 and 12.7.8.1).
-/

namespace Pdf

mutual

/-- An object with each of its references changed. -/
def Object.eachReference {m : Type → Type} [Monad m] (change : Nat → Nat → m Object) : Object → m Object
  | .reference number generation => change number generation
  | .array items => return .array (← eachReferenceOf change items)
  | .dictionary entries => return .dictionary (← eachReferenceIn change entries)
  | .stream entries data => return .stream (← eachReferenceIn change entries) data
  | object => return object

def eachReferenceOf {m : Type → Type} [Monad m] (change : Nat → Nat → m Object) : List Object → m (List Object)
  | [] => return []
  | item :: rest => return (← item.eachReference change) :: (← eachReferenceOf change rest)

def eachReferenceIn {m : Type → Type} [Monad m] (change : Nat → Nat → m Object) : Dictionary → m Dictionary
  | [] => return []
  | (key, value) :: rest => return (key, ← value.eachReference change) :: (← eachReferenceIn change rest)

end

/-- What is known on the way: the numbers that objects get in the other file, the next one that is free, and what has got a number and is not
there yet. -/
structure Copying where
  numbers : Std.TreeMap (Nat × Nat) Nat (compareLex (compareOn Prod.fst) (compareOn Prod.snd)) := {}
  next : Nat
  waiting : List ((Nat × Nat) × Nat) := []

/-- An object as it stands in another file where the numbers from `first` on are free, and the objects that come with it. What leads to
nothing is null there, and so is what leads to a page or to the catalog, since such a file has none of this document. -/
def Place.copied (place : Place) (first : Nat) (object : Object) : Object × List (Nat × Object) :=
  let (object, copying) := (object.eachReference renamed).run { next := first }
  (object, go (place.objects.size + 1) copying [])
where
  isLeftOut (object : Object) : Bool := match object, (object.entries.lookup "Type").map place.follow with
    | .null, _ => true
    | _, some (.name type) => ["Page", "Pages", "Template", "Catalog"].contains type
    | _, _ => false
  renamed (number generation : Nat) : StateM Copying Object := do
    let copying ← get
    match copying.numbers[(number, generation)]? with
    | some own => return .reference own 0
    | none =>
      if isLeftOut (place.follow (.reference number generation)) then return .null
      let own := copying.next
      set { copying with
        numbers := copying.numbers.insert (number, generation) own, next := own + 1
        waiting := ((number, generation), own) :: copying.waiting }
      return .reference own 0
  /-- One object after the other. Each gets a number once, so there are no more of them than the file has. -/
  go : Nat → Copying → List (Nat × Object) → List (Nat × Object)
    | 0, _, done => done.reverse
    | fuel + 1, copying, done => match copying.waiting with
      | [] => done.reverse
      | ((number, generation), own) :: waiting =>
        let object := place.follow (.reference number generation)
        let (object, copying) := (object.eachReference renamed).run { copying with waiting }
        go fuel copying ((own, object) :: done)

end Pdf
