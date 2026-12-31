import Crypto.Asn1.Tree
import Std.Data.HashMap

/-!
# Reading a text by a grammar

Earley's algorithm: at every place between two items the productions that can be going on there, each with how far it is and where it began.
It takes any grammar, and ASN.1's needs that: much of its notation can be read in several ways until it is known what governs it (X.680,
17.7 and 50.1; X.681, 11.6 and 14.3), so that a part is read again as the production that its governor asks for.

What `parse` answers is a tree of the grammar whose items are the text (`parse_derives`): both are looked at when the tree is there.
-/

namespace Crypto.Asn1

/-- A symbol of an alternative for the search: an item, or a production by its number. -/
inductive Step where
  | item (symbol : Symbol)
  | rule (number : Nat)
deriving Inhabited

/-- A grammar for the search. -/
structure Table where
  grammar : Grammar
  numbers : Std.HashMap String Nat
  /-- For each production its alternatives; `empty` and `&` are not there, and `Tree.fits` looks at `&` later. -/
  rules : Array (String × Array (Array Step))
  /-- Which productions give no item at all, too. -/
  nullable : Array Bool

/-- The productions that give nothing, too, after so many rounds. -/
def nullables (rules : Array (String × Array (Array Step))) : (rounds : Nat) → Array Bool → Array Bool
  | 0, own => own
  | n + 1, own =>
    let next := rules.map fun (_, alternatives) => alternatives.any fun steps => steps.all fun
      | .item _ => false
      | .rule number => own[number]?.getD false
    if next == own then own else nullables rules n next

def Table.of (grammar : Grammar) : Table :=
  let numbers := (grammar.productions.zipIdx.foldl (fun (own : Std.HashMap String Nat) (production, i) =>
    own.insertIfNew production.name i) {})
  let step : Symbol → Option Step
    | .near => none
    | .name name => if name == "empty" then none else some (match numbers[name]? with
      | some number => .rule number
      | none => .item (.name name))
    | symbol => some (.item symbol)
  let rules := (grammar.productions.map fun own =>
    (own.name, (own.alternatives.map fun symbols => (symbols.filterMap step).toArray).toArray)).toArray
  { grammar, numbers, rules, nullable := nullables rules (rules.size + 1) (rules.map fun _ => false) }

/-- How far an alternative of a production is, and where it began. -/
structure State where
  rule : Nat
  alternative : Nat
  done : Nat
  start : Nat
deriving BEq, Hashable, Inhabited

/-- How a state came about: from one before it at some place, by an item or by a production that was whole. -/
inductive Link where
  | first
  | item (before : State)
  | rule (before : State) (place : Nat) (whole : State)
deriving Inhabited

/-- The states of a place, in the order in which they came, with the first way to each, and which wait for a production. -/
structure Place where
  states : Array State := #[]
  links : Std.HashMap State Link := {}
  waiting : Std.HashMap Nat (Array State) := {}
  asked : Std.HashMap Nat Unit := {}
deriving Inhabited

/-- Whether an item is one that a grammar takes: `Grammar.takes` with the numbers that are there. -/
def Table.takes (own : Table) (symbol : Symbol) (token : Token) : Bool :=
  match symbol with
  | .name name => own.grammar.isA token.item name
  | _ => own.grammar.takes symbol token

/-- With a state more, if the text can go on with it: one that needs an item which is not there is left out. -/
def Table.add (own : Table) (next : Option Token) (place : Place) (state : State) (link : Link) : Place :=
  if place.links.contains state then place
  else
    let steps := ((own.rules[state.rule]?.getD default).2[state.alternative]?.getD #[])
    match steps[state.done]? with
    | some (.item symbol) =>
      if next.any (own.takes symbol) then
        { place with states := place.states.push state, links := place.links.insert state link } else place
    | some (.rule number) =>
      { place with states := place.states.push state, links := place.links.insert state link,
                   waiting := place.waiting.insert number ((place.waiting[number]?.getD #[]).push state) }
    | none => { place with states := place.states.push state, links := place.links.insert state link }

/-- What a state brings at its own place. -/
def Table.go (own : Table) (before : Array Place) (here : Nat) (next : Option Token) (place : Place) (state : State) : Place :=
  let steps := ((own.rules[state.rule]?.getD default).2[state.alternative]?.getD #[])
  match steps[state.done]? with
  | some (.item _) => place
  | some (.rule number) =>
    let place := if place.asked.contains number then place
      else (List.range (own.rules[number]?.getD default).2.size).foldl (fun place alternative =>
        own.add next place { rule := number, alternative, done := 0, start := here } .first)
        { place with asked := place.asked.insert number () }
    if own.nullable[number]?.getD false then
      -- A production that gives nothing is whole here at once.
      own.add next place { state with done := state.done + 1 }
        (.rule state here { rule := number, alternative := (own.rules[number]?.getD default).2.size, done := 0, start := here })
    else place
  | none =>
    if state.start = here then place
    else
      let waiting := (before[state.start]?.getD default).waiting[state.rule]?.getD #[]
      waiting.foldl (fun place one => own.add next place { one with done := one.done + 1 } (.rule one state.start state)) place

/-- All that the states of a place bring there; `fuel` is as many as there can be. -/
def Table.close (own : Table) (before : Array Place) (here : Nat) (next : Option Token) : (fuel i : Nat) → Place → Place
  | 0, _, place => place
  | fuel + 1, i, place => match place.states[i]? with
    | some state => own.close before here next fuel (i + 1) (own.go before here next place state)
    | none => place

/-- How many states a place can have: each alternative at each of its steps, for each place where it can have begun. -/
def Table.most (own : Table) (here : Nat) : Nat :=
  (own.rules.foldl (fun n (_, alternatives) => alternatives.foldl (fun n steps => n + steps.size + 1) n) 0) * (here + 1) + 1

/-- The places behind the first `here` ones. -/
def Table.places (own : Table) : (tokens : List Token) → (here : Nat) → Array Place → Array Place
  | [], _, before => before
  | _ :: more, here, before =>
    let last := before[here]?.getD default
    let next := more.head?
    let place := last.states.foldl (fun place state =>
      match ((own.rules[state.rule]?.getD default).2[state.alternative]?.getD #[])[state.done]? with
      | some (.item _) => own.add next place { state with done := state.done + 1 } (.item state)
      | _ => place) ({} : Place)
    if place.states.isEmpty then before.push place
    else own.places more (here + 1) (before.push (own.close before (here + 1) next (own.most (here + 1)) 0 place))

/-- A tree without an item for a production that can have one. -/
def Table.nothing (own : Table) : (fuel number : Nat) → Option Tree
  | 0, _ => none
  | fuel + 1, number => do
    let (name, alternatives) ← own.rules[number]?
    let i ← (List.range alternatives.size).find? fun i => (alternatives[i]?.getD #[]).all fun
      | .item _ => false
      | .rule other => own.nullable[other]?.getD false && other != number
    let parts ← (alternatives[i]?.getD #[]).toList.mapM fun
      | .item _ => none
      | .rule other => own.nothing fuel other
    return .node name i parts

/-- The parts of a state at a place, the last one first. -/
def Table.parts (own : Table) (places : Array Place) (tokens : Array Token) : (fuel : Nat) → State → (here : Nat) → Option (List Tree)
  | 0, _, _ => none
  | fuel + 1, state, here => do
    match ← (places[here]?.getD default).links[state]? with
    | .first => return []
    | .item before =>
      let token ← tokens[here - 1]?
      return .item token :: (← own.parts places tokens fuel before (here - 1))
    | .rule before place whole =>
      let (name, alternatives) ← own.rules[whole.rule]?
      let tree ← if whole.alternative = alternatives.size then own.nothing (own.rules.size + 1) whole.rule
        else (own.parts places tokens fuel whole here).map fun parts => Tree.node name whole.alternative parts.reverse
      return tree :: (← own.parts places tokens fuel before place)

/-- The first place for a production, with these alternatives of it going on. -/
def Table.begin (own : Table) (number : Nat) (next : Option Token) : Place :=
  let first := (List.range (own.rules[number]?.getD default).2.size).foldl (fun place alternative =>
    own.add next place { rule := number, alternative, done := 0, start := 0 } .first)
    ({ asked := ({} : Std.HashMap Nat Unit).insert number () } : Place)
  own.close #[] 0 next (own.most 0) 0 first

/-- Whether a place has a production whole that began at the first one, by an alternative of it. -/
def Table.whole? (own : Table) (number : Nat) (place : Place) : Option State :=
  (List.range (own.rules[number]?.getD default).2.size).findSome? fun alternative =>
    let state : State := { rule := number, alternative
                           done := ((own.rules[number]?.getD default).2[alternative]?.getD #[]).size, start := 0 }
    if place.links.contains state then some state else none

/-- Whether an item can be the first one of what a production says. -/
def Table.canBegin (own : Table) (start : String) (token : Token) : Bool :=
  match own.numbers[start]? with
  | none => false
  | some number => (own.begin number (some token)).states.any fun state =>
      match ((own.rules[state.rule]?.getD default).2[state.alternative]?.getD #[])[state.done]? with
      | some (.item _) => true
      | _ => false

/-- How many items from the first one on can be what a production says: all numbers for which that is so, the largest first. -/
def Table.lengths (own : Table) (start : String) (tokens : List Token) : List Nat :=
  match own.numbers[start]? with
  | none => []
  | some number =>
    let places := own.places tokens 0 #[own.begin number tokens.head?]
    ((List.range places.size).filter fun i => (own.whole? number (places[i]?.getD default)).isSome).reverse

/-- What is wrong with a text for a grammar: how many items were read, and which could have come. -/
structure Refusal where
  read : Nat
  wanted : List String
deriving Repr

/-- The items as what a production says, all of them. -/
def Table.parse (own : Table) (start : String) (tokens : List Token) : Except Refusal Tree := do
  let some number := own.numbers[start]? | throw ⟨0, []⟩
  let all := tokens.toArray
  let places := own.places tokens 0 #[own.begin number tokens.head?]
  let refusal (_ : Unit) : Refusal :=
    let last := places.size - 1 - (if (places.back?.getD default).states.isEmpty then 1 else 0)
    let waiting := (places[last]?.getD default).asked.keys.filterMap fun number => (own.rules[number]?).map (·.1)
    ⟨last, waiting⟩
  if places.size != all.size + 1 then throw (refusal ())
  let end_ := places[all.size]?.getD default
  let some whole := own.whole? number end_ | throw (refusal ())
  let some parts := own.parts places all ((own.rules.size + 2) * (all.size + 2) * 8) whole all.size | throw (refusal ())
  let tree := Tree.node start whole.alternative parts.reverse
  if tree.fits own.grammar (.name start) && tree.tokens == tokens then return tree else throw (refusal ())

/-- spec 063 FR8: what is read is a tree of the grammar, and its leaves are the items that were read. -/
theorem parse_derives (own : Table) (start : String) (tokens : List Token) (tree : Tree) (h : own.parse start tokens = .ok tree) :
    Derives own.grammar (.name start) tree ∧ tree.tokens = tokens := by
  unfold Table.parse at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | (simp at h; done)
    | (rename_i hf
       simp only [Except.ok.injEq] at h
       subst h
       simp only [Bool.and_eq_true, beq_iff_eq] at hf
       exact ⟨fits_derives _ _ _ hf.1, hf.2⟩)

end Crypto.Asn1
