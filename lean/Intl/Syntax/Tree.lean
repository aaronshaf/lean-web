import Intl.Syntax.Accepts

/-!
# What a text is made of

`Grammar.accepts` says whether a production matches a text; `Grammar.parse?` says how: which productions its parts are. What a text of UTS #35 means, such
as the condition of a plural rule or an identifier of a unit, is read from this tree.
-/

namespace Intl.Syntax

open Ecma (Name find?)

/-- A part of a text: what a production matched, with its parts, or one character that no production below it has. -/
inductive Tree where
  | node (name : Name) (parts : List Tree)
  | unit (c : Nat)
deriving Repr, Inhabited

namespace Tree

mutual

/-- The characters of a part. -/
def units : Tree → List Nat
  | node _ parts => unitsOfAll parts
  | unit c => [c]

def unitsOfAll : List Tree → List Nat
  | [] => []
  | t :: ts => t.units ++ unitsOfAll ts

end

def parts : Tree → List Tree
  | node _ parts => parts
  | unit _ => []

/-- Is this what a production matched? -/
def isA (n : Name) : Tree → Bool
  | node m _ => m == n
  | unit _ => false

/-- The parts that a production matched, in their order. -/
def all (t : Tree) (n : Name) : List Tree := t.parts.filter (·.isA n)

mutual

/-- The parts that a production matched, however deep they are, in their order; not those inside of one that is found. -/
def deep (n : Name) : Tree → List Tree
  | unit _ => []
  | node m parts => if m == n then [node m parts] else deepOfAll n parts

def deepOfAll (n : Name) : List Tree → List Tree
  | [] => []
  | t :: ts => t.deep n ++ deepOfAll n ts

end

/-- The characters of the part that no production below it has: the marks and the words of the notation. -/
def own (t : Tree) : List Nat := t.parts.filterMap fun
  | unit c => some c
  | node _ _ => none

/-- The number that decimal digits are. -/
def number (t : Tree) : Nat := t.units.foldl (fun n c => n * 10 + (c - 48)) 0

/-- The part as a text of Lean. -/
def text (t : Tree) : String := String.ofList (t.units.map Char.ofNat)

end Tree

/-- The parts of a match at the beginning of a text, and what stands behind it. -/
abbrev Parse := List Tree × List Nat

/-- Two lists as one, with one way for each end: the first. -/
def mergeParses (a b : List Parse) : List Parse := a ++ b.filter fun p => !a.any fun q => q.2 == p.2

/-- What a function finds behind each of some matches, all together. -/
def forEachParse (f : List Nat → List Parse) : List Parse → List Parse
  | [] => []
  | (ts, s) :: ps => mergeParses ((f s).map fun (us, t) => (ts ++ us, t)) (forEachParse f ps)

/-- The matches at the beginning of a text, as `restsWithin` finds them, one for each way that a match can end. -/
def parsesWithin (g : Productions) : (fuel : Nat) → Expression → List Nat → List Parse
  | 0, _, _ => []
  | _ + 1, .text units, s => match behind units s with
    | some t => [(units.map .unit, t)]
    | none => []
  | _ + 1, .set ranges, s => match s with
    | [] => []
    | c :: t => if isIn c ranges then [([.unit c], t)] else []
  | fuel + 1, .name n, s => match find? n g with
    | some e => (parsesWithin g fuel e s).map fun (ts, t) => ([.node n ts], t)
    | none => []
  | fuel + 1, .sequence a b, s => forEachParse (parsesWithin g fuel b) (parsesWithin g fuel a s)
  | fuel + 1, .choice a b, s => mergeParses (parsesWithin g fuel a s) (parsesWithin g fuel b s)
  | fuel + 1, .repeated a least most, s =>
    if most.any (Nat.blt · least) then []
    else if most = some 0 then [([], s)]
    else
      let ps := parsesWithin g fuel a s
      let least := if ps.any fun p => p.2 == s then 0 else least
      let more := forEachParse (parsesWithin g fuel (.repeated a (least - 1) (oneLess most))) (ps.filter fun p => Nat.blt p.2.length s.length)
      if least = 0 then mergeParses more [([], s)] else more

/-- What a text is, if a production matches all of it. -/
def Grammar.parse? (g : Grammar) (n : Name) (s : List Nat) : Option Tree :=
  match (parsesWithin g.productions (depth g.productions (.name n) s.length) (.name n) s).find? fun p => p.2.isEmpty with
  | some ([t], _) => some t
  | _ => none

/-! ## A tree is there exactly for the texts that match -/

theorem behind_of_merge {a b : List Parse} {t : List Nat} : (∃ p ∈ mergeParses a b, p.2 = t) ↔ (∃ p ∈ a, p.2 = t) ∨ ∃ p ∈ b, p.2 = t := by
  simp only [mergeParses, List.mem_append, List.mem_filter]
  constructor
  · rintro ⟨p, h | ⟨h, -⟩, rfl⟩
    · exact .inl ⟨p, h, rfl⟩
    · exact .inr ⟨p, h, rfl⟩
  · rintro (⟨p, h, rfl⟩ | ⟨p, h, rfl⟩)
    · exact ⟨p, .inl h, rfl⟩
    · by_cases ha : (a.any fun q => q.2 == p.2) = true
      · obtain ⟨q, hq, he⟩ := List.any_eq_true.mp ha
        exact ⟨q, .inl hq, by simpa using he⟩
      · exact ⟨p, .inr ⟨h, by rw [Bool.not_eq_true] at ha; rw [ha]; rfl⟩, rfl⟩

theorem behind_of_forEach {f : List Nat → List Parse} {t : List Nat} : ∀ {ps : List Parse},
    (∃ p ∈ forEachParse f ps, p.2 = t) ↔ ∃ p ∈ ps, ∃ q ∈ f p.2, q.2 = t
  | [] => by simp [forEachParse]
  | (ts, s) :: ps => by
    simp only [forEachParse, behind_of_merge, behind_of_forEach, List.mem_map, List.mem_cons]
    constructor
    · rintro (⟨-, ⟨⟨us, u⟩, h, rfl⟩, rfl⟩ | ⟨p, hp, h⟩)
      · exact ⟨(ts, s), .inl rfl, (us, u), h, rfl⟩
      · exact ⟨p, .inr hp, h⟩
    · rintro ⟨p, rfl | hp, q, hq, rfl⟩
      · exact .inl ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      · exact .inr ⟨p, hp, q, hq, rfl⟩

/-- The two searches find the same ends. -/
theorem behind_of_parses (g : Productions) (t : List Nat) : ∀ (fuel : Nat) (e : Expression) (s : List Nat),
    (∃ p ∈ parsesWithin g fuel e s, p.2 = t) ↔ t ∈ restsWithin g fuel e s := by
  intro fuel
  induction fuel generalizing t with
  | zero => intro e s; simp [parsesWithin, restsWithin]
  | succ fuel ih =>
    intro e s
    have each {f : Expression} {ps : List Parse} {ss : List (List Nat)} (h : ∀ u, (∃ p ∈ ps, p.2 = u) ↔ u ∈ ss) :
        (∃ p ∈ forEachParse (parsesWithin g fuel f) ps, p.2 = t) ↔ t ∈ forEach (restsWithin g fuel f) ss := by
      rw [behind_of_forEach, mem_forEach]
      constructor
      · rintro ⟨p, hp, hq⟩; exact ⟨p.2, (h _).mp ⟨p, hp, rfl⟩, (ih t f p.2).mp hq⟩
      · rintro ⟨u, hu, ht⟩
        obtain ⟨p, hp, rfl⟩ := (h u).mpr hu
        exact ⟨p, hp, (ih t f p.2).mpr ht⟩
    cases e with
    | text units => cases h : behind units s <;> simp [parsesWithin, restsWithin, h, eq_comm]
    | set ranges => cases s with
      | nil => simp [parsesWithin, restsWithin]
      | cons c s => by_cases h : isIn c ranges <;> simp [parsesWithin, restsWithin, h, eq_comm]
    | name n =>
      cases h : find? n g with
      | none => simp [parsesWithin, restsWithin, h]
      | some e =>
        simp only [parsesWithin, restsWithin, h, ← ih t e s, List.mem_map]
        constructor
        · rintro ⟨-, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, rfl⟩
        · rintro ⟨p, hp, rfl⟩; exact ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    | sequence a b => simp only [parsesWithin, restsWithin]; exact each fun u => ih u a s
    | choice a b => simp only [parsesWithin, restsWithin, behind_of_merge, mem_merge, ih]
    | repeated a least most =>
      have hself : ((parsesWithin g fuel a s).any fun p => p.2 == s) = (restsWithin g fuel a s).contains s := by
        rw [Bool.eq_iff_iff, List.any_eq_true, List.contains_iff_mem, ← ih s a s]
        simp
      have hless (u : List Nat) : (∃ p ∈ (parsesWithin g fuel a s).filter fun p => Nat.blt p.2.length s.length, p.2 = u) ↔
          u ∈ (restsWithin g fuel a s).filter fun u => Nat.blt u.length s.length := by
        simp only [List.mem_filter, ← ih u a s]
        constructor
        · rintro ⟨p, ⟨hp, hl⟩, rfl⟩; exact ⟨⟨p, hp, rfl⟩, hl⟩
        · rintro ⟨⟨p, hp, rfl⟩, hl⟩; exact ⟨p, ⟨hp, hl⟩, rfl⟩
      simp only [parsesWithin, restsWithin, hself]
      split
      · simp
      · split
        · simp [eq_comm]
        · generalize (if (restsWithin g fuel a s).contains s then 0 else least) = least'
          split
          · rw [behind_of_merge, mem_merge, each hless]
            simp [eq_comm]
          · exact each hless

/-- spec 017 FR3: a text has a tree exactly when the production matches it. -/
theorem Grammar.parse?_isSome {g : Grammar} {n : Name} {s : List Nat} (hs : ∀ p ∈ parsesWithin g.productions
    (depth g.productions (.name n) s.length) (.name n) s, ∃ t, p.1 = [t]) : (g.parse? n s).isSome = true ↔ g.Accepts n s := by
  rw [← Grammar.accepts_iff, Grammar.accepts, List.contains_iff_mem, Grammar.rests, ← behind_of_parses]
  unfold Grammar.parse?
  cases h : (parsesWithin g.productions (depth g.productions (.name n) s.length) (.name n) s).find? fun p => p.2.isEmpty with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨p, hp, he⟩
    exact absurd (by simp [he]) (List.find?_eq_none.mp h p hp)
  | some p =>
    have hp := List.mem_of_find?_eq_some h
    obtain ⟨t, ht⟩ := hs p hp
    obtain ⟨ts, u⟩ := p
    simp only at ht
    subst ht
    have he : u = [] := by simpa using List.find?_some h
    simp only [Option.isSome_some, true_iff]
    exact ⟨_, hp, he⟩

end Intl.Syntax
