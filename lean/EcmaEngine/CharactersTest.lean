import EcmaEngine.Store

/-!
# Tests of what is known of the characters of a text

`Store.characters_eq` says for every List that the answer is what one finds in going through it, whatever was asked before. Here are wrong ways to go on from the last question,
refuted, and what a store knows after questions and writes.
-/

namespace EcmaEngine.CharactersTest

open Ecma

def number (n : Nat) : Val sorts := .math (.int (.ofNat n))

/-- Forty characters, of which numbers 3 and 35 were obtained from two elements of a String each. -/
def text : List Nat := (List.range 40).map fun i => if i = 3 ∨ i = 35 then 0x1F600 else 0x61 + i % 26

def textRow : Row (Val sorts) := .ofList (text.map number)

/-! ## Wrong ways to go on -/

/-- What `goTo_eq` says of `goTo`, for some way to go on: the character for a place is the one that is found from the start. -/
def GoesOn (go : (row : Row (Val sorts)) → (n unit units index : Nat) → Nat × Nat) : Prop :=
  ∀ (row : Row (Val sorts)) (cs : List Nat), natsOf row.toList = some cs → ∀ unit units index, index ≤ row.size → Passed cs units index →
    (go row (row.size - index) unit units index).2 = characterAt (units + unit) 0 cs

theorem goTo_goesOn : GoesOn goTo := fun _ cs h unit units index hi hp => by
  rw [(goTo_eq h _ unit units index (by omega) hp).1]; exact (hp unit).symm

/-- To count a character beyond U+FFFF for one element. -/
def oneEach (row : Row (Val sorts)) : (n unit units index : Nat) → Nat × Nat
  | 0, _, units, index | _, 0, units, index => (units, index)
  | n + 1, unit + 1, units, index => match row.get? index with
    | some _ => oneEach row n unit (units + 1) (index + 1)
    | none => (units, index)

/-- spec 011 FR18, spec 005 FR13: then every place behind such a character is wrong. -/
theorem not_oneEach : ¬GoesOn oneEach := fun h => by
  have := h textRow text (by decide +kernel) 10 0 0 (by decide +kernel) (.start _)
  exact absurd this (by decide +kernel)

/-- To go to the second element of a pair as if it was the next character. -/
def pastPairs (row : Row (Val sorts)) : (n unit units index : Nat) → Nat × Nat
  | 0, _, units, index | _, 0, units, index => (units, index)
  | n + 1, unit + 1, units, index => match row.get? index with
    | some (.math (.int (.ofNat c))) => match Nat.ble c 0xFFFF with
      | true => pastPairs row n unit (units + 1) (index + 1)
      | false => pastPairs row n (unit - 1) (units + 2) (index + 1)
    | _ => (units, index)

/-- spec 011 FR18, spec 005 FR13: both elements of a pair were the same character. -/
theorem not_pastPairs : ¬GoesOn pastPairs := fun h => by
  have := h textRow text (by decide +kernel) 4 0 0 (by decide +kernel) (.start _)
  exact absurd this (by decide +kernel)

/-! ## What is known of a List -/

/-- The cells with the text at the address 0, and what is known of it. -/
structure Shown where
  row : Row (Val sorts) := textRow
  known : Trie (Option Characters) := .leaf

def Shown.ask (s : Shown) (unit : Nat) : Option (Nat × Nat) × Shown :=
  match charactersIn s.known 0 s.row unit with
  | (found, known) => (found, { s with known })

/-- The largest character that is known, and how far the last question came. -/
def Shown.state (s : Shown) : Option (Nat × Nat × Nat) :=
  match s.known.get? 0 with
  | some (some c) => some (c.largest, c.units, c.index)
  | _ => none

/-- spec 011 FR18: the first question goes through the text, and the next ones go on from there; one about a place before that is answered, too, and changes nothing. A short List is
not remembered, and neither is one with something else than characters. -/
theorem a_text_is_gone_through_once :
    let asked := (({} : Shown).ask 0).2
    let more := (asked.ask 38).2
    ({} : Shown).state = none ∧ (({} : Shown).ask 0).1 = some (0x1F600, 0) ∧ asked.state = some (0x1F600, 0, 0) ∧
      (asked.ask 38).1 = some (0x1F600, 36) ∧ more.state = some (0x1F600, 38, 36) ∧ (more.ask 37).1 = some (0x1F600, 35) ∧ (more.ask 37).2.state = more.state ∧
      (more.ask 5).1 = some (0x1F600, 4) ∧ (more.ask 4).1 = some (0x1F600, 3) ∧ (more.ask 100).1 = some (0x1F600, 40) ∧
      (({ row := .ofList [number 1, number 2] } : Shown).ask 1).2.state = none ∧
      (({ row := textRow.push .undefined } : Shown).ask 1).1 = none ∧ (({ row := textRow.push .undefined } : Shown).ask 1).2.state = none := by
  decide +kernel

/-- Two Lists with the text, at the addresses 0 and 1. -/
def two : Memory Cell 2 :=
  let list : Cell := { kind := n%"List" }
  ((Memory.of .leaf : Memory Cell 0).push (list.withElems textRow)).push (list.withElems textRow)

/-- What is known after both were asked. -/
def asked : Texts two :=
  let first : Texts two := ⟨_, Texts.nothing.snd 0 38⟩
  ⟨_, first.snd 1 5⟩

/-- How far the last question about each of the two came. -/
def reached {cells : Memory Cell 2} (x : Texts cells) : List (Option Nat) := [0, 1].map fun r => match x.1.get? r with
  | some (some c) => some c.index
  | _ => none

/-- spec 011 FR18: after a write to one of the Lists nothing is known of it any more, and what is known of the other stays. A new cell changes nothing. -/
theorem a_write_forgets_one : reached asked = [some 36, some 4] ∧ reached (asked.after (fun c => c.withElems (c.elems.push (number 5))) 0) = [none, some 4] ∧
    reached (asked.after (fun c => { c with fields := setIn n%"Key" .null c.fields }) 7) = [some 36, some 4] ∧
    ((asked.new (c := { kind := n%"List" }) rfl).1.get? 0).isSome = true := by
  decide +kernel

/-- spec 005 FR13, spec 011 FR18: it has to be forgotten: what was known of the characters before the write is wrong after it. -/
theorem not_keeping_after_a_write : ∃ (x : Trie (Option Characters)) (c : Characters), (∀ r c, x.get? r = some (some c) → c.IsOf (elemsAt two r)) ∧ x.get? 0 = some (some c) ∧
    ¬c.IsOf (elemsAt (two.modify (fun c => c.withElems (c.elems.push (number 0x10FFFF))) 0) 0) := by
  refine ⟨asked.1, ⟨0x1F600, 38, 36⟩, asked.2, by decide +kernel, ?_⟩
  rintro ⟨cs, hcs, hl, _⟩
  have : natsOf (elemsAt (two.modify (fun c => c.withElems (c.elems.push (number 0x10FFFF))) 0) 0).toList = some (text ++ [0x10FFFF]) := by decide +kernel
  rw [this] at hcs
  cases hcs
  exact absurd hl (by decide +kernel)

end EcmaEngine.CharactersTest
