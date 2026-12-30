import Ecma.Notation.Name

/-!
# The regular expressions of Web IDL's terminals

“… terminal symbols that are matched by the regular expressions (using Perl 5 regular expression syntax) as follows” (Web IDL, IDL grammar). An
expression says which texts are matched and nothing of how, so `1.0` is one |decimal|, though two of the alternatives match it. `after` is what is left
of an expression behind a scalar value: the texts that it matches are those that the expression matches behind that one.
-/

namespace Web.Idl

inductive Pattern where
  | nothing
  /-- the empty text -/
  | empty
  /-- one scalar value of these ranges -/
  | oneOf (ranges : List (Nat × Nat))
  | both (first second : Pattern)
  | either (one other : Pattern)
  /-- `x*` -/
  | many (one : Pattern)
  /-- what two expressions match -/
  | and (one other : Pattern)
  | not (one : Pattern)
deriving DecidableEq, Repr, Inhabited

namespace Pattern

def anything : Pattern := .many (.oneOf [(0, 0x10FFFF)])

/-- A text that is written as it stands. -/
def text : List Nat → Pattern
  | [] => .empty
  | [c] => .oneOf [(c, c)]
  | c :: cs => .both (.oneOf [(c, c)]) (text cs)

/-- `x*?` in front of a text: as few as possible, so the text is only at the end. -/
def upTo (one : Pattern) (last : List Nat) : Pattern :=
  .and (.both (.many one) (text last)) (.not (.both anything (.both (text last) (.both (.oneOf [(0, 0x10FFFF)]) anything))))

/-- Whether it matches the empty text. -/
def isDone : Pattern → Bool
  | .nothing | .oneOf _ => false
  | .empty | .many _ => true
  | .both p q | .and p q => isDone p && isDone q
  | .either p q => isDone p || isDone q
  | .not p => !isDone p

/-- `both`, `either`, `and` and `not` without the parts that say nothing. An expression stays small this way, and one that matches no text is `nothing`. -/
def both' : Pattern → Pattern → Pattern
  | .nothing, _ | _, .nothing => .nothing
  | .empty, p => p
  | p, q => .both p q

def either' (p q : Pattern) : Pattern :=
  if p = .nothing ∨ p = q then q else if q = .nothing then p else if p = anything ∨ q = anything then anything else .either p q

def and' : Pattern → Pattern → Pattern
  | .nothing, _ | _, .nothing => .nothing
  | p, q => .and p q

def not' (p : Pattern) : Pattern := if p = anything then .nothing else .not p

/-- What is left of it behind a scalar value. -/
def after (c : Nat) : Pattern → Pattern
  | .nothing | .empty => .nothing
  | .oneOf ranges => if ranges.any fun range => Nat.ble range.1 c && Nat.ble c range.2 then .empty else .nothing
  | .both p q => match isDone p with
    | true => either' (both' (after c p) q) (after c q)
    | false => both' (after c p) q
  | .either p q => either' (after c p) (after c q)
  | .many p => both' (after c p) (.many p)
  | .and p q => and' (after c p) (after c q)
  | .not p => not' (after c p)

/-- How many scalar values of a text the longest match at its start has. -/
def longest (p : Pattern) (all : List Nat) : Nat := go p all 0 0
where
  go : Pattern → List Nat → (read best : Nat) → Nat
    | p, [], read, best => if isDone p then read else best
    | p, c :: cs, read, best =>
      let best := if isDone p then read else best
      if p = .nothing then best else go (after c p) cs (read + 1) best

end Pattern
end Web.Idl
