import Shaders.Wgsl.Join

/-!
# Questions that a draw decides

Whether a pixel is covered, or a depth passes its test, hangs on numbers that are only known between bounds. So an answer has the way that is taken here, and whether the other one is allowed too.
-/

namespace Shaders.Render

open Raster.Real Shaders.Wgsl

/-- An answer, and whether the other one is not allowed. -/
structure Decision where
  holds : Bool
  isSure : Bool := true
deriving DecidableEq, Repr, Inhabited

namespace Decision

/-- Both. One that surely does not hold decides it. -/
def and (a b : Decision) : Decision where
  holds := a.holds && b.holds
  isSure := (a.isSure && b.isSure) || (a.isSure && !a.holds) || (b.isSure && !b.holds)

def all (of : List Decision) : Decision := of.foldl and { holds := true }

def isPossible (d : Decision) : Bool := d.holds || !d.isSure

/-- The answer of a comparison, which is a truth value or the number 0 or 1. -/
def ofApprox : Approx → Decision
  | .bool b isSure => { holds := b, isSure }
  | .float (.finite x) range _ => { holds := x ≠ 0, isSure := range.any fun i => i.isPoint }
  | _ => { holds := true, isSure := false }

/-- What is there after a decision: one of two, or the one that is taken joined with the other. -/
def choose {α : Type} (d : Decision) (join : α → α → α) (yes no : α) : α :=
  if d.isSure then (if d.holds then yes else no) else if d.holds then join yes no else join no yes

end Decision

/-- A number that is taken, with the bounds of all that it can be. -/
structure Number where
  value : Dyadic
  range : Interval
deriving Repr, Inhabited

namespace Number

def exact (x : Dyadic) : Number := ⟨x, .point x⟩

/-- Bounds that every finite number of `f32` lies between, for a number that can be any. -/
def anywhere : Interval := ⟨-twoTo 128, twoTo 128⟩

/-- A floating point number that is finite. One without bounds can be any, and is taken as it is. -/
def of? : Approx → Option Number
  | .float (.finite x) range _ => some ⟨x, range.getD anywhere⟩
  | _ => none

def neg (a : Number) : Number := ⟨-a.value, a.range.neg⟩
def add (a b : Number) : Number := ⟨a.value + b.value, a.range.add b.range⟩
def sub (a b : Number) : Number := a.add b.neg
def mul (a b : Number) : Number := ⟨a.value * b.value, a.range.mul b.range⟩
def times (k : Dyadic) (a : Number) : Number := (exact k).mul a
def sum (all : List Number) : Number := all.foldl add (exact 0)

/-- A quotient to 64 binary digits, if the divisor is not 0. If it could be, the quotient can be any number. -/
def div? (a b : Number) : Option Number :=
  if b.value = 0 then none else some ⟨(quotient 64 a.value b.value).middle, if b.range.has 0 then anywhere else a.range.div 64 b.range⟩

/-- The same number with these bounds too. -/
def hull (a : Number) (more : Interval) : Number := ⟨a.value, a.range.hull more⟩

/-- Whether it is not less than 0. -/
def isPositive (a : Number) : Decision := { holds := 0 ≤ a.value, isSure := 0 ≤ a.range.low ∨ a.range.high < 0 }

/-- The nearest number of a floating point type, with what its rounding can make of it. -/
def toApprox (a : Number) (f : Format := binary32) : Approx := .float (roundNearest f a.value) (roundedRange f a.range) none

end Number

end Shaders.Render
