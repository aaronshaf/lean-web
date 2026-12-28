/-!
# The table of LZW

"The expander takes input from the compressed data stream and builds the code or translation table from it" (GIF89a, appendix F).
-/

namespace Compression.Lzw

/-- What a code of the table stands for: the series of values of another code, and one more value. -/
structure Entry where
  before : Nat := 0
  last : UInt8 := 0
deriving Repr, DecidableEq

/-- The entries of a table, by the numbers of their codes. -/
abbrev Table := Array Entry

/-- The entry of a code. It is all zeros where there is none. -/
def Table.entry (t : Table) (code : Nat) : Entry := t.getD code {}

/-- The table with this entry for a code, which has one, or is the first that has none. -/
def Table.enter (t : Table) (code : Nat) (e : Entry) : Table := if code < t.size then t.set! code e else t.push e

/-- The entry that was made last is that of its code, and the others are what they were. -/
theorem Table.entry_enter (t : Table) {code : Nat} (h : code ≤ t.size) (e : Entry) (other : Nat) :
    (t.enter code e).entry other = if other = code then e else t.entry other := by
  unfold enter entry
  split
  · next hc =>
    simp only [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    by_cases ho : code = other
    · subst ho
      simp only [ite_true, hc, Option.getD_some]
    · simp only [ho, ite_false, Ne.symm ho]
  · next hc =>
    have hc : code = t.size := by omega
    subst hc
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]
    split <;> rfl

theorem Table.size_enter (t : Table) {code : Nat} (h : code ≤ t.size) (e : Entry) : code < (t.enter code e).size := by
  unfold enter
  split
  · next hc => simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact hc
  · simp only [Array.size_push]; omega

end Compression.Lzw
