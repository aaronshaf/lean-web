/-!
# What the language of the source is written in

Lean's own types for the numbers, bytes, characters and lists of the WebAssembly specification (1.1-syntax.values), each with the
partial function that the source has as a constructor, and a few functions that the generated definitions share (spec 016 FR1). The
generator checks that the source defines each of these types as it did when this was written.
-/

namespace Wasm

/-- `uN(N)`: the natural numbers below 2^N. -/
abbrev uN (N : Nat) := BitVec N

/-- `n` as a `uN(N)`, if it is one. -/
def uN.mk? (N n : Nat) : Option (uN N) := if n < 2 ^ N then some (BitVec.ofNat N n) else none

/-- A `uN(N)` is made of the number that it is read as. -/
theorem uN.mk?_eq_some {N n : Nat} {c : uN N} : uN.mk? N n = some c ↔ c.toNat = n := by
  unfold uN.mk?
  split
  · next h =>
    rw [Option.some.injEq]
    constructor
    · rintro rfl
      simpa using Nat.mod_eq_of_lt h
    · rintro rfl
      simp
  · next h =>
    simp only [reduceCtorEq, false_iff]
    rintro rfl
    exact h c.isLt

/-- `sN(N)`: the integers from -2^(N-1) to 2^(N-1) - 1. The source has none for N = 0. -/
abbrev sN (N : Nat) := BitVec N

/-- `i` as an `sN(N)`, if it is one. -/
def sN.mk? (N : Nat) (i : Int) : Option (sN N) :=
  if 0 < N ∧ -(2 ^ (N - 1) : Int) ≤ i ∧ i < 2 ^ (N - 1) then some (BitVec.ofInt N i) else none

/-- An `sN(N)` is made of the number that it is read as. -/
theorem sN.mk?_eq_some {N : Nat} {i : Int} {c : sN N} : sN.mk? N i = some c ↔ 0 < N ∧ c.toInt = i := by
  unfold sN.mk?
  split
  · next h =>
    rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨h.1, BitVec.toInt_ofInt_eq_self h.1 h.2.1 h.2.2⟩
    · rintro ⟨_, rfl⟩
      simp
  · next h =>
    simp only [reduceCtorEq, false_iff]
    rintro ⟨positive, rfl⟩
    exact h ⟨positive, BitVec.le_toInt c, BitVec.toInt_lt⟩

/-- `byte`: the numbers from 0 to 255. -/
abbrev Byte := UInt8

/-- `n` as a byte, if it is one. -/
def Byte.mk? (n : Nat) : Option Byte := if n < 256 then some (UInt8.ofNat n) else none

/-- A byte is made of the number that it is read as. -/
theorem Byte.mk?_eq_some {n : Nat} {b : Byte} : Byte.mk? n = some b ↔ b.toNat = n := by
  unfold Byte.mk?
  split
  · next h =>
    rw [Option.some.injEq]
    constructor
    · rintro rfl
      simpa using Nat.mod_eq_of_lt h
    · rintro rfl
      simp
  · next h =>
    simp only [reduceCtorEq, false_iff]
    rintro rfl
    exact h b.toNat_lt

/-- `bit`: 0 or 1. -/
abbrev Bit := BitVec 1

/-- `n` as a bit, if it is one. -/
def Bit.mk? (n : Nat) : Option Bit := uN.mk? 1 n

/-- The Unicode scalar value `n`, if it is one: `char` of the source is Lean's `Char`. -/
def Char.mk? (n : Nat) : Option Char := if h : n.isValidChar then some (Char.ofNatAux n h) else none

/-- A character is made of the number that it is read as. -/
theorem Char.mk?_eq_some {n : Nat} {c : Char} : Char.mk? n = some c ↔ c.toNat = n := by
  unfold Char.mk?
  split
  · next h =>
    rw [Option.some.injEq]
    constructor
    · rintro rfl
      rfl
    · rintro rfl
      exact Char.ext (UInt32.toNat_inj.mp rfl)
  · next h =>
    simp only [reduceCtorEq, false_iff]
    rintro rfl
    exact h c.valid

/-- `name`: a sequence of characters. -/
abbrev Name := List Char

/-- What a grammar of characters derives, in a sequence of tokens: a token, or nothing where it derives the empty string. -/
inductive Lexeme {α : Type} (G : List Char → α → Prop) : List String → α → Prop where
  | nothing {v : α} : G [] v → Lexeme G [] v
  | token {t : String} {v : α} : t ≠ "" → G t.toList v → Lexeme G [t] v

/-- `$utf8single(ch)`: the bytes of a character in UTF-8. The source says of which bytes a character is the number, and not how to
find them; that these are the ones it means is `Wasm.Spec.utf8single_iff`. -/
def Spec.utf8single (ch : Char) : List Byte := String.utf8EncodeChar ch

/-- The integer that a rational number is, if it is one. -/
def Rat.toInt? (q : Rat) : Option Int := if q.den = 1 then some q.num else none

/-- The natural number that a rational number is, if it is one. -/
def Rat.toNat? (q : Rat) : Option Nat := (Rat.toInt? q).bind Int.toNat?

/-! ## The three functions on rational numbers that no clause can compute

The clauses from the document's chapter on numerics are written with them, and with nothing else that is written by hand
(`numerics.spectec` of `wasm-gen`). -/

/-- `$floorz(q)`: the integer `i` with `i ≤ q < i + 1`. -/
def Spec.floorz (q : Rat) : Int := q.floor

/-- spec 016 FR1: what `$floorz` is, and that there is only one such integer. -/
theorem Spec.floorz_iff {q : Rat} {i : Int} : Spec.floorz q = i ↔ (i : Rat) ≤ q ∧ q < i + 1 := by
  unfold Spec.floorz
  constructor
  · rintro rfl
    exact ⟨Rat.floor_le q, by simpa using Rat.lt_floor_add_one q⟩
  · rintro ⟨low, high⟩
    have a : i ≤ q.floor := Rat.le_floor_iff.mpr low
    have b : q.floor < i + 1 := Rat.floor_lt_iff.mpr (by simpa using high)
    omega

/-- The power of two with an exponent that can be negative. -/
def twoTo (i : Int) : Rat := if 0 ≤ i then ((2 ^ i.toNat : Nat) : Rat) else 1 / ((2 ^ (-i).toNat : Nat) : Rat)

/-- `$log2z(q)`: the integer `i` with `2^i ≤ q < 2^(i + 1)`, for a positive number. The difference between the lengths of the
numerator and the denominator is that, or one more. -/
def Spec.log2z (q : Rat) : Option Int :=
  if 0 < q then
    let i : Int := (q.num.toNat.log2 : Int) - (q.den.log2 : Int)
    some (if twoTo i ≤ q then i else i - 1)
  else none

/-- The root of `n` from its highest bit on: `s` has the bits above bit `k`. -/
def rootBits (n : Nat) : (k s : Nat) → Nat
  | 0, s => s
  | k + 1, s => if (s + 2 ^ k) * (s + 2 ^ k) ≤ n then rootBits n k (s + 2 ^ k) else rootBits n k s

/-- `$sqrtz(q)`: the natural number `n` with `n^2 ≤ q < (n + 1)^2`, for a number that is not negative. -/
def Spec.sqrtz (q : Rat) : Option Nat :=
  if 0 ≤ q then some (rootBits q.floor.toNat (q.floor.toNat.log2 / 2 + 1) 0) else none

/-! Lean decides what holds of all numbers of a width by trying each of them, also when it is only about those in a sequence.
These instances come before that one: they only try what the sequence has. -/

instance (priority := high) {α : Type} (xs : List α) (p : α → Prop) [DecidablePred p] : Decidable (∀ x ∈ xs, p x) :=
  List.decidableBAll p xs

instance (priority := high) {α : Type} (xs : List α) (p : α → Prop) [DecidablePred p] : Decidable (∃ x ∈ xs, p x) :=
  List.decidableBEx p xs

instance (priority := high) {α : Type} (x? : Option α) (p : α → Prop) [DecidablePred p] : Decidable (∀ x ∈ x?, p x) :=
  Option.decidableForallMem x?

instance (priority := high) {α : Type} (x? : Option α) (p : α → Prop) [DecidablePred p] : Decidable (∃ x ∈ x?, p x) :=
  Option.decidableExistsMem x?

/-- Both of two optional values. -/
def zip? {α β : Type} : Option α → Option β → Option (α × β)
  | some a, some b => some (a, b)
  | _, _ => none

/-- The list as lists of `n` elements, if it can be cut into them. -/
def chunks? {α : Type} (n : Nat) (xs : List α) : Option (List (List α)) :=
  go xs.length xs
where
  /-- With at most `fuel` more lists. -/
  go : Nat → List α → Option (List (List α))
    | _, [] => some []
    | 0, _ => none
    | fuel + 1, xs => if n ≤ xs.length then (go fuel (xs.drop n)).map (xs.take n :: ·) else none

end Wasm
