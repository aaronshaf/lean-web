import Crypto.Lattice.Ntt
import Crypto.Lattice.Pack

/-!
# Vectors of polynomials, and their bytes

What ML-KEM and ML-DSA do with the entries of a vector one after the other: the encodings of polynomials are joined, and each is found
again by its place.
-/

namespace Crypto.Lattice

variable {q : Nat} [NeZero q]

/-- A vector's polynomial, for a place that it has. -/
def _root_.Vector.poly {q : Nat} [NeZero q] {k : Nat} (v : Vector (Poly q) k) (i : Nat) : Poly q := v.getD i .zero

theorem poly_ofFn {k : Nat} (f : Fin k → Poly q) {i : Nat} (hi : i < k) : (Vector.ofFn f).poly i = f ⟨i, hi⟩ := by
  simp [Vector.poly, Vector.getD, hi]

theorem poly_map {k : Nat} (v : Vector (Poly q) k) (f : Poly q → Poly q) {i : Nat} (hi : i < k) : (v.map f).poly i = f (v.poly i) := by
  simp [Vector.poly, Vector.getD, hi]

theorem poly_map_getElem {α : Type} {k : Nat} (v : Vector α k) (f : α → Poly q) {i : Nat} (hi : i < k) : (v.map f).poly i = f v[i] := by
  simp [Vector.poly, Vector.getD, hi]

theorem poly_getElem {k : Nat} (v : Vector (Poly q) k) {i : Nat} (hi : i < k) : v.poly i = v[i] := by simp [Vector.poly, Vector.getD, hi]

/-! ## Bytes -/

/-- The encodings of the polynomials of a vector, one after the other. -/
def concat {k : Nat} (v : Vector ByteArray k) : ByteArray := v.foldl (· ++ ·) .empty

/-- Part `i` of a string of bytes in parts of `size` bytes. -/
def part (B : ByteArray) (size i : Nat) : ByteArray := B.extract (size * i) (size * i + size)

theorem size_foldl_append (n : Nat) (l : List ByteArray) (h : ∀ b ∈ l, b.size = n) (a : ByteArray) :
    (l.foldl (· ++ ·) a).size = a.size + l.length * n := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    rw [List.foldl_cons, ih (fun c hc => h c (List.mem_cons_of_mem _ hc)), ByteArray.size_append, h b List.mem_cons_self,
      List.length_cons, Nat.succ_mul]
    omega

theorem size_concat {k n : Nat} (v : Vector ByteArray k) (h : ∀ b ∈ v, b.size = n) : (concat v).size = k * n := by
  have : (concat v) = v.toList.foldl (· ++ ·) .empty := by
    simp [concat, Vector.foldl_toList]
  rw [this, size_foldl_append n _ (fun b hb => h b (Vector.mem_toList_iff.mp hb)), ByteArray.size_empty, Vector.length_toList, Nat.zero_add]

/-- The middle one of three parts, by its place. -/
theorem extract_middle {a b c : ByteArray} {i j : Nat} (ha : a.size = i) (hb : i + b.size = j) : (a ++ b ++ c).extract i j = b := by
  subst ha hb
  have := ByteArray.extract_append_size_add (a := a) (b := b ++ c) (i := 0) (j := b.size)
  rw [Nat.add_zero] at this
  rw [ByteArray.append_assoc, this]
  exact ByteArray.extract_append_eq_left rfl

theorem foldl_append (l : List ByteArray) (a : ByteArray) : l.foldl (· ++ ·) a = a ++ l.foldl (· ++ ·) .empty := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih => rw [List.foldl_cons, List.foldl_cons, ih, ih (.empty ++ b), ByteArray.empty_append, ByteArray.append_assoc]

theorem extract_foldl (n : Nat) (l : List ByteArray) (h : ∀ b ∈ l, b.size = n) (a rest : ByteArray) (i : Nat) (hi : i < l.length) :
    (l.foldl (· ++ ·) a ++ rest).extract (a.size + n * i) (a.size + n * i + n) = l[i] := by
  induction l generalizing a i with
  | nil => simp at hi
  | cons b l ih =>
    have hb := h b List.mem_cons_self
    cases i with
    | zero =>
      rw [List.foldl_cons, foldl_append, ByteArray.append_assoc (a := a ++ b), Nat.mul_zero, Nat.add_zero]
      exact extract_middle rfl (by rw [hb])
    | succ i =>
      have := ih (fun c hc => h c (List.mem_cons_of_mem _ hc)) (a ++ b) i (by simpa using hi)
      rw [ByteArray.size_append, hb, show a.size + n + n * i = a.size + n * (i + 1) by rw [Nat.mul_succ]; omega] at this
      exact this

/-- A part of parts of the same size, by its place. -/
theorem part_concat {k n : Nat} (v : Vector ByteArray k) (h : ∀ b ∈ v, b.size = n) (rest : ByteArray) {i : Nat} (hi : i < k) :
    part (concat v ++ rest) n i = v[i] := by
  have := extract_foldl n v.toList (fun b hb => h b (Vector.mem_toList_iff.mp hb)) .empty rest i (by simpa using hi)
  rw [ByteArray.size_empty, Nat.zero_add] at this
  have fold : concat v = v.toList.foldl (· ++ ·) .empty := by simp [concat, Vector.foldl_toList]
  rw [part, fold, this]
  simp

end Crypto.Lattice
