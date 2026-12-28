import Crypto.Basic.Lemmas

/-!
# 256 numbers of d bits as 32 d bytes

ML-KEM (FIPS 203, Algorithms 5 and 6) and ML-DSA (FIPS 204, Algorithms 16 to 19) write 256 numbers of d bits each one after the
other: the bits of each number, and those of each byte, with the least significant first. So the bytes are, in little-endian order,
those of the number Σ F[i] 2^(d i). Reading gives back what was written (`unpack_pack`), and bytes have one reading, which writes them
again (`pack_unpack`).
-/

namespace Crypto.Lattice

/-- Σ l[i] 2^(d i). -/
def join (d : Nat) (l : List Nat) : Nat := l.foldr (fun x n => n <<< d + x) 0

/-- 256 numbers of d bits as bytes. -/
def pack (d : Nat) (F : Vector Nat 256) : ByteArray := ofNatLE (32 * d) (join d F.toList)

/-- The 256 numbers of d bits that bytes are. -/
def unpack (d : Nat) (B : ByteArray) : Vector Nat 256 :=
  let n := toNatLE B
  Vector.ofFn fun i => (n >>> (d * i.val)) % 2 ^ d

theorem size_pack (d : Nat) (F : Vector Nat 256) : (pack d F).size = 32 * d := size_ofNatLE _ _

theorem unpack_lt (d : Nat) (B : ByteArray) {i : Nat} (hi : i < 256) : (unpack d B)[i] < 2 ^ d := by
  simp only [unpack, Vector.getElem_ofFn]; exact Nat.mod_lt _ (Nat.two_pow_pos d)

theorem join_cons (d x : Nat) (l : List Nat) : join d (x :: l) = join d l * 2 ^ d + x := by
  rw [join, List.foldr_cons, ← join, Nat.shiftLeft_eq]

theorem join_lt (d : Nat) (l : List Nat) (h : ∀ x ∈ l, x < 2 ^ d) : join d l < 2 ^ (d * l.length) := by
  induction l with
  | nil => simp [join]
  | cons x l ih =>
    have rest := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have first := h x List.mem_cons_self
    rw [join_cons, List.length_cons, Nat.mul_succ, Nat.pow_add]
    calc join d l * 2 ^ d + x < join d l * 2 ^ d + 2 ^ d := by omega
      _ = (join d l + 1) * 2 ^ d := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ rest

/-- Number i of what numbers of d bits were joined to. -/
theorem join_get (d : Nat) (l : List Nat) (h : ∀ x ∈ l, x < 2 ^ d) (i : Nat) (hi : i < l.length) :
    (join d l >>> (d * i)) % 2 ^ d = l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x l ih =>
    have first := h x List.mem_cons_self
    rw [join_cons]
    cases i with
    | zero => rw [Nat.mul_zero, Nat.shiftRight_zero, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt first]; rfl
    | succ i =>
      rw [Nat.mul_succ, Nat.add_comm (d * i), Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ d,
        Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos d), Nat.div_eq_of_lt first, Nat.zero_add]
      exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) i (by simpa using hi)

/-- The numbers of d bits of a number, joined. -/
theorem join_split (d n k : Nat) : join d (List.ofFn fun i : Fin k => (n >>> (d * i.val)) % 2 ^ d) = n % 2 ^ (d * k) := by
  induction k generalizing n with
  | zero => simp [join, Nat.mod_one]
  | succ k ih =>
    rw [List.ofFn_succ, join_cons]
    have shifted : (fun i : Fin k => (n >>> (d * i.succ.val)) % 2 ^ d) = fun i : Fin k => ((n / 2 ^ d) >>> (d * i.val)) % 2 ^ d := by
      funext i
      rw [Fin.val_succ, Nat.mul_succ, Nat.add_comm (d * i.val), Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ d]
    rw [shifted, ih, Fin.val_zero, Nat.mul_zero, Nat.shiftRight_zero, Nat.mul_succ, Nat.add_comm (d * k), Nat.pow_add, Nat.mod_mul]
    rw [Nat.mul_comm (2 ^ d), Nat.add_comm]

theorem bytes_bits (d : Nat) : 256 ^ (32 * d) = 2 ^ (d * 256) := by
  rw [show 256 = 2 ^ 8 from rfl, ← Nat.pow_mul, show 8 * (32 * d) = d * 2 ^ 8 by omega]

/-- spec 063 FR7: what was written is read back, for all numbers of d bits. -/
theorem unpack_pack {d : Nat} {F : Vector Nat 256} (h : ∀ x ∈ F, x < 2 ^ d) : unpack d (pack d F) = F := by
  have small := join_lt d F.toList fun x hx => h x (Vector.mem_toList_iff.mp hx)
  rw [Vector.length_toList] at small
  have number : toNatLE (pack d F) = join d F.toList := toNatLE_ofNatLE (by rw [bytes_bits]; exact small)
  apply Vector.ext
  intro i hi
  simp only [unpack, Vector.getElem_ofFn, number]
  rw [join_get d F.toList (fun x hx => h x (Vector.mem_toList_iff.mp hx)) i (by simpa using hi)]
  simp

/-- spec 063 FR7: what is read is written back, for all bytes. -/
theorem pack_unpack {d : Nat} {B : ByteArray} (h : B.size = 32 * d) : pack d (unpack d B) = B := by
  have small : toNatLE B < 2 ^ (d * 256) := by rw [← bytes_bits, ← h]; exact toNatLE_lt B
  rw [pack, unpack, Vector.toList_ofFn, join_split, Nat.mod_eq_of_lt small, ← h]
  exact ofNatLE_toNatLE B

end Crypto.Lattice
