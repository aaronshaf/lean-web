import Crypto.Lattice.Rounding
import Crypto.Lattice.Short

/-!
# The bytes of ML-DSA's keys and signatures

FIPS 204, 7.1 and 7.2: what is written is read back, and what is read as a hint is written back, so that a signature has no second
encoding of its hint.
-/

namespace Crypto.MlDsa

open Lattice (all? concat extract_middle pack part part_concat size_concat unpack)

/-! ## Polynomials -/

/-- Coefficients from -a to b, as BitPack takes them. -/
def InRange (a b : Nat) (w : Poly) : Prop := ∀ i < 256, ((b : Field q) - w.at i).val ≤ a + b

theorem bitlen_spec (n : Nat) : n < 2 ^ bitlen n := by
  unfold bitlen
  exact Nat.lt_log2_self

/-- What BitPack writes fits its bits, for coefficients in their range. -/
theorem bitPack_small {a b : Nat} {w : Poly} (h : InRange a b w) :
    ∀ x ∈ w.map (fun x => ((b : Field q) - x).val), x < 2 ^ bitlen (a + b) := fun x hx => by
  obtain ⟨y, hy, rfl⟩ := Vector.mem_map.mp hx
  obtain ⟨i, hi, rfl⟩ := Vector.getElem_of_mem hy
  rw [Lattice.Poly.getElem_nat _ hi]
  exact Nat.lt_of_le_of_lt (h i hi) (bitlen_spec _)

/-- spec 063 FR7: **what BitPack writes, BitUnpack reads back** (Algorithms 17 and 19), for coefficients from -a to b. -/
theorem bitUnpack_bitPack {a b : Nat} {w : Poly} (h : InRange a b w) : bitUnpack a b (bitPack a b w) = w := by
  have small := bitPack_small h
  rw [bitUnpack, bitPack]
  dsimp only
  rw [Lattice.unpack_pack small]
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_map]
  apply Field.ext
  have hx := w[i].lt
  simp only [Field.val_sub, Field.val_natCast]
  generalize (w[i]).val = x at *
  simp only [show q = 8380417 from rfl] at *
  omega

theorem size_bitPack (a b : Nat) (w : Poly) : (bitPack a b w).size = 32 * bitlen (a + b) := Lattice.size_pack _ _

/-- What is small is in range. -/
theorem inRange_of_short {a b c : Nat} (ha : c ≤ a) (hb : c ≤ b) (hq : a + b < q) {w : Poly} (h : Short c w) : InRange a b w := fun i hi => by
  obtain ⟨n, hn, eq⟩ := h i hi
  rw [eq, Field.val_sub, Field.val_natCast]
  have := val_intCast n
  simp only [show q = 8380417 from rfl] at *
  omega

/-! ## Hints -/

theorem size_bytesOf (l : List Nat) : (bytesOf l).size = l.length := by
  show ((l.map Nat.toUInt8).toArray).size = _; simp

theorem get_bytesOf {l : List Nat} (h : ∀ x ∈ l, x < 256) {i : Nat} (hi : i < l.length) : ((bytesOf l)[i]!).toNat = l[i] := by
  have : (bytesOf l)[i]! = (l[i]).toUInt8 := by
    rw [getElem!_eq_getElem (by rw [size_bytesOf]; exact hi)]
    show ((l.map Nat.toUInt8).toArray)[i]'(by simpa using hi) = _
    simp
  rw [this]
  exact Nat.mod_eq_of_lt (h _ (List.getElem_mem hi))

theorem increasing_iff (l : List Nat) : increasing l = true ↔ l.Pairwise (· < ·) := by
  induction l with
  | nil => simp [increasing]
  | cons a l ih =>
    cases l with
    | nil => simp [increasing]
    | cons b l =>
      rw [increasing, Bool.and_eq_true, decide_eq_true_eq, ih, List.pairwise_cons (a := a)]
      constructor
      · intro ⟨ab, rest⟩
        refine ⟨fun x hx => ?_, rest⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ab
        · exact Nat.lt_trans ab ((List.pairwise_cons.mp rest).1 x hx)
      · intro ⟨all, rest⟩
        exact ⟨all b List.mem_cons_self, rest⟩

theorem places_increasing (h : Vector Bool 256) : (places h).Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range

theorem mem_places {h : Vector Bool 256} {j : Nat} : j ∈ places h ↔ j < 256 ∧ h.getD j false = true := by
  rw [places, List.mem_filter, List.mem_range]

/-- The loop of HintBitUnpack reads the lists that HintBitPack wrote, one after the other. -/
theorem hintUnpackFrom_ends {omega : Nat} {y : ByteArray} (lists : List (List Nat)) (index : Nat)
    (bytes : ∀ j (hj : j < lists.flatten.length), y[index + j]!.toNat = lists.flatten[j])
    (sorted : ∀ l ∈ lists, increasing l = true) (room : index + lists.flatten.length ≤ omega) :
    hintUnpackFrom omega y (ends index lists) index = some (lists, index + lists.flatten.length) := by
  induction lists generalizing index with
  | nil => simp [hintUnpackFrom, ends]
  | cons l lists ih =>
    rw [List.flatten_cons, List.length_append] at room
    have here : ((List.range (index + l.length - index)).map fun j => y[index + j]!.toNat) = l := by
      apply List.ext_getElem
      · simp
      · intro j hj hj'
        have := bytes j (by rw [List.flatten_cons, List.length_append]; omega)
        rw [List.getElem_map, List.getElem_range, this]
        simp only [List.flatten_cons]
        exact List.getElem_append_left hj'
    have rest := ih (index + l.length) (fun j hj => by
      have := bytes (l.length + j) (by rw [List.flatten_cons, List.length_append]; omega)
      rw [← Nat.add_assoc] at this
      rw [this]
      simp only [List.flatten_cons]
      rw [List.getElem_append_right (by omega)]
      simp) (fun m hm => sorted m (List.mem_cons_of_mem _ hm)) (by omega)
    rw [ends, hintUnpackFrom, ite_eq_right (by omega)]
    dsimp only
    rw [here, ite_eq_left (sorted l List.mem_cons_self), rest]
    simp only [Option.map_some, List.flatten_cons, List.length_append, Nat.add_assoc]

theorem ends_length (index : Nat) (lists : List (List Nat)) : (ends index lists).length = lists.length := by
  induction lists generalizing index with
  | nil => rfl
  | cons l lists ih => rw [ends, List.length_cons, List.length_cons, ih]

theorem ends_le (index : Nat) (lists : List (List Nat)) : ∀ x ∈ ends index lists, x ≤ index + lists.flatten.length := by
  induction lists generalizing index with
  | nil => simp [ends]
  | cons l lists ih =>
    intro x hx
    rw [List.flatten_cons, List.length_append]
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · have := ih _ x hx; omega

/-- spec 063 FR7: **what HintBitPack writes, HintBitUnpack reads back**, for every hint with no more than ω ones (Algorithms 20
and 21). -/
theorem hintUnpack_hintPack {k omega : Nat} (ho : omega < 256) (h : Hint k) (few : (h.toList.map places).flatten.length ≤ omega) :
    hintUnpack k omega (hintPack omega h) = some h := by
  have count : (h.toList.map places).length = k := by simp
  unfold hintPack
  dsimp only
  generalize hl : h.toList.map places = lists at *
  -- What is written: the places, zeros, and the ends.
  have small : ∀ x ∈ lists.flatten ++ List.replicate (omega - lists.flatten.length) 0 ++ ends 0 lists, x < 256 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨l, hm, hx⟩ := List.mem_flatten.mp hx
        rw [← hl] at hm
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hm
        exact (mem_places.mp hx).1
      · rw [List.eq_of_mem_replicate hx]; decide
    · have := ends_le 0 lists x hx; omega
  have first : (lists.flatten ++ List.replicate (omega - lists.flatten.length) 0).length = omega := by
    rw [List.length_append, List.length_replicate]; omega
  have total : (lists.flatten ++ List.replicate (omega - lists.flatten.length) 0 ++ ends 0 lists).length = omega + k := by
    rw [List.length_append, first, ends_length, count]
  generalize hL : lists.flatten ++ List.replicate (omega - lists.flatten.length) 0 ++ ends 0 lists = L at *
  have stops : ((List.range k).map fun i => ((bytesOf L)[omega + i]!).toNat) = ends 0 lists := by
    apply List.ext_getElem
    · simp [ends_length, count]
    · intro i hi hi'
      rw [List.length_map, List.length_range] at hi
      rw [List.getElem_map, List.getElem_range, get_bytesOf small (by omega)]
      simp only [← hL]
      rw [List.getElem_append_right (by omega)]
      simp only [first, Nat.add_sub_cancel_left]
  have read : hintUnpackFrom omega (bytesOf L) (ends 0 lists) 0 = some (lists, 0 + lists.flatten.length) := by
    refine hintUnpackFrom_ends lists 0 (fun j hj => ?_) (fun l hm => ?_) (by omega)
    · rw [Nat.zero_add, get_bytesOf small (by omega)]
      simp only [← hL]
      rw [List.getElem_append_left (by omega), List.getElem_append_left hj]
    · rw [← hl] at hm
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hm
      exact (increasing_iff _).mpr (places_increasing p)
  have zeros : ((List.range (omega - (0 + lists.flatten.length))).all fun j => (bytesOf L)[0 + lists.flatten.length + j]! = 0) = true := by
    rw [List.all_eq_true]
    intro j hj
    have hj := List.mem_range.mp hj
    rw [decide_eq_true_eq]
    apply UInt8.toNat_inj.mp
    rw [get_bytesOf small (by omega)]
    simp only [← hL]
    rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega), List.getElem_replicate]
    rfl
  unfold hintUnpack
  rw [stops, read]
  simp only [Option.bind_eq_bind, Option.bind_some, zeros, ite_true, Option.pure_def, Option.some.injEq]
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  simp only [Vector.getElem_ofFn]
  have here : lists.getD i [] = places h[i] := by
    rw [← hl, List.getD_eq_getElem?_getD, List.getElem?_map]
    simp [hi]
  rw [here, Bool.eq_iff_iff, List.contains_iff_mem, mem_places]
  simp [hj, Vector.getD]

/-- What the loop of HintBitUnpack accepts: lists that grow, the bytes that they came from, and their ends. -/
theorem hintUnpackFrom_spec {omega : Nat} {y : ByteArray} (stops : List Nat) (index : Nat) {lists : List (List Nat)} {last : Nat}
    (h : hintUnpackFrom omega y stops index = some (lists, last)) :
    stops = ends index lists ∧ last = index + lists.flatten.length ∧ (∀ l ∈ lists, increasing l = true) ∧
      (∀ j (hj : j < lists.flatten.length), y[index + j]!.toNat = lists.flatten[j]) ∧ (index ≤ omega → last ≤ omega) := by
  induction stops generalizing index lists last with
  | nil =>
    simp only [hintUnpackFrom, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [ends]
  | cons stop stops ih =>
    rw [hintUnpackFrom] at h
    split at h
    · simp at h
    · next bounds =>
      dsimp only at h
      split at h
      · next sorted =>
        obtain ⟨⟨rest, last'⟩, hr, h⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨stops', last_, sorted', bytes, room⟩ := ih _ hr
        have length : ((List.range (stop - index)).map fun j => y[index + j]!.toNat).length = stop - index := by simp
        refine ⟨?_, ?_, ?_, ?_, fun _ => room (by omega)⟩
        · rw [ends, length, show index + (stop - index) = stop by omega, ← stops']
        · rw [last_, List.flatten_cons, List.length_append, length]; omega
        · intro l hl
          rcases List.mem_cons.mp hl with rfl | hl
          · exact sorted
          · exact sorted' l hl
        · intro j hj
          simp only [List.flatten_cons]
          rw [List.flatten_cons, List.length_append, length] at hj
          by_cases here : j < stop - index
          · rw [List.getElem_append_left (by rw [length]; exact here), List.getElem_map, List.getElem_range]
          · rw [List.getElem_append_right (by rw [length]; omega)]
            have := bytes (j - (stop - index)) (by omega)
            rw [show stop + (j - (stop - index)) = index + j by omega] at this
            rw [this]
            simp only [length]
      · simp at h

/-- The places of the bits that a list of growing numbers sets are the list. -/
theorem places_ofFn {l : List Nat} (sorted : increasing l = true) (small : ∀ x ∈ l, x < 256) :
    places (Vector.ofFn fun j => l.contains j.val) = l := by
  have grows := (increasing_iff l).mp sorted
  have distinct {m : List Nat} (h : m.Pairwise (· < ·)) : m.Nodup := h.imp fun lt => Nat.ne_of_lt lt
  have same : (places (Vector.ofFn fun j => l.contains j.val)).Perm l := by
    refine (List.perm_ext_iff_of_nodup (distinct (places_increasing _)) (distinct grows)).mpr fun j => ?_
    rw [mem_places]
    constructor
    · intro ⟨hj, bit⟩
      simpa [Vector.getD, hj] using bit
    · intro hj
      have := small j hj
      exact ⟨this, by simp [Vector.getD, this, hj]⟩
  exact same.eq_of_pairwise (fun a b _ _ ab ba => absurd ab (Nat.lt_asymm ba)) (places_increasing _) grows

/-- spec 063 FR7: **what HintBitUnpack reads, HintBitPack writes back**: a hint has one encoding (Algorithms 20 and 21). -/
theorem hintPack_hintUnpack {k omega : Nat} (ho : omega < 256) {y : ByteArray} (hy : y.size = omega + k) {h : Hint k}
    (read : hintUnpack k omega y = some h) : hintPack omega h = y := by
  unfold hintUnpack at read
  obtain ⟨⟨lists, last⟩, loop, read⟩ := Option.bind_eq_some_iff.mp read
  dsimp only at read
  split at read
  · next zeros =>
    simp only [Option.pure_def, Option.some.injEq] at read
    obtain ⟨stops, last_, sorted, bytes, room⟩ := hintUnpackFrom_spec _ _ loop
    have room := room (Nat.zero_le _)
    rw [Nat.zero_add] at last_
    have count : lists.length = k := by
      have := congrArg List.length stops
      rw [ends_length, List.length_map, List.length_range] at this
      exact this.symm
    have small : ∀ l ∈ lists, ∀ x ∈ l, x < 256 := by
      intro l hl x hx
      obtain ⟨j, hj, eq⟩ := List.getElem_of_mem (List.mem_flatten.mpr ⟨l, hl, hx⟩)
      rw [← eq, ← bytes j hj]
      exact UInt8.toNat_lt _
    have back : h.toList.map places = lists := by
      subst read
      apply List.ext_getElem
      · simp [count]
      · intro i hi hi'
        simp only [List.getElem_map, Vector.getElem_toList, Vector.getElem_ofFn]
        have : lists.getD i [] = lists[i] := by simp [hi']
        rw [this]
        exact places_ofFn (sorted _ (List.getElem_mem hi')) (small _ (List.getElem_mem hi'))
    have ends_small := ends_le 0 lists
    unfold hintPack
    dsimp only
    rw [back]
    have first : (lists.flatten ++ List.replicate (omega - lists.flatten.length) 0).length = omega := by
      rw [List.length_append, List.length_replicate]; omega
    have all_small : ∀ x ∈ lists.flatten ++ List.replicate (omega - lists.flatten.length) 0 ++ ends 0 lists, x < 256 := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨l, hl, hx⟩ := List.mem_flatten.mp hx; exact small l hl x hx
        · rw [List.eq_of_mem_replicate hx]; decide
      · have := ends_small x hx; omega
    have total : (lists.flatten ++ List.replicate (omega - lists.flatten.length) 0 ++ ends 0 lists).length = omega + k := by
      rw [List.length_append, first, ends_length, count]
    refine ext_getElem! (by rw [size_bytesOf, total, hy]) fun i hi => ?_
    rw [size_bytesOf, total] at hi
    apply UInt8.toNat_inj.mp
    rw [get_bytesOf all_small (by omega)]
    by_cases inside : i < omega
    · rw [List.getElem_append_left (by omega)]
      by_cases place : i < lists.flatten.length
      · rw [List.getElem_append_left place, ← bytes i place, Nat.zero_add]
      · rw [List.getElem_append_right (by omega), List.getElem_replicate]
        have := List.all_eq_true.mp zeros (i - last) (List.mem_range.mpr (by omega))
        rw [decide_eq_true_eq, show last + (i - last) = i by omega] at this
        rw [this]; rfl
    · rw [List.getElem_append_right (by omega)]
      have at_ : (ends 0 lists)[i - omega]? = some (y[omega + (i - omega)]!.toNat) := by
        rw [← stops, List.getElem?_map, List.getElem?_range (by omega)]; rfl
      rw [show omega + (i - omega) = i by omega] at at_
      simp only [first]
      exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans at_)
  · simp at read

/-! ## Keys -/

/-- What follows a string, by its place. -/
theorem extract_rest {a b : ByteArray} {i : Nat} (h : a.size = i) : (a ++ b).extract i (a ++ b).size = b := by
  have := extract_middle (a := a) (b := b) (c := .empty) h (show i + b.size = (a ++ b).size by rw [ByteArray.size_append, h])
  rwa [ByteArray.append_empty] at this

theorem isBelow_iff {n : Nat} {b : Nat} {w : Vector Poly n} : isBelow b w = true ↔ ∀ i (hi : i < n), ∀ j < 256, size (w[i].at j) < b := by
  unfold isBelow
  rw [Vector.all_eq_true]
  constructor
  · intro h i hi j hj
    have := Vector.all_eq_true.mp (h i hi) j hj
    rw [decide_eq_true_eq, Lattice.Poly.getElem_nat _ hj] at this
    exact this
  · intro h i hi
    refine Vector.all_eq_true.mpr fun j hj => ?_
    rw [decide_eq_true_eq, Lattice.Poly.getElem_nat _ hj]
    exact h i hi j hj

theorem isBelow_of_short {n b : Nat} (hb : 2 * (b + 1) ≤ q + 1) {w : Vector Poly n} (h : ∀ i (hi : i < n), Short b w[i]) :
    isBelow (b + 1) w = true := isBelow_iff.mpr fun i hi j hj => by
  obtain ⟨m, hm, eq⟩ := h i hi j hj
  exact (size_lt_iff hb).mpr ⟨m, by omega, eq⟩

/-- The parts of the encodings of a vector. -/
theorem part_packed {n a b : Nat} {w : Vector Poly n} (rest : ByteArray) {i : Nat} (hi : i < n) :
    part (concat (w.map (bitPack a b)) ++ rest) (32 * bitlen (a + b)) i = bitPack a b w[i] := by
  rw [part_concat _ (fun x hx => by
    obtain ⟨f, _, rfl⟩ := Vector.mem_map.mp hx
    exact size_bitPack a b f) rest hi, Vector.getElem_map]

theorem size_packed {n a b : Nat} (w : Vector Poly n) : (concat (w.map (bitPack a b))).size = 32 * bitlen (a + b) * n := by
  rw [Nat.mul_comm]
  refine size_concat _ fun x hx => ?_
  obtain ⟨f, _, rfl⟩ := Vector.mem_map.mp hx
  exact size_bitPack a b f

theorem unpacked {n a b : Nat} {w : Vector Poly n} (h : ∀ i (hi : i < n), InRange a b w[i]) (rest : ByteArray) :
    (Vector.ofFn fun i : Fin n => bitUnpack a b (part (concat (w.map (bitPack a b)) ++ rest) (32 * bitlen (a + b)) i.val)) = w := by
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn, part_packed rest hi, bitUnpack_bitPack (h i hi)]

/-- spec 063 FR7: **what skEncode writes, skDecode reads back** (Algorithms 24 and 25), for secrets with coefficients in their
ranges. -/
theorem Secret.decode_encode {P : Params} (hη : P.eta ≤ 4) {s : Secret P} (h1 : s.rho.size = 32) (h2 : s.key.size = 32) (h3 : s.tr.size = 64)
    (short1 : ∀ i (hi : i < P.l), Short P.eta s.s1[i]) (short2 : ∀ i (hi : i < P.k), Short P.eta s.s2[i])
    (range0 : ∀ i (hi : i < P.k), InRange (2 ^ (d - 1) - 1) (2 ^ (d - 1)) s.t0[i]) : Secret.decode P s.encode = some s := by
  have hq : P.eta + P.eta < q := by simp only [show q = 8380417 from rfl]; omega
  have range1 := fun i (hi : i < P.l) => inRange_of_short (Nat.le_refl _) (Nat.le_refl _) hq (short1 i hi)
  have range2 := fun i (hi : i < P.k) => inRange_of_short (Nat.le_refl _) (Nat.le_refl _) hq (short2 i hi)
  have secret : P.secretSize = 32 * bitlen (P.eta + P.eta) := by rw [Params.secretSize, Nat.two_mul]
  have thirteen : bitlen (2 ^ (d - 1) - 1 + 2 ^ (d - 1)) = d := by decide
  obtain ⟨rho, key, tr, s1, s2, t0⟩ := s
  dsimp only at *
  -- The parts one after the other: 128 bytes, s₁, s₂ and t₀.
  have head : (rho ++ key ++ tr).size = 128 := by simp only [ByteArray.size_append]; omega
  have hs1 := size_packed (a := P.eta) (b := P.eta) s1
  have hs2 := size_packed (a := P.eta) (b := P.eta) s2
  have ht0 := size_packed (a := 2 ^ (d - 1) - 1) (b := 2 ^ (d - 1)) t0
  have u1 := unpacked range1
  have u2 := unpacked range2
  have u0 := unpacked range0
  rw [thirteen] at ht0 u0
  rw [← secret] at hs1 hs2 u1 u2
  unfold Secret.encode
  dsimp only
  generalize concat (s1.map (bitPack P.eta P.eta)) = B at *
  generalize concat (s2.map (bitPack P.eta P.eta)) = C at *
  generalize concat (t0.map (bitPack (2 ^ (d - 1) - 1) (2 ^ (d - 1)))) = D at *
  have r1 : (rho ++ key ++ tr ++ B ++ C ++ D).extract 128 (rho ++ key ++ tr ++ B ++ C ++ D).size = B ++ (C ++ D) := by
    rw [ByteArray.append_assoc (a := rho ++ key ++ tr ++ B), ByteArray.append_assoc (a := rho ++ key ++ tr)]
    exact extract_rest head
  have r2 : (rho ++ key ++ tr ++ B ++ C ++ D).extract (128 + P.secretSize * P.l) (rho ++ key ++ tr ++ B ++ C ++ D).size = C ++ D := by
    rw [ByteArray.append_assoc (a := rho ++ key ++ tr ++ B)]
    exact extract_rest (by rw [ByteArray.size_append, head, hs1])
  have r3 : (rho ++ key ++ tr ++ B ++ C ++ D).extract (128 + P.secretSize * (P.l + P.k)) (rho ++ key ++ tr ++ B ++ C ++ D).size = D :=
    extract_rest (by rw [ByteArray.size_append, ByteArray.size_append, head, hs1, hs2, Nat.mul_add]; omega)
  have total : (rho ++ key ++ tr ++ B ++ C ++ D).size = P.privateKeySize := by
    rw [Params.privateKeySize, ByteArray.size_append, ByteArray.size_append, ByteArray.size_append, head, hs1, hs2, ht0, Nat.mul_add]; omega
  have p1 : (rho ++ key ++ tr ++ B ++ C ++ D).extract 0 32 = rho := by
    rw [ByteArray.append_assoc, ByteArray.append_assoc, ByteArray.append_assoc, ByteArray.append_assoc]
    exact ByteArray.extract_append_eq_left h1.symm
  have p2 : (rho ++ key ++ tr ++ B ++ C ++ D).extract 32 64 = key := by
    rw [ByteArray.append_assoc (a := rho ++ key ++ tr ++ B), ByteArray.append_assoc (a := rho ++ key ++ tr), ByteArray.append_assoc (a := rho ++ key)]
    exact extract_middle h1 (by omega)
  have p3 : (rho ++ key ++ tr ++ B ++ C ++ D).extract 64 128 = tr := by
    rw [ByteArray.append_assoc (a := rho ++ key ++ tr ++ B), ByteArray.append_assoc (a := rho ++ key ++ tr)]
    exact extract_middle (by rw [ByteArray.size_append]; omega) (by omega)
  have below : 2 * (P.eta + 1) ≤ q + 1 := by simp only [show q = 8380417 from rfl]; omega
  have w0 := u0 .empty
  rw [ByteArray.append_empty] at w0
  have small1 := isBelow_of_short below short1
  have small2 := isBelow_of_short below short2
  rw [total] at r1 r2 r3
  unfold Secret.decode
  simp only [total, r1, r2, r3, p1, p2, p3, u1, u2, w0, small1, small2, and_self, ite_true]

/-- The parts of a public key (Algorithms 22 and 23). -/
theorem publicEncode_parts {k : Nat} {rho : ByteArray} (hr : rho.size = 32) {t1 : Vector (Vector Nat 256) k}
    (small : ∀ i (hi : i < k), ∀ x ∈ t1[i], x < 2 ^ 10) :
    (publicEncode rho t1).size = 32 + 320 * k ∧ (publicEncode rho t1).extract 0 32 = rho ∧
      ∀ i (hi : i < k), unpack 10 (part ((publicEncode rho t1).extract 32 (publicEncode rho t1).size) 320 i) = t1[i] := by
  have sizes : ∀ x ∈ t1.map (pack 10), x.size = 320 := fun x hx => by
    obtain ⟨f, _, rfl⟩ := Vector.mem_map.mp hx
    exact Lattice.size_pack 10 f
  have whole := size_concat _ sizes
  unfold publicEncode
  refine ⟨by rw [ByteArray.size_append, whole, hr, Nat.mul_comm], ByteArray.extract_append_eq_left hr.symm, fun i hi => ?_⟩
  rw [extract_rest hr]
  have := part_concat _ sizes .empty hi
  rw [ByteArray.append_empty, Vector.getElem_map] at this
  rw [this, Lattice.unpack_pack (small i hi)]

/-- The parts of a signature (Algorithms 26 and 27). -/
theorem signature_parts {P : Params} {commitment hint : ByteArray} {z : Vector Poly P.l} (hc : commitment.size = P.lambda / 4)
    (hh : hint.size = P.omega + P.k) (hbits : P.responseSize = 32 * bitlen (P.gamma1 - 1 + P.gamma1))
    (range : ∀ i (hi : i < P.l), InRange (P.gamma1 - 1) P.gamma1 z[i]) :
    let sigma := commitment ++ concat (z.map (bitPack (P.gamma1 - 1) P.gamma1)) ++ hint
    sigma.size = P.signatureSize ∧ sigma.extract 0 (P.lambda / 4) = commitment ∧
      (Vector.ofFn fun i : Fin P.l => bitUnpack (P.gamma1 - 1) P.gamma1 (part (sigma.extract (P.lambda / 4) sigma.size) P.responseSize i.val)) = z ∧
      sigma.extract (P.lambda / 4 + P.responseSize * P.l) sigma.size = hint := by
  have hz := size_packed (a := P.gamma1 - 1) (b := P.gamma1) z
  have back := unpacked range
  rw [← hbits] at hz back
  generalize concat (z.map (bitPack (P.gamma1 - 1) P.gamma1)) = Z at *
  dsimp only
  refine ⟨by rw [ByteArray.size_append, ByteArray.size_append, hc, hz, hh, Params.signatureSize]; omega, ?_, ?_, ?_⟩
  · rw [ByteArray.append_assoc]; exact ByteArray.extract_append_eq_left hc.symm
  · rw [ByteArray.append_assoc, extract_rest hc]; exact back hint
  · exact extract_rest (by rw [ByteArray.size_append, hc, hz])

end Crypto.MlDsa
