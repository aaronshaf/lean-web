import Ecma.Utf16

/-!
# The exact model's Strings

A String (§6.1.4) is an array of pieces, each with 256 code units but the last, which has what is left. A piece is one natural number, with
its unit `i` at the bits `16 * i` to `16 * i + 15`, as in `Ecma.Utf16`. So reading a code unit takes the same time in a String of any
length, and no number gets longer than 4,096 bits; comparing and slicing are still a few operations on numbers, which the kernel does in one
step each (spec 011 FR14, spec 012 FR5).
-/

set_option exponentiation.threshold 4100

namespace EcmaEngine

open Ecma

namespace Text

/-- How many of `n` code units the first piece has. -/
def inFirst (n : Nat) : Nat := Nat.min n 256

/-- Whether these are the pieces of a sequence with `n` code units: all full but the last, with nothing beyond their units. So a sequence has
one representation only. -/
def canonical : (n : Nat) → List Nat → Bool
  | n, [] => Nat.beq n 0
  | n, p :: ps => Nat.blt 0 n && Nat.blt p (2 ^ (16 * inFirst n)) && canonical (n - 256) ps

/-- The code units of `n` in these pieces. -/
def unitsOf : (n : Nat) → List Nat → List Nat
  | _, [] => []
  | n, p :: ps => Utf16.unpackOnto 8 (inFirst n) p (unitsOf (n - 256) ps)

/-- `unitsOf` in a loop, over the pieces from the last to the first: `n` units come before the end of the first of `ps`, and `rest` are the units
after it. -/
def unitsLoop : (pieces : List (Nat × Nat)) → (rest : List Nat) → List Nat
  | [], rest => rest
  | (n, p) :: ps, rest => unitsLoop ps (Utf16.unpackOnto 8 (inFirst n) p rest)

/-- Each piece with the number of units from its start on, the last one first. -/
def withCounts : (done : List (Nat × Nat)) → (n : Nat) → List Nat → List (Nat × Nat)
  | done, _, [] => done
  | done, n, p :: ps => withCounts ((n, p) :: done) (n - 256) ps

theorem unitsLoop_withCounts : ∀ (ps : List Nat) (n : Nat) (done : List (Nat × Nat)),
    unitsLoop (withCounts done n ps) [] = unitsLoop done (unitsOf n ps)
  | [], _, _ => by simp [withCounts, unitsOf]
  | p :: ps, n, done => by rw [withCounts, unitsLoop_withCounts ps, unitsLoop, unitsOf]

def unitsByLoop (n : Nat) (ps : List Nat) : List Nat := unitsLoop (withCounts [] n ps) []

@[csimp] theorem unitsOf_eq : @unitsOf = @unitsByLoop := by
  funext n ps; rw [unitsByLoop, unitsLoop_withCounts]; rfl

end Text

/-- A String of the exact model. -/
structure Text where
  /-- How many code units there are. -/
  length : Nat
  pieces : Array Nat
  valid : Text.canonical length pieces.toList = true
deriving DecidableEq

namespace Text

theorem canonical_cons {n p : Nat} {ps : List Nat} :
    canonical n (p :: ps) = true ↔ 0 < n ∧ p < 2 ^ (16 * inFirst n) ∧ canonical (n - 256) ps = true := by
  simp only [canonical, Bool.and_eq_true, Nat.blt_eq, and_assoc]

theorem unitsOf_cons (n p : Nat) (ps : List Nat) :
    unitsOf n (p :: ps) = Utf16.unpack (inFirst n) p ++ unitsOf (n - 256) ps := Utf16.unpackOnto_eq ..

theorem inFirst_eq (n : Nat) : inFirst n = min n 256 := rfl

/-- `ps` are the pieces of the sequence `us`. -/
def Holds (n : Nat) (ps : List Nat) (us : List Nat) : Prop := canonical n ps = true ∧ unitsOf n ps = us

theorem Holds.nil : Holds 0 [] [] := ⟨rfl, rfl⟩

theorem Holds.cons {n p : Nat} {ps us vs : List Nat} (h0 : 0 < n) (hp : p < 2 ^ (16 * inFirst n)) (hu : Utf16.unpack (inFirst n) p = us)
    (h : Holds (n - 256) ps vs) : Holds n (p :: ps) (us ++ vs) :=
  ⟨canonical_cons.2 ⟨h0, hp, h.1⟩, by rw [unitsOf_cons, hu, h.2]⟩

theorem length_unitsOf : ∀ {n : Nat} {ps : List Nat}, canonical n ps = true → (unitsOf n ps).length = n
  | n, [], h => by simp only [canonical, Nat.beq_eq] at h; rw [h]; rfl
  | n, p :: ps, h => by
    obtain ⟨h0, _, h⟩ := canonical_cons.1 h
    rw [unitsOf_cons, List.length_append, Utf16.length_unpack, length_unitsOf h, inFirst_eq]
    omega

/-- One sequence has one list of pieces. -/
theorem pieces_unique : ∀ {n : Nat} {ps qs : List Nat}, canonical n ps = true → canonical n qs = true → unitsOf n ps = unitsOf n qs → ps = qs
  | _, [], [], _, _, _ => rfl
  | n, [], q :: qs, h, h', _ => by
    simp only [canonical, Nat.beq_eq] at h
    have := (canonical_cons.1 h').1; omega
  | n, p :: ps, [], h, h', _ => by
    simp only [canonical, Nat.beq_eq] at h'
    have := (canonical_cons.1 h).1; omega
  | n, p :: ps, q :: qs, h, h', hu => by
    obtain ⟨_, hp, h⟩ := canonical_cons.1 h
    obtain ⟨_, hq, h'⟩ := canonical_cons.1 h'
    rw [unitsOf_cons, unitsOf_cons] at hu
    obtain ⟨h1, h2⟩ := List.append_inj hu (by rw [Utf16.length_unpack, Utf16.length_unpack])
    have := congrArg Utf16.packBits h1
    rw [Utf16.packBits_unpack _ _ hp, Utf16.packBits_unpack _ _ hq] at this
    rw [this, pieces_unique h h' h2]

/-- The code units, in order. -/
def units (s : Text) : List Nat := unitsOf s.length s.pieces.toList

theorem holds (s : Text) : Holds s.length s.pieces.toList s.units := ⟨s.valid, rfl⟩

theorem length_units (s : Text) : s.units.length = s.length := length_unitsOf s.valid

theorem units_inj {s t : Text} : s.units = t.units ↔ s = t := by
  refine ⟨fun h => ?_, congrArg _⟩
  have hl : s.length = t.length := by rw [← length_units s, h, length_units]
  obtain ⟨n, ps, hs⟩ := s
  obtain ⟨m, qs, ht⟩ := t
  cases hl
  have := pieces_unique hs ht h
  rw [Array.toList_inj] at this
  cases this
  rfl

theorem units_lt (s : Text) : ∀ u ∈ s.units, u < 65536 := by
  have : ∀ (n : Nat) (ps : List Nat), ∀ u ∈ unitsOf n ps, u < 65536 := by
    intro n ps
    induction ps generalizing n with
    | nil => intro u h; cases h
    | cons p ps ih =>
      intro u h
      rw [unitsOf_cons, List.mem_append] at h
      exact h.elim (Utf16.unpack_lt _ _ u) (ih _ u)
  exact this _ _

/-- The sequence with given pieces. -/
def ofHolds {n : Nat} {ps : Array Nat} {us : List Nat} (h : Holds n ps.toList us) : Text := ⟨n, ps, h.1⟩

theorem units_ofHolds {n : Nat} {ps : Array Nat} {us : List Nat} (h : Holds n ps.toList us) : (ofHolds h).units = us := h.2

/-! ## Making a String -/

/-- The pieces of `n` code units, after `acc`. `fuel` bounds how many there are. -/
def chunks : (fuel n : Nat) → (us : List Nat) → (acc : Array Nat) → Array Nat
  | 0, _, _, acc => acc
  | fuel + 1, n, us, acc => match Nat.beq n 0 with
    | true => acc
    | false => match Utf16.packOnto 8 (inFirst n) us with
      | (p, us) => chunks fuel (n - 256) us (acc.push p)

theorem chunks_spec : ∀ (fuel n : Nat) (us : List Nat) (acc : Array Nat), us.length = n → n ≤ 256 * fuel → (∀ u ∈ us, u < 65536) →
    ∃ ps, (chunks fuel n us acc).toList = acc.toList ++ ps ∧ Holds n ps us
  | 0, n, us, acc, hl, hf, _ => by
    obtain rfl : n = 0 := by omega
    obtain rfl := List.length_eq_zero_iff.1 hl
    exact ⟨[], by simp [chunks], .nil⟩
  | fuel + 1, n, us, acc, hl, hf, hu => by
    unfold chunks
    cases h0 : Nat.beq n 0 with
    | true =>
      obtain rfl := Nat.eq_of_beq_eq_true h0
      obtain rfl := List.length_eq_zero_iff.1 hl
      exact ⟨[], by simp, .nil⟩
    | false =>
      have h0 : 0 < n := Nat.pos_of_ne_zero fun h => by subst h; cases h0
      have hm : inFirst n ≤ us.length := by rw [hl, inFirst_eq]; omega
      simp only [Utf16.packOnto_eq 8 _ us hm]
      have ht : ∀ u ∈ us.take (inFirst n), u < 65536 := fun u h => hu u (List.mem_of_mem_take h)
      have hlen : (us.take (inFirst n)).length = inFirst n := by rw [List.length_take]; omega
      obtain ⟨ps, he, h⟩ := chunks_spec fuel (n - 256) (us.drop (inFirst n)) (acc.push (Utf16.packBits (us.take (inFirst n))))
        (by rw [List.length_drop, hl, inFirst_eq]; omega) (by omega) (fun u h => hu u (List.mem_of_mem_drop h))
      refine ⟨Utf16.packBits (us.take (inFirst n)) :: ps, by rw [he]; simp, ?_⟩
      have hp := Utf16.packBits_lt (us.take (inFirst n))
      have hq := Utf16.unpack_packBits _ ht
      rw [hlen] at hp hq
      have := Holds.cons h0 hp hq h
      rwa [List.take_append_drop] at this

/-- The String with the given code units, each cut to 16 bits. -/
def ofUnits (us : List Nat) : Text :=
  let us := us.map fun u => Nat.mod u 65536
  ⟨us.length, chunks (us.length / 256 + 1) us.length us #[], by
    obtain ⟨ps, he, h⟩ := chunks_spec (us.length / 256 + 1) us.length us #[] rfl (by omega)
      (fun u h => by obtain ⟨v, _, rfl⟩ := List.mem_map.1 h; exact Nat.mod_lt _ (by decide))
    rw [he]; exact h.1⟩

theorem units_ofUnits (us : List Nat) (hu : ∀ u ∈ us, u < 65536) : (ofUnits us).units = us := by
  have hm : (us.map fun u => Nat.mod u 65536) = us := by
    conv => rhs; rw [← List.map_id us]
    exact List.map_congr_left fun u h => Nat.mod_eq_of_lt (hu u h)
  show unitsOf (us.map fun u => Nat.mod u 65536).length
    (chunks ((us.map fun u => Nat.mod u 65536).length / 256 + 1) (us.map fun u => Nat.mod u 65536).length _ #[]).toList = us
  rw [hm]
  obtain ⟨ps, he, h⟩ := chunks_spec (us.length / 256 + 1) us.length us #[] rfl (by omega) hu
  rw [he]
  exact h.2

/-- What a literal of an algorithm denotes: nearly all of them have one piece. -/
def ofLiteral (s : Utf16) : Text :=
  match h : Nat.blt 0 s.length && Nat.ble s.length 256 with
  | true => ⟨s.length, #[s.bits], by
      rw [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
      refine canonical_cons.2 ⟨h.1, ?_, ?_⟩
      · have := s.valid; rw [Nat.blt_eq] at this; rwa [inFirst_eq, Nat.min_eq_left h.2]
      · rw [show s.length - 256 = 0 by omega]; rfl⟩
  | false => ofUnits s.units

theorem units_ofLiteral (s : Utf16) : (ofLiteral s).units = s.units := by
  unfold ofLiteral
  split
  · next h =>
    rw [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
    show unitsOf s.length [s.bits] = _
    rw [unitsOf_cons, inFirst_eq, Nat.min_eq_left h.2, Utf16.units_eq]
    simp [unitsOf]
  · exact units_ofUnits _ s.units_lt

/-! ## Reading -/

/-- The code unit at an index; `none` at or beyond the length. -/
def unit? (s : Text) (i : Nat) : Option Nat :=
  match Nat.blt i s.length with
  | true => some (Nat.land (Nat.shiftRight (s.pieces.getD (Nat.div i 256) 0) (16 * Nat.mod i 256)) 65535)
  | false => none

theorem unitsOf_getElem? : ∀ {n : Nat} {ps : List Nat} {i : Nat}, canonical n ps = true → i < n →
    (unitsOf n ps)[i]? = some (ps.getD (i / 256) 0 / 2 ^ (16 * (i % 256)) % 65536)
  | n, [], i, h, hi => by simp only [canonical, Nat.beq_eq] at h; omega
  | n, p :: ps, i, h, hi => by
    obtain ⟨_, _, h⟩ := canonical_cons.1 h
    rw [unitsOf_cons]
    by_cases hf : i < 256
    · have : i < inFirst n := by rw [inFirst_eq]; omega
      rw [List.getElem?_append_left (by rw [Utf16.length_unpack]; exact this), Utf16.getElem?_unpack, ite_eq_left this,
        Nat.div_eq_of_lt hf, Nat.mod_eq_of_lt hf]
      rfl
    · have hn : inFirst n = 256 := by rw [inFirst_eq]; omega
      rw [List.getElem?_append_right (by rw [Utf16.length_unpack, hn]; omega), Utf16.length_unpack, hn, unitsOf_getElem? h (by omega),
        show i / 256 = (i - 256) / 256 + 1 by omega, show i % 256 = (i - 256) % 256 by omega]
      rfl

theorem unit?_eq (s : Text) (i : Nat) : s.unit? i = s.units[i]? := by
  unfold unit?
  by_cases h : i < s.length
  · rw [show Nat.blt i s.length = true by rw [Nat.blt_eq]; exact h]
    have := unitsOf_getElem? s.valid h
    show some _ = (unitsOf _ _)[i]?
    rw [this, Utf16.shift_eq, show (65535 : Nat) = 2 ^ 16 - 1 from rfl, Utf16.mask_eq]
    congr 4
    show s.pieces.getD (i / 256) 0 = _
    simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  · rw [show Nat.blt i s.length = false by rw [← Bool.not_eq_true, Nat.blt_eq]; exact h]
    rw [List.getElem?_eq_none (by rw [length_units]; omega)]

theorem piece_lt : ∀ {n : Nat} {ps : List Nat} (i : Nat), canonical n ps = true → ps.getD i 0 < 2 ^ (16 * 256)
  | _, [], _, _ => by rw [List.getD_nil]; exact Nat.two_pow_pos _
  | n, p :: ps, 0, h => by
    have := (canonical_cons.1 h).2.1
    exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by rw [inFirst_eq]; omega))
  | n, p :: ps, i + 1, h => piece_lt i (canonical_cons.1 h).2.2

/-! ## A part of a String -/

/-- 256 units: those of `x` from the unit `o` on, then the first ones of `y`. -/
def window (x y o : Nat) : Nat := Nat.shiftRight x (16 * o) + Nat.shiftLeft y (16 * (256 - o))

/-- `m` of these units. Most often they all lie in `x`. -/
def windowOf (x y o m : Nat) : Nat :=
  match Nat.ble (o + m) 256 with
  | true => Nat.land (Nat.shiftRight x (16 * o)) (2 ^ (16 * m) - 1)
  | false => Nat.land (window x y o) (2 ^ (16 * m) - 1)

theorem window_unit {x y o j : Nat} (hx : x < 2 ^ (16 * 256)) (ho : o < 256) (hj : j < 256) :
    window x y o / 2 ^ (16 * j) % 65536 =
      if o + j < 256 then x / 2 ^ (16 * (o + j)) % 65536 else y / 2 ^ (16 * (o + j - 256)) % 65536 := by
  have hl : x / 2 ^ (16 * o) < 2 ^ (16 * (256 - o)) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
    rwa [show 16 * (256 - o) + 16 * o = 16 * 256 by omega]
  have hw : window x y o = x / 2 ^ (16 * o) + y * 2 ^ (16 * (256 - o)) := by
    unfold window
    rw [Utf16.shift_eq, show Nat.shiftLeft y (16 * (256 - o)) = _ from Nat.shiftLeft_eq ..]
  have h1 : (Utf16.unpack 256 (window x y o))[j]? = some (window x y o / 2 ^ (16 * j) % 65536) := by
    rw [Utf16.getElem?_unpack, ite_eq_left hj]
  have h2 : Utf16.unpack 256 (window x y o) = Utf16.unpack (256 - o) (x / 2 ^ (16 * o)) ++ Utf16.unpack o y := by
    rw [hw, ← Utf16.unpack_append _ _ _ _ hl, show 256 - o + o = 256 by omega]
  rw [h2] at h1
  by_cases h : o + j < 256
  · rw [List.getElem?_append_left (by rw [Utf16.length_unpack]; omega), Utf16.getElem?_unpack, ite_eq_left (by omega)] at h1
    rw [ite_eq_left h, ← Option.some.inj h1, Nat.div_div_eq_div_mul, ← Nat.pow_add, show 16 * o + 16 * j = 16 * (o + j) by omega]
  · rw [List.getElem?_append_right (by rw [Utf16.length_unpack]; omega), Utf16.length_unpack, Utf16.getElem?_unpack,
      ite_eq_left (by omega)] at h1
    rw [ite_eq_right h, ← Option.some.inj h1, show j - (256 - o) = o + j - 256 by omega]

theorem windowOf_eq {x y o m : Nat} (ho : o < 256) : windowOf x y o m = Nat.land (window x y o) (2 ^ (16 * m) - 1) := by
  unfold windowOf
  split
  · next h =>
    rw [Nat.ble_eq] at h
    unfold window
    rw [Utf16.mask_eq, Utf16.mask_eq, Utf16.shift_eq, show Nat.shiftLeft y (16 * (256 - o)) = y * 2 ^ (16 * (256 - o)) from Nat.shiftLeft_eq ..,
      show 16 * (256 - o) = 16 * m + 16 * (256 - o - m) by omega, Nat.pow_add, Nat.mul_comm (2 ^ (16 * m)), ← Nat.mul_assoc,
      Nat.add_mul_mod_self_right]
  · rfl

/-- The pieces of `n` units, which begin with the unit `o` of the piece `i`. `fuel` bounds how many there are. -/
def windows (ps : Array Nat) (o : Nat) : (fuel i n : Nat) → (acc : Array Nat) → Array Nat
  | 0, _, _, acc => acc
  | fuel + 1, i, n, acc => match Nat.beq n 0 with
    | true => acc
    | false => windows ps o fuel (i + 1) (n - 256)
      (acc.push (windowOf (ps.getD i 0) (ps.getD (i + 1) 0) o (inFirst n)))

theorem getD_toList (ps : Array Nat) (i : Nat) : ps.getD i 0 = ps.toList.getD i 0 := by
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

theorem windows_spec {N : Nat} {ps : Array Nat} (hc : canonical N ps.toList = true) {o : Nat} (ho : o < 256) :
    ∀ (fuel i n : Nat) (acc : Array Nat), n ≤ 256 * fuel → n = 0 ∨ 256 * i + o + n ≤ N →
      ∃ qs, (windows ps o fuel i n acc).toList = acc.toList ++ qs ∧ Holds n qs (((unitsOf N ps.toList).drop (256 * i + o)).take n)
  | 0, i, n, acc, hf, _ => by
    obtain rfl : n = 0 := by omega
    exact ⟨[], by simp [windows], by rw [List.take_zero]; exact .nil⟩
  | fuel + 1, i, n, acc, hf, hn => by
    unfold windows
    cases h0 : Nat.beq n 0 with
    | true =>
      obtain rfl := Nat.eq_of_beq_eq_true h0
      exact ⟨[], by simp, by rw [List.take_zero]; exact .nil⟩
    | false =>
      have h0 : 0 < n := Nat.pos_of_ne_zero fun h => by subst h; cases h0
      have hn : 256 * i + o + n ≤ N := hn.resolve_left (by omega)
      simp only [windowOf_eq ho]
      obtain ⟨qs, he, h⟩ := windows_spec hc ho fuel (i + 1) (n - 256)
        (acc.push (Nat.land (window (ps.getD i 0) (ps.getD (i + 1) 0) o) (2 ^ (16 * inFirst n) - 1))) (by omega) (by omega)
      refine ⟨Nat.land (window (ps.getD i 0) (ps.getD (i + 1) 0) o) (2 ^ (16 * inFirst n) - 1) :: qs, by rw [he]; simp, ?_⟩
      have hm : inFirst n = min n 256 := inFirst_eq n
      have hu : Utf16.unpack (inFirst n) (Nat.land (window (ps.getD i 0) (ps.getD (i + 1) 0) o) (2 ^ (16 * inFirst n) - 1)) =
          ((unitsOf N ps.toList).drop (256 * i + o)).take (inFirst n) := by
        rw [Utf16.mask_eq, Utf16.unpack_mod]
        apply List.ext_getElem?
        intro j
        rw [Utf16.getElem?_unpack, List.getElem?_take, List.getElem?_drop]
        by_cases hj : j < inFirst n
        · rw [ite_eq_left hj, ite_eq_left hj, unitsOf_getElem? hc (by omega), getD_toList, getD_toList,
            window_unit (piece_lt i hc) ho (by omega)]
          by_cases hs : o + j < 256
          · rw [ite_eq_left hs, show (256 * i + o + j) / 256 = i by omega, show (256 * i + o + j) % 256 = o + j by omega]
          · rw [ite_eq_right hs, show (256 * i + o + j) / 256 = i + 1 by omega, show (256 * i + o + j) % 256 = o + j - 256 by omega]
        · rw [ite_eq_right hj, ite_eq_right hj]
      have := Holds.cons h0 (by rw [Utf16.mask_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos _)) hu h
      have split : ((unitsOf N ps.toList).drop (256 * i + o)).take n =
          ((unitsOf N ps.toList).drop (256 * i + o)).take (inFirst n) ++ ((unitsOf N ps.toList).drop (256 * (i + 1) + o)).take (n - 256) := by
        by_cases hb : n ≤ 256
        · rw [hm, Nat.min_eq_left hb, show n - 256 = 0 by omega, List.take_zero, List.append_nil]
        · conv => lhs; rw [show n = 256 + (n - 256) by omega, List.take_add, List.drop_drop]
          rw [hm, Nat.min_eq_right (by omega), show 256 * i + o + 256 = 256 * (i + 1) + o by omega]
      rwa [← split] at this

/-- The units from the index `a` to before the index `b`: "the substring of _S_ from _inclusiveStart_ to _exclusiveEnd_" (§6.1.4). -/
def sub (s : Text) (a b : Nat) : Text :=
  let n := Nat.min b s.length - a
  ⟨n, windows s.pieces (Nat.mod a 256) (n / 256 + 1) (Nat.div a 256) n #[], by
    by_cases h : n = 0
    · rw [h]; rfl
    · have hm : Nat.min b s.length = min b s.length := rfl
      obtain ⟨qs, he, h⟩ := windows_spec s.valid (o := a % 256) (Nat.mod_lt _ (by decide)) (n / 256 + 1) (a / 256) n #[] (by omega) (.inr (by omega))
      show canonical n (windows s.pieces (a % 256) (n / 256 + 1) (a / 256) n #[]).toList = true
      rw [he]; exact h.1⟩

theorem units_sub (s : Text) (a b : Nat) : (sub s a b).units = (s.units.take b).drop a := by
  have hm : Nat.min b s.length = min b s.length := rfl
  show unitsOf (Nat.min b s.length - a) (windows s.pieces (a % 256) ((Nat.min b s.length - a) / 256 + 1) (a / 256) _ #[]).toList = _
  rw [hm]
  by_cases h : min b s.length - a = 0
  · rw [h, List.drop_eq_nil_of_le (by rw [List.length_take, length_units]; omega)]
    rfl
  · obtain ⟨qs, he, h⟩ := windows_spec s.valid (o := a % 256) (Nat.mod_lt _ (by decide)) ((min b s.length - a) / 256 + 1) (a / 256)
      (min b s.length - a) #[] (by omega) (.inr (by omega))
    rw [he]
    refine h.2.trans ?_
    show ((s.units).drop _).take _ = _
    rw [show 256 * (a / 256) + a % 256 = a by omega, List.drop_take, ← length_units s]
    rcases Nat.le_total b s.units.length with hb | hb
    · rw [Nat.min_eq_left hb]
    · rw [Nat.min_eq_right hb, List.take_of_length_le (by rw [List.length_drop]; omega), List.take_of_length_le (by rw [List.length_drop]; omega)]

/-! ## Joining two Strings -/

/-- The units of `n` in the pieces `ps`, behind the `r` units of `carry`, in pieces after `acc`: `r` is below 256. -/
def merge (r : Nat) : (carry n : Nat) → (ps : List Nat) → (acc : Array Nat) → Array Nat
  | carry, _, [], acc => match Nat.beq r 0 with
    | true => acc
    | false => acc.push carry
  | carry, n, p :: ps, acc =>
    let both := carry + Nat.shiftLeft p (16 * r)
    match Nat.blt 256 (r + n) with
    | true => merge r (Nat.shiftRight both (16 * 256)) (n - 256) ps (acc.push (Nat.land both (2 ^ (16 * 256) - 1)))
    | false => acc.push both

theorem merge_spec {r : Nat} (hr : r < 256) : ∀ (ps : List Nat) (carry n : Nat) (acc : Array Nat), carry < 2 ^ (16 * r) → canonical n ps = true →
    ∃ qs, (merge r carry n ps acc).toList = acc.toList ++ qs ∧ Holds (r + n) qs (Utf16.unpack r carry ++ unitsOf n ps)
  | [], carry, n, acc, hc, h => by
    simp only [canonical, Nat.beq_eq] at h
    subst h
    unfold merge
    cases h0 : Nat.beq r 0 with
    | true => obtain rfl := Nat.eq_of_beq_eq_true h0; exact ⟨[], by simp, .nil⟩
    | false =>
      have h0 : 0 < r := Nat.pos_of_ne_zero fun h => by subst h; cases h0
      have hi : inFirst (r + 0) = r := by rw [inFirst_eq]; omega
      refine ⟨[carry], by simp, ?_⟩
      exact Holds.cons (us := Utf16.unpack r carry) (vs := []) (by omega) (by rw [hi]; exact hc) (by rw [hi])
        (by rw [show r + 0 - 256 = 0 by omega]; exact .nil)
  | p :: ps, carry, n, acc, hc, h => by
    obtain ⟨h0, hp, h⟩ := canonical_cons.1 h
    have hi : inFirst n = min n 256 := inFirst_eq n
    have hb : carry + Nat.shiftLeft p (16 * r) = carry + p * 2 ^ (16 * r) := by
      rw [show Nat.shiftLeft p (16 * r) = _ from Nat.shiftLeft_eq ..]
    have hbu : Utf16.unpack (r + inFirst n) (carry + p * 2 ^ (16 * r)) = Utf16.unpack r carry ++ Utf16.unpack (inFirst n) p :=
      Utf16.unpack_append _ _ _ _ hc
    have hbl : carry + p * 2 ^ (16 * r) < 2 ^ (16 * (r + inFirst n)) := by
      rw [show 16 * (r + inFirst n) = 16 * inFirst n + 16 * r by omega, Nat.pow_add]
      calc carry + p * 2 ^ (16 * r) < 2 ^ (16 * r) + p * 2 ^ (16 * r) := Nat.add_lt_add_right hc _
        _ = (p + 1) * 2 ^ (16 * r) := by rw [Nat.succ_mul p (2 ^ (16 * r)), Nat.add_comm]
        _ ≤ _ := Nat.mul_le_mul_right _ hp
    unfold merge
    simp only [hb]
    cases hs : Nat.blt 256 (r + n) with
    | false =>
      have hs : r + n ≤ 256 := by rw [← Bool.not_eq_true, Nat.blt_eq] at hs; omega
      have hr' : inFirst (r + n) = r + inFirst n := by rw [inFirst_eq, hi]; omega
      refine ⟨[carry + p * 2 ^ (16 * r)], by simp, ?_⟩
      have hps : ps = [] := by
        cases ps with
        | nil => rfl
        | cons q qs => have := (canonical_cons.1 h).1; omega
      subst hps
      have last : Holds (r + n) [carry + p * 2 ^ (16 * r)] (Utf16.unpack r carry ++ Utf16.unpack (inFirst n) p ++ []) :=
        Holds.cons (by omega) (by rw [hr']; exact hbl) (by rw [hr', hbu]) (by rw [show r + n - 256 = 0 by omega]; exact .nil)
      rw [List.append_nil] at last
      rw [unitsOf_cons, show unitsOf (n - 256) [] = [] from rfl, List.append_nil]
      exact last
    | true =>
      have hs : 256 < r + n := by rw [Nat.blt_eq] at hs; exact hs
      have hh : Nat.shiftRight (carry + p * 2 ^ (16 * r)) (16 * 256) = (carry + p * 2 ^ (16 * r)) / 2 ^ (16 * 256) := Utf16.shift_eq ..
      by_cases hn : 256 ≤ n
      · have hi : inFirst n = 256 := by omega
        rw [hi] at hbu hbl
        have hcarry : (carry + p * 2 ^ (16 * r)) / 2 ^ (16 * 256) < 2 ^ (16 * r) := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]; rwa [show 16 * r + 16 * 256 = 16 * (r + 256) by omega]
        obtain ⟨qs, he, hq⟩ := merge_spec hr ps _ (n - 256) (acc.push (Nat.land (carry + p * 2 ^ (16 * r)) (2 ^ (16 * 256) - 1))) hcarry h
        rw [hh]
        refine ⟨Nat.land (carry + p * 2 ^ (16 * r)) (2 ^ (16 * 256) - 1) :: qs, by rw [he]; simp, ?_⟩
        have hf : inFirst (r + n) = 256 := by rw [inFirst_eq]; omega
        rw [show r + (n - 256) = r + n - 256 by omega] at hq
        have low : Nat.land (carry + p * 2 ^ (16 * r)) (2 ^ (16 * 256) - 1) < 2 ^ (16 * inFirst (r + n)) := by
          rw [hf, Utf16.mask_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
        have := Holds.cons (n := r + n) (by omega) low rfl hq
        have cut : Utf16.unpack 256 (Nat.land (carry + p * 2 ^ (16 * r)) (2 ^ (16 * 256) - 1)) ++
            Utf16.unpack r ((carry + p * 2 ^ (16 * r)) / 2 ^ (16 * 256)) = Utf16.unpack r carry ++ Utf16.unpack 256 p := by
          rw [Utf16.mask_eq, Utf16.unpack_halves, ← hbu, show 256 + r = r + 256 by omega]
        rw [hf, ← List.append_assoc, cut, List.append_assoc] at this
        rw [unitsOf_cons, hi]
        exact this
      · -- the last piece, which doesn't fit
        have hi : inFirst n = n := by omega
        rw [hi] at hbu hbl
        have hps : ps = [] := by
          cases ps with
          | nil => rfl
          | cons q qs => have := (canonical_cons.1 h).1; omega
        subst hps
        have hcarry : (carry + p * 2 ^ (16 * r)) / 2 ^ (16 * 256) < 2 ^ (16 * (r + n - 256)) := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]; rwa [show 16 * (r + n - 256) + 16 * 256 = 16 * (r + n) by omega]
        rw [hh]
        have h0r : Nat.beq r 0 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; omega
        refine ⟨[Nat.land (carry + p * 2 ^ (16 * r)) (2 ^ (16 * 256) - 1), (carry + p * 2 ^ (16 * r)) / 2 ^ (16 * 256)], ?_, ?_⟩
        · unfold merge; rw [h0r]; simp
        · have hf : inFirst (r + n) = 256 := by rw [inFirst_eq]; omega
          have hl : inFirst (r + n - 256) = r + n - 256 := by rw [inFirst_eq]; omega
          have low : Nat.land (carry + p * 2 ^ (16 * r)) (2 ^ (16 * 256) - 1) < 2 ^ (16 * inFirst (r + n)) := by
            rw [hf, Utf16.mask_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
          have last := Holds.cons (n := r + n - 256) (vs := []) (by omega) (by rw [hl]; exact hcarry) rfl
            (by rw [show r + n - 256 - 256 = 0 by omega]; exact .nil)
          have := Holds.cons (n := r + n) (by omega) low rfl last
          rw [hf, hl, List.append_nil, Utf16.mask_eq, Utf16.unpack_halves, show 256 + (r + n - 256) = r + n by omega, hbu] at this
          rw [unitsOf_cons, hi, show unitsOf (n - 256) [] = [] from rfl, List.append_nil]
          rwa [Utf16.mask_eq]

/-- The pieces of a sequence whose last piece is `last`, without it. -/
theorem last_piece : ∀ {n : Nat} {ps : List Nat} {last : Nat}, canonical n (ps ++ [last]) = true →
    256 * ps.length < n ∧ n ≤ 256 * ps.length + 256 ∧ last < 2 ^ (16 * (n - 256 * ps.length)) ∧
      canonical (256 * ps.length) ps = true ∧ unitsOf n (ps ++ [last]) = unitsOf (256 * ps.length) ps ++ Utf16.unpack (n - 256 * ps.length) last
  | n, [], last, h => by
    obtain ⟨h0, hp, h⟩ := canonical_cons.1 h
    simp only [canonical, Nat.beq_eq] at h
    have hi : inFirst n = n := by rw [inFirst_eq]; omega
    rw [hi] at hp
    refine ⟨h0, by show n ≤ 0 + 256; omega, hp, rfl, ?_⟩
    show unitsOf n [last] = _
    rw [unitsOf_cons, hi]
    show _ ++ [] = [] ++ _
    rw [List.append_nil, List.nil_append]; rfl
  | n, p :: ps, last, h => by
    obtain ⟨h0, hp, h⟩ := canonical_cons.1 h
    obtain ⟨h1, h2, h3, h4, h5⟩ := last_piece h
    have hl : (p :: ps).length = ps.length + 1 := rfl
    have hi : inFirst n = 256 := by rw [inFirst_eq]; omega
    have hi' : inFirst (256 * (ps.length + 1)) = 256 := by rw [inFirst_eq]; omega
    rw [hi] at hp
    refine ⟨by rw [hl]; omega, by rw [hl]; omega, ?_, ?_, ?_⟩
    · rw [hl, show n - 256 * (ps.length + 1) = n - 256 - 256 * ps.length by omega]; exact h3
    · rw [hl]
      exact canonical_cons.2 ⟨by omega, by rw [hi']; exact hp, by rw [show 256 * (ps.length + 1) - 256 = 256 * ps.length by omega]; exact h4⟩
    · rw [hl, List.cons_append, unitsOf_cons, h5, unitsOf_cons, hi, hi', List.append_assoc,
        show 256 * (ps.length + 1) - 256 = 256 * ps.length by omega, show n - 256 * (ps.length + 1) = n - 256 - 256 * ps.length by omega]

/-- Full pieces, and others after them. -/
theorem holds_append : ∀ {ps qs : List Nat} {m : Nat} {us : List Nat}, canonical (256 * ps.length) ps = true → Holds m qs us →
    Holds (256 * ps.length + m) (ps ++ qs) (unitsOf (256 * ps.length) ps ++ us)
  | [], qs, m, us, _, h => by simpa [unitsOf] using h
  | p :: ps, qs, m, us, h, hq => by
    obtain ⟨h0, hp, h⟩ := canonical_cons.1 h
    have hl : (p :: ps).length = ps.length + 1 := rfl
    rw [hl] at h0 hp h ⊢
    have hi : inFirst (256 * (ps.length + 1)) = 256 := by rw [inFirst_eq]; omega
    have hi' : inFirst (256 * (ps.length + 1) + m) = 256 := by rw [inFirst_eq]; omega
    rw [show 256 * (ps.length + 1) - 256 = 256 * ps.length by omega] at h
    have := holds_append h hq
    rw [show 256 * ps.length + m = 256 * (ps.length + 1) + m - 256 by omega] at this
    rw [unitsOf_cons, hi, List.append_assoc, show 256 * (ps.length + 1) - 256 = 256 * ps.length by omega]
    exact Holds.cons (by omega) (by rw [hi']; rwa [hi] at hp) (by rw [hi']) this

/-- `s`, then `t`, with the pieces of `s` kept in place but the last one when it isn't full. -/
def appended (s t : Text) : Array Nat :=
  match Nat.beq (Nat.mod s.length 256) 0 with
  | true => s.pieces ++ t.pieces
  | false => merge (Nat.mod s.length 256) (s.pieces.getD (s.pieces.size - 1) 0) t.length t.pieces.toList s.pieces.pop

theorem appended_spec (s t : Text) : Holds (s.length + t.length) (appended s t).toList (s.units ++ t.units) := by
  obtain ⟨n, ps, hs⟩ := s
  obtain ⟨m, qs, ht⟩ := t
  show Holds (n + m) (appended ⟨n, ps, hs⟩ ⟨m, qs, ht⟩).toList (unitsOf n ps.toList ++ unitsOf m qs.toList)
  -- the pieces of `s`, as a list
  rcases List.eq_nil_or_concat ps.toList with he | ⟨init, last, he⟩
  · have h0 : n = 0 := by
      have h := hs; rw [he] at h; simp only [canonical, Nat.beq_eq] at h; exact h
    subst h0
    show Holds _ (ps ++ qs).toList _
    rw [Array.toList_append, he, Nat.zero_add]
    exact ⟨ht, rfl⟩
  · have he : ps.toList = init ++ [last] := by rw [he, List.concat_eq_append]
    have h := hs
    rw [he] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := last_piece h
    unfold appended
    cases hr : Nat.beq (Nat.mod n 256) 0 with
    | true =>
      have hr : n % 256 = 0 := Nat.eq_of_beq_eq_true hr
      have hn : n = 256 * (init ++ [last]).length := by rw [List.length_append]; show n = 256 * (init.length + 1); omega
      show Holds _ (ps ++ qs).toList _
      rw [Array.toList_append, he]
      have := holds_append (ps := init ++ [last]) (qs := qs.toList) (m := m) (us := unitsOf m qs.toList) (by rw [← hn]; exact h) ⟨ht, rfl⟩
      rwa [← hn] at this
    | false =>
      have hr : n % 256 ≠ 0 := fun h => by rw [show Nat.mod n 256 = n % 256 from rfl, h] at hr; cases hr
      have hm : n - 256 * init.length = n % 256 := by omega
      rw [hm] at h3 h5
      have hget : ps.getD (ps.size - 1) 0 = last := by
        rw [getD_toList, he, ← Array.length_toList, he]; simp
      have hpop : ps.pop.toList = init := by rw [Array.toList_pop, he, List.dropLast_concat]
      show Holds _ (merge (n % 256) (ps.getD (ps.size - 1) 0) m qs.toList ps.pop).toList _
      obtain ⟨rs, hrs, hq⟩ := merge_spec (Nat.mod_lt n (by decide)) qs.toList last m ps.pop h3 ht
      rw [hget, hrs, hpop, he, h5, List.append_assoc]
      have := holds_append h4 hq
      rwa [show 256 * init.length + (n % 256 + m) = n + m by omega] at this

/-- "the string-concatenation of" two Strings (§6.1.4). -/
def append (s t : Text) : Text := ⟨s.length + t.length, appended s t, (appended_spec s t).1⟩

theorem units_append (s t : Text) : (append s t).units = s.units ++ t.units := (appended_spec s t).2

/-! ## Comparing -/

/-- Whether the first `n` pieces are the same. -/
def samePieces (ps qs : Array Nat) : (n : Nat) → Bool
  | 0 => true
  | n + 1 => Nat.beq (ps.getD n 0) (qs.getD n 0) && samePieces ps qs n

/-- Whether two Strings are the same, by their pieces. -/
def same (s t : Text) : Bool := Nat.beq s.length t.length && samePieces s.pieces t.pieces s.pieces.size

theorem size_eq : ∀ {n : Nat} {ps : List Nat}, canonical n ps = true → ps.length = (n + 255) / 256
  | n, [], h => by simp only [canonical, Nat.beq_eq] at h; subst h; rfl
  | n, p :: ps, h => by
    obtain ⟨h0, _, h⟩ := canonical_cons.1 h
    rw [List.length_cons, size_eq h]; omega

theorem samePieces_iff (ps qs : Array Nat) : ∀ n, samePieces ps qs n = true ↔ ∀ i, i < n → ps.getD i 0 = qs.getD i 0
  | 0 => by simp [samePieces]
  | n + 1 => by
    rw [samePieces, Bool.and_eq_true, Nat.beq_eq, samePieces_iff ps qs n]
    constructor
    · intro h i hi
      by_cases hn : i = n
      · rw [hn]; exact h.1
      · exact h.2 i (by omega)
    · exact fun h => ⟨h n (Nat.lt_succ_self n), fun i hi => h i (by omega)⟩

theorem same_iff (s t : Text) : same s t = true ↔ s = t := by
  obtain ⟨n, ps, hs⟩ := s
  obtain ⟨m, qs, ht⟩ := t
  unfold same
  rw [Bool.and_eq_true, Nat.beq_eq, samePieces_iff]
  constructor
  · rintro ⟨h1, h2⟩
    cases h1
    have hl : ps.size = qs.size := by rw [← Array.length_toList, ← Array.length_toList, size_eq hs, size_eq ht]
    have : ps = qs := Array.ext hl fun i h1' h2' => by
      have := h2 i h1'
      rwa [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1', Array.getElem?_eq_getElem h2'] at this
    cases this; rfl
  · intro h; cases h; exact ⟨rfl, fun _ _ => rfl⟩

/-- spec 012 FR5: Strings with one, two and three pieces, put together, cut and compared. -/
example : let s := ofUnits (List.range 700); s.pieces.size = 3 ∧ s.units = List.range 700 ∧ s.unit? 300 = some 300 ∧ s.unit? 700 = none ∧
    (sub s 250 520).units = (List.range 270).map (· + 250) ∧ (append (sub s 0 300) (sub s 300 700)) = s ∧ same s (sub s 0 700) = true ∧
    same s (sub s 1 700) = false := by decide +kernel

end Text

end EcmaEngine
