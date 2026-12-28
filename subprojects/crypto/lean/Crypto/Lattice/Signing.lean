import Crypto.Lattice.Encoding

/-!
# What ML-DSA signs, it verifies

For the keys that key generation makes, every message, every context and every random value (FIPS 204, 5 and 6): a signature that signing
gives is one that verification accepts (`verify_sign`). The verifier finds w - c s₂ + c t₀ where the signer had w, and the hint gives
back the high bits of w.
-/

namespace Crypto.MlDsa

open Lattice (all? concat pack part poly_getElem poly_map poly_ofFn total total_add total_congr total_mul unpack)

/-- What the parameter sets have in common that the theorem needs. -/
structure Good (P : Params) : Prop where
  gamma2 : IsGamma2 P.gamma2
  eta : P.eta ≤ 4
  tau : P.tau ≤ 256
  beta : P.beta < P.gamma2
  gamma1 : P.beta < P.gamma1 ∧ 2 * P.gamma1 ≤ q
  omega : P.omega < 256
  bits : P.responseSize = 32 * bitlen (P.gamma1 - 1 + P.gamma1)

theorem good44 : Good mlDsa44 := ⟨Or.inl rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem good65 : Good mlDsa65 := ⟨Or.inr rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem good87 : Good mlDsa87 := ⟨Or.inr rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## The algebra -/

theorem at_dot {n : Nat} (a b : Vector Poly n) {j : Nat} (hj : j < 256) :
    (dot a b).at j = total n fun i => (a.poly i).at j * (b.poly i).at j := by
  rw [dot, Lattice.Poly.at_sum _ _ _ hj]
  exact total_congr fun i _ => at_multiply _ _ hj

theorem getElem_product {k l : Nat} (A : Vector (Vector Poly l) k) (v : Vector Poly l) {i : Nat} (hi : i < k) :
    (product A v)[i] = nttInverse (dot A[i] v) := by simp [product]

theorem getElem_times {n : Nat} (c : Poly) (v : Vector Poly n) {i : Nat} (hi : i < n) : (times c v)[i] = nttInverse (multiply c v[i]) := by
  simp [times]

theorem getElem_plus {n : Nat} (a b : Vector Poly n) {i : Nat} (hi : i < n) : (plus a b)[i] = a[i].add b[i] := by simp [plus]
theorem getElem_minus {n : Nat} (a b : Vector Poly n) {i : Nat} (hi : i < n) : (minus a b)[i] = a[i].sub b[i] := by simp [minus]

theorem ntt_sub (a b : Poly) : ntt (a.sub b) = (ntt a).sub (ntt b) := by
  have sum : (a.sub b).add b = a := Lattice.Poly.ext_at fun j hj => by rw [Lattice.Poly.at_add _ _ _ hj, Lattice.Poly.at_sub _ _ _ hj]; grind
  have := congrArg ntt sum
  rw [ntt_add] at this
  rw [← this]
  exact Lattice.Poly.ext_at fun j hj => by rw [Lattice.Poly.at_sub _ _ _ hj, Lattice.Poly.at_add _ _ _ hj]; grind

/-- A row of the matrix times the response y + c s₁: that times y, and c times that times s₁. -/
theorem dot_response {l : Nat} (a : Vector Poly l) (c : Poly) (y s1 : Vector Poly l) :
    dot a ((plus y (times c (s1.map ntt))).map ntt) = (dot a (y.map ntt)).add (multiply c (dot a (s1.map ntt))) := by
  refine Lattice.Poly.ext_at fun j hj => ?_
  rw [Lattice.Poly.at_add _ _ _ hj, at_multiply _ _ hj, at_dot _ _ hj, at_dot _ _ hj, at_dot _ _ hj, ← total_mul, ← total_add]
  refine total_congr fun m hm => ?_
  rw [poly_map _ _ hm, poly_map _ _ hm, poly_map _ _ hm, poly_getElem (plus y _) hm, getElem_plus _ _ hm, getElem_times _ _ hm, ntt_add,
    ntt_nttInverse, Lattice.Poly.at_add _ _ _ hj, at_multiply _ _ hj, Vector.getElem_map, poly_getElem y hm, poly_getElem s1 hm]
  generalize Lattice.Poly.at (ntt y[m]) j = u
  generalize Lattice.Poly.at (ntt s1[m]) j = v
  grind

/-- The numbers of one row: with t₁ 2^d + t₀ = t = A s₁ + s₂. -/
theorem row_eq {t1 t0 as1 s2 ay c : Field q} (split : t1 + t0 = as1 + s2) : ay + c * as1 - c * t1 = ay - c * s2 + c * t0 := by
  have : t1 = as1 + s2 - t0 := by grind
  subst this
  grind

/-- **What the verifier computes is w - c s₂ + c t₀** (6.3): A z - c t₁ 2^d, with z = y + c s₁ and t₁ 2^d + t₀ = t = A s₁ + s₂. -/
theorem approximation {k l : Nat} (A : Vector (Vector Poly l) k) (c : Poly) (y s1 : Vector Poly l) (s2 t0 t1 : Vector Poly k)
    (split : ∀ i (hi : i < k), t1[i].add t0[i] = (plus (product A (s1.map ntt)) s2)[i]) :
    minus (product A ((plus y (times c (s1.map ntt))).map ntt)) (times c (t1.map ntt)) =
      plus (minus (product A (y.map ntt)) (times c (s2.map ntt))) (times c (t0.map ntt)) := by
  apply Vector.ext
  intro i hi
  have split := split i hi
  rw [getElem_plus _ _ hi, getElem_product _ _ hi] at split
  have split := congrArg ntt split
  rw [ntt_add, ntt_add, ntt_nttInverse] at split
  rw [getElem_minus _ _ hi, getElem_product _ _ hi, getElem_times _ _ hi, getElem_plus _ _ hi, getElem_minus _ _ hi, getElem_product _ _ hi,
    getElem_times _ _ hi, getElem_times _ _ hi, dot_response, Vector.getElem_map, Vector.getElem_map, Vector.getElem_map]
  generalize dot A[i] (y.map ntt) = ay
  generalize dot A[i] (s1.map ntt) = as1 at split
  -- Both sides are NTT⁻¹ of the same.
  rw [← nttInverse_ntt (Lattice.Poly.sub _ _), ← nttInverse_ntt (Lattice.Poly.add (Lattice.Poly.sub _ _) _), ntt_sub, ntt_add, ntt_sub,
    ntt_nttInverse, ntt_nttInverse, ntt_nttInverse, ntt_nttInverse, ntt_nttInverse]
  refine congrArg nttInverse (Lattice.Poly.ext_at fun j hj => ?_)
  have split := congrArg (Lattice.Poly.at · j) split
  rw [Lattice.Poly.at_add _ _ _ hj, Lattice.Poly.at_add _ _ _ hj] at split
  rw [Lattice.Poly.at_sub _ _ _ hj, Lattice.Poly.at_add _ _ _ hj, Lattice.Poly.at_add _ _ _ hj, Lattice.Poly.at_sub _ _ _ hj,
    at_multiply _ _ hj, at_multiply _ _ hj, at_multiply _ _ hj, at_multiply _ _ hj]
  exact row_eq split

/-! ## Signing -/

/-- What a round of signing that is not rejected gives (Algorithm 7, steps 11 to 33). -/
theorem attempt_spec {P : Params} {A : Vector (Vector Poly P.l) P.k} {s1 : Vector Poly P.l} {s2 t0 : Vector Poly P.k} {mu rho : ByteArray}
    {kappa : Nat} {sigma : ByteArray} (h : attempt P A s1 s2 t0 mu rho kappa = some (some sigma)) :
    ∃ (y : Vector Poly P.l) (c : Poly) (hint : Hint P.k),
      let w := product A (y.map ntt)
      let commitment := H (mu ++ w1Encode P.gamma2 (w.map fun f => f.map (highBits P.gamma2))) (P.lambda / 4)
      let z := plus y (times (ntt c) s1)
      let r := minus w (times (ntt c) s2)
      let ct0 := times (ntt c) t0
      sampleInBall P.tau commitment = some c ∧ isBelow (P.gamma1 - P.beta) z = true ∧
        (∀ i (hi : i < P.k), ∀ j (hj : j < 256), (lowBits P.gamma2 r[i][j]).natAbs < P.gamma2 - P.beta) ∧
        isBelow P.gamma2 ct0 = true ∧ ones hint ≤ P.omega ∧
        (∀ i (hi : i < P.k), ∀ j (hj : j < 256), hint[i][j] = makeHint P.gamma2 (-(ct0[i][j])) (r[i][j] + ct0[i][j])) ∧
        sigma = commitment ++ concat (z.map (bitPack (P.gamma1 - 1) P.gamma1)) ++ hintPack P.omega hint := by
  unfold attempt at h
  dsimp only at h
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · simp at h
  · next first =>
    split at h
    · simp at h
    · next second =>
      simp only [Option.pure_def, Option.some.injEq] at h
      rw [not_or, Classical.not_not, Classical.not_not] at first
      rw [not_or, Classical.not_not, Nat.not_lt] at second
      refine ⟨expandMask P rho kappa, c, _, hc, first.1, fun i hi j hj => ?_, second.1, second.2, fun i hi j hj => ?_, h.symm⟩
      · have := Vector.all_eq_true.mp (Vector.all_eq_true.mp first.2 i hi) j hj
        exact decide_eq_true_eq.mp this
      · simp only [Vector.getElem_ofFn, Fin.getElem_fin]

/-- The loop of signing gives what one of its rounds gives. -/
theorem rounds_spec {P : Params} {attempt : Nat → Option (Option ByteArray)} {n kappa : Nat} {sigma : ByteArray}
    (h : rounds P attempt n kappa = some sigma) : ∃ kappa', attempt kappa' = some (some sigma) := by
  induction n generalizing kappa with
  | zero => simp [rounds] at h
  | succ n ih =>
    rw [rounds] at h
    obtain ⟨round, hr, h⟩ := Option.bind_eq_some_iff.mp h
    cases round with
    | none => exact ih h
    | some signature => dsimp only at h; rw [Option.some.injEq] at h; subst h; exact ⟨_, hr⟩

/-- What the verifier makes of the hint: the high bits that the signer had (Algorithm 8, step 10). -/
theorem useHint_eq {P : Params} (good : Good P) {c : Poly} {s2 : Vector Poly P.k} (hc : ∀ i < 256, c.at i = 0 ∨ c.at i = 1 ∨ c.at i = -1)
    (few : weight c 256 = P.tau) (short : ∀ i (hi : i < P.k), Short P.eta s2[i]) {w ct0 : Vector Poly P.k} {hint : Hint P.k}
    (low : ∀ i (hi : i < P.k), ∀ j (hj : j < 256),
      (lowBits P.gamma2 (minus w (times (ntt c) (s2.map ntt)))[i][j]).natAbs < P.gamma2 - P.beta)
    (small : isBelow P.gamma2 ct0 = true)
    (hh : ∀ i (hi : i < P.k), ∀ j (hj : j < 256),
      hint[i][j] = makeHint P.gamma2 (-(ct0[i][j])) ((minus w (times (ntt c) (s2.map ntt)))[i][j] + ct0[i][j]))
    {i : Nat} (hi : i < P.k) {j : Nat} (hj : j < 256) :
    useHint P.gamma2 hint[i][j] (plus (minus w (times (ntt c) (s2.map ntt))) ct0)[i][j] = highBits P.gamma2 w[i][j] := by
  have low := low i hi j hj
  have hint_ := hh i hi j hj
  have ct := isBelow_iff.mp small i hi j hj
  have cs2 : (times (ntt c) (s2.map ntt))[i] = c.mul s2[i] := by rw [getElem_times _ _ hi, Vector.getElem_map, nttInverse_multiply]
  obtain ⟨m, hm, eq⟩ := Short.mul hc (short i hi) j hj
  have hm : m.natAbs ≤ P.beta := Nat.le_trans hm (Nat.mul_le_mul_right _ (Nat.le_of_eq few))
  -- The numbers at i and j.
  have wide : 2 * P.gamma2 ≤ q + 1 := by rcases good.gamma2 with h | h <;> rw [h] <;> decide
  obtain ⟨n, hn, ctn⟩ := (size_lt_iff wide).mp ct
  have r_ : (minus w (times (ntt c) (s2.map ntt)))[i][j] = w[i][j] - (m : Field q) := by
    rw [Lattice.Poly.getElem_nat _ hj, getElem_minus _ _ hi, Lattice.Poly.at_sub _ _ _ hj, cs2, eq, Lattice.Poly.getElem_nat _ hj]
  have v_ : (plus (minus w (times (ntt c) (s2.map ntt))) ct0)[i][j] = (minus w (times (ntt c) (s2.map ntt)))[i][j] + ct0[i][j] := by
    rw [Lattice.Poly.getElem_nat _ hj, getElem_plus _ _ hi, Lattice.Poly.at_add _ _ _ hj, Lattice.Poly.getElem_nat _ hj,
      Lattice.Poly.getElem_nat _ hj]
  have ct_ : ct0[i][j] = (n : Field q) := by rw [Lattice.Poly.getElem_nat _ hj, ctn]
  rw [r_] at low hint_ v_
  rw [hint_, v_, ct_]
  have neg : -((n : Int) : Field q) = ((-n : Int) : Field q) := by rw [Field.intCast_neg]
  rw [neg, useHint_makeHint good.gamma2 (by omega : (-n).natAbs ≤ P.gamma2), ← neg]
  have back : w[i][j] - (m : Field q) + (n : Field q) + -(n : Field q) = w[i][j] - (m : Field q) := by grind
  have whole : w[i][j] = w[i][j] - (m : Field q) + (m : Field q) := by grind
  rw [back]
  conv => rhs; rw [whole]
  exact (highBits_add good.gamma2 hm low).symm

/-! ## Keys -/

/-- A number of t by its two parts, as they stand for elements of Z_q. -/
theorem power2Round_sum (r : Field q) :
    (((power2Round r).1.toNat * 2 ^ d : Nat) : Field q) + ((power2Round r).2 : Field q) = r := by
  obtain ⟨sum, low, _, _, _⟩ := power2Round_spec r
  have hr := r.lt
  apply Field.ext
  have := val_intCast (power2Round r).2
  rw [Field.val_add, Field.val_natCast]
  generalize (power2Round r).1 = a at *
  generalize (power2Round r).2 = b at *
  simp only [show q = 8380417 from rfl, show d = 13 from rfl, Int.reducePow, Nat.reducePow] at *
  omega

theorem power2Round_range (r : Field q) :
    (((2 ^ (d - 1) : Nat) : Field q) - ((power2Round r).2 : Field q)).val ≤ 2 ^ (d - 1) - 1 + 2 ^ (d - 1) := by
  obtain ⟨_, _, _, low, high⟩ := power2Round_spec r
  have := val_intCast (power2Round r).2
  rw [Field.val_sub, Field.val_natCast]
  generalize (power2Round r).2 = b at *
  simp only [show q = 8380417 from rfl, show d = 13 from rfl, Int.reducePow, Nat.reducePow, Nat.reduceSub, Nat.reduceMod] at *
  omega

theorem expandS_spec {P : Params} {rho : ByteArray} {s1 : Vector Poly P.l} {s2 : Vector Poly P.k} (h : expandS P rho = some (s1, s2)) :
    (∀ i (hi : i < P.l), Short P.eta s1[i]) ∧ ∀ i (hi : i < P.k), Short P.eta s2[i] := by
  unfold expandS at h
  obtain ⟨s1', h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s2', h2, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨fun i hi => rejBoundedPoly_short (Lattice.all?_spec h1 i hi), fun i hi => rejBoundedPoly_short (Lattice.all?_spec h2 i hi)⟩

theorem size_H (s : ByteArray) (l : Nat) : (H s l).size = l := by
  rw [H, Sha3.shake256, Sha3.size_keccak (by decide) (by decide)]; omega

/-- What key generation makes (Algorithm 6): the two vectors t₁ and t₀ of t. -/
def highPart {k : Nat} (t : Vector Poly k) : Vector (Vector Nat 256) k := t.map fun f => f.map fun x => (power2Round x).1.toNat
def lowPart {k : Nat} (t : Vector Poly k) : Vector Poly k := t.map fun f => f.map fun x => ((power2Round x).2 : Field q)

theorem parts_spec {k : Nat} (t : Vector Poly k) {i : Nat} (hi : i < k) :
    InRange (2 ^ (d - 1) - 1) (2 ^ (d - 1)) (lowPart t)[i] ∧ (∀ x ∈ (highPart t)[i], x < 2 ^ 10) ∧
      Lattice.Poly.add ((highPart t)[i].map fun (x : Nat) => ((x * 2 ^ d : Nat) : Field q)) (lowPart t)[i] = t[i] := by
  refine ⟨fun j hj => ?_, fun x hx => ?_, ?_⟩
  · rw [lowPart, Vector.getElem_map, ← Lattice.Poly.getElem_nat _ hj, Vector.getElem_map]
    exact power2Round_range _
  · rw [highPart, Vector.getElem_map] at hx
    obtain ⟨y, _, rfl⟩ := Vector.mem_map.mp hx
    have := power2Round_spec y
    omega
  · rw [lowPart, highPart, Vector.getElem_map, Vector.getElem_map]
    refine Lattice.Poly.ext_at fun j hj => ?_
    rw [Lattice.Poly.at_add _ _ _ hj, ← Lattice.Poly.getElem_nat _ hj, ← Lattice.Poly.getElem_nat _ hj, ← Lattice.Poly.getElem_nat _ hj,
      Vector.getElem_map, Vector.getElem_map, Vector.getElem_map]
    exact power2Round_sum _

theorem keyGen_eq {P : Params} {xi pk sk : ByteArray} (h : keyGen P xi = some (pk, sk)) :
    ∃ (A : Vector (Vector Poly P.l) P.k) (s : Secret P) (t : Vector Poly P.k),
      expandA P s.rho = some A ∧ pk = publicEncode s.rho (highPart t) ∧ sk = s.encode ∧ s.tr = H pk 64 ∧
      s.rho.size = 32 ∧ s.key.size = 32 ∧ (∀ i (hi : i < P.l), Short P.eta s.s1[i]) ∧ (∀ i (hi : i < P.k), Short P.eta s.s2[i]) ∧
      s.t0 = lowPart t ∧ t = plus (product A (s.s1.map ntt)) s.s2 := by
  unfold keyGen at h
  split at h
  · next sizes =>
    have seeds := size_H ((xi.push P.k.toUInt8).push P.l.toUInt8) 128
    generalize H ((xi.push P.k.toUInt8).push P.l.toUInt8) 128 = seed at *
    dsimp only at h
    obtain ⟨A, hA, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨s1, s2⟩, hs, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hpk, hsk⟩ := h
    obtain ⟨short1, short2⟩ := expandS_spec hs
    refine ⟨A, ⟨seed.extract 0 32, seed.extract 96 128, H pk 64, s1, s2, lowPart (plus (product A (s1.map ntt)) s2)⟩,
      plus (product A (s1.map ntt)) s2, hA, hpk.symm, ?_, rfl, ?_, ?_, short1, short2, rfl, rfl⟩
    · rw [← hsk, ← hpk]; rfl
    · rw [ByteArray.size_extract, seeds]; rfl
    · rw [ByteArray.size_extract, seeds]; rfl
  · simp at h

/-! ## What is signed is verified -/

theorem size_hintPack {k omega : Nat} (h : Hint k) (few : ones h ≤ omega) : (hintPack omega h).size = omega + k := by
  unfold ones at few
  rw [hintPack, size_bytesOf, List.length_append, List.length_append, List.length_replicate, ends_length, List.length_map, Vector.length_toList]
  omega

/-- t₁ 2^d, as the verifier has it (Algorithm 8, step 9). -/
def lifted {k : Nat} (t1 : Vector (Vector Nat 256) k) : Vector Poly k := t1.map fun f => f.map fun (x : Nat) => ((x * 2 ^ d : Nat) : Field q)

/-- The same for the representative μ (Algorithms 7 and 8). -/
theorem verifyRepresentative_eq {P : Params} (good : Good P) {rho mu : ByteArray} (hrho : rho.size = 32) (hmu : mu.size = 64)
    {A : Vector (Vector Poly P.l) P.k}
    (hA : expandA P rho = some A) {s1 : Vector Poly P.l} {s2 t : Vector Poly P.k} (short2 : ∀ i (hi : i < P.k), Short P.eta s2[i])
    (ht : t = plus (product A (s1.map ntt)) s2) {rho' : ByteArray} {kappa : Nat} {sigma : ByteArray}
    (round : attempt P A (s1.map ntt) (s2.map ntt) ((lowPart t).map ntt) mu rho' kappa = some (some sigma)) :
    verifyRepresentative P (publicEncode rho (highPart t)) mu sigma = true := by
  obtain ⟨y, c, hint, hc, hz, low, small, few, hh, hsigma⟩ := attempt_spec round
  have t_parts := fun i (hi : i < P.k) => parts_spec t hi
  obtain ⟨pkSize, pkRho, pkT1⟩ := publicEncode_parts hrho fun i hi => (t_parts i hi).2.1
  obtain ⟨values, weight_⟩ := sampleInBall_spec good.tau hc
  -- What the verifier computes with the response.
  have near := approximation A (ntt c) y s1 s2 (lowPart t) (lifted (highPart t)) fun i hi => by
    rw [lifted, Vector.getElem_map, (t_parts i hi).2.2, ht]
  have high : (Vector.ofFn fun i : Fin P.k => Vector.ofFn fun j : Fin 256 => useHint P.gamma2 hint[i][j]
      (minus (product A ((plus y (times (ntt c) (s1.map ntt))).map ntt)) (times (ntt c) ((lifted (highPart t)).map ntt)))[i][j]) =
      (product A (y.map ntt)).map fun f => f.map (highBits P.gamma2) := by
    rw [near]
    apply Vector.ext
    intro i hi
    apply Vector.ext
    intro j hj
    rw [Vector.getElem_ofFn, Vector.getElem_ofFn, Vector.getElem_map, Vector.getElem_map]
    exact useHint_eq good values weight_ short2 low small hh hi hj
  -- The parts of the signature.
  have range : ∀ i (hi : i < P.l), InRange (P.gamma1 - 1) P.gamma1 (plus y (times (ntt c) (s1.map ntt)))[i] := fun i hi => by
    have := good.gamma1
    refine inRange_of_short (c := P.gamma1 - 1) (Nat.le_refl _) (Nat.sub_le _ _) (by omega) fun j hj => ?_
    obtain ⟨n, hn, eq⟩ := (size_lt_iff (by omega)).mp (isBelow_iff.mp hz i hi j hj)
    exact ⟨n, by omega, eq⟩
  have sizeC := size_H (mu ++ w1Encode P.gamma2 ((product A (y.map ntt)).map fun f => f.map (highBits P.gamma2))) (P.lambda / 4)
  have parts := signature_parts sizeC (size_hintPack hint few) good.bits range
  dsimp only at parts hsigma hz hc
  rw [← hsigma] at parts
  obtain ⟨sSize, sCommit, sZ, sHint⟩ := parts
  have readT1 : (Vector.ofFn fun i : Fin P.k => (unpack 10 (part ((publicEncode rho (highPart t)).extract 32 (publicEncode rho (highPart t)).size)
      320 i.val)).map fun (x : Nat) => ((x * 2 ^ d : Nat) : Field q)) = lifted (highPart t) := by
    apply Vector.ext
    intro i hi
    rw [Vector.getElem_ofFn, pkT1 i hi, lifted, Vector.getElem_map]
  unfold verifyRepresentative
  rw [decide_eq_true_eq]
  refine ⟨hmu, pkSize, sSize, ?_⟩
  dsimp only
  rw [sCommit, sZ, sHint, hintUnpack_hintPack good.omega hint few, pkRho, hA, readT1]
  simp only [Option.bind_eq_bind, Option.bind_some, hc, Option.pure_def, Option.some.injEq]
  rw [high, hz]
  simp

/-! ## When there is a result -/

/-- spec 063 FR15: **key generation has a result exactly when ξ has 32 bytes** (Algorithm 1), and A, s₁ and s₂ can be sampled, which takes
at most 2^64 blocks of SHAKE for each polynomial (`Lattice.sample`). -/
theorem keyGen_isSome_iff {P : Params} {xi : ByteArray} : (keyGen P xi).isSome = true ↔
    xi.size = 32 ∧ (expandA P ((H ((xi.push P.k.toUInt8).push P.l.toUInt8) 128).extract 0 32)).isSome = true ∧
      (expandS P ((H ((xi.push P.k.toUInt8).push P.l.toUInt8) 128).extract 32 96)).isSome = true := by
  unfold keyGen
  by_cases size : xi.size = 32
  · rw [ite_eq_left size]
    dsimp only
    generalize expandA P ((H ((xi.push P.k.toUInt8).push P.l.toUInt8) 128).extract 0 32) = a
    generalize expandS P ((H ((xi.push P.k.toUInt8).push P.l.toUInt8) 128).extract 32 96) = b
    cases a <;> cases b <;> simp [size]
  · rw [ite_eq_right size]; simp [size]

/-- spec 063 FR15: **signing has a result only when the context has at most 255 bytes, the private key decodes and rnd has 32 bytes**
(Algorithms 2, 7 and 25). A key that key generation makes always decodes (`Secret.decode_encode`); then signing gives none only if A
cannot be sampled or 2^16 rounds are all rejected. -/
theorem sign_isSome {P : Params} {sk message context rnd : ByteArray} {length : Nat} (h : (sign P sk message context rnd length).isSome = true) :
    context.size ≤ 255 ∧ (Secret.decode P sk).isSome = true ∧ rnd.size = 32 := by
  unfold sign at h
  split at h
  · next hctx =>
    cases hd : Secret.decode P sk with
    | none => rw [hd] at h; simp at h
    | some s =>
      rw [hd] at h
      dsimp only [Option.bind_eq_bind, Option.bind_some] at h
      unfold signRepresentative at h
      split at h
      · next sizes => exact ⟨hctx, rfl, sizes.2⟩
      · simp at h
  · simp at h

/-- spec 063 FR5: **what ML-DSA signs, it verifies** (5.2, 5.3): for the keys that key generation makes of any seed, every message of any number of
bits, every context and every rnd, a signature that signing gives is one that verification accepts. -/
theorem verify_sign {P : Params} (good : Good P) {xi pk sk message context rnd sigma : ByteArray} {length : Nat}
    (keys : keyGen P xi = some (pk, sk)) (signed : sign P sk message context rnd length = some sigma) :
    verify P pk message context sigma length = true := by
  obtain ⟨A, s, t, hA, rfl, rfl, htr, hrho, hkey, short1, short2, h0, ht⟩ := keyGen_eq keys
  have htr_ : s.tr.size = 64 := by rw [htr, size_H]
  have t_parts := fun i (hi : i < P.k) => parts_spec t hi
  -- The private key is read as it was written.
  have decoded := Secret.decode_encode good.eta hrho hkey htr_ short1 short2 fun i hi => by rw [h0]; exact (t_parts i hi).1
  unfold sign at signed
  split at signed
  · next hctx =>
    rw [decoded] at signed
    dsimp only [Option.bind_eq_bind, Option.bind_some] at signed
    rw [htr] at signed
    unfold verify
    rw [decide_eq_true_eq]
    refine ⟨hctx, ?_⟩
    generalize representative (H (publicEncode s.rho (highPart t)) 64) (header context ++ message) (8 * (header context).size + length) = mu at *
    unfold signRepresentative at signed
    split at signed
    · next sizes =>
      rw [hA] at signed
      dsimp only [Option.bind_eq_bind, Option.bind_some] at signed
      obtain ⟨kappa, round⟩ := rounds_spec signed
      rw [h0] at round
      exact verifyRepresentative_eq good hrho sizes.1 hA short2 ht round
    · simp at signed
  · simp at signed

/-! ## The bound of 2^16 rounds is the text's loop without one -/

theorem rounds_iff {P : Params} {f : Nat → Option (Option ByteArray)} {n kappa : Nat} {sigma : ByteArray} :
    rounds P f n kappa = some sigma ↔
      ∃ m < n, f (kappa + m * P.l) = some (some sigma) ∧ ∀ j < m, f (kappa + j * P.l) = some none := by
  induction n generalizing kappa with
  | zero => simp [rounds]
  | succ n ih =>
    rw [rounds]
    cases round : f kappa with
    | none =>
      constructor
      · intro h; simp at h
      · rintro ⟨m, _, hm, before⟩
        cases m with
        | zero => rw [Nat.zero_mul, Nat.add_zero, round] at hm; simp at hm
        | succ m => have := before 0 (Nat.succ_pos _); rw [Nat.zero_mul, Nat.add_zero, round] at this; simp at this
    | some r =>
      rw [Option.bind_some]
      cases r with
      | some s =>
        constructor
        · intro h
          exact ⟨0, Nat.succ_pos _, by rw [Nat.zero_mul, Nat.add_zero, round, ← h], fun j hj => absurd hj (Nat.not_lt_zero _)⟩
        · rintro ⟨m, _, hm, before⟩
          cases m with
          | zero => rw [Nat.zero_mul, Nat.add_zero, round, Option.some.injEq] at hm; exact hm
          | succ m => have := before 0 (Nat.succ_pos _); rw [Nat.zero_mul, Nat.add_zero, round] at this; simp at this
      | none =>
        dsimp only
        rw [ih]
        constructor
        · rintro ⟨m, hm, last, before⟩
          refine ⟨m + 1, Nat.succ_lt_succ hm, by rw [Nat.succ_mul, Nat.add_comm (m * P.l), ← Nat.add_assoc]; exact last, fun j hj => ?_⟩
          cases j with
          | zero => rw [Nat.zero_mul, Nat.add_zero, round]
          | succ j => rw [Nat.succ_mul, Nat.add_comm (j * P.l), ← Nat.add_assoc]; exact before j (Nat.lt_of_succ_lt_succ hj)
        · rintro ⟨m, hm, last, before⟩
          cases m with
          | zero => rw [Nat.zero_mul, Nat.add_zero, round] at last; simp at last
          | succ m =>
            refine ⟨m, Nat.lt_of_succ_lt_succ hm, by rw [Nat.add_assoc, Nat.add_comm P.l, ← Nat.succ_mul]; exact last, fun j hj => ?_⟩
            rw [Nat.add_assoc, Nat.add_comm P.l, ← Nat.succ_mul]
            exact before (j + 1) (Nat.succ_lt_succ hj)

/-- IntegerToBytes(x, 2) is of x modulo 2^16. -/
theorem ofNatLE_two_add (n k : Nat) : ofNatLE 2 (n + 2 ^ 16 * k) = ofNatLE 2 n := by
  have low : ((n + 2 ^ 16 * k) >>> (8 * 0)).toUInt8 = (n >>> (8 * 0)).toUInt8 := by
    apply UInt8.toNat_inj.mp; simp only [Nat.mul_zero, Nat.shiftRight_zero, Nat.toUInt8_eq, UInt8.toNat_ofNat']; omega
  have high : ((n + 2 ^ 16 * k) >>> (8 * 1)).toUInt8 = (n >>> (8 * 1)).toUInt8 := by
    apply UInt8.toNat_inj.mp; simp only [Nat.mul_one, Nat.shiftRight_eq_div_pow, Nat.toUInt8_eq, UInt8.toNat_ofNat']; omega
  simp only [ofNatLE, tabulate, tabulate.go, low, high]

/-- A round of signing only depends on the counter modulo 2^16 (Algorithm 34, step 3). -/
theorem attempt_add {P : Params} {A : Vector (Vector Poly P.l) P.k} {s1 : Vector Poly P.l} {s2 t0 : Vector Poly P.k} {mu rho : ByteArray}
    (kappa k : Nat) : attempt P A s1 s2 t0 mu rho (kappa + 2 ^ 16 * k) = attempt P A s1 s2 t0 mu rho kappa := by
  have mask : expandMask P rho (kappa + 2 ^ 16 * k) = expandMask P rho kappa := by
    have each : ∀ r : Fin P.l, ofNatLE 2 (kappa + 2 ^ 16 * k + r.val) = ofNatLE 2 (kappa + r.val) := fun r => by
      rw [Nat.add_right_comm, ofNatLE_two_add]
    unfold expandMask
    simp only [each]
  unfold attempt
  rw [mask]

/-- spec 063 FR15: **signing gives what the text's loop gives, which has no bound** (Algorithm 7, steps 8 to 32): the signature of the first
round that is not rejected; and it has none only where the text has none: for a context of more than 255 bytes, a private key that does
not decode, an rnd of another length, where A cannot be sampled, or where the loop does not end. -/
theorem sign_eq_some_iff {P : Params} {sk message context rnd sigma : ByteArray} {length : Nat} :
    sign P sk message context rnd length = some sigma ↔ context.size ≤ 255 ∧ rnd.size = 32 ∧
      ∃ secret A, Secret.decode P sk = some secret ∧ expandA P secret.rho = some A ∧
        let mu := representative secret.tr (header context ++ message) (8 * (header context).size + length)
        let round := fun m => attempt P A (secret.s1.map ntt) (secret.s2.map ntt) (secret.t0.map ntt) mu (H (secret.key ++ rnd ++ mu) 64) (m * P.l)
        ∃ m, round m = some (some sigma) ∧ ∀ j < m, round j = some none := by
  unfold sign
  by_cases short : context.size ≤ 255
  · rw [ite_eq_left short]
    cases decoded : Secret.decode P sk with
    | none => simp
    | some secret =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      generalize hmu : representative secret.tr (header context ++ message) (8 * (header context).size + length) = mu
      have size : mu.size = 64 := by rw [← hmu, representative, Sha3.shake256, Sha3.size_keccak (by decide) (by decide)]
      unfold signRepresentative
      by_cases random : rnd.size = 32
      · rw [ite_eq_left ⟨size, random⟩]
        cases sampled : expandA P secret.rho with
        | none => simp [sampled]
        | some A =>
          simp only [Option.bind_eq_bind, Option.bind_some]
          rw [rounds_iff]
          simp only [Nat.zero_add]
          constructor
          · rintro ⟨m, _, last, before⟩
            exact ⟨short, random, secret, A, rfl, sampled, by rw [hmu]; exact ⟨m, last, before⟩⟩
          · rintro ⟨_, _, secret', A', same, sampled', rest⟩
            obtain rfl : secret = secret' := Option.some.inj same
            obtain rfl : A = A' := Option.some.inj (sampled.symm.trans sampled')
            rw [hmu] at rest
            obtain ⟨m, last, before⟩ := rest
            refine ⟨m, Nat.lt_of_not_le fun far => ?_, last, before⟩
            -- 2^16 rounds before it the counter was the same.
            have same := before (m - 2 ^ 16) (by omega)
            rw [← attempt_add _ P.l, ← Nat.add_mul, Nat.sub_add_cancel far, last] at same
            simp at same
      · rw [ite_eq_right fun h => random h.2]
        simp [random]
  · rw [ite_eq_right short]
    simp [short]

/-! ## Verification refuses what the text says -/

/-- spec 063 FR15: **verification accepts only** with a context of at most 255 bytes, a public key and a signature of the lengths of Table 2,
a hint that decodes, and a response below γ₁ - β (Algorithms 3, 8 and 21). -/
theorem verify_only_if {P : Params} {pk message context signature : ByteArray} {length : Nat}
    (h : verify P pk message context signature length = true) :
    context.size ≤ 255 ∧ pk.size = P.publicKeySize ∧ signature.size = P.signatureSize ∧
      (hintUnpack P.k P.omega (signature.extract (P.lambda / 4 + P.responseSize * P.l) signature.size)).isSome = true ∧
      isBelow (P.gamma1 - P.beta) (Vector.ofFn fun i : Fin P.l => bitUnpack (P.gamma1 - 1) P.gamma1
        (part (signature.extract (P.lambda / 4) signature.size) P.responseSize i.val)) = true := by
  unfold verify at h
  rw [decide_eq_true_eq] at h
  obtain ⟨short, h⟩ := h
  unfold verifyRepresentative at h
  rw [decide_eq_true_eq] at h
  obtain ⟨_, keySize, size, h⟩ := h
  dsimp only at h
  obtain ⟨hint, decoded, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨A, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c, _, h⟩ := Option.bind_eq_some_iff.mp h
  rw [Option.pure_def, Option.some.injEq, Bool.and_eq_true] at h
  exact ⟨short, keySize, size, by rw [decoded]; rfl, h.1⟩

/-! ## Algorithm 8, step 9 -/

theorem nttInverse_sub (a b : Poly) : nttInverse (a.sub b) = (nttInverse a).sub (nttInverse b) := by
  rw [← nttInverse_ntt ((nttInverse a).sub (nttInverse b)), ntt_sub, ntt_nttInverse, ntt_nttInverse]

/-- NTT⁻¹(Â ∘ ẑ - ĉ ∘ t̂), as step 9 has it, is the difference of the two inverses. -/
theorem step_nine {k l : Nat} (A : Vector (Vector Poly l) k) (z : Vector Poly l) (c : Poly) (t : Vector Poly k) :
    minus (product A z) (times c t) = Vector.ofFn fun i => nttInverse ((dot A[i] z).sub (multiply c t[i])) := by
  apply Vector.ext
  intro i hi
  rw [getElem_minus _ _ hi, getElem_product _ _ hi, getElem_times _ _ hi, Vector.getElem_ofFn, nttInverse_sub]
  rfl

end Crypto.MlDsa
