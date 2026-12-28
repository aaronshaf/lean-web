import Crypto.Lattice.Signing

/-!
# Examples of ML-DSA

The table of FIPS 204's Appendix B and rounding at the ends of its ranges, computed by the kernel; the checks of keys, signatures and
contexts, and whole signatures, as `#guard`s, which run compiled code. NIST's and Wycheproof's vectors run in the suites.
-/

namespace Crypto.Test.MlDsa

open Crypto Crypto.MlDsa

set_option maxRecDepth 100000 in
/-- spec 063 FR5: the powers of ζ that the transforms use are those of Appendix B, but for its first, which no step reads: the table
writes 0 for ζ^0 = 1. -/
theorem dsa_zetas : (zetas.toList.map (·.val)).drop 1 = ([
      0, 4808194, 3765607, 3761513, 5178923, 5496691, 5234739, 5178987,
      7778734, 3542485, 2682288, 2129892, 3764867, 7375178, 557458, 7159240,
      5010068, 4317364, 2663378, 6705802, 4855975, 7946292, 676590, 7044481,
      5152541, 1714295, 2453983, 1460718, 7737789, 4795319, 2815639, 2283733,
      3602218, 3182878, 2740543, 4793971, 5269599, 2101410, 3704823, 1159875,
      394148, 928749, 1095468, 4874037, 2071829, 4361428, 3241972, 2156050,
      3415069, 1759347, 7562881, 4805951, 3756790, 6444618, 6663429, 4430364,
      5483103, 3192354, 556856, 3870317, 2917338, 1853806, 3345963, 1858416,
      3073009, 1277625, 5744944, 3852015, 4183372, 5157610, 5258977, 8106357,
      2508980, 2028118, 1937570, 4564692, 2811291, 5396636, 7270901, 4158088,
      1528066, 482649, 1148858, 5418153, 7814814, 169688, 2462444, 5046034,
      4213992, 4892034, 1987814, 5183169, 1736313, 235407, 5130263, 3258457,
      5801164, 1787943, 5989328, 6125690, 3482206, 4197502, 7080401, 6018354,
      7062739, 2461387, 3035980, 621164, 3901472, 7153756, 2925816, 3374250,
      1356448, 5604662, 2683270, 5601629, 4912752, 2312838, 7727142, 7921254,
      348812, 8052569, 1011223, 6026202, 4561790, 6458164, 6143691, 1744507,
      1753, 6444997, 5720892, 6924527, 2660408, 6600190, 8321269, 2772600,
      1182243, 87208, 636927, 4415111, 4423672, 6084020, 5095502, 4663471,
      8352605, 822541, 1009365, 5926272, 6400920, 1596822, 4423473, 4620952,
      6695264, 4969849, 2678278, 4611469, 4829411, 635956, 8129971, 5925040,
      4234153, 6607829, 2192938, 6653329, 2387513, 4768667, 8111961, 5199961,
      3747250, 2296099, 1239911, 4541938, 3195676, 2642980, 1254190, 8368000,
      2998219, 141835, 8291116, 2513018, 7025525, 613238, 7070156, 6161950,
      7921677, 6458423, 4040196, 4908348, 2039144, 6500539, 7561656, 6201452,
      6757063, 2105286, 6006015, 6346610, 586241, 7200804, 527981, 5637006,
      6903432, 1994046, 2491325, 6987258, 507927, 7192532, 7655613, 6545891,
      5346675, 8041997, 2647994, 3009748, 5767564, 4148469, 749577, 4357667,
      3980599, 2569011, 6764887, 1723229, 1665318, 2028038, 1163598, 5011144,
      3994671, 8368538, 7009900, 3020393, 3363542, 214880, 545376, 7609976,
      3105558, 7277073, 508145, 7826699, 860144, 3430436, 140244, 6866265,
      6195333, 3123762, 2358373, 6187330, 5365997, 6663603, 2926054, 7987710,
      8077412, 3531229, 4405932, 4606686, 1900052, 7598542, 1054478, 7648983] : List Nat).drop 1 := by decide +kernel

/-- spec 063 FR7: Power2Round splits at 2^12 (Algorithm 35): r₀ is from -2^12 + 1 to 2^12. -/
theorem dsa_power2Round :
    power2Round 4096 = (0, 4096) ∧ power2Round 4097 = (1, -4095) ∧ power2Round 8191 = (1, -1) ∧ power2Round 8192 = (1, 0) ∧
      power2Round 8380416 = (1023, 0) := by decide +kernel

/-- spec 063 FR7: Decompose has the special case at the top (Algorithm 36, steps 3 to 5): from q - γ₂ on, r - r₀ = q - 1, which gives
r₁ = 0 and r₀ - 1, for both values of γ₂; just below it, r₁ is the largest; and r₀ = γ₂ stays with the lower r₁. -/
theorem dsa_decompose :
    decompose 95232 8380416 = (0, -1) ∧ decompose 95232 8285185 = (0, -95232) ∧ decompose 95232 8285184 = (43, 95232) ∧
      decompose 95232 95232 = (0, 95232) ∧ decompose 95232 95233 = (1, -95231) ∧
      decompose 261888 8380416 = (0, -1) ∧ decompose 261888 8118529 = (0, -261888) ∧ decompose 261888 8118528 = (15, 261888) ∧
      decompose 261888 261888 = (0, 261888) ∧ decompose 261888 261889 = (1, -261887) := by decide +kernel

/-- spec 063 FR7: UseHint goes around (Algorithm 40): with the hint, r₁ = 43 and r₀ > 0 give 0, and r₁ = 0 with r₀ ≤ 0 gives 43; 15 for the
other γ₂; without it, r₁. -/
theorem dsa_useHint :
    useHint 95232 true 8285184 = 0 ∧ useHint 95232 true 8380416 = 43 ∧ useHint 95232 false 8380416 = 0 ∧
      useHint 95232 true 95232 = 1 ∧ useHint 261888 true 8118528 = 0 ∧ useHint 261888 true 8380416 = 15 := by decide +kernel

/-- The bytes from `n` on. -/
def bytesFrom (k n : Nat) : ByteArray := tabulate k fun i => (n + i).toUInt8

/-- spec 063 FR5, FR7: for each parameter set, a key pair from a seed has the lengths of Table 2, what is signed is verified, with an
empty and a full context and with a random and a zero rnd, and a change of the message, of the context, of the signature or of the key
is not; the signature has the length of Table 2. -/
def dsa_round_trip : Bool :=
  [(mlDsa44, 1312, 2560, 2420), (mlDsa65, 1952, 4032, 3309), (mlDsa87, 2592, 4896, 4627)].all fun (P, pkSize, skSize, sigSize) =>
    match keyGen P (bytesFrom 32 1) with
    | some (pk, sk) =>
      let message := bytesFrom 17 3
      let context := bytesFrom 255 5
      match sign P sk message .empty (zeros 32), sign P sk message context (bytesFrom 32 7) with
      | some sigma, some sigma' =>
        pk.size == pkSize && sk.size == skSize && sigma.size == sigSize && sigma'.size == sigSize &&
          verify P pk message .empty sigma && verify P pk message context sigma' &&
          !verify P pk (bytesFrom 17 4) .empty sigma && !verify P pk message (bytesFrom 1 0) sigma && !verify P pk message .empty sigma' &&
          !verify P pk message .empty (sigma.set! 0 (sigma.get! 0 ^^^ 1)) && !verify P (pk.set! 40 (pk.get! 40 ^^^ 1)) message .empty sigma
      | _, _ => false
    | none => false
#guard dsa_round_trip

/-- spec 063 FR15: what does not pass the checks gives no result, or is not verified: a seed of another length; a context of 256 bytes,
for signing and for verifying (5.2, 5.3, and NIST's list of corrections); a private key of another length, or with a coefficient of s₁
outside -η to η (Algorithm 25); a public key or a signature of another length (Algorithm 8); and a μ of another length than 64 bytes,
for signing's internal function (Algorithm 7, step 6). -/
def dsa_refusals : Bool :=
  keyGen mlDsa44 (zeros 31) == none && keyGen mlDsa44 (zeros 33) == none &&
    match keyGen mlDsa44 (zeros 32) with
    | some (pk, sk) =>
      match sign mlDsa44 sk (zeros 1) .empty (zeros 32) with
      | some sigma =>
        sign mlDsa44 sk (zeros 1) (zeros 256) (zeros 32) == none && (sign mlDsa44 sk (zeros 1) (zeros 255) (zeros 32)).isSome &&
          !verify mlDsa44 pk (zeros 1) (zeros 256) sigma && sign mlDsa44 (sk.push 0) (zeros 1) .empty (zeros 32) == none &&
          sign mlDsa44 (sk.extract 0 2559) (zeros 1) .empty (zeros 32) == none &&
          -- 7 in the first three bits of s₁: 2 - 7 is -5, outside -2 to 2.
          sign mlDsa44 (sk.set! 128 ((sk.get! 128 &&& 0xF8) ||| 7)) (zeros 1) .empty (zeros 32) == none &&
          sign mlDsa44 sk (zeros 1) .empty (zeros 31) == none &&
          !verify mlDsa44 (pk.push 0) (zeros 1) .empty sigma && !verify mlDsa44 pk (zeros 1) .empty (sigma.push 0) &&
          !verify mlDsa44 pk (zeros 1) .empty (sigma.extract 0 2419) &&
          -- A μ of 63 bytes, to signing's internal function.
          (match Secret.decode mlDsa44 sk with
            | some secret => signRepresentative mlDsa44 secret (zeros 63) (zeros 32) == none
            | none => false)
      | none => false
    | none => false
#guard dsa_refusals

/-- spec 063 FR15: a hint has one encoding (Algorithm 21): places that do not grow, an end past ω, and bytes after the last place that
are not 0 are refused, where the same hint written as HintBitPack writes it is read. -/
def dsa_hints : Bool :=
  let ends (l : List Nat) : ByteArray := ⟨(l.map Nat.toUInt8).toArray⟩
  let good := ends ([3, 5] ++ List.replicate 78 0 ++ [2, 2, 2, 2])
  (hintUnpack 4 80 good).isSome && hintPack 80 ((hintUnpack 4 80 good).getD default) == good &&
    hintUnpack 4 80 (ends ([5, 3] ++ List.replicate 78 0 ++ [2, 2, 2, 2])) == none &&
    hintUnpack 4 80 (ends ([3, 3] ++ List.replicate 78 0 ++ [2, 2, 2, 2])) == none &&
    hintUnpack 4 80 (ends ([3, 5] ++ List.replicate 78 0 ++ [2, 81, 81, 81])) == none &&
    hintUnpack 4 80 (ends ([3, 5, 1] ++ List.replicate 77 0 ++ [2, 2, 2, 2])) == none &&
    hintUnpack 4 80 (ends ([3, 5] ++ List.replicate 78 0 ++ [2, 1, 2, 2])) == none
#guard dsa_hints

/-- spec 063 FR15: verification's internal function is false for a μ of another length than the 64 bytes of Algorithm 8, step 7, whatever
the key and the signature: one that has the right hash for w₁ is not taken either. -/
theorem dsa_mu_of_64_bytes (P : Params) (pk mu signature : ByteArray) (h : mu.size ≠ 64) :
    verifyRepresentative P pk mu signature = false := by
  unfold verifyRepresentative
  simp [h]

end Crypto.Test.MlDsa
