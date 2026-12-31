import Crypto.Lattice.MlKem

/-!
# Examples of ML-KEM

The table of FIPS 203's Appendix A and the rounding of (4.7) and (4.8), computed by the kernel; the checks of keys and whole
exchanges, as `#guard`s, which run compiled code. NIST's and Wycheproof's vectors run in the suites.
-/

namespace Crypto.Test.MlKem

open Crypto Crypto.MlKem

set_option maxRecDepth 100000 in
/-- spec 063 FR5: the powers of ζ that the transforms use are those of Appendix A. -/
theorem kem_zetas : zetas.toList.map (·.val) = [
      1, 1729, 2580, 3289, 2642, 630, 1897, 848, 1062, 1919, 193, 797, 2786, 3260, 569, 1746,
      296, 2447, 1339, 1476, 3046, 56, 2240, 1333, 1426, 2094, 535, 2882, 2393, 2879, 1974, 821,
      289, 331, 3253, 1756, 1197, 2304, 2277, 2055, 650, 1977, 2513, 632, 2865, 33, 1320, 1915,
      2319, 1435, 807, 452, 1438, 2868, 1534, 2402, 2647, 2617, 1481, 648, 2474, 3110, 1227, 910,
      17, 2761, 583, 2649, 1637, 723, 2288, 1100, 1409, 2662, 3281, 233, 756, 2156, 3015, 3050,
      1703, 1651, 2789, 1789, 1847, 952, 1461, 2687, 939, 2308, 2437, 2388, 733, 2337, 268, 641,
      1584, 2298, 2037, 3220, 375, 2549, 2090, 1645, 1063, 319, 2773, 757, 2099, 561, 2466, 2594,
      2804, 1092, 403, 1026, 1143, 2150, 2775, 886, 1722, 1212, 1874, 1029, 2110, 2935, 885, 2154] := by decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR5: the numbers that a product of two transforms is computed with (Algorithm 11) are those of the second table of Appendix A. -/
theorem kem_gammas : (List.range 128).map (fun i => (Lattice.root zeta 2 i).val) = ([
      17, -17, 2761, -2761, 583, -583, 2649, -2649, 1637, -1637, 723, -723, 2288, -2288, 1100, -1100,
      1409, -1409, 2662, -2662, 3281, -3281, 233, -233, 756, -756, 2156, -2156, 3015, -3015, 3050, -3050,
      1703, -1703, 1651, -1651, 2789, -2789, 1789, -1789, 1847, -1847, 952, -952, 1461, -1461, 2687, -2687,
      939, -939, 2308, -2308, 2437, -2437, 2388, -2388, 733, -733, 2337, -2337, 268, -268, 641, -641,
      1584, -1584, 2298, -2298, 2037, -2037, 3220, -3220, 375, -375, 2549, -2549, 2090, -2090, 1645, -1645,
      1063, -1063, 319, -319, 2773, -2773, 757, -757, 2099, -2099, 561, -561, 2466, -2466, 2594, -2594,
      2804, -2804, 1092, -1092, 403, -403, 1026, -1026, 1143, -1143, 2150, -2150, 2775, -2775, 886, -886,
      1722, -1722, 1212, -1212, 1874, -1874, 1029, -1029, 2110, -2110, 2935, -2935, 885, -885, 2154, -2154] : List Int).map (fun n => (n % 3329).toNat) := by decide +kernel

/-- spec 063 FR7: halves are rounded up (2.3): 2/q · 832 is just below 1/2 and 2/q · 833 above it, and q/2 · 1 is 1664.5, which gives 1665. -/
theorem kem_rounding : compress 1 832 = 0 ∧ compress 1 833 = 1 ∧ compress 1 2496 = 1 ∧ compress 1 2497 = 0 ∧ decompress 1 1 = 1665 := by
  decide +kernel

/-- An encapsulation key of ML-KEM-512 whose first number is `n` and whose others are 0. -/
def keyWith (n : Nat) : ByteArray := ofNatLE 800 n

/-- spec 063 FR15: an encapsulation key has 384 k + 32 bytes, and numbers below q (7.2): 3328 is allowed and 3329 is not. -/
def kem_encapsulation_key_limits : Bool :=
  isEncapsulationKey mlKem512 (keyWith 3328) && !isEncapsulationKey mlKem512 (keyWith 3329) && !isEncapsulationKey mlKem512 (zeros 799) &&
    !isEncapsulationKey mlKem512 (zeros 801) && !isEncapsulationKey mlKem768 (zeros 800)
#guard kem_encapsulation_key_limits

/-- 32 bytes: the numbers from `n` on. -/
def bytesFrom (n : Nat) : ByteArray := tabulate 32 fun i => (n + i).toUInt8

/-- spec 063 FR5, FR7: for each parameter set, what is encapsulated is decapsulated (7), a ciphertext with a bit changed gives another
secret, the implicit rejection, which the same ciphertext gives again and another z changes (Algorithm 18, steps 7 to 11), and the
keys and the ciphertext have the lengths of Table 3. -/
def kem_round_trip : Bool :=
  [(mlKem512, 800, 1632, 768), (mlKem768, 1184, 2400, 1088), (mlKem1024, 1568, 3168, 1568)].all fun (P, ekSize, dkSize, cSize) =>
    match keyGen P (bytesFrom 1) (bytesFrom 2), keyGen P (bytesFrom 1) (bytesFrom 3) with
    | some (ek, dk), some (_, dk') =>
      match encaps P ek (bytesFrom 4) with
      | some (K, c) =>
        let changed := c.set! 0 (c[0]! ^^^ 1)
        ek.size == ekSize && dk.size == dkSize && c.size == cSize && K.size == 32 && decaps P dk c == some K && decaps P dk' c == some K &&
          decaps P dk changed == some (J (bytesFrom 2 ++ changed)) && decaps P dk' changed == some (J (bytesFrom 3 ++ changed))
      | none => false
    | _, _ => false
#guard kem_round_trip

/-- spec 063 FR15: what does not pass the checks gives no result: a seed of another length (3.3), a key with a number that is not below q or
an m of another length (7.2), a decapsulation key or a ciphertext of another length, and a key whose digest is not that of its
encapsulation key (7.3). -/
def kem_refusals : Bool :=
  keyGen mlKem512 (zeros 31) (zeros 32) == none && keyGen mlKem512 (zeros 32) (zeros 33) == none &&
    encaps mlKem512 (keyWith 3329) (zeros 32) == none && encaps mlKem512 (keyWith 0) (zeros 31) == none &&
    match keyGen mlKem512 (zeros 32) (zeros 32) with
    | some (_, dk) =>
      decaps mlKem512 dk (zeros 768) != none && decaps mlKem512 dk (zeros 767) == none && decaps mlKem512 (dk.push 0) (zeros 768) == none &&
        decaps mlKem512 (dk.set! 1568 (dk[1568]! ^^^ 1)) (zeros 768) == none
    | none => false
#guard kem_refusals

/-- spec 063 FR7: the loops of sampling go on as long as they need (FIPS 203, Appendix B): a loop that wants 100 blocks gets them. A bound
of 4 blocks passes every vector, and Table 4 allows none below 280 iterations, which is 5 blocks. -/
def kem_sampling_not_cut_short : Bool :=
  Lattice.sample 168 .empty (fun _ n => n + 1) (fun n => if n = 100 then some n else none) 0 == some 100
#guard kem_sampling_not_cut_short

/-- spec 063 FR15: all 32 bytes of the digest are compared (7.3): a key with its last byte changed is refused, as `kem_refusals` refuses
one with its first. -/
def kem_last_byte_of_digest : Bool :=
  match keyGen mlKem512 (zeros 32) (zeros 32) with
  | some (_, dk) => decaps mlKem512 (dk.set! 1599 (dk[1599]! ^^^ 1)) (zeros 768) == none
  | none => false
#guard kem_last_byte_of_digest

/-- spec 063 FR15: decapsulation does not check the numbers of the encapsulation key that a decapsulation key holds, as 7.3 does not: a
key whose first number is 3329, with its digest, still decapsulates, though encapsulation refuses its encapsulation key. -/
def kem_decapsulation_key_numbers : Bool :=
  match keyGen mlKem512 (zeros 32) (zeros 32) with
  | some (ek, dk) =>
    let large := (ek.set! 0 0x01).set! 1 ((ek[1]! &&& 0xF0) ||| 0x0D)
    let key := dk.extract 0 768 ++ large ++ H large ++ dk.extract 1600 1632
    !isEncapsulationKey mlKem512 large && encaps mlKem512 large (zeros 32) == none && (decaps mlKem512 key (zeros 768)).isSome
  | none => false
#guard kem_decapsulation_key_numbers

end Crypto.Test.MlKem
