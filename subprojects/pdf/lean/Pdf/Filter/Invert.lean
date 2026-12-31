import Compression.Deflate.Wrapped
import Pdf.Filter.Decode
import Pdf.Filter.Encode

/-!
# Filters invert their encoders (ISO 32000-2, 7.4)

Proofs for `spec 070 FR5, FR22`: for the filters that have an encoder here or in spec 062
(ASCIIHexDecode, ASCII85Decode, RunLengthDecode, LZWDecode, and FlateDecode with each predictor),
decoding an encoding gives the input back.
-/

namespace Pdf.Filter

/-! ## Shared ByteArray helpers -/

private theorem ba_getElem?_append_left {a b : ByteArray} {i : Nat} (h : i < a.size) :
    (a ++ b)[i]? = a[i]? := by
  have hi : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  rw [getElem?_pos (a ++ b) i hi, getElem?_pos a i h, ByteArray.getElem_append_left h]

private theorem ba_getElem?_append_right {a b : ByteArray} {i : Nat} (h : a.size ≤ i) :
    (a ++ b)[i]? = b[i - a.size]? := by
  by_cases hb : i - a.size < b.size
  · have hi : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
    rw [getElem?_pos (a ++ b) i hi, getElem?_pos b (i - a.size) hb, ByteArray.getElem_append_right h]
  · have hi : ¬(i < (a ++ b).size) := by rw [ByteArray.size_append]; omega
    rw [getElem?_neg (a ++ b) i hi, getElem?_neg b (i - a.size) hb]

private theorem ba_getElem!_append_left {a b : ByteArray} {i : Nat} (h : i < a.size) :
    (a ++ b)[i]! = a[i]! := by
  have hi : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  rw [getElem!_pos (a ++ b) i hi, getElem!_pos a i h, ByteArray.getElem_append_left h]

private theorem ba_getElem!_append_right {a b : ByteArray} {i : Nat} (h : a.size ≤ i) :
    (a ++ b)[i]! = b[i - a.size]! := by
  by_cases hb : i - a.size < b.size
  · have hi : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
    rw [getElem!_pos (a ++ b) i hi, getElem!_pos b (i - a.size) hb, ByteArray.getElem_append_right h]
  · have hi : ¬(i < (a ++ b).size) := by rw [ByteArray.size_append]; omega
    rw [getElem!_neg (a ++ b) i hi, getElem!_neg b (i - a.size) hb]

private theorem ba_getElem_eq_data (a : ByteArray) (i : Nat) (h : i < a.size) :
    a[i] = a.data[i]'(by rwa [ByteArray.size] at h) := rfl

private theorem ba_getElem!_push_lt {a : ByteArray} {x : UInt8} {i : Nat} (h : i < a.size) :
    (a.push x)[i]! = a[i]! := by
  have hi : i < (a.push x).size := by rw [ByteArray.size_push]; omega
  rw [getElem!_pos (a.push x) i hi, getElem!_pos a i h]
  exact Array.getElem_push_lt h

private theorem ba_getElem!_push_eq {a : ByteArray} {x : UInt8} :
    (a.push x)[a.size]! = x := by
  have hi : a.size < (a.push x).size := by rw [ByteArray.size_push]; omega
  rw [getElem!_pos (a.push x) a.size hi]
  exact Array.getElem_push_eq

private theorem ba_append_empty (a : ByteArray) : a ++ .empty = a := ByteArray.append_empty

private theorem ba_empty_append (a : ByteArray) : .empty ++ a = a := ByteArray.empty_append

private theorem ba_append_assoc (a b c : ByteArray) : (a ++ b) ++ c = a ++ (b ++ c) := ByteArray.append_assoc

private theorem ba_push_eq_append (a : ByteArray) (x : UInt8) :
    a.push x = a ++ ⟨#[x]⟩ := by
  apply ByteArray.ext
  simp [ByteArray.push]

private theorem ba_of_list_nil : (⟨([] : List UInt8).toArray⟩ : ByteArray) = .empty := rfl

private theorem ba_of_list_cons (c : UInt8) (rest : List UInt8) :
    (⟨(c :: rest).toArray⟩ : ByteArray) = ⟨#[c]⟩ ++ ⟨rest.toArray⟩ := by
  apply ByteArray.ext
  simp

private theorem ba_of_list_append (a b : List UInt8) :
    (⟨(a ++ b).toArray⟩ : ByteArray) = ⟨a.toArray⟩ ++ ⟨b.toArray⟩ := by
  apply ByteArray.ext
  simp

private theorem ba_size_of_list (l : List UInt8) :
    (⟨l.toArray⟩ : ByteArray).size = l.length := by
  show l.toArray.size = l.length
  exact List.size_toArray

private theorem ba_data_length (a : ByteArray) : a.data.toList.length = a.size :=
  Array.length_toList

private theorem ba_toList_loop_eq (a : ByteArray) (i : Nat) (acc : List UInt8) :
    ByteArray.toList.loop a i acc = acc.reverse ++ a.data.toList.drop i := by
  induction hn : a.size - i generalizing i acc with
  | zero =>
    unfold ByteArray.toList.loop
    have hge : ¬(i < a.size) := by omega
    rw [ite_eq_right hge]
    have : a.data.toList.length ≤ i := by rw [ba_data_length]; omega
    rw [List.drop_eq_nil_of_le this, List.append_nil]
  | succ rem ih =>
    unfold ByteArray.toList.loop
    have hlt : i < a.size := by omega
    rw [ite_eq_left hlt]
    have hidx : i < a.data.toList.length := by rw [ba_data_length]; omega
    rw [ih (i + 1) (a.get! i :: acc) (by omega)]
    rw [List.reverse_cons, List.append_assoc]
    congr 1
    have hdrop : a.data.toList.drop i = a.data.toList[i] :: a.data.toList.drop (i + 1) :=
      List.drop_eq_getElem_cons hidx
    rw [hdrop, List.singleton_append]
    congr 1
    show a.data[i]! = a.data.toList[i]
    rw [getElem!_pos a.data i hlt, Array.getElem_toList]

private theorem ba_of_toList (a : ByteArray) :
    (⟨a.toList.toArray⟩ : ByteArray) = a := by
  apply ByteArray.ext
  show (ByteArray.toList.loop a 0 []).toArray = a.data
  rw [ba_toList_loop_eq]
  simp

private theorem ba_toList_length (a : ByteArray) : a.toList.length = a.size := by
  show (ByteArray.toList.loop a 0 []).length = a.size
  rw [ba_toList_loop_eq]
  simp

private theorem ba_extract_eq_of_data (a b : ByteArray) (s e : Nat)
    (hs : (a.extract s e).size = b.size)
    (hg : ∀ (i : Nat) (h1 : i < (a.extract s e).size) (h2 : i < b.size), (a.extract s e)[i]'h1 = b[i]'h2) :
    a.extract s e = b := by
  apply ByteArray.ext
  exact Array.ext hs hg

private theorem ba_extract_append_exact (a b c : ByteArray) :
    (a ++ b ++ c).extract a.size (a.size + b.size) = b := by
  apply ba_extract_eq_of_data
  · rw [ByteArray.size_extract, ByteArray.size_append, ByteArray.size_append]; omega
  · intro i h1 h2
    rw [ByteArray.getElem_extract]
    rw [ByteArray.getElem_append_left (by rw [ByteArray.size_append]; omega)]
    rw [ByteArray.getElem_append_right (by omega)]
    congr 1; omega

private theorem ba_extract_zero_size (a : ByteArray) :
    a.extract 0 a.size = a := by
  apply ba_extract_eq_of_data
  · rw [ByteArray.size_extract]; omega
  · intro i h1 h2
    rw [ByteArray.getElem_extract]
    congr 1; omega

private theorem ba_extract_zero_push (a : ByteArray) (i : Nat) (h : i < a.size) :
    (a.extract 0 i).push a[i]! = a.extract 0 (i + 1) := by
  apply ByteArray.ext
  apply Array.ext
  · change ((a.extract 0 i).push a[i]!).size = (a.extract 0 (i + 1)).size
    rw [ByteArray.size_push, ByteArray.size_extract, ByteArray.size_extract]; omega
  · intro j hj1 hj2
    have hsz : (a.extract 0 i).size = i := by rw [ByteArray.size_extract]; omega
    have hj_lt : j < i + 1 := by
      change j < (a.extract 0 (i + 1)).size at hj2
      rw [ByteArray.size_extract] at hj2; omega
    change ((a.extract 0 i).push a[i]!)[j]'hj1 = (a.extract 0 (i + 1))[j]'hj2
    by_cases hji : j < i
    · have hj_ext : j < (a.extract 0 i).size := by rw [hsz]; exact hji
      have hpush : ((a.extract 0 i).push a[i]!)[j]'hj1 = (a.extract 0 i)[j]'hj_ext :=
        Array.getElem_push_lt hj_ext
      rw [hpush, ByteArray.getElem_extract, ByteArray.getElem_extract]
    · have hj_eq : j = i := by omega
      subst hj_eq
      rw [ByteArray.getElem_extract]
      have hpush : ((a.extract 0 j).push a[j]!)[j]'hj1 = a[j]! := by
        have hdsz : (a.extract 0 j).data.size = j := hsz
        have heq := Array.getElem_push_eq (xs := (a.extract 0 j).data) (x := a[j]!)
        change ((a.extract 0 j).data.push a[j]!)[j]'hj1 = a[j]!
        have : ∀ (k : Nat) (hk : k = (a.extract 0 j).data.size) (hlt : k < ((a.extract 0 j).data.push a[j]!).size),
            ((a.extract 0 j).data.push a[j]!)[k]'hlt = a[j]! := by
          intro k hk hlt; subst hk; exact heq
        exact this j hdsz.symm hj1
      rw [hpush, getElem!_pos a j h]
      congr 1; omega

private theorem ba_foldl_eq_toList {α : Type} (f : α → UInt8 → α) (init : α) (a : ByteArray) :
    a.foldl f init = a.toList.foldl f init := by
  have hdata : a.toList = a.data.toList := by
    show ByteArray.toList.loop a 0 [] = a.data.toList
    rw [ba_toList_loop_eq]
    simp
  rw [hdata]
  have hloop : ∀ (stop : Nat) (hs : stop ≤ a.size) (rem i : Nat) (hsum : i + rem = stop) (acc : α),
      (ByteArray.foldlM.loop (m := Id) (fun x1 x2 => pure (f x1 x2)) a stop hs rem i acc).run =
        ((a.data.toList.drop i).take rem).foldl f acc := by
    intro stop hs rem
    induction rem with
    | zero =>
      intro i _ acc
      unfold ByteArray.foldlM.loop
      rw [dite_eq_right (by omega), List.take_zero, List.foldl_nil]
      rfl
    | succ rem ih =>
      intro i hsum acc
      unfold ByteArray.foldlM.loop
      have hilt : i < stop := by omega
      rw [dite_eq_left hilt]
      have hidx : i < a.data.toList.length := by rw [ba_data_length]; omega
      have htake : (a.data.toList.drop i).take (rem + 1) =
          a.data.toList[i]'hidx :: (a.data.toList.drop (i + 1)).take rem := by
        rw [List.drop_eq_getElem_cons hidx, List.take_succ_cons]
      rw [htake, List.foldl_cons]
      have hget : a[i]'(Nat.lt_of_lt_of_le hilt hs) = a.data.toList[i]'hidx := by
        rw [Array.getElem_toList]; rfl
      show (ByteArray.foldlM.loop (m := Id) (fun x1 x2 => pure (f x1 x2)) a stop hs rem (i + 1) (f acc a[i])).run = _
      rw [hget]
      exact ih (i + 1) (by omega) _
  show (if h : a.size ≤ a.size then ByteArray.foldlM.loop (m := Id) (fun x1 x2 => pure (f x1 x2)) a a.size h (a.size - 0) 0 init
        else _).run = _
  rw [dite_eq_left (Nat.le_refl _), Nat.sub_zero, hloop a.size (Nat.le_refl _) a.size 0 (by omega) init]
  rw [List.drop_zero, List.take_of_length_le (Nat.le_of_eq (ba_data_length a))]

private theorem u8_eq {a b : UInt8} (h : a.toNat = b.toNat) : a = b :=
  UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem u8_toUInt8_toNat (c : UInt8) : c.toNat.toUInt8 = c :=
  u8_eq (Nat.mod_eq_of_lt c.toNat_lt)

private theorem ba_list_getElem?_zero (c : UInt8) (rest : List UInt8) :
    (⟨(c :: rest).toArray⟩ : ByteArray)[0]? = some c := by
  rw [getElem?_pos _ 0 (by rw [ba_size_of_list]; exact Nat.succ_pos _)]
  rfl

private theorem ba_list_getElem?_one (c d : UInt8) (rest : List UInt8) :
    (⟨(c :: d :: rest).toArray⟩ : ByteArray)[1]? = some d := by
  rw [getElem?_pos _ 1 (by rw [ba_size_of_list]; exact Nat.succ_lt_succ (Nat.succ_pos _))]
  rfl

private theorem ba_extract_getElem! (a : ByteArray) {start stop i : Nat}
    (hi : start + i < stop) (hs : stop ≤ a.size) :
    (a.extract start stop)[i]! = a[start + i]! := by
  have h1 : i < (a.extract start stop).size := by rw [ByteArray.size_extract]; omega
  have h2 : start + i < a.size := by omega
  rw [getElem!_pos (a.extract start stop) i h1, getElem!_pos a (start + i) h2, ByteArray.getElem_extract]

/-! ## White-space classification helper (avoids unfolding the 256-entry table in `decide`) -/

private theorem isWhite_eq_of (c : UInt8) : isWhite c = (Class.of false c.toNat == .whiteSpace) := by
  unfold isWhite Class.inFile Class.all
  rw [getElem!_pos _ c.toNat (by rw [Array.size_ofFn]; exact c.toNat_lt), Array.getElem_ofFn]

private theorem isWhite_false_of_range (c : UInt8) (h1 : 33 ≤ c.toNat) (h2 : c.toNat ≤ 126) :
    isWhite c = false := by
  rw [isWhite_eq_of]
  have hmem : ∀ n < 127, 33 ≤ n → (Class.of false n == .whiteSpace) = false := by decide +kernel
  exact hmem c.toNat (by omega) h1

/-! ## 1. ASCIIHexDecode (ISO 32000-2, 7.4.2) -/

private theorem hexDigit_bounds (n : Nat) (h : n < 16) :
    33 ≤ (Encode.hexadecimalDigit n).toNat ∧ (Encode.hexadecimalDigit n).toNat ≤ 126 := by
  revert n h; decide +kernel

private theorem hexDigit_isWhite_false (n : Nat) (h : n < 16) :
    isWhite (Encode.hexadecimalDigit n) = false :=
  isWhite_false_of_range _ (hexDigit_bounds n h).1 (hexDigit_bounds n h).2

private theorem hexDigit_ne_gt (n : Nat) (h : n < 16) :
    (Encode.hexadecimalDigit n == '>'.toUInt8) = false := by
  revert n h; decide +kernel

private theorem hexDigit?_hexDigit (n : Nat) (h : n < 16) :
    hexadecimalDigit? (Encode.hexadecimalDigit n) = some n := by
  revert n h; decide +kernel

private theorem asciiHex_foldl_eq (l : List UInt8) (acc : ByteArray) :
    l.foldl (fun (out : ByteArray) (c : UInt8) =>
      (out.push (Encode.hexadecimalDigit (c.toNat / 16))).push (Encode.hexadecimalDigit (c.toNat % 16))) acc =
    acc ++ ⟨(l.flatMap fun c =>
      [Encode.hexadecimalDigit (c.toNat / 16), Encode.hexadecimalDigit (c.toNat % 16)]).toArray⟩ := by
  induction l generalizing acc with
  | nil => rw [List.foldl_nil, List.flatMap_nil, ba_of_list_nil, ba_append_empty]
  | cons c rest ih =>
    simp only [List.foldl_cons, List.flatMap_cons, List.cons_append, List.nil_append]
    rw [ih]
    apply ByteArray.ext
    simp [ByteArray.push]

private theorem hex_go (l : List UInt8) (pre suf out : ByteArray) (fuel : Nat)
    (hf : 2 * l.length < fuel) :
    let enc := pre ++ ⟨(l.flatMap fun c =>
      [Encode.hexadecimalDigit (c.toNat / 16), Encode.hexadecimalDigit (c.toNat % 16)]).toArray⟩ ++ (⟨#['>'.toUInt8]⟩ ++ suf)
    hexadecimal enc fuel pre.size none out = .ok (out ++ ⟨l.toArray⟩, pre.size + 2 * l.length + 1) := by
  induction l generalizing pre out fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [List.flatMap_nil, ba_of_list_nil, ba_append_empty, List.length_nil, Nat.mul_zero, Nat.add_zero]
      have hgt : (pre ++ (⟨#['>'.toUInt8]⟩ ++ suf))[pre.size]? = some '>'.toUInt8 := by
        rw [ba_getElem?_append_right (Nat.le_refl _), Nat.sub_self, ba_getElem?_append_left (by decide)]
        rfl
      rw [hexadecimal, hgt]
      simp
  | cons c rest ih =>
    have hc1 : c.toNat / 16 < 16 := by have := c.toNat_lt; omega
    have hc2 : c.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
    cases fuel with
    | zero => omega
    | succ fuel =>
      cases fuel with
      | zero => simp at hf
      | succ fuel =>
        let d1 := Encode.hexadecimalDigit (c.toNat / 16)
        let d2 := Encode.hexadecimalDigit (c.toNat % 16)
        let restEnc := rest.flatMap fun c =>
          [Encode.hexadecimalDigit (c.toNat / 16), Encode.hexadecimalDigit (c.toNat % 16)]
        let enc := pre ++ ⟨(d1 :: d2 :: restEnc).toArray⟩ ++ (⟨#['>'.toUInt8]⟩ ++ suf)
        have h1 : enc[pre.size]? = some d1 := by
          dsimp [enc]
          rw [ba_getElem?_append_left (by rw [ByteArray.size_append, ba_size_of_list (d1 :: d2 :: restEnc)]; simp),
              ba_getElem?_append_right (Nat.le_refl _), Nat.sub_self, ba_list_getElem?_zero]
        have h2 : enc[pre.size + 1]? = some d2 := by
          dsimp [enc]
          rw [ba_getElem?_append_left (by rw [ByteArray.size_append, ba_size_of_list (d1 :: d2 :: restEnc)]; simp),
              ba_getElem?_append_right (by omega), Nat.add_sub_cancel_left, ba_list_getElem?_one]
        have hrew : enc = ((pre.push d1).push d2) ++ ⟨restEnc.toArray⟩ ++ (⟨#['>'.toUInt8]⟩ ++ suf) := by
          dsimp [enc]
          apply ByteArray.ext
          simp [ByteArray.push]
        have hsz : ((pre.push d1).push d2).size = pre.size + 2 := by rw [ByteArray.size_push, ByteArray.size_push]
        have hbyte : (16 * (c.toNat / 16) + c.toNat % 16).toUInt8 = c := by
          have : 16 * (c.toNat / 16) + c.toNat % 16 = c.toNat := by omega
          rw [this]; exact u8_toUInt8_toNat c
        show hexadecimal enc (fuel + 1 + 1) pre.size none out = _
        rw [hexadecimal, h1]
        simp only [d1, hexDigit_ne_gt _ hc1, Bool.false_eq_true, ↓reduceIte, hexDigit_isWhite_false _ hc1,
          hexDigit?_hexDigit _ hc1]
        rw [hexadecimal, h2]
        simp only [d2, hexDigit_ne_gt _ hc2, Bool.false_eq_true, ↓reduceIte, hexDigit_isWhite_false _ hc2,
          hexDigit?_hexDigit _ hc2]
        rw [hbyte, hrew, show pre.size + 1 + 1 = ((pre.push d1).push d2).size from hsz.symm]
        have hrec := ih ((pre.push d1).push d2) (out.push c) fuel (by simp [List.length_cons] at hf; omega)
        rw [hrec, hsz]
        refine congrArg Except.ok (Prod.ext ?_ ?_)
        · apply ByteArray.ext; simp [ByteArray.push]
        · simp [List.length_cons]; omega

/-- spec 070 FR5, FR22: `asciiHex` inverts `Encode.asciiHex` and consumes all of its output. -/
theorem asciiHex_encode (data : ByteArray) :
    asciiHex (Encode.asciiHex data) = .ok (data, (Encode.asciiHex data).size) := by
  have henc : Encode.asciiHex data =
      .empty ++ ⟨(data.toList.flatMap fun c =>
        [Encode.hexadecimalDigit (c.toNat / 16), Encode.hexadecimalDigit (c.toNat % 16)]).toArray⟩ ++
        (⟨#['>'.toUInt8]⟩ ++ .empty) := by
    unfold Encode.asciiHex
    dsimp only
    rw [ba_foldl_eq_toList, asciiHex_foldl_eq, ba_push_eq_append, ba_append_empty]
  have hlen : (data.toList.flatMap fun c =>
      [Encode.hexadecimalDigit (c.toNat / 16), Encode.hexadecimalDigit (c.toNat % 16)]).length = 2 * data.size := by
    have : ∀ l : List UInt8, (l.flatMap fun c =>
        [Encode.hexadecimalDigit (c.toNat / 16), Encode.hexadecimalDigit (c.toNat % 16)]).length = 2 * l.length := by
      intro l; induction l with
      | nil => simp
      | cons _ _ ih => simp [List.flatMap_cons, ih]; omega
    rw [this, ba_toList_length]
  have hsize : (Encode.asciiHex data).size = 2 * data.size + 1 := by
    rw [henc, ByteArray.size_append, ByteArray.size_append, ByteArray.size_append,
        ByteArray.size_empty, ba_size_of_list _, hlen]
    show 0 + 2 * data.size + (1 + 0) = 2 * data.size + 1
    omega
  unfold asciiHex
  rw [hsize, henc]
  have h := hex_go data.toList .empty .empty .empty (2 * data.size + 1 + 1) (by rw [ba_toList_length]; omega)
  rw [ByteArray.size_empty, Nat.zero_add, ba_empty_append, ba_of_toList, ba_toList_length] at h
  exact h

/-! ## 2. ASCII85Decode (ISO 32000-2, 7.4.3) -/

private theorem a85_char_bounds (d : Nat) (h : d < 85) :
    let c := (d + '!'.toNat).toUInt8
    33 ≤ c.toNat ∧ c.toNat ≤ 117 ∧ ('!'.toUInt8 ≤ c && c ≤ 'u'.toUInt8) = true ∧ (c.toNat - '!'.toNat) = d := by
  revert d h; decide +kernel

private theorem a85_z_props :
    isWhite 'z'.toUInt8 = false ∧ ('!'.toUInt8 ≤ 'z'.toUInt8 && 'z'.toUInt8 ≤ 'u'.toUInt8) = false :=
  ⟨isWhite_false_of_range _ (by decide) (by decide), by decide +kernel⟩

private theorem a85_tilde_props :
    isWhite '~'.toUInt8 = false ∧ ('!'.toUInt8 ≤ '~'.toUInt8 && '~'.toUInt8 ≤ 'u'.toUInt8) = false ∧
      ('~'.toUInt8 == 'z'.toUInt8) = false :=
  ⟨isWhite_false_of_range _ (by decide) (by decide), by decide +kernel, by decide +kernel⟩

private theorem base85_encode_decode (v : Nat) (hv : v < 85 ^ 5) :
    base85 ((Encode.base85 v).reverse.map (fun c => c.toNat - '!'.toNat)) = v := by
  have h0 : v % 85 < 85 := Nat.mod_lt _ (by decide)
  have h1 : v / 85 % 85 < 85 := Nat.mod_lt _ (by decide)
  have h2 : v / 85 ^ 2 % 85 < 85 := Nat.mod_lt _ (by decide)
  have h3 : v / 85 ^ 3 % 85 < 85 := Nat.mod_lt _ (by decide)
  have h4 : v / 85 ^ 4 % 85 < 85 := Nat.mod_lt _ (by decide)
  have hpow : 85 ^ 2 = 7225 ∧ 85 ^ 3 = 614125 ∧ 85 ^ 4 = 52200625 ∧ 85 ^ 5 = 4437053125 := by decide
  unfold Encode.base85
  simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    Nat.pow_zero, Nat.div_one, Nat.pow_one]
  rw [(a85_char_bounds _ h0).2.2.2, (a85_char_bounds _ h1).2.2.2, (a85_char_bounds _ h2).2.2.2,
      (a85_char_bounds _ h3).2.2.2, (a85_char_bounds _ h4).2.2.2]
  simp only [base85, hpow.1, hpow.2.1, hpow.2.2.1]
  omega

private theorem base85_take_decode (v : Nat) (hv : v < 85 ^ 5) :
    base85 (((Encode.base85 v).take 4).reverse.map (fun c => c.toNat - '!'.toNat)) = v / 85 ∧
    base85 (((Encode.base85 v).take 3).reverse.map (fun c => c.toNat - '!'.toNat)) = v / 85 ^ 2 ∧
    base85 (((Encode.base85 v).take 2).reverse.map (fun c => c.toNat - '!'.toNat)) = v / 85 ^ 3 := by
  have h1 : v / 85 % 85 < 85 := Nat.mod_lt _ (by decide)
  have h2 : v / 85 ^ 2 % 85 < 85 := Nat.mod_lt _ (by decide)
  have h3 : v / 85 ^ 3 % 85 < 85 := Nat.mod_lt _ (by decide)
  have h4 : v / 85 ^ 4 % 85 < 85 := Nat.mod_lt _ (by decide)
  have hpow : 85 ^ 2 = 7225 ∧ 85 ^ 3 = 614125 ∧ 85 ^ 4 = 52200625 ∧ 85 ^ 5 = 4437053125 := by decide
  unfold Encode.base85
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.map_cons, List.map_nil, List.take_succ_cons, List.take_zero, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, Nat.pow_one]
    rw [(a85_char_bounds _ h1).2.2.2, (a85_char_bounds _ h2).2.2.2, (a85_char_bounds _ h3).2.2.2,
        (a85_char_bounds _ h4).2.2.2]
    simp only [base85, hpow.2.1, hpow.2.2.1]; omega
  · simp only [List.map_cons, List.map_nil, List.take_succ_cons, List.take_zero, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append]
    rw [(a85_char_bounds _ h2).2.2.2, (a85_char_bounds _ h3).2.2.2, (a85_char_bounds _ h4).2.2.2]
    simp only [base85, hpow.2.1, hpow.2.2.1]; omega
  · simp only [List.map_cons, List.map_nil, List.take_succ_cons, List.take_zero, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append]
    rw [(a85_char_bounds _ h3).2.2.2, (a85_char_bounds _ h4).2.2.2]
    simp only [base85, hpow.2.1, hpow.2.2.1]; omega

private theorem ascii85From_digits (chars : List UInt8) (pre suf : ByteArray) (group : List Nat) (out : ByteArray)
    (fuel : Nat) (hchars : ∀ c ∈ chars, '!'.toUInt8 ≤ c ∧ c ≤ 'u'.toUInt8)
    (hlen : group.length + chars.length < 5) (hf : chars.length < fuel) :
    let enc := pre ++ ⟨chars.toArray⟩ ++ suf
    ascii85From enc fuel pre.size group out =
      ascii85From enc (fuel - chars.length) (pre.size + chars.length)
        ((chars.map (fun c => c.toNat - '!'.toNat)).reverse ++ group) out := by
  induction chars generalizing pre group fuel with
  | nil => simp
  | cons c rest ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hc := hchars c (by simp)
      have hc_white : isWhite c = false :=
        isWhite_false_of_range c hc.1 (Nat.le_trans hc.2 (by decide))
      have hc_in : ('!'.toUInt8 ≤ c && c ≤ 'u'.toUInt8) = true := by simp [hc.1, hc.2]
      let enc := pre ++ ⟨(c :: rest).toArray⟩ ++ suf
      have hget : enc[pre.size]? = some c := by
        dsimp [enc]
        rw [ba_getElem?_append_left (by rw [ByteArray.size_append, ba_size_of_list (c :: rest)]; simp),
            ba_getElem?_append_right (Nat.le_refl _), Nat.sub_self, ba_list_getElem?_zero]
      have hstep : ascii85From enc (fuel + 1) pre.size group out =
          ascii85From enc fuel (pre.size + 1) ((c.toNat - '!'.toNat) :: group) out := by
        rw [ascii85From, hget]
        simp only [hc_white, Bool.false_eq_true, ↓reduceIte, hc_in]
        have hlt : ((c.toNat - '!'.toNat) :: group).length < 5 := by simp at hlen ⊢; omega
        exact ite_eq_left hlt
      have hrew : enc = pre.push c ++ ⟨rest.toArray⟩ ++ suf := by
        dsimp [enc]; apply ByteArray.ext; apply Array.toList_inj.1; simp
      dsimp only
      rw [show pre ++ ⟨(c :: rest).toArray⟩ ++ suf = enc from rfl, hstep, hrew]
      have hrec := ih (pre.push c) ((c.toNat - '!'.toNat) :: group) fuel
        (fun x hx => hchars x (by simp [hx]))
        (by simp at hlen ⊢; omega)
        (by simp at hf; omega)
      dsimp only at hrec
      rw [ByteArray.size_push] at hrec
      rw [hrec]
      have hf' : fuel - rest.length = fuel + 1 - (c :: rest).length := by simp [List.length_cons]
      have hp' : pre.size + 1 + rest.length = pre.size + (c :: rest).length := by simp [List.length_cons]; omega
      have hg' : (rest.map (fun c => c.toNat - '!'.toNat)).reverse ++ (c.toNat - '!'.toNat) :: group =
          ((c :: rest).map (fun c => c.toNat - '!'.toNat)).reverse ++ group := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hf', hp', hg']

private theorem encode_base85_bounds (v : Nat) :
    ∀ c ∈ Encode.base85 v, '!'.toUInt8 ≤ c ∧ c ≤ 'u'.toUInt8 := by
  intro c hc
  unfold Encode.base85 at hc
  simp only [List.mem_map] at hc
  obtain ⟨i, _, rfl⟩ := hc
  have h := a85_char_bounds (v / 85 ^ i % 85) (Nat.mod_lt _ (by decide))
  have hb := h.2.2.1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  exact hb

private theorem highFirst_four (a b c d : UInt8) (out : ByteArray) :
    highFirst 4 (((a.toNat * 256 + b.toNat) * 256 + c.toNat) * 256 + d.toNat) out =
      out ++ ⟨#[a, b, c, d]⟩ := by
  have ha := a.toNat_lt; have hb := b.toNat_lt; have hc := c.toNat_lt; have hd := d.toNat_lt
  unfold highFirst highFirst highFirst highFirst highFirst
  have e3 : ((((a.toNat * 256 + b.toNat) * 256 + c.toNat) * 256 + d.toNat) >>> 24).toUInt8 = a :=
    u8_eq (by rw [Nat.shiftRight_eq_div_pow]; simp; omega)
  have e2 : ((((a.toNat * 256 + b.toNat) * 256 + c.toNat) * 256 + d.toNat) >>> 16).toUInt8 = b :=
    u8_eq (by rw [Nat.shiftRight_eq_div_pow]; simp; omega)
  have e1 : ((((a.toNat * 256 + b.toNat) * 256 + c.toNat) * 256 + d.toNat) >>> 8).toUInt8 = c :=
    u8_eq (by rw [Nat.shiftRight_eq_div_pow]; simp; omega)
  have e0 : ((((a.toNat * 256 + b.toNat) * 256 + c.toNat) * 256 + d.toNat) >>> 0).toUInt8 = d :=
    u8_eq (by rw [Nat.shiftRight_eq_div_pow]; simp)
  simp only [Nat.mul_zero, e3, e2, e1, e0]
  apply ByteArray.ext; apply Array.toList_inj.1; simp [ByteArray.push]

private theorem highFirst_three (a b c : UInt8) (out : ByteArray) :
    highFirst 3 ((a.toNat * 256 + b.toNat) * 256 + c.toNat) out = out ++ ⟨#[a, b, c]⟩ := by
  have ha := a.toNat_lt; have hb := b.toNat_lt; have hc := c.toNat_lt
  unfold highFirst highFirst highFirst highFirst
  have e2 : (((a.toNat * 256 + b.toNat) * 256 + c.toNat) >>> 16).toUInt8 = a :=
    u8_eq (by rw [Nat.shiftRight_eq_div_pow]; simp; omega)
  have e1 : (((a.toNat * 256 + b.toNat) * 256 + c.toNat) >>> 8).toUInt8 = b :=
    u8_eq (by rw [Nat.shiftRight_eq_div_pow]; simp; omega)
  have e0 : (((a.toNat * 256 + b.toNat) * 256 + c.toNat) >>> 0).toUInt8 = c :=
    u8_eq (by rw [Nat.shiftRight_eq_div_pow]; simp)
  simp only [Nat.mul_zero, e2, e1, e0]
  apply ByteArray.ext; apply Array.toList_inj.1; simp [ByteArray.push]

private theorem highFirst_two (a b : UInt8) (out : ByteArray) :
    highFirst 2 (a.toNat * 256 + b.toNat) out = out ++ ⟨#[a, b]⟩ := by
  have ha := a.toNat_lt; have hb := b.toNat_lt
  unfold highFirst highFirst highFirst
  have e1 : ((a.toNat * 256 + b.toNat) >>> 8).toUInt8 = a :=
    u8_eq (by rw [Nat.shiftRight_eq_div_pow]; simp; omega)
  have e0 : ((a.toNat * 256 + b.toNat) >>> 0).toUInt8 = b :=
    u8_eq (by rw [Nat.shiftRight_eq_div_pow]; simp)
  simp only [Nat.mul_zero, e1, e0]
  apply ByteArray.ext; apply Array.toList_inj.1; simp [ByteArray.push]

private theorem highFirst_one (a : UInt8) (out : ByteArray) :
    highFirst 1 a.toNat out = out ++ ⟨#[a]⟩ := by
  unfold highFirst highFirst
  have e0 : (a.toNat >>> 0).toUInt8 = a :=
    u8_eq (by rw [Nat.shiftRight_eq_div_pow]; simp)
  simp only [Nat.mul_zero, e0]
  exact ba_push_eq_append out a

private theorem ascii85_ending (pre : ByteArray) (group : List Nat) (out : ByteArray) (fuel count value : Nat)
    (hf : 0 < fuel) (hlg : lastGroup group = some (count, value)) :
    ascii85From (pre ++ ⟨#['~'.toUInt8, '>'.toUInt8]⟩) fuel pre.size group out =
      .ok (highFirst count value out, pre.size + 2) := by
  cases fuel with
  | zero => omega
  | succ fuel =>
    have h1 : (pre ++ ⟨#['~'.toUInt8, '>'.toUInt8]⟩)[pre.size]? = some '~'.toUInt8 := by
      rw [ba_getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    have h2 : (pre ++ ⟨#['~'.toUInt8, '>'.toUInt8]⟩)[pre.size + 1]? = some '>'.toUInt8 := by
      rw [ba_getElem?_append_right (by omega), Nat.add_sub_cancel_left]; rfl
    rw [ascii85From, h1]
    have ht1 : isWhite '~'.toUInt8 = false := a85_tilde_props.1
    have ht2 : ('!'.toUInt8 ≤ '~'.toUInt8 && '~'.toUInt8 ≤ 'u'.toUInt8) = false := a85_tilde_props.2.1
    have ht3 : ('~'.toUInt8 == 'z'.toUInt8) = false := a85_tilde_props.2.2
    simp only [ht1, ht2, ht3, Bool.false_eq_true, Bool.false_and, ↓reduceIte, beq_self_eq_true, Bool.true_and, h2, hlg]
    rfl

private theorem ascii85_ending_digits (pre : ByteArray) (chars : List UInt8) (out : ByteArray)
    (fuel count value : Nat)
    (hchars : ∀ c ∈ chars, '!'.toUInt8 ≤ c ∧ c ≤ 'u'.toUInt8)
    (hlen : chars.length < 5)
    (hf : chars.length + 2 ≤ fuel)
    (hlg : lastGroup ((chars.map (fun c => c.toNat - '!'.toNat)).reverse) = some (count, value)) :
    ascii85From (pre ++ ⟨(chars ++ ['~'.toUInt8, '>'.toUInt8]).toArray⟩) fuel pre.size [] out =
      .ok (highFirst count value out, pre.size + (chars.length + 2)) := by
  have hrew : pre ++ ⟨(chars ++ ['~'.toUInt8, '>'.toUInt8]).toArray⟩ =
      pre ++ ⟨chars.toArray⟩ ++ ⟨#['~'.toUInt8, '>'.toUInt8]⟩ := by
    rw [ba_of_list_append, ← ba_append_assoc]
  rw [hrew]
  have hstep := ascii85From_digits chars pre ⟨#['~'.toUInt8, '>'.toUInt8]⟩ [] out fuel
    hchars (by simp; omega) (by omega)
  dsimp only at hstep
  rw [hstep, List.append_nil]
  have hsz : (pre ++ ⟨chars.toArray⟩).size = pre.size + chars.length := by
    rw [ByteArray.size_append, ba_size_of_list chars]
  have hend := ascii85_ending (pre ++ ⟨chars.toArray⟩) _ out (fuel - chars.length) count value
    (by omega) hlg
  rw [hsz] at hend
  rw [hend, Nat.add_assoc]

private theorem encode_base85_len (v : Nat) : (Encode.base85 v).length = 5 := rfl

private theorem lastGroup_div_eq (m z q : Nat) (hm_pos : 0 < m) (hm_le : m ≤ z) :
    (q * z / m * m + (m - 1)) / z = q := by
  have h1 := Nat.div_add_mod (q * z) m
  have h2 := Nat.mod_lt (q * z) hm_pos
  have hle : q * z ≤ q * z / m * m + (m - 1) := by
    rw [Nat.mul_comm (q * z / m) m]
    omega
  have hlt : q * z / m * m + (m - 1) < (q + 1) * z := by
    rw [Nat.mul_comm (q * z / m) m, Nat.succ_mul]
    omega
  exact Nat.div_eq_of_lt_le hle hlt

private theorem lastGroup_eq_some (digits : List Nat) (count q : Nat)
    (hcount : 1 ≤ count) (hlen : digits.length = count + 1)
    (hdiv : base85 digits = q * 256 ^ (4 - count) / 85 ^ (4 - count))
    (hq_lt : q < 256 ^ count) :
    lastGroup digits = some (count, q) := by
  have h1 : 0 < 85 ^ (4 - count) := Nat.pow_pos (by decide)
  have h2 : 85 ^ (4 - count) ≤ 256 ^ (4 - count) := Nat.pow_le_pow_left (by decide) _
  have hq : (base85 digits * 85 ^ (4 - count) + (85 ^ (4 - count) - 1)) / 256 ^ (4 - count) = q := by
    rw [hdiv]; exact lastGroup_div_eq _ _ q h1 h2
  have hback : q * 256 ^ (4 - count) / 85 ^ (4 - count) = base85 digits := hdiv.symm
  unfold lastGroup
  obtain ⟨c, rfl⟩ : ∃ c, count = c + 1 := ⟨count - 1, by omega⟩
  rw [hlen]
  dsimp only
  show (if (((base85 digits * 85 ^ (4 - (c + 1)) + (85 ^ (4 - (c + 1)) - 1)) / 256 ^ (4 - (c + 1))) *
      256 ^ (4 - (c + 1)) / 85 ^ (4 - (c + 1)) == base85 digits &&
      decide ((base85 digits * 85 ^ (4 - (c + 1)) + (85 ^ (4 - (c + 1)) - 1)) / 256 ^ (4 - (c + 1)) <
        256 ^ (c + 1))) = true then _ else _) = _
  rw [hq, hback, ite_eq_left (by simp [hq_lt])]

private theorem byte3_lt (a b c : UInt8) : (a.toNat * 256 + b.toNat) * 256 + c.toNat < 256 ^ 3 := by
  have h1 : a.toNat * 256 + b.toNat + 1 ≤ 256 * 256 := by
    have ha := a.toNat_lt; have hb := b.toNat_lt; omega
  have h2 : (a.toNat * 256 + b.toNat + 1) * 256 ≤ (256 * 256) * 256 := Nat.mul_le_mul_right 256 h1
  have h3 : (a.toNat * 256 + b.toNat) * 256 + c.toNat < (a.toNat * 256 + b.toNat + 1) * 256 := by
    rw [Nat.add_mul (a.toNat * 256 + b.toNat) 1 256, Nat.one_mul]; exact Nat.add_lt_add_left c.toNat_lt _
  exact Nat.lt_of_lt_of_le h3 h2

private theorem byte2_lt (a b : UInt8) : a.toNat * 256 + b.toNat < 256 ^ 2 := by
  have ha := a.toNat_lt; have hb := b.toNat_lt
  have h1 : a.toNat * 256 + b.toNat < 256 * 256 := by omega
  exact h1

private theorem ascii85_go (l : List UInt8) (pre out : ByteArray) (fuel : Nat)
    (hf : (Encode.ascii85 l).length ≤ fuel) :
    let enc := pre ++ ⟨(Encode.ascii85 l).toArray⟩
    ascii85From enc fuel pre.size [] out = .ok (out ++ ⟨l.toArray⟩, pre.size + (Encode.ascii85 l).length) := by
  induction l using Encode.ascii85.induct generalizing pre out fuel with
  | case1 a b c d rest ih =>
    let v := ((a.toNat * 256 + b.toNat) * 256 + c.toNat) * 256 + d.toNat
    have hv_lt : v < 2 ^ 32 := by
      have := a.toNat_lt; have := b.toNat_lt; have := c.toNat_lt; have := d.toNat_lt
      dsimp [v]; omega
    have hv_85 : v < 85 ^ 5 := by omega
    unfold Encode.ascii85
    by_cases hv0 : v = 0
    · have h0 : a.toNat = 0 ∧ b.toNat = 0 ∧ c.toNat = 0 ∧ d.toNat = 0 := by
        dsimp [v] at hv0; omega
      have ha0 : a = 0 := u8_eq h0.1
      have hb0 : b = 0 := u8_eq h0.2.1
      have hc0 : c = 0 := u8_eq h0.2.2.1
      have hd0 : d = 0 := u8_eq h0.2.2.2
      simp only [show ((a.toNat * 256 + b.toNat) * 256 + c.toNat) * 256 + d.toNat = v from rfl, hv0,
        ↓reduceIte, List.cons_append, List.nil_append] at hf ⊢
      cases fuel with
      | zero => simp [Encode.ascii85, show ((a.toNat * 256 + b.toNat) * 256 + c.toNat) * 256 + d.toNat = v from rfl, hv0] at hf
      | succ fuel =>
        have hget : (pre ++ ⟨('z'.toUInt8 :: Encode.ascii85 rest).toArray⟩)[pre.size]? = some 'z'.toUInt8 := by
          rw [ba_getElem?_append_right (Nat.le_refl _), Nat.sub_self, ba_list_getElem?_zero]
        rw [ascii85From, hget]
        have hz1 : isWhite 'z'.toUInt8 = false := a85_z_props.1
        have hz2 : ('!'.toUInt8 ≤ 'z'.toUInt8 && 'z'.toUInt8 ≤ 'u'.toUInt8) = false := a85_z_props.2
        simp only [hz1, hz2, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, List.isEmpty_nil, Bool.and_self]
        have hrew : pre ++ ⟨('z'.toUInt8 :: Encode.ascii85 rest).toArray⟩ =
            pre.push 'z'.toUInt8 ++ ⟨(Encode.ascii85 rest).toArray⟩ := by
          apply ByteArray.ext; apply Array.toList_inj.1; simp [ByteArray.push]
        rw [hrew]
        have hrec := ih (pre.push 'z'.toUInt8) (highFirst 4 0 out) fuel (by
          simp only [Encode.ascii85, show ((a.toNat * 256 + b.toNat) * 256 + c.toNat) * 256 + d.toNat = v from rfl, hv0,
            ↓reduceIte, List.cons_append, List.nil_append, List.length_cons] at hf; omega)
        dsimp only at hrec
        rw [ByteArray.size_push] at hrec
        rw [hrec]
        have hhf : highFirst 4 0 out = out ++ ⟨#[a, b, c, d]⟩ := by
          subst ha0 hb0 hc0 hd0
          simpa using highFirst_four 0 0 0 0 out
        rw [hhf]
        refine congrArg Except.ok (Prod.ext ?_ ?_)
        · apply ByteArray.ext; apply Array.toList_inj.1; simp
        · simp [List.length_cons]; omega
    · simp only [show ((a.toNat * 256 + b.toNat) * 256 + c.toNat) * 256 + d.toNat = v from rfl, hv0,
        ↓reduceIte] at hf ⊢
      have hblen : (Encode.base85 v).length = 5 := encode_base85_len v
      let first4 := (Encode.base85 v).take 4
      let lastChar := (Encode.base85 v)[4]'(by omega)
      have hsplit : Encode.base85 v = first4 ++ [lastChar] := by
        dsimp [first4, lastChar]; simp [Encode.base85]
      have h4_mem : ∀ x ∈ first4, '!'.toUInt8 ≤ x ∧ x ≤ 'u'.toUInt8 :=
        fun x hx => encode_base85_bounds v x (List.mem_of_mem_take hx)
      have hlast_bound := encode_base85_bounds v lastChar (List.getElem_mem _)
      have htake_len : first4.length = 4 := by dsimp [first4]; rw [List.length_take, hblen]; decide
      have hrew1 : pre ++ ⟨(Encode.base85 v ++ Encode.ascii85 rest).toArray⟩ =
          pre ++ ⟨first4.toArray⟩ ++ (⟨[lastChar].toArray⟩ ++ ⟨(Encode.ascii85 rest).toArray⟩) := by
        apply ByteArray.ext; apply Array.toList_inj.1
        rw [show (Encode.base85 v) = first4 ++ [lastChar] from hsplit]; simp
      rw [hrew1]
      have hstep := ascii85From_digits first4 pre
        (⟨[lastChar].toArray⟩ ++ ⟨(Encode.ascii85 rest).toArray⟩) [] out fuel
        h4_mem (by rw [htake_len]; decide) (by
          simp only [Encode.ascii85, show ((a.toNat * 256 + b.toNat) * 256 + c.toNat) * 256 + d.toNat = v from rfl,
            hv0, ↓reduceIte, List.length_append] at hf; rw [hblen] at hf; omega)
      rw [hstep, htake_len, List.append_nil]
      obtain ⟨fuel', hfuel'⟩ : ∃ k, fuel - 4 = k + 1 := ⟨fuel - 5, by
        simp only [Encode.ascii85, show ((a.toNat * 256 + b.toNat) * 256 + c.toNat) * 256 + d.toNat = v from rfl,
          hv0, ↓reduceIte, List.length_append] at hf; rw [hblen] at hf; omega⟩
      rw [hfuel']
      have hget_last : (pre ++ ⟨first4.toArray⟩ ++
          (⟨[lastChar].toArray⟩ ++ ⟨(Encode.ascii85 rest).toArray⟩))[pre.size + 4]? = some lastChar := by
        rw [ba_getElem?_append_right (by rw [ByteArray.size_append, ba_size_of_list first4, htake_len]; omega),
            show pre.size + 4 - (pre ++ ⟨first4.toArray⟩).size = 0 by
              rw [ByteArray.size_append, ba_size_of_list first4, htake_len]; omega,
            ba_getElem?_append_left (by rw [ba_size_of_list [lastChar]]; exact Nat.succ_pos _), ba_list_getElem?_zero]
      have hlast_white : isWhite lastChar = false :=
        isWhite_false_of_range lastChar hlast_bound.1 (Nat.le_trans hlast_bound.2 (by decide))
      have hlast_in : ('!'.toUInt8 ≤ lastChar && lastChar ≤ 'u'.toUInt8) = true := by
        simp [hlast_bound.1, hlast_bound.2]
      rw [ascii85From, hget_last]
      simp only [hlast_white, Bool.false_eq_true, ↓reduceIte, hlast_in]
      have hgrp_eq : (lastChar.toNat - '!'.toNat) :: (first4.map (fun c => c.toNat - '!'.toNat)).reverse =
          (Encode.base85 v).reverse.map (fun c => c.toNat - '!'.toNat) := by
        rw [hsplit]; simp [List.reverse_append, List.map_reverse]
      rw [hgrp_eq]
      have hgrp_len : ((Encode.base85 v).reverse.map (fun c => c.toNat - '!'.toNat)).length = 5 := by
        rw [List.length_map, List.length_reverse, hblen]
      have hb85 : base85 ((Encode.base85 v).reverse.map (fun c => c.toNat - '!'.toNat)) = v :=
        base85_encode_decode v hv_85
      rw [hgrp_len, ite_eq_right (by omega), hb85, ite_eq_left hv_lt]
      let pre' := pre ++ ⟨(Encode.base85 v).toArray⟩
      have hrew2 : pre ++ ⟨first4.toArray⟩ ++ (⟨[lastChar].toArray⟩ ++ ⟨(Encode.ascii85 rest).toArray⟩) =
          pre' ++ ⟨(Encode.ascii85 rest).toArray⟩ := by
        dsimp [pre']; apply ByteArray.ext; apply Array.toList_inj.1; rw [hsplit]; simp
      rw [hrew2]
      have hsz' : pre'.size = pre.size + 5 := by
        dsimp [pre']; rw [ByteArray.size_append, ba_size_of_list (Encode.base85 v), hblen]
      have hrec := ih pre' (highFirst 4 v out) fuel' (by
        simp only [Encode.ascii85, show ((a.toNat * 256 + b.toNat) * 256 + c.toNat) * 256 + d.toNat = v from rfl,
          hv0, ↓reduceIte, List.length_append] at hf; rw [hblen] at hf; omega)
      dsimp only at hrec
      rw [hsz'] at hrec
      rw [show pre.size + 4 + 1 = pre.size + 5 by omega, hrec, highFirst_four]
      refine congrArg Except.ok (Prod.ext ?_ ?_)
      · apply ByteArray.ext; apply Array.toList_inj.1; simp
      · rw [List.length_append, hblen]; omega
  | case2 a b c =>
    let v := ((a.toNat * 256 + b.toNat) * 256 + c.toNat) * 256
    have hv_lt : v < 85 ^ 5 := by
      have := a.toNat_lt; have := b.toNat_lt; have := c.toNat_lt; dsimp [v]; omega
    unfold Encode.ascii85 at hf ⊢
    simp only [Encode.ascii85.ending] at hf ⊢
    let chars := (Encode.base85 v).take 4
    have hchars_len : chars.length = 4 := by dsimp [chars]; rw [List.length_take, encode_base85_len]; decide
    have hlg : lastGroup ((chars.map (fun x => x.toNat - '!'.toNat)).reverse) =
        some (3, (a.toNat * 256 + b.toNat) * 256 + c.toNat) := by
      rw [← List.map_reverse]
      exact lastGroup_eq_some _ 3 _ (by decide) (by rw [List.length_map, List.length_reverse, hchars_len])
        (by rw [(base85_take_decode v hv_lt).1])
        (byte3_lt a b c)
    have h := ascii85_ending_digits pre chars out fuel 3 _
      (fun x hx => encode_base85_bounds v x (List.mem_of_mem_take hx))
      (by rw [hchars_len]; decide)
      (by simp only [List.length_append, List.length_cons, List.length_nil] at hf; exact hf) hlg
    rw [h, highFirst_three, List.length_append, hchars_len]
    rfl
  | case3 a b =>
    let v := (a.toNat * 256 + b.toNat) * 256 * 256
    have hv_lt : v < 85 ^ 5 := by
      have := a.toNat_lt; have := b.toNat_lt; dsimp [v]; omega
    unfold Encode.ascii85 at hf ⊢
    simp only [Encode.ascii85.ending] at hf ⊢
    let chars := (Encode.base85 v).take 3
    have hchars_len : chars.length = 3 := by dsimp [chars]; rw [List.length_take, encode_base85_len]; decide
    have hlg : lastGroup ((chars.map (fun x => x.toNat - '!'.toNat)).reverse) =
        some (2, a.toNat * 256 + b.toNat) := by
      rw [← List.map_reverse]
      exact lastGroup_eq_some _ 2 _ (by decide) (by rw [List.length_map, List.length_reverse, hchars_len])
        (by rw [(base85_take_decode v hv_lt).2.1]; dsimp [v]; rw [Nat.mul_assoc])
        (byte2_lt a b)
    have h := ascii85_ending_digits pre chars out fuel 2 _
      (fun x hx => encode_base85_bounds v x (List.mem_of_mem_take hx))
      (by rw [hchars_len]; decide)
      (by simp only [List.length_append, List.length_cons, List.length_nil] at hf; exact hf) hlg
    rw [h, highFirst_two, List.length_append, hchars_len]
    rfl
  | case4 a =>
    let v := a.toNat * 256 * 256 * 256
    have hv_lt : v < 85 ^ 5 := by have := a.toNat_lt; dsimp [v]; omega
    unfold Encode.ascii85 at hf ⊢
    simp only [Encode.ascii85.ending] at hf ⊢
    let chars := (Encode.base85 v).take 2
    have hchars_len : chars.length = 2 := by dsimp [chars]; rw [List.length_take, encode_base85_len]; decide
    have hlg : lastGroup ((chars.map (fun x => x.toNat - '!'.toNat)).reverse) = some (1, a.toNat) := by
      rw [← List.map_reverse]
      exact lastGroup_eq_some _ 1 _ (by decide) (by rw [List.length_map, List.length_reverse, hchars_len])
        (by rw [(base85_take_decode v hv_lt).2.2]; dsimp [v]; rw [Nat.mul_assoc, Nat.mul_assoc])
        (by have := a.toNat_lt; omega)
    have h := ascii85_ending_digits pre chars out fuel 1 _
      (fun x hx => encode_base85_bounds v x (List.mem_of_mem_take hx))
      (by rw [hchars_len]; decide)
      (by simp only [List.length_append, List.length_cons, List.length_nil] at hf; exact hf) hlg
    rw [h, highFirst_one, List.length_append, hchars_len]
    rfl
  | case5 =>
    unfold Encode.ascii85 at hf ⊢
    simp only [Encode.ascii85.ending] at hf ⊢
    have hend := ascii85_ending pre [] out fuel 0 0 (by simp only [List.length_cons, List.length_nil] at hf; omega) rfl
    rw [hend, highFirst, ba_of_list_nil, ba_append_empty]
    rfl

/-- spec 070 FR5, FR22: `ascii85` inverts `Encode.ascii85` and consumes all of its output. -/
theorem ascii85_encode (data : ByteArray) :
    ascii85 ⟨(Encode.ascii85 data.toList).toArray⟩ = .ok (data, (Encode.ascii85 data.toList).length) := by
  unfold ascii85
  have h := ascii85_go data.toList .empty .empty ((⟨(Encode.ascii85 data.toList).toArray⟩ : ByteArray).size + 1)
    (by rw [ba_size_of_list]; omega)
  simp only [ba_empty_append, ByteArray.size_empty, Nat.zero_add, ba_of_toList] at h
  exact h

/-! ## 3. RunLengthDecode (ISO 32000-2, 7.4.5) -/

private theorem repeated_eq_append (n : Nat) (c : UInt8) (out : ByteArray) :
    repeated n c out = out ++ ⟨(List.replicate n c).toArray⟩ := by
  induction n generalizing out with
  | zero => rw [repeated, List.replicate_zero, ba_of_list_nil, ba_append_empty]
  | succ n ih =>
    simp only [repeated, List.replicate_succ]
    rw [ih]
    apply ByteArray.ext; apply Array.toList_inj.1; simp [ByteArray.push]

private theorem times_spec (c : UInt8) (atMost : Nat) (l : List UInt8) :
    let (count, rest) := Encode.times c atMost l
    count ≤ atMost ∧ l = List.replicate count c ++ rest := by
  induction atMost generalizing l with
  | zero => simp [Encode.times]
  | succ atMost ih =>
    cases l with
    | nil => simp [Encode.times]
    | cons d rest =>
      simp only [Encode.times]
      by_cases hcd : c == d
      · have heq : c = d := beq_iff_eq.1 hcd
        subst heq
        simp only [beq_self_eq_true, ↓reduceIte]
        have h := ih rest
        rcases hpair : Encode.times c atMost rest with ⟨count, rest'⟩
        rw [hpair] at h
        exact ⟨Nat.succ_le_succ h.1, by simp [h.2, List.replicate_succ]⟩
      · simp [hcd]

private theorem runLength_plain_step (before : List UInt8) (pre suf out : ByteArray) (atMost fuel : Nat)
    (hb : before.length ≤ 128) (hlim : out.size ≤ atMost) (hf : 0 < fuel) :
    let enc := pre ++ ⟨(Encode.runLength.plain before).toArray⟩ ++ suf
    runLengthFrom enc atMost fuel pre.size out =
      runLengthFrom enc atMost
        (if before.isEmpty then fuel else fuel - 1) (pre.size + (Encode.runLength.plain before).length)
        (out ++ ⟨before.reverse.toArray⟩) := by
  cases hbef : before.isEmpty with
  | true =>
    have hnil : before = [] := List.isEmpty_iff.1 hbef
    subst hnil
    dsimp only
    rw [Encode.runLength.plain, List.reverse_nil, List.isEmpty_nil, ite_eq_left rfl,
        List.length_nil, Nat.add_zero, ba_of_list_nil, ba_append_empty]
    simp
  | false =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hpos : 0 < before.length := List.length_pos_iff.mpr (by intro h; simp [h] at hbef)
      have hlen_lt : before.length - 1 < 128 := by omega
      have hlen_byte : (before.length - 1).toUInt8.toNat = before.length - 1 := by
        simp; omega
      have hp : Encode.runLength.plain before = (before.length - 1).toUInt8 :: before.reverse := by
        simp [Encode.runLength.plain, hbef]
      have hget : (pre ++ ⟨(Encode.runLength.plain before).toArray⟩ ++ suf)[pre.size]? =
          some (before.length - 1).toUInt8 := by
        rw [hp, ba_getElem?_append_left (by rw [ByteArray.size_append, ba_size_of_list ((before.length - 1).toUInt8 :: before.reverse), List.length_cons, List.length_reverse]; omega),
            ba_getElem?_append_right (Nat.le_refl _), Nat.sub_self, ba_list_getElem?_zero]
      have hbound : pre.size + 1 + (before.length - 1 + 1) ≤ (pre ++ ⟨(Encode.runLength.plain before).toArray⟩ ++ suf).size := by
        rw [hp, ByteArray.size_append, ByteArray.size_append, ba_size_of_list ((before.length - 1).toUInt8 :: before.reverse),
            List.length_cons, List.length_reverse]; omega
      have hext : (pre ++ ⟨(Encode.runLength.plain before).toArray⟩ ++ suf).extract (pre.size + 1)
          (pre.size + (before.length - 1) + 2) = ⟨before.reverse.toArray⟩ := by
        have hrew : pre ++ ⟨(Encode.runLength.plain before).toArray⟩ ++ suf =
            (pre.push (before.length - 1).toUInt8) ++ ⟨before.reverse.toArray⟩ ++ suf := by
          rw [hp]; apply ByteArray.ext; apply Array.toList_inj.1; simp [ByteArray.push]
        rw [hrew]
        have h := ba_extract_append_exact (pre.push (before.length - 1).toUInt8) ⟨before.reverse.toArray⟩ suf
        rw [ByteArray.size_push, ba_size_of_list before.reverse, List.length_reverse] at h
        rw [show pre.size + (before.length - 1) + 2 = pre.size + 1 + before.length by omega]
        exact h
      show runLengthFrom _ atMost (fuel + 1) pre.size out = _
      rw [runLengthFrom, hget]
      dsimp only
      rw [hlen_byte, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hlen_lt,
          ite_eq_left hbound, hext, hp, List.length_cons, List.length_reverse,
          show pre.size + (before.length - 1) + 2 = pre.size + (before.length + 1) by omega]
      rfl

private theorem runLength_plain_len (before : List UInt8) (hb : before.isEmpty = false) :
    (Encode.runLength.plain before).length = before.length + 1 := by
  rw [Encode.runLength.plain, hb]; simp

private theorem runLength_go (l before : List UInt8) (pre out : ByteArray) (atMost encFuel runFuel : Nat)
    (hbefore : before.length ≤ 128) (henc : l.length < encFuel)
    (hrun : (Encode.runLength encFuel l before).length ≤ runFuel)
    (hlim : out.size + before.length + l.length ≤ atMost) :
    let enc := pre ++ ⟨(Encode.runLength encFuel l before).toArray⟩
    runLengthFrom enc atMost runFuel pre.size out =
      .ok (out ++ ⟨(before.reverse ++ l).toArray⟩, pre.size + (Encode.runLength encFuel l before).length) := by
  induction encFuel generalizing l before pre out runFuel with
  | zero => omega
  | succ encFuel ih =>
    cases l with
    | nil =>
      have hdef : Encode.runLength (encFuel + 1) [] before = Encode.runLength.plain before ++ [128] := rfl
      rw [hdef] at hrun ⊢
      have hrew : pre ++ ⟨(Encode.runLength.plain before ++ [128]).toArray⟩ =
          pre ++ ⟨(Encode.runLength.plain before).toArray⟩ ++ ⟨#[128]⟩ := by
        rw [ba_of_list_append, ← ba_append_assoc]
      dsimp only
      rw [hrew]
      have hstep := runLength_plain_step before pre ⟨#[128]⟩ out atMost runFuel hbefore (by omega)
        (by rw [List.length_append] at hrun; simp only [List.length_singleton] at hrun; omega)
      dsimp only at hstep
      rw [hstep]
      have hrem_pos : 0 < (if before.isEmpty then runFuel else runFuel - 1) := by
        cases hbef : before.isEmpty with
        | true =>
          rw [ite_eq_left rfl]
          rw [List.length_append, List.length_singleton] at hrun; omega
        | false =>
          rw [ite_eq_right Bool.false_ne_true]
          rw [List.length_append, runLength_plain_len before hbef, List.length_singleton] at hrun
          have : 0 < runFuel - 1 := by omega
          exact this
      obtain ⟨k, hk⟩ : ∃ k, (if before.isEmpty then runFuel else runFuel - 1) = k + 1 := ⟨(if before.isEmpty then runFuel else runFuel - 1) - 1, by omega⟩
      rw [hk]
      have hget : (pre ++ ⟨(Encode.runLength.plain before).toArray⟩ ++ ⟨#[128]⟩)[pre.size + (Encode.runLength.plain before).length]? =
          some 128 := by
        rw [ba_getElem?_append_right (by rw [ByteArray.size_append, ba_size_of_list (Encode.runLength.plain before)]; exact Nat.le_refl _),
            show pre.size + (Encode.runLength.plain before).length - (pre ++ ⟨(Encode.runLength.plain before).toArray⟩).size = 0 by
              rw [ByteArray.size_append, ba_size_of_list (Encode.runLength.plain before)]; exact Nat.sub_self _]
        rfl
      rw [runLengthFrom, hget]
      dsimp only
      have hout_lim : ¬(atMost < (out ++ ⟨before.reverse.toArray⟩).size) := by
        rw [ByteArray.size_append, ba_size_of_list before.reverse, List.length_reverse]; simp only [List.length_nil] at hlim; omega
      have h128 : (128 : UInt8).toNat = 128 := rfl
      rw [h128, ite_eq_right hout_lim, ite_eq_left rfl]
      rw [List.append_nil, List.length_append, List.length_singleton, Nat.add_assoc]
    | cons c rest =>
      have hts := times_spec c 127 rest
      rcases hpair : Encode.times c 127 rest with ⟨count, others⟩
      rw [hpair] at hts
      obtain ⟨hcount_le, hrest_eq⟩ := hts
      have hrest_len : rest.length = count + others.length := by
        rw [hrest_eq, List.length_append, List.length_replicate]
      by_cases hcount0 : count = 0
      · subst hcount0
        have hdef : Encode.runLength (encFuel + 1) (c :: rest) before =
            if before.length = 128 then Encode.runLength.plain before ++ Encode.runLength encFuel rest [c]
            else Encode.runLength encFuel rest (c :: before) := by
          rw [Encode.runLength, hpair]; simp
        rw [hdef] at hrun ⊢
        by_cases hfull : before.length = 128
        · rw [ite_eq_left hfull] at hrun ⊢
          have hrew : pre ++ ⟨(Encode.runLength.plain before ++ Encode.runLength encFuel rest [c]).toArray⟩ =
              pre ++ ⟨(Encode.runLength.plain before).toArray⟩ ++ ⟨(Encode.runLength encFuel rest [c]).toArray⟩ := by
            rw [ba_of_list_append, ← ba_append_assoc]
          dsimp only
          rw [hrew]
          have hplain := runLength_plain_step before pre ⟨(Encode.runLength encFuel rest [c]).toArray⟩ out
            atMost runFuel hbefore (by omega)
            (by
              have hbef_f : before.isEmpty = false := by cases before <;> simp_all
              rw [List.length_append, runLength_plain_len before hbef_f] at hrun; omega)
          dsimp only at hplain
          rw [hplain]
          have hbef_f : before.isEmpty = false := by cases before <;> simp_all
          rw [hbef_f]
          have hplain_pos : 0 < (Encode.runLength.plain before).length := by
            rw [runLength_plain_len before hbef_f]; omega
          have hrec := ih rest [c] (pre ++ ⟨(Encode.runLength.plain before).toArray⟩)
            (out ++ ⟨before.reverse.toArray⟩) (runFuel - 1) (by show 1 ≤ 128; decide)
            (by simp only [List.length_cons] at henc; omega)
            (by rw [List.length_append] at hrun; omega)
            (by rw [ByteArray.size_append, ba_size_of_list before.reverse, List.length_reverse]
                rw [List.length_singleton]; simp only [List.length_cons] at hlim; omega)
          dsimp only at hrec
          rw [ByteArray.size_append, ba_size_of_list (Encode.runLength.plain before)] at hrec
          rw [ite_eq_right Bool.false_ne_true, hrec]
          refine congrArg Except.ok (Prod.ext ?_ ?_)
          · apply ByteArray.ext; apply Array.toList_inj.1; simp
          · rw [List.length_append]; omega
        · rw [ite_eq_right hfull] at hrun ⊢
          dsimp only
          have hrec := ih rest (c :: before) pre out runFuel (by rw [List.length_cons]; omega)
            (by simp only [List.length_cons] at henc; omega) hrun
            (by simp only [List.length_cons] at hlim ⊢; omega)
          dsimp only at hrec
          rw [hrec]
          refine congrArg Except.ok (Prod.ext ?_ rfl)
          apply ByteArray.ext; apply Array.toList_inj.1; simp [List.reverse_cons]
      · have hdef : Encode.runLength (encFuel + 1) (c :: rest) before =
            Encode.runLength.plain before ++ (256 - count).toUInt8 :: c :: Encode.runLength encFuel others [] := by
          rw [Encode.runLength, hpair]; simp [hcount0]
        rw [hdef] at hrun ⊢
        have hrew : pre ++ ⟨(Encode.runLength.plain before ++ (256 - count).toUInt8 :: c ::
            Encode.runLength encFuel others []).toArray⟩ =
            pre ++ ⟨(Encode.runLength.plain before).toArray⟩ ++
              (⟨#[(256 - count).toUInt8, c]⟩ ++ ⟨(Encode.runLength encFuel others []).toArray⟩) := by
          apply ByteArray.ext; apply Array.toList_inj.1; simp
        dsimp only
        rw [hrew]
        have hplain := runLength_plain_step before pre
          (⟨#[(256 - count).toUInt8, c]⟩ ++ ⟨(Encode.runLength encFuel others []).toArray⟩) out atMost runFuel
          hbefore (by omega) (by rw [List.length_append, List.length_cons, List.length_cons] at hrun; omega)
        dsimp only at hplain
        rw [hplain]
        let p2 := pre ++ ⟨(Encode.runLength.plain before).toArray⟩ ++ ⟨#[(256 - count).toUInt8, c]⟩
        let out2 := out ++ ⟨before.reverse.toArray⟩
        have hrem_pos : 0 < (if before.isEmpty then runFuel else runFuel - 1) := by
          cases hbef : before.isEmpty with
          | true =>
            rw [ite_eq_left rfl]
            rw [List.length_append, List.length_cons, List.length_cons] at hrun; omega
          | false =>
            rw [ite_eq_right Bool.false_ne_true]
            rw [List.length_append, runLength_plain_len before hbef, List.length_cons, List.length_cons] at hrun
            have : 0 < runFuel - 1 := by omega
            exact this
        obtain ⟨rf', hrf'⟩ : ∃ k, (if before.isEmpty then runFuel else runFuel - 1) = k + 1 :=
          ⟨(if before.isEmpty then runFuel else runFuel - 1) - 1, by omega⟩
        rw [hrf']
        have hget1 : (pre ++ ⟨(Encode.runLength.plain before).toArray⟩ ++
            (⟨#[(256 - count).toUInt8, c]⟩ ++ ⟨(Encode.runLength encFuel others []).toArray⟩))[pre.size + (Encode.runLength.plain before).length]? =
            some (256 - count).toUInt8 := by
          rw [ba_getElem?_append_right (by rw [ByteArray.size_append, ba_size_of_list (Encode.runLength.plain before)]; exact Nat.le_refl _),
              show pre.size + (Encode.runLength.plain before).length - (pre ++ ⟨(Encode.runLength.plain before).toArray⟩).size = 0 by
                rw [ByteArray.size_append, ba_size_of_list (Encode.runLength.plain before)]; omega,
              ba_getElem?_append_left (by show 0 < 2; decide)]
          rfl
        have hget2 : (pre ++ ⟨(Encode.runLength.plain before).toArray⟩ ++
            (⟨#[(256 - count).toUInt8, c]⟩ ++ ⟨(Encode.runLength encFuel others []).toArray⟩))[pre.size + (Encode.runLength.plain before).length + 1]? =
            some c := by
          rw [ba_getElem?_append_right (by rw [ByteArray.size_append, ba_size_of_list (Encode.runLength.plain before)]; omega),
              show pre.size + (Encode.runLength.plain before).length + 1 - (pre ++ ⟨(Encode.runLength.plain before).toArray⟩).size = 1 by
                rw [ByteArray.size_append, ba_size_of_list (Encode.runLength.plain before)]; omega,
              ba_getElem?_append_left (by show 1 < 2; decide)]
          rfl
        have hlen_val : (256 - count).toUInt8.toNat = 256 - count := by simp; omega
        rw [runLengthFrom, hget1]
        dsimp only
        have hout2_lim : ¬(atMost < out2.size) := by
          dsimp [out2]; rw [ByteArray.size_append, ba_size_of_list before.reverse, List.length_reverse]; omega
        rw [hlen_val, ite_eq_right hout2_lim, ite_eq_right (by omega), ite_eq_right (by omega), hget2]
        dsimp only
        rw [show 257 - (256 - count) = count + 1 by omega]
        have hrew2 : pre ++ ⟨(Encode.runLength.plain before).toArray⟩ ++
            (⟨#[(256 - count).toUInt8, c]⟩ ++ ⟨(Encode.runLength encFuel others []).toArray⟩) =
            p2 ++ ⟨(Encode.runLength encFuel others []).toArray⟩ := by
          dsimp [p2]; rw [← ba_append_assoc]
        rw [hrew2, repeated_eq_append]
        have hothers_len : others.length < encFuel := by
          simp only [List.length_cons] at henc; omega
        have hp2_sz : p2.size = pre.size + (Encode.runLength.plain before).length + 2 := by
          dsimp [p2]; rw [ByteArray.size_append, ByteArray.size_append, ba_size_of_list (Encode.runLength.plain before)]; rfl
        have hrf_bound : (Encode.runLength encFuel others []).length ≤ rf' := by
          cases hbef : before.isEmpty with
          | true =>
            have hnil : before = [] := List.isEmpty_iff.1 hbef
            subst hnil
            rw [Encode.runLength.plain, List.isEmpty_nil, ite_eq_left rfl, List.nil_append,
                List.length_cons, List.length_cons] at hrun
            rw [List.isEmpty_nil, ite_eq_left rfl] at hrf'; omega
          | false =>
            rw [List.length_append, runLength_plain_len before hbef, List.length_cons, List.length_cons] at hrun
            rw [hbef, ite_eq_right Bool.false_ne_true] at hrf'; omega
        have hlim2 : (out2 ++ ⟨(List.replicate (count + 1) c).toArray⟩).size + ([] : List UInt8).length + others.length ≤ atMost := by
          dsimp [out2]
          rw [ByteArray.size_append, ByteArray.size_append, ba_size_of_list before.reverse, List.length_reverse]
          have hrep_sz : (⟨Array.replicate (count + 1) c⟩ : ByteArray).size = count + 1 := Array.size_replicate
          rw [hrep_sz]
          simp only [List.length_cons] at hlim ⊢; omega
        have hrec := ih others [] p2 (out2 ++ ⟨(List.replicate (count + 1) c).toArray⟩) rf'
          (by decide) hothers_len hrf_bound hlim2
        dsimp only at hrec
        rw [hp2_sz] at hrec
        rw [hrec]
        refine congrArg Except.ok (Prod.ext ?_ ?_)
        · dsimp [out2]; apply ByteArray.ext; apply Array.toList_inj.1
          rw [hrest_eq]; simp [List.replicate_succ]
        · rw [List.length_append, List.length_cons, List.length_cons]; omega

/-- spec 070 FR5, FR22: `runLength` inverts `Encode.runLength` within the output limit and consumes all of its output. -/
theorem runLength_encode (data : ByteArray) (atMost : Nat) (h : data.size ≤ atMost) :
    runLength ⟨(Encode.runLength (data.size + 1) data.toList []).toArray⟩ atMost =
      .ok (data, (Encode.runLength (data.size + 1) data.toList []).length) := by
  unfold runLength
  have hgo := runLength_go data.toList [] .empty .empty atMost (data.size + 1)
    ((⟨(Encode.runLength (data.size + 1) data.toList []).toArray⟩ : ByteArray).size + 1)
    (by show 0 ≤ 128; decide) (by rw [ba_toList_length]; omega)
    (by rw [ba_size_of_list (Encode.runLength (data.size + 1) data.toList [])]; omega)
    (by rw [ByteArray.size_empty, List.length_nil, ba_toList_length]; omega)
  dsimp only at hgo
  rw [ba_empty_append, ByteArray.size_empty, Nat.zero_add, List.reverse_nil, List.nil_append,
      ba_of_toList] at hgo
  exact hgo

/-! ## 4. Predictors (ISO 32000-2, 7.4.4.4) -/

/-- spec 070 FR5, FR22: `Predictor.undo 1` is the identity. -/
theorem predictor_none (layout : Predictor.Layout) (data : ByteArray) :
    Predictor.undo 1 layout data = .ok data := rfl

/-! ### 4a. PNG predictors (table 9, predictors ≥ 10) -/

private theorem png_recon_filt (t : Images.Gen.Png.FilterType) (x a b c : UInt8) :
    t.recon (t.filt x a b c) a b c = x := by
  cases t <;> simp [Images.Gen.Png.FilterType.recon, Images.Gen.Png.FilterType.filt]

private theorem encode_pngRow_size (layout : Predictor.Layout) (type : Images.Gen.Png.FilterType)
    (data : ByteArray) (row : Nat) :
    (Encode.pngRow layout type data row).size = layout.row := by
  have hfold : ∀ (l : List Nat) (acc : ByteArray),
      (l.foldl (init := acc) (fun output i =>
        output.push (type.filt data[row * layout.row + i]!
          (if decide (layout.sample ≤ i) = true then data[row * layout.row + i - layout.sample]! else 0)
          (if (row != 0) = true then data[row * layout.row + i - layout.row]! else 0)
          (if (decide (layout.sample ≤ i) && (row != 0)) = true then data[row * layout.row + i - layout.row - layout.sample]! else 0)))).size =
      acc.size + l.length := by
    intro l; induction l with
    | nil => intro acc; rw [List.foldl_nil, List.length_nil, Nat.add_zero]
    | cons _ xs ihl =>
      intro acc
      rw [List.foldl_cons, ihl, ByteArray.size_push, List.length_cons]; omega
  unfold Encode.pngRow
  dsimp only
  have h := hfold (List.range layout.row) .empty
  rw [ByteArray.size_empty, Nat.zero_add, List.length_range] at h
  exact h

private theorem encode_pngRow_getElem! (layout : Predictor.Layout) (type : Images.Gen.Png.FilterType)
    (data : ByteArray) (row k : Nat) (hk : k < layout.row) :
    (Encode.pngRow layout type data row)[k]! =
      type.filt data[row * layout.row + k]!
        (if layout.sample ≤ k then data[row * layout.row + k - layout.sample]! else 0)
        (if row ≠ 0 then data[row * layout.row + k - layout.row]! else 0)
        (if layout.sample ≤ k && row ≠ 0 then data[row * layout.row + k - layout.row - layout.sample]! else 0) := by
  have hfold : ∀ (l : List Nat) (acc : ByteArray),
      l.foldl (init := acc) (fun output i =>
        output.push (type.filt data[row * layout.row + i]!
          (if decide (layout.sample ≤ i) = true then data[row * layout.row + i - layout.sample]! else 0)
          (if decide (row ≠ 0) = true then data[row * layout.row + i - layout.row]! else 0)
          (if (decide (layout.sample ≤ i) && decide (row ≠ 0)) = true then data[row * layout.row + i - layout.row - layout.sample]! else 0))) =
      acc ++ ⟨(l.map fun i =>
        type.filt data[row * layout.row + i]!
          (if decide (layout.sample ≤ i) = true then data[row * layout.row + i - layout.sample]! else 0)
          (if decide (row ≠ 0) = true then data[row * layout.row + i - layout.row]! else 0)
          (if (decide (layout.sample ≤ i) && decide (row ≠ 0)) = true then data[row * layout.row + i - layout.row - layout.sample]! else 0)).toArray⟩ := by
    intro l; induction l with
    | nil => intro acc; rw [List.foldl_nil, List.map_nil, ba_of_list_nil, ba_append_empty]
    | cons _ xs ihl =>
      intro acc; simp only [List.foldl_cons, List.map_cons]
      rw [ihl]
      apply ByteArray.ext; apply Array.toList_inj.1; simp [ByteArray.push]
  unfold Encode.pngRow
  dsimp only
  have h := hfold (List.range layout.row) .empty
  rw [ba_empty_append] at h
  rw [h, getElem!_pos _ k (by rw [ba_size_of_list _, List.length_map, List.length_range]; exact hk)]
  change ((List.range layout.row).map _)[k]'_ = _
  rw [List.getElem_map, List.getElem_range]
  simp only [Bool.and_eq_true, decide_eq_true_eq]

private theorem pngRow_of_encode (layout : Predictor.Layout) (type : Images.Gen.Png.FilterType)
    (data : ByteArray) (row : Nat) (hr : (row + 1) * layout.row ≤ data.size) :
    ∀ k, k ≤ layout.row →
      Predictor.pngRow layout type (Encode.pngRow layout type data row) (layout.row - k) k k
        (data.extract 0 (row * layout.row + k)) =
      data.extract 0 (row * layout.row + layout.row) := by
  intro k hk
  induction hd : layout.row - k generalizing k with
  | zero =>
    have hk_eq : k = layout.row := by omega
    subst hk_eq
    rfl
  | succ rem ih =>
    have hk_lt : k < layout.row := by omega
    have hplace_lt : row * layout.row + k < data.size := by
      have : row * layout.row + layout.row = (row + 1) * layout.row := by rw [Nat.succ_mul]
      omega
    have hsz : (data.extract 0 (row * layout.row + k)).size = row * layout.row + k := by
      rw [ByteArray.size_extract]; omega
    have hback_eq (d : Nat) (hd : 0 < d) (h : d ≤ row * layout.row + k) :
        Predictor.back (data.extract 0 (row * layout.row + k)) d = data[row * layout.row + k - d]! := by
      unfold Predictor.back
      rw [hsz, ite_eq_left h]
      have he := ba_extract_getElem! data (start := 0) (stop := row * layout.row + k) (i := row * layout.row + k - d)
        (by rw [Nat.zero_add]; exact Nat.sub_lt (Nat.lt_of_lt_of_le hd h) hd) (Nat.le_of_lt hplace_lt)
      rwa [Nat.zero_add] at he
    have hback_zero (d : Nat) (h : ¬(d ≤ row * layout.row + k)) :
        Predictor.back (data.extract 0 (row * layout.row + k)) d = 0 := by
      unfold Predictor.back
      rw [hsz, ite_eq_right h]
    have hs_pos : 0 < layout.sample := Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left 1 _)
    have hr_pos : 0 < layout.row := by omega
    have ha : (if layout.sample ≤ k then Predictor.back (data.extract 0 (row * layout.row + k)) layout.sample else 0) =
        (if layout.sample ≤ k then data[row * layout.row + k - layout.sample]! else 0) := by
      by_cases hs : layout.sample ≤ k
      · rw [ite_eq_left hs, ite_eq_left hs, hback_eq layout.sample hs_pos (by omega)]
      · rw [ite_eq_right hs, ite_eq_right hs]
    have hb : Predictor.back (data.extract 0 (row * layout.row + k)) layout.row =
        (if row ≠ 0 then data[row * layout.row + k - layout.row]! else 0) := by
      by_cases hrow0 : row = 0
      · subst hrow0; rw [ite_eq_right (by omega)]; exact hback_zero layout.row (by omega)
      · have hle : layout.row ≤ row * layout.row := Nat.le_mul_of_pos_left _ (by omega)
        rw [ite_eq_left hrow0, hback_eq layout.row hr_pos (by omega)]
    have hc : (if layout.sample ≤ k then Predictor.back (data.extract 0 (row * layout.row + k)) (layout.row + layout.sample) else 0) =
        (if layout.sample ≤ k && row ≠ 0 then data[row * layout.row + k - layout.row - layout.sample]! else 0) := by
      by_cases hs : layout.sample ≤ k
      · by_cases hrow0 : row = 0
        · subst hrow0
          rw [ite_eq_left hs, show (decide (layout.sample ≤ k) && decide (0 ≠ 0)) = false by simp, ite_eq_right Bool.false_ne_true]
          exact hback_zero (layout.row + layout.sample) (by omega)
        · have hle : layout.row ≤ row * layout.row := Nat.le_mul_of_pos_left _ (by omega)
          rw [ite_eq_left hs, show (decide (layout.sample ≤ k) && decide (row ≠ 0)) = true by simp [hs, hrow0],
              ite_eq_left rfl, hback_eq (layout.row + layout.sample) (by omega) (by omega), Nat.sub_sub]
      · rw [ite_eq_right hs, show (decide (layout.sample ≤ k) && decide (row ≠ 0)) = false by simp [hs], ite_eq_right Bool.false_ne_true]
    rw [Predictor.pngRow]
    dsimp only
    rw [ha, hb, hc, encode_pngRow_getElem! layout type data row k hk_lt, png_recon_filt,
        ba_extract_zero_push data (row * layout.row + k) hplace_lt,
        show row * layout.row + k + 1 = row * layout.row + (k + 1) by omega]
    exact ih (k + 1) (by omega) (by omega)

private theorem pngRow_shift (layout : Predictor.Layout) (type : Images.Gen.Png.FilterType)
    (pre row suf : ByteArray) :
    ∀ count at' out, at' + count ≤ row.size →
      Predictor.pngRow layout type (pre ++ row ++ suf) count at' (pre.size + at') out =
      Predictor.pngRow layout type row count at' at' out := by
  intro count
  induction count with
  | zero => intro _ _ _; rfl
  | succ count ih =>
    intro at' out hle
    have hlt : at' < row.size := by omega
    have hget : (pre ++ row ++ suf)[pre.size + at']! = row[at']! := by
      rw [ba_getElem!_append_left (by rw [ByteArray.size_append]; omega),
          ba_getElem!_append_right (Nat.le_add_right ..),
          Nat.add_sub_cancel_left]
    simp only [Predictor.pngRow, hget]
    have hrec := ih (at' + 1) (out.push (type.recon row[at']!
      (if layout.sample ≤ at' then Predictor.back out layout.sample else 0)
      (Predictor.back out layout.row)
      (if layout.sample ≤ at' then Predictor.back out (layout.row + layout.sample) else 0))) (by omega)
    rwa [show pre.size + at' + 1 = pre.size + (at' + 1) by omega]

private theorem encode_png_prefix_size (layout : Predictor.Layout) (type : Nat → Images.Gen.Png.FilterType)
    (data : ByteArray) (n : Nat) :
    ((List.range n).foldl (init := ByteArray.empty) (fun output row =>
      output.push (type row).number.toUInt8 ++ Encode.pngRow layout (type row) data row)).size =
    n * (1 + layout.row) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ByteArray.size_append, ByteArray.size_push, encode_pngRow_size, ih, Nat.succ_mul]
    omega

private theorem encode_png_eq_append (layout : Predictor.Layout) (type : Nat → Images.Gen.Png.FilterType)
    (data : ByteArray) (k n : Nat) (h : k ≤ n) :
    ∃ suf : ByteArray,
      (List.range n).foldl (init := ByteArray.empty) (fun output row =>
        output.push (type row).number.toUInt8 ++ Encode.pngRow layout (type row) data row) =
      (List.range k).foldl (init := ByteArray.empty) (fun output row =>
        output.push (type row).number.toUInt8 ++ Encode.pngRow layout (type row) data row) ++ suf := by
  induction n with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; exact ⟨.empty, (ba_append_empty _).symm⟩
  | succ n ih =>
    by_cases hkn : k = n + 1
    · subst hkn; exact ⟨.empty, (ba_append_empty _).symm⟩
    · obtain ⟨suf, hsuf⟩ := ih (by omega)
      refine ⟨suf ++ (⟨#[(type n).number.toUInt8]⟩ ++ Encode.pngRow layout (type n) data n), ?_⟩
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hsuf,
          ba_push_eq_append, ba_append_assoc, ba_append_assoc]

private theorem png_go (layout : Predictor.Layout) (type : Nat → Images.Gen.Png.FilterType)
    (data : ByteArray) (rows : Nat) (hrows : rows * layout.row ≤ data.size) :
    ∀ k, k ≤ rows → ∀ fuel, rows - k < fuel →
      let enc := (List.range rows).foldl (init := ByteArray.empty) (fun output row =>
        output.push (type row).number.toUInt8 ++ Encode.pngRow layout (type row) data row)
      Predictor.png layout enc fuel (k * (1 + layout.row)) (data.extract 0 (k * layout.row)) =
        .ok (data.extract 0 (rows * layout.row)) := by
  intro k hk fuel hf
  induction hd : rows - k generalizing k fuel with
  | zero =>
    have hk_eq : k = rows := by omega
    subst hk_eq
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hge : ¬(k * (1 + layout.row) < ((List.range k).foldl (init := ByteArray.empty)
          (fun output row => output.push (type row).number.toUInt8 ++ Encode.pngRow layout (type row) data row)).size) := by
        rw [encode_png_prefix_size]; exact Nat.lt_irrefl _
      unfold Predictor.png
      exact ite_eq_right hge
  | succ rem ih =>
    have hk_lt : k < rows := by omega
    cases fuel with
    | zero => omega
    | succ fuel =>
      let step := fun (output : ByteArray) (row : Nat) =>
        output.push (type row).number.toUInt8 ++ Encode.pngRow layout (type row) data row
      let pre := (List.range k).foldl step .empty
      let rowBytes := Encode.pngRow layout (type k) data k
      obtain ⟨suf, hsuf⟩ := encode_png_eq_append layout type data (k + 1) rows (by omega)
      have henc_split : (List.range rows).foldl step .empty =
          (pre.push (type k).number.toUInt8) ++ rowBytes ++ suf := by
        rw [hsuf]
        change (List.range (k + 1)).foldl step .empty ++ suf = _
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hpre_sz : pre.size = k * (1 + layout.row) := encode_png_prefix_size layout type data k
      have hrow_sz : rowBytes.size = layout.row := encode_pngRow_size layout (type k) data k
      have henc_sz : ((List.range rows).foldl step .empty).size = rows * (1 + layout.row) :=
        encode_png_prefix_size layout type data rows
      have hpos_lt : k * (1 + layout.row) < ((List.range rows).foldl step .empty).size := by
        rw [henc_sz]
        have : (k + 1) * (1 + layout.row) ≤ rows * (1 + layout.row) := Nat.mul_le_mul_right _ (by omega)
        have : k * (1 + layout.row) + (1 + layout.row) = (k + 1) * (1 + layout.row) := (Nat.succ_mul ..).symm
        omega
      have hcount : min layout.row (((List.range rows).foldl step .empty).size - (k * (1 + layout.row) + 1)) = layout.row := by
        rw [henc_sz]
        have : (k + 1) * (1 + layout.row) ≤ rows * (1 + layout.row) := Nat.mul_le_mul_right _ (by omega)
        have : k * (1 + layout.row) + (1 + layout.row) = (k + 1) * (1 + layout.row) := (Nat.succ_mul ..).symm
        omega
      have htag : ((List.range rows).foldl step .empty)[k * (1 + layout.row)]! = (type k).number.toUInt8 := by
        rw [henc_split, ba_getElem!_append_left (by rw [ByteArray.size_append, ByteArray.size_push, hpre_sz]; omega),
            ba_getElem!_append_left (by rw [ByteArray.size_push, hpre_sz]; omega)]
        simpa [hpre_sz] using ba_getElem!_push_eq (a := pre) (x := (type k).number.toUInt8)
      have htag_nat : (type k).number.toUInt8.toNat = (type k).number := by
        have hlt : (type k).number < 256 := by cases type k <;> decide
        simp; omega
      have hof : Images.Gen.Png.FilterType.of? ((type k).number.toUInt8.toNat) = some (type k) := by
        rw [htag_nat]; exact (Images.Gen.Png.FilterType.of?_iff _ _).2 rfl
      show Predictor.png layout ((List.range rows).foldl step .empty) (fuel + 1)
          (k * (1 + layout.row)) (data.extract 0 (k * layout.row)) = _
      rw [Predictor.png, ite_eq_left hpos_lt]
      dsimp only
      rw [hcount, htag, hof]
      have hshift := pngRow_shift layout (type k) (pre.push (type k).number.toUInt8) rowBytes suf
        layout.row 0 (data.extract 0 (k * layout.row)) (by rw [hrow_sz]; omega)
      rw [ByteArray.size_push, hpre_sz, Nat.add_zero] at hshift
      rw [henc_split]
      change (match some (type k) with
        | some t => Predictor.png layout (pre.push (type k).number.toUInt8 ++ rowBytes ++ suf) fuel
            (k * (1 + layout.row) + 1 + layout.row)
            (Predictor.pngRow layout t (pre.push (type k).number.toUInt8 ++ rowBytes ++ suf) layout.row 0
              (k * (1 + layout.row) + 1) (data.extract 0 (k * layout.row)))
        | none => .error ⟨k * (1 + layout.row), .data⟩) = _
      dsimp only
      rw [hshift]
      have hrow_ok := pngRow_of_encode layout (type k) data k
        (Nat.le_trans (Nat.mul_le_mul_right _ (by omega : k + 1 ≤ rows)) hrows) 0 (Nat.zero_le _)
      simp only [Nat.sub_zero, Nat.add_zero] at hrow_ok
      rw [show rowBytes = Encode.pngRow layout (type k) data k from rfl, hrow_ok]
      rw [show k * (1 + layout.row) + 1 + layout.row = (k + 1) * (1 + layout.row) by rw [Nat.succ_mul]; omega]
      rw [show k * layout.row + layout.row = (k + 1) * layout.row by rw [Nat.succ_mul]]
      rw [← henc_split]
      exact ih (k + 1) (by omega) fuel (by omega) (by omega)

/-- spec 070 FR5, FR22: `Predictor.undo` with any PNG predictor (`≥ 10`) inverts `Encode.png`
for any choice of per-row filter types (including constants 10..14 and varying 15). -/
theorem predictor_png_encode (predictor : Nat) (layout : Predictor.Layout)
    (type : Nat → Images.Gen.Png.FilterType) (data : ByteArray)
    (hpred : 10 ≤ predictor)
    (hrow : layout.row ≠ 0)
    (hbits : [1, 2, 4, 8, 16].contains layout.bitsPerComponent = true)
    (hmod : data.size % layout.row = 0) :
    Predictor.undo predictor layout (Encode.png layout type data) = .ok data := by
  unfold Predictor.undo
  have hne1 : predictor ≠ 1 := by omega
  have hne2 : predictor ≠ 2 := by omega
  rw [ite_eq_right hne1]
  have hcond : (decide (layout.row = 0) || ![1, 2, 4, 8, 16].contains layout.bitsPerComponent) = false := by
    have hb : [1, 2, 4, 8, 16].contains layout.bitsPerComponent = true := hbits
    rw [decide_eq_false hrow, show (!([1, 2, 4, 8, 16].contains layout.bitsPerComponent)) = false by rw [hb]; rfl]
    rfl
  rw [hcond, ite_eq_right Bool.false_ne_true, ite_eq_right hne2, ite_eq_left hpred]
  let rows := data.size / layout.row
  have hmul : rows * layout.row = data.size := by
    dsimp [rows]; have := Nat.div_add_mod data.size layout.row; rw [Nat.mul_comm] at this; omega
  have henc_sz : (Encode.png layout type data).size = rows * (1 + layout.row) :=
    encode_png_prefix_size layout type data rows
  have hrows_le : rows ≤ rows * (1 + layout.row) := Nat.le_mul_of_pos_right _ (by omega)
  have h := png_go layout type data rows (by rw [hmul]; exact Nat.le_refl _) 0 (Nat.zero_le rows)
    ((Encode.png layout type data).size + 1)
    (by rw [henc_sz, Nat.sub_zero]; exact Nat.lt_succ_of_le hrows_le)
  have hempty : data.extract 0 0 = .empty := by
    apply ByteArray.ext
    apply Array.ext
    · change (data.extract 0 0).size = 0; rw [ByteArray.size_extract]; simp
    · intro i h1 _; change i < (data.extract 0 0).size at h1; rw [ByteArray.size_extract] at h1; omega
  rw [Nat.zero_mul, Nat.zero_mul, hempty, hmul, ba_extract_zero_size] at h
  exact h

/-! ## 5. FlateDecode (ISO 32000-2, 7.4.4.1; RFC 1950) -/

/-- spec 070 FR5, FR22: `flate` inverts any zlib stream valid under spec 062 within the output limit
and consumes all of its bytes. -/
theorem flate_encode (data : ByteArray) (bits : List Bool) (limits : Limits)
    (hcomp : Compression.Zlib.Compresses .standard [] data bits)
    (hlim : data.size ≤ limits.data) :
    flate (Compression.pack bits) limits = .ok (data, (Compression.pack bits).size) := by
  have hdec : Compression.Zlib.decode (Compression.pack bits) {} .standard [] =
      ⟨data, (Compression.pack bits).size, .done⟩ :=
    Compression.Zlib.compressed_streams_decode hcomp
  have ob := Compression.Zlib.zlib_obeys { output := some limits.data } .standard []
  have hno : ∀ l, (Compression.Zlib.decode (Compression.pack bits) { output := some limits.data } .standard []).ended ≠ .limit l := by
    intro l hl
    cases l with
    | output =>
      have ⟨hsz, hlt⟩ := ob.output hl
      rw [hdec] at hlt
      have heq_sz : limits.data = (Compression.Zlib.decode (Compression.pack bits) { output := some limits.data } .standard []).output.size :=
        Option.some.inj hsz
      change (Compression.Zlib.decode (Compression.pack bits) { output := some limits.data } .standard []).output.size < data.size at hlt
      omega
    | ratio =>
      have ⟨_, hnone, _, _⟩ := ob.ratio hl
      cases hnone
    | window =>
      have ⟨_, hnone, _⟩ := ob.window.1 hl
      cases hnone
  have heq : Compression.Zlib.decode (Compression.pack bits) { output := some limits.data } .standard [] =
      ⟨data, (Compression.pack bits).size, .done⟩ :=
    (ob.same hno).symm.trans hdec
  unfold flate
  rw [heq]

/-! ## 6. Shared MSB-first bit writer (`Encode.Bits`) -/

/-- Big-endian bit list of length `width` for `value` (MSB first). -/
def bitsBE (width value : Nat) : List Bool :=
  (List.range width).reverse.map fun i => value.testBit i

private theorem bitsBE_length (width value : Nat) : (bitsBE width value).length = width := by
  simp [bitsBE]

private theorem bitsBE_getD (width value i : Nat) (h : i < width) :
    (bitsBE width value).getD i false = value.testBit (width - 1 - i) := by
  unfold bitsBE
  have hlen : (List.range width).reverse.length = width := by simp
  rw [List.getD_eq_getElem?_getD, List.getElem?_map,
      getElem?_pos (List.range width).reverse i (by omega),
      List.getElem_reverse (by simp; omega), List.getElem_range]
  simp only [List.length_range, Option.map_some, Option.getD_some]

private theorem bitsBE_zero (value : Nat) : bitsBE 0 value = [] := rfl

private theorem bitsBE_append_bits (w1 w2 v1 v2 : Nat) (hv2 : v2 < 2 ^ w2) :
    bitsBE (w1 + w2) (v1 <<< w2 ||| v2) = bitsBE w1 v1 ++ bitsBE w2 v2 := by
  apply List.ext_getElem
  · simp [bitsBE_length]
  · intro i h1 h2
    rw [bitsBE_length] at h1
    have gl : (bitsBE (w1 + w2) (v1 <<< w2 ||| v2))[i]'(by rw [bitsBE_length]; exact h1) =
        (v1 <<< w2 ||| v2).testBit (w1 + w2 - 1 - i) := by
      have hgd := bitsBE_getD (w1 + w2) (v1 <<< w2 ||| v2) i h1
      rw [List.getD_eq_getElem?_getD, getElem?_pos (bitsBE (w1 + w2) (v1 <<< w2 ||| v2)) i (by rw [bitsBE_length]; exact h1), Option.getD_some] at hgd
      exact hgd
    rw [gl]
    by_cases hi : i < w1
    · have gr : (bitsBE w1 v1 ++ bitsBE w2 v2)[i]'h2 = v1.testBit (w1 - 1 - i) := by
        rw [List.getElem_append_left (by rw [bitsBE_length]; exact hi)]
        have hgd := bitsBE_getD w1 v1 i hi
        rw [List.getD_eq_getElem?_getD, getElem?_pos (bitsBE w1 v1) i (by rw [bitsBE_length]; exact hi), Option.getD_some] at hgd
        exact hgd
      rw [gr, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hge : w2 ≤ w1 + w2 - 1 - i := by omega
      have hv2_zero : v2.testBit (w1 + w2 - 1 - i) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv2 (Nat.pow_le_pow_right (by decide) hge))
      rw [hv2_zero, Bool.or_false, decide_eq_true hge, Bool.true_and]
      congr 1; omega
    · have hj : i - w1 < w2 := by omega
      have gr : (bitsBE w1 v1 ++ bitsBE w2 v2)[i]'h2 = v2.testBit (w2 - 1 - (i - w1)) := by
        rw [List.getElem_append_right (by rw [bitsBE_length]; omega)]
        have hlen : (bitsBE w1 v1).length = w1 := bitsBE_length w1 v1
        have hgd := bitsBE_getD w2 v2 (i - w1) hj
        rw [List.getD_eq_getElem?_getD, getElem?_pos (bitsBE w2 v2) (i - w1) (by rw [bitsBE_length]; exact hj), Option.getD_some] at hgd
        simpa [hlen] using hgd
      rw [gr, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hlt : ¬(w2 ≤ w1 + w2 - 1 - i) := by omega
      rw [decide_eq_false hlt, Bool.false_and, Bool.false_or]
      congr 1; omega

/-- The `i`-th bit of `data`, counting MSB-first inside each byte. -/
def bitBE (data : ByteArray) (i : Nat) : Bool :=
  data[i / 8]!.toNat.testBit (7 - i % 8)

private theorem bitBE_append_left (a b : ByteArray) (i : Nat) (h : i < 8 * a.size) :
    bitBE (a ++ b) i = bitBE a i := by
  unfold bitBE
  rw [ba_getElem!_append_left (by omega)]

private theorem bitBE_push_lt (a : ByteArray) (x : UInt8) (i : Nat) (h : i < 8 * a.size) :
    bitBE (a.push x) i = bitBE a i := by
  unfold bitBE
  rw [ba_getElem!_push_lt (by omega)]

private theorem bitBE_push_byte (a : ByteArray) (x : UInt8) (j : Nat) (hj : j < 8) :
    bitBE (a.push x) (8 * a.size + j) = x.toNat.testBit (7 - j) := by
  unfold bitBE
  have hd : (8 * a.size + j) / 8 = a.size := by omega
  have hm : (8 * a.size + j) % 8 = j := by omega
  rw [hd, hm, ba_getElem!_push_eq]

/-- Invariant relating `Encode.Bits` to the MSB-first bit stream `bs` written so far. -/
structure BitsHolds (b : Encode.Bits) (bs : List Bool) : Prop where
  count_lt : b.count < 8
  value_lt : b.value < 2 ^ b.count
  len_eq : 8 * b.output.size + b.count = bs.length
  bits_eq : ∀ i, i < bs.length → bitBE b.all i = bs.getD i false

private theorem bitsHolds_empty : BitsHolds {} [] where
  count_lt := by decide
  value_lt := by decide
  len_eq := by simp
  bits_eq := fun _ h => absurd h (Nat.not_lt_zero _)

private theorem bits_whole_spec (count value : Nat) (out : ByteArray) (fuel : Nat)
    (hv : value < 2 ^ count) (hf : count ≤ fuel) (pre : List Bool)
    (hpre_len : 8 * out.size = pre.length)
    (hpre_bits : ∀ i, i < pre.length → bitBE out i = pre.getD i false) :
    BitsHolds (Encode.Bits.add.whole count value out fuel) (pre ++ bitsBE count value) := by
  induction fuel generalizing count value out pre with
  | zero =>
    have hc0 : count = 0 := by omega
    subst hc0
    have hv0 : value = 0 := by simp at hv; exact hv
    subst hv0
    refine ⟨Nat.succ_pos 7, Nat.succ_pos 0, by rw [Encode.Bits.add.whole]; simp [hpre_len, bitsBE_zero], ?_⟩
    intro i hi
    rw [bitsBE_zero, List.append_nil] at hi ⊢
    change bitBE (if (0 : Nat) = 0 then out else _) i = _
    rw [ite_eq_left rfl]
    exact hpre_bits i hi
  | succ fuel ih =>
    unfold Encode.Bits.add.whole
    by_cases hlt : count < 8
    · rw [ite_eq_left hlt]
      refine ⟨hlt, hv, by simp [hpre_len, bitsBE_length], ?_⟩
      intro i hi
      rw [List.length_append, bitsBE_length] at hi
      unfold Encode.Bits.all
      dsimp only
      by_cases hc0 : count = 0
      · subst hc0
        rw [ite_eq_left rfl]
        have hip : i < pre.length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hip, ← List.getD_eq_getElem?_getD]
        exact hpre_bits i hip
      · rw [ite_eq_right hc0]
        by_cases hip : i < pre.length
        · rw [bitBE_push_lt _ _ _ (by omega),
              List.getD_eq_getElem?_getD, List.getElem?_append_left hip, ← List.getD_eq_getElem?_getD]
          exact hpre_bits i hip
        · let j := i - pre.length
          have hj : j < count := by omega
          have hi_eq : i = 8 * out.size + j := by omega
          rw [hi_eq, bitBE_push_byte _ _ _ (by omega)]
          have hval_byte : (value <<< (8 - count)).toUInt8.toNat = value * 2 ^ (8 - count) := by
            rw [Nat.shiftLeft_eq]
            apply Nat.mod_eq_of_lt
            have hmul : value * 2 ^ (8 - count) < 2 ^ count * 2 ^ (8 - count) :=
              Nat.mul_lt_mul_of_pos_right hv (Nat.pow_pos (by decide))
            rw [← Nat.pow_add, show count + (8 - count) = 8 by omega] at hmul
            exact hmul
          rw [hval_byte, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft,
              decide_eq_true (by omega : 8 - count ≤ 7 - j), Bool.true_and,
              show 7 - j - (8 - count) = count - 1 - j by omega]
          rw [List.getD_eq_getElem?_getD,
              show 8 * out.size + j = pre.length + j by omega,
              List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left,
              ← List.getD_eq_getElem?_getD, bitsBE_getD count value j hj]
    · rw [ite_eq_right hlt]
      have hge8 : 8 ≤ count := by omega
      let rem := count - 8
      let byte := (value >>> rem).toUInt8
      have hbyte_val : value >>> rem < 2 ^ 8 := by
        rw [Nat.shiftRight_eq_div_pow]
        have : value < 2 ^ 8 * 2 ^ rem := by
          rw [← Nat.pow_add, show 8 + rem = count by omega]; exact hv
        exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hbyte_nat : byte.toNat = value >>> rem := Nat.mod_eq_of_lt hbyte_val
      have hsplit : bitsBE count value = bitsBE 8 byte.toNat ++ bitsBE rem (value % 2 ^ rem) := by
        have hv_eq : value = (value >>> rem) <<< rem ||| (value % 2 ^ rem) := by
          apply Nat.eq_of_testBit_eq
          intro k
          rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
          by_cases hk : rem ≤ k
          · have h1 : decide (rem ≤ k) = true := decide_eq_true hk
            have h2 : decide (k < rem) = false := decide_eq_false (by omega)
            rw [h1, h2, Bool.true_and, Bool.false_and, Bool.or_false, Nat.testBit_shiftRight,
                show rem + (k - rem) = k by omega]
          · have h1 : decide (rem ≤ k) = false := decide_eq_false hk
            have h2 : decide (k < rem) = true := decide_eq_true (by omega)
            rw [h1, h2, Bool.false_and, Bool.false_or, Bool.true_and]
        have h_eq := congrArg (bitsBE (8 + rem)) hv_eq
        rw [show count = 8 + rem by omega, h_eq,
            bitsBE_append_bits 8 rem (value >>> rem) (value % 2 ^ rem) (Nat.mod_lt _ (Nat.pow_pos (by decide))),
            ← hbyte_nat]
      have hpre'_bits : ∀ i, i < (pre ++ bitsBE 8 byte.toNat).length →
          bitBE (out.push byte) i = (pre ++ bitsBE 8 byte.toNat).getD i false := by
        intro i hi
        rw [List.length_append, bitsBE_length] at hi
        by_cases hip : i < pre.length
        · rw [bitBE_push_lt _ _ _ (by omega), List.getD_eq_getElem?_getD,
              List.getElem?_append_left hip, ← List.getD_eq_getElem?_getD]
          exact hpre_bits i hip
        · let j := i - pre.length
          have hj : j < 8 := by omega
          rw [show i = 8 * out.size + j by omega, bitBE_push_byte _ _ _ hj,
              List.getD_eq_getElem?_getD, show 8 * out.size + j = pre.length + j by omega,
              List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left,
              ← List.getD_eq_getElem?_getD, bitsBE_getD 8 byte.toNat j hj]
      have hrec := ih rem (value % 2 ^ rem) (out.push byte)
        (Nat.mod_lt _ (Nat.pow_pos (by decide))) (by omega)
        (pre ++ bitsBE 8 byte.toNat)
        (by rw [ByteArray.size_push, List.length_append, bitsBE_length]; omega)
        hpre'_bits
      rwa [List.append_assoc, ← hsplit] at hrec

private theorem bitsHolds_add {b : Encode.Bits} {bs : List Bool} {width code : Nat}
    (h : BitsHolds b bs) (hc : code < 2 ^ width) :
    BitsHolds (b.add width code) (bs ++ bitsBE width code) := by
  let pre := bs.take (8 * b.output.size)
  let tail := bs.drop (8 * b.output.size)
  have hpre_len : 8 * b.output.size = pre.length := by
    dsimp [pre]; rw [List.length_take]; have := h.len_eq; omega
  have htail_len : tail.length = b.count := by
    dsimp [tail]; rw [List.length_drop]; have := h.len_eq; omega
  have htail_eq : tail = bitsBE b.count b.value := by
    apply List.ext_getElem
    · rw [htail_len, bitsBE_length]
    · intro j hj1 hj2
      rw [htail_len] at hj1
      have hidx : 8 * b.output.size + j < bs.length := by have := h.len_eq; omega
      have hbit := h.bits_eq (8 * b.output.size + j) hidx
      have hbc : b.count ≠ 0 := by omega
      unfold Encode.Bits.all at hbit
      rw [ite_eq_right hbc, bitBE_push_byte _ _ _ (by have := h.count_lt; omega)] at hbit
      have hval_byte : (b.value <<< (8 - b.count)).toUInt8.toNat = b.value * 2 ^ (8 - b.count) := by
        rw [Nat.shiftLeft_eq]
        apply Nat.mod_eq_of_lt
        have hmul : b.value * 2 ^ (8 - b.count) < 2 ^ b.count * 2 ^ (8 - b.count) :=
          Nat.mul_lt_mul_of_pos_right h.value_lt (Nat.pow_pos (by decide))
        rw [← Nat.pow_add, show b.count + (8 - b.count) = 8 by have := h.count_lt; omega] at hmul
        exact hmul
      rw [hval_byte, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft,
          decide_eq_true (by have := h.count_lt; omega : 8 - b.count ≤ 7 - j), Bool.true_and,
          show 7 - j - (8 - b.count) = b.count - 1 - j by have := h.count_lt; omega] at hbit
      have hL : tail[j]'(by omega) = bs.getD (8 * b.output.size + j) false := by
        rw [List.getD_eq_getElem?_getD, getElem?_pos bs _ hidx, Option.getD_some]
        exact List.getElem_drop
      have hR : (bitsBE b.count b.value)[j]'hj2 = b.value.testBit (b.count - 1 - j) := by
        have hgd := bitsBE_getD b.count b.value j hj1
        rw [List.getD_eq_getElem?_getD, getElem?_pos (bitsBE b.count b.value) j hj2, Option.getD_some] at hgd
        exact hgd
      rw [hL, hR, ← hbit]
  have hpre_bits : ∀ i, i < pre.length → bitBE b.output i = pre.getD i false := by
    intro i hi
    have hip : i < bs.length := by have := h.len_eq; omega
    have hbit := h.bits_eq i hip
    have hleft : bitBE b.all i = bitBE b.output i := by
      unfold Encode.Bits.all
      by_cases hc0 : b.count = 0
      · rw [ite_eq_left hc0]
      · rw [ite_eq_right hc0, bitBE_push_lt _ _ _ (by omega)]
    rw [← hleft, hbit, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    dsimp [pre]
    rw [List.getElem?_take_of_lt (by omega)]
  have hv' : (b.value <<< width ||| code) < 2 ^ (b.count + width) := by
    apply Nat.or_lt_two_pow
    · rw [Nat.shiftLeft_eq, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right h.value_lt (Nat.pow_pos (by decide))
    · exact Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))
  have hres := bits_whole_spec (b.count + width) (b.value <<< width ||| code) b.output (b.count + width)
    hv' (Nat.le_refl _) pre hpre_len hpre_bits
  rwa [bitsBE_append_bits b.count width b.value code hc, ← List.append_assoc, ← htail_eq, List.take_append_drop] at hres

/-- Reading `count` MSB-first bits from `data` starting at `pre.length` recovers `value` when `data` holds `pre ++ bitsBE count value`. -/
private theorem bitsAt_of_bitBE {data : ByteArray} {bs : List Bool} {pos count value : Nat}
    (hbits : ∀ i, i < bs.length → bitBE data i = bs.getD i false)
    (hlen : bs.length ≤ 8 * data.size)
    (hpos : pos + count ≤ bs.length)
    (hcount : count ≤ 16)
    (hval : value < 2 ^ count)
    (hmatch : ∀ j, j < count → bs.getD (pos + j) false = value.testBit (count - 1 - j)) :
    Lzw.bitsAt data pos count = some value := by
  unfold Lzw.bitsAt
  rw [ite_eq_left (by omega)]
  dsimp only
  congr 1
  let first := pos / 8
  let all := (data[first]!.toNat <<< 16) ||| ((data[first + 1]?.getD 0).toNat <<< 8) ||| (data[first + 2]?.getD 0).toNat
  have hbyte (k : Nat) (hk : k < 3) :
      ((data[first + k]?.getD 0).toNat).testBit = fun t => if t < 8 then bitBE data (8 * (first + k) + (7 - t)) else false := by
    funext t
    by_cases ht : t < 8
    · rw [ite_eq_left ht]
      unfold bitBE
      have hd : (8 * (first + k) + (7 - t)) / 8 = first + k := by omega
      have hm : (8 * (first + k) + (7 - t)) % 8 = 7 - t := by omega
      rw [hd, hm, show 7 - (7 - t) = t by omega]
      by_cases hi : first + k < data.size
      · rw [getElem?_pos data (first + k) hi, Option.getD_some, getElem!_pos data (first + k) hi]
      · rw [getElem?_neg data (first + k) hi, Option.getD_none, getElem!_neg data (first + k) hi]; rfl
    · rw [ite_eq_right ht]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (data[first + k]?.getD 0).toNat_lt
        (Nat.pow_le_pow_right (by decide) (by omega)))
  have hfirst_eq : data[first]! = data[first]?.getD 0 := by
    by_cases hi : first < data.size
    · rw [getElem?_pos data first hi, Option.getD_some, getElem!_pos data first hi]
    · rw [getElem?_neg data first hi, Option.getD_none, getElem!_neg data first hi]; rfl
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_mod_two_pow]
  by_cases ht : t < count
  · rw [decide_eq_true ht, Bool.true_and, Nat.testBit_shiftRight]
    have hidx : 24 - pos % 8 - count + t = 23 - (pos % 8 + (count - 1 - t)) := by omega
    rw [hidx]
    let j := count - 1 - t
    have hj : j < count := by omega
    have hpos_j : pos + j = 8 * first + (pos % 8 + j) := by dsimp [first]; omega
    have hm_lt : pos % 8 + j < 24 := by omega
    have hbit_eq : all.testBit (23 - (pos % 8 + j)) = bitBE data (pos + j) := by
      dsimp [all]
      rw [hfirst_eq, Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
      by_cases c0 : pos % 8 + j < 8
      · have s16 : 16 ≤ 23 - (pos % 8 + j) := by omega
        have s8 : 8 ≤ 23 - (pos % 8 + j) := by omega
        rw [decide_eq_true s16, Bool.true_and,
            show ((data[first + 1]?.getD 0).toNat).testBit (23 - (pos % 8 + j) - 8) = false by
              rw [hbyte 1 (by decide)]; exact ite_eq_right (by omega),
            show ((data[first + 2]?.getD 0).toNat).testBit (23 - (pos % 8 + j)) = false by
              rw [hbyte 2 (by decide)]; exact ite_eq_right (by omega),
            Bool.and_false, Bool.or_false, Bool.or_false,
            show (data[first]?.getD 0).toNat.testBit (23 - (pos % 8 + j) - 16) =
              bitBE data (8 * (first + 0) + (7 - (23 - (pos % 8 + j) - 16))) by
              have := congrFun (hbyte 0 (by decide)) (23 - (pos % 8 + j) - 16)
              simpa [show 23 - (pos % 8 + j) - 16 < 8 by omega] using this]
        congr 1; omega
      · by_cases c1 : pos % 8 + j < 16
        · have ns16 : ¬(16 ≤ 23 - (pos % 8 + j)) := by omega
          have s8 : 8 ≤ 23 - (pos % 8 + j) := by omega
          rw [decide_eq_false ns16, Bool.false_and, Bool.false_or, decide_eq_true s8, Bool.true_and,
              show ((data[first + 2]?.getD 0).toNat).testBit (23 - (pos % 8 + j)) = false by
                rw [hbyte 2 (by decide)]; exact ite_eq_right (by omega),
              Bool.or_false,
              show (data[first + 1]?.getD 0).toNat.testBit (23 - (pos % 8 + j) - 8) =
                bitBE data (8 * (first + 1) + (7 - (23 - (pos % 8 + j) - 8))) by
                have := congrFun (hbyte 1 (by decide)) (23 - (pos % 8 + j) - 8)
                simpa [show 23 - (pos % 8 + j) - 8 < 8 by omega] using this]
          congr 1; omega
        · have ns16 : ¬(16 ≤ 23 - (pos % 8 + j)) := by omega
          have ns8 : ¬(8 ≤ 23 - (pos % 8 + j)) := by omega
          rw [decide_eq_false ns16, Bool.false_and, Bool.false_or, decide_eq_false ns8, Bool.false_and, Bool.false_or,
              show (data[first + 2]?.getD 0).toNat.testBit (23 - (pos % 8 + j)) =
                bitBE data (8 * (first + 2) + (7 - (23 - (pos % 8 + j)))) by
                have := congrFun (hbyte 2 (by decide)) (23 - (pos % 8 + j))
                simpa [show 23 - (pos % 8 + j) < 8 by omega] using this]
          congr 1; omega
    rw [hbit_eq, hbits (pos + j) (by omega), hmatch j hj]
    congr 1; omega
  · rw [decide_eq_false ht, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hval (Nat.pow_le_pow_right (by decide) (by omega)))).symm

/-! ## 4b. TIFF predictor (ISO 32000-2, 7.4.4.4, predictor 2) -/

private theorem bitsHolds_foldl_same (bits : Nat) (values : List Nat) (b : Encode.Bits) (bs : List Bool)
    (hb : BitsHolds b bs) (hvals : ∀ v ∈ values, v < 2 ^ bits) :
    BitsHolds (values.foldl (fun all v => all.add bits v) b) (bs ++ values.flatMap (bitsBE bits)) := by
  induction values generalizing b bs with
  | nil => simp [hb]
  | cons v rest ih =>
    simp only [List.foldl_cons, List.flatMap_cons, ← List.append_assoc]
    exact ih (b.add bits v) (bs ++ bitsBE bits v)
      (bitsHolds_add hb (hvals v (by simp)))
      (fun x hx => hvals x (by simp [hx]))

private theorem bits_all_size {b : Encode.Bits} {bs : List Bool} (h : BitsHolds b bs) :
    b.all.size = (bs.length + 7) / 8 := by
  unfold Encode.Bits.all
  by_cases hc0 : b.count = 0
  · rw [ite_eq_left hc0]; have := h.len_eq; omega
  · rw [ite_eq_right hc0, ByteArray.size_push]; have := h.len_eq; have := h.count_lt; omega

private theorem component_lt (data : ByteArray) (row bit count : Nat) (hc : count ≤ 16) :
    Predictor.component data row bit count < 2 ^ count := by
  unfold Predictor.component
  by_cases h16 : count = 16
  · subst h16
    rw [ite_eq_left rfl]
    have h1 := (data[row + bit / 8]?.getD 0).toNat_lt
    have h2 := (data[row + bit / 8 + 1]?.getD 0).toNat_lt
    show 256 * _ + _ < 65536
    omega
  · rw [ite_eq_right h16]
    exact Nat.mod_lt _ (Nat.pow_pos (by decide))

private theorem component_of_bitBE (_data : ByteArray) (pre rowBuf suf : ByteArray)
    (bs : List Bool) (bits i count : Nat)
    (hbits : bits ∈ [1, 2, 4, 8, 16])
    (hrow_sz : rowBuf.size = (count * bits + 7) / 8)
    (hbs_len : bs.length = count * bits)
    (hrow_bits : ∀ j, j < bs.length → bitBE rowBuf j = bs.getD j false)
    (hi : i < count) (val : Nat) (hval : val < 2 ^ bits)
    (hmatch : ∀ j, j < bits → bs.getD (i * bits + j) false = val.testBit (bits - 1 - j)) :
    Predictor.component (pre ++ rowBuf ++ suf) pre.size (i * bits) bits = val := by
  have hbyte_get (k : Nat) (hk : k < rowBuf.size) :
      ((pre ++ rowBuf ++ suf)[pre.size + k]?.getD 0) = rowBuf[k]! := by
    rw [ba_getElem?_append_left (by rw [ByteArray.size_append]; omega),
        ba_getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left,
        getElem?_pos rowBuf k hk, Option.getD_some, getElem!_pos rowBuf k hk]
  have hbit_at (j : Nat) (hj : j < bits) :
      bitBE rowBuf (i * bits + j) = val.testBit (bits - 1 - j) := by
    rw [hrow_bits (i * bits + j) (by rw [hbs_len]; have := Nat.mul_le_mul_right bits (by omega : i + 1 ≤ count); rw [Nat.succ_mul] at this; omega)]
    exact hmatch j hj
  unfold Predictor.component
  rcases List.mem_cons.1 hbits with h1 | hrest
  · subst h1
    rw [ite_eq_right (by decide)]
    have hk : i / 8 < rowBuf.size := by rw [hrow_sz]; omega
    rw [show i * 1 = i by omega, hbyte_get (i / 8) hk]
    apply Nat.eq_of_testBit_eq; intro t
    rw [Nat.testBit_mod_two_pow]
    by_cases ht : t = 0
    · subst ht
      have hbt := hbit_at 0 (by decide)
      unfold bitBE at hbt
      rw [show (decide (0 < 1)) = true by decide, Bool.true_and, Nat.testBit_shiftRight]
      rw [show i * 1 + 0 = i by omega] at hbt
      rw [show (8 - i % 8 - 1 + 0) = 7 - i % 8 by omega]
      exact hbt
    · rw [show decide (t < 1) = false by simp [show ¬(t < 1) by omega], Bool.false_and]
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hval (Nat.pow_le_pow_right (by decide) (by omega)))).symm
  rcases List.mem_cons.1 hrest with h2 | hrest
  · subst h2
    rw [ite_eq_right (by decide)]
    have hk : (i * 2) / 8 < rowBuf.size := by rw [hrow_sz]; omega
    rw [hbyte_get ((i * 2) / 8) hk]
    apply Nat.eq_of_testBit_eq; intro t
    rw [Nat.testBit_mod_two_pow]
    by_cases ht : t < 2
    · have hbt := hbit_at (1 - t) (by omega)
      unfold bitBE at hbt
      have hd : (i * 2 + (1 - t)) / 8 = (i * 2) / 8 := by omega
      have hm : (i * 2 + (1 - t)) % 8 = (i * 2) % 8 + (1 - t) := by omega
      rw [hd, hm] at hbt
      rw [decide_eq_true ht, Bool.true_and, Nat.testBit_shiftRight,
          show 8 - (i * 2) % 8 - 2 + t = 7 - ((i * 2) % 8 + (1 - t)) by omega,
          hbt, show 2 - 1 - (1 - t) = t by omega]
    · rw [decide_eq_false ht, Bool.false_and]
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hval (Nat.pow_le_pow_right (by decide) (by omega)))).symm
  rcases List.mem_cons.1 hrest with h4 | hrest
  · subst h4
    rw [ite_eq_right (by decide)]
    have hk : (i * 4) / 8 < rowBuf.size := by rw [hrow_sz]; omega
    rw [hbyte_get ((i * 4) / 8) hk]
    apply Nat.eq_of_testBit_eq; intro t
    rw [Nat.testBit_mod_two_pow]
    by_cases ht : t < 4
    · have hbt := hbit_at (3 - t) (by omega)
      unfold bitBE at hbt
      have hd : (i * 4 + (3 - t)) / 8 = (i * 4) / 8 := by omega
      have hm : (i * 4 + (3 - t)) % 8 = (i * 4) % 8 + (3 - t) := by omega
      rw [hd, hm] at hbt
      rw [decide_eq_true ht, Bool.true_and, Nat.testBit_shiftRight,
          show 8 - (i * 4) % 8 - 4 + t = 7 - ((i * 4) % 8 + (3 - t)) by omega,
          hbt, show 4 - 1 - (3 - t) = t by omega]
    · rw [decide_eq_false ht, Bool.false_and]
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hval (Nat.pow_le_pow_right (by decide) (by omega)))).symm
  rcases List.mem_cons.1 hrest with h8 | hrest
  · subst h8
    rw [ite_eq_right (by decide)]
    have hk : (i * 8) / 8 < rowBuf.size := by rw [hrow_sz]; omega
    rw [hbyte_get ((i * 8) / 8) hk]
    apply Nat.eq_of_testBit_eq; intro t
    rw [Nat.testBit_mod_two_pow]
    by_cases ht : t < 8
    · have hbt := hbit_at (7 - t) (by omega)
      unfold bitBE at hbt
      have hd : (i * 8 + (7 - t)) / 8 = (i * 8) / 8 := by omega
      have hm : (i * 8 + (7 - t)) % 8 = 7 - t := by omega
      rw [hd, hm, show 7 - (7 - t) = t by omega] at hbt
      rw [decide_eq_true ht, Bool.true_and, Nat.testBit_shiftRight,
          show 8 - (i * 8) % 8 - 8 + t = t by omega, hbt]
    · rw [decide_eq_false ht, Bool.false_and]
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hval (Nat.pow_le_pow_right (by decide) (by omega)))).symm
  · have h16 : bits = 16 := by simpa using hrest
    subst h16
    rw [ite_eq_left rfl]
    have hk0 : (i * 16) / 8 < rowBuf.size := by rw [hrow_sz]; omega
    have hk1 : (i * 16) / 8 + 1 < rowBuf.size := by rw [hrow_sz]; omega
    rw [hbyte_get ((i * 16) / 8) hk0,
        show pre.size + (i * 16) / 8 + 1 = pre.size + ((i * 16) / 8 + 1) by omega,
        hbyte_get ((i * 16) / 8 + 1) hk1]
    apply Nat.eq_of_testBit_eq; intro t
    by_cases ht : t < 8
    · have hbt := hbit_at (15 - t) (by omega)
      unfold bitBE at hbt
      have hd : (i * 16 + (15 - t)) / 8 = (i * 16) / 8 + 1 := by omega
      have hm : (i * 16 + (15 - t)) % 8 = 7 - t := by omega
      rw [hd, hm, show 7 - (7 - t) = t by omega, show 16 - 1 - (15 - t) = t by omega] at hbt
      have hhi : (256 * rowBuf[(i * 16) / 8]!.toNat + rowBuf[(i * 16) / 8 + 1]!.toNat).testBit t =
          rowBuf[(i * 16) / 8 + 1]!.toNat.testBit t := by
        rw [show 256 * rowBuf[(i * 16) / 8]!.toNat + rowBuf[(i * 16) / 8 + 1]!.toNat =
              2 ^ 8 * rowBuf[(i * 16) / 8]!.toNat + rowBuf[(i * 16) / 8 + 1]!.toNat by rfl,
            Nat.testBit_two_pow_mul_add _ rowBuf[(i * 16) / 8 + 1]!.toNat_lt, ite_eq_left ht]
      rw [hhi, hbt]
    · by_cases ht16 : t < 16
      · have hbt := hbit_at (15 - t) (by omega)
        unfold bitBE at hbt
        have hd : (i * 16 + (15 - t)) / 8 = (i * 16) / 8 := by omega
        have hm : (i * 16 + (15 - t)) % 8 = 15 - t := by omega
        rw [hd, hm, show 7 - (15 - t) = t - 8 by omega, show 16 - 1 - (15 - t) = t by omega] at hbt
        have hhi : (256 * rowBuf[(i * 16) / 8]!.toNat + rowBuf[(i * 16) / 8 + 1]!.toNat).testBit t =
            rowBuf[(i * 16) / 8]!.toNat.testBit (t - 8) := by
          rw [show 256 * rowBuf[(i * 16) / 8]!.toNat + rowBuf[(i * 16) / 8 + 1]!.toNat =
                2 ^ 8 * rowBuf[(i * 16) / 8]!.toNat + rowBuf[(i * 16) / 8 + 1]!.toNat by rfl,
              Nat.testBit_two_pow_mul_add _ rowBuf[(i * 16) / 8 + 1]!.toNat_lt, ite_eq_right ht]
        rw [hhi, hbt]
      · have hlo : 256 * rowBuf[(i * 16) / 8]!.toNat + rowBuf[(i * 16) / 8 + 1]!.toNat < 2 ^ t := by
          have h1 : rowBuf[(i * 16) / 8]!.toNat < 256 := rowBuf[(i * 16) / 8]!.toNat_lt
          have h2 : rowBuf[(i * 16) / 8 + 1]!.toNat < 256 := rowBuf[(i * 16) / 8 + 1]!.toNat_lt
          have h16_lt : 256 * rowBuf[(i * 16) / 8]!.toNat + rowBuf[(i * 16) / 8 + 1]!.toNat < 2 ^ 16 := by
            show _ < 65536; omega
          exact Nat.lt_of_lt_of_le h16_lt (Nat.pow_le_pow_right (by decide) (by omega))
        rw [Nat.testBit_lt_two_pow hlo, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hval (Nat.pow_le_pow_right (by decide) (by omega)))]

private theorem flatMap_bitsBE_getD (bits : Nat) (values : List Nat) (i j : Nat)
    (hi : i < values.length) (hj : j < bits) :
    (values.flatMap (bitsBE bits)).getD (i * bits + j) false = (values[i]'hi).testBit (bits - 1 - j) := by
  induction values generalizing i with
  | nil => cases hi
  | cons v rest ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      rw [Nat.zero_mul, Nat.zero_add, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by rw [bitsBE_length]; exact hj), ← List.getD_eq_getElem?_getD,
          bitsBE_getD bits v j hj]
      rfl
    | succ i =>
      rw [Nat.succ_mul, show i * bits + bits + j = bits + (i * bits + j) by omega,
          List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by rw [bitsBE_length]; exact Nat.le_add_right ..),
          bitsBE_length, Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
      exact ih i (Nat.lt_of_succ_lt_succ hi)

private theorem flatMap_bitsBE_length (bits : Nat) (values : List Nat) :
    (values.flatMap (bitsBE bits)).length = values.length * bits := by
  induction values with
  | nil => simp
  | cons _ rest ih => simp [List.flatMap_cons, bitsBE_length, ih, Nat.succ_mul]; omega

/-- `Predictor.tiffRow` packs the reconstructed component sequence MSB-first via `Encode.Bits`. -/
private theorem tiffRow_eq_bits (layout : Predictor.Layout) (data : ByteArray) (row : Nat)
    (hbits : layout.bitsPerComponent ∈ [1, 2, 4, 8, 16])
    (hcolors : 0 < layout.colors) :
    ∀ (count at' : Nat) (last : List Nat) (byte : Nat) (out : ByteArray),
      last.length = layout.colors →
      (byte < 2 ^ ((at' * layout.bitsPerComponent) % 8)) →
      (layout.bitsPerComponent = 16 → byte = 0) →
      let rec_vals := (List.range count).foldl (init := ([], last)) (fun (acc, lst) k =>
        let v := (Predictor.component data row ((at' + k) * layout.bitsPerComponent) layout.bitsPerComponent + lst.headD 0) % 2 ^ layout.bitsPerComponent
        (acc ++ [v], lst.tail ++ [v])) |>.1
      Predictor.tiffRow layout data row count at' last byte out =
        (rec_vals.foldl (init := ({ count := (at' * layout.bitsPerComponent) % 8, value := byte, output := out } : Encode.Bits))
          fun all v => all.add layout.bitsPerComponent v).all := by
  intro count
  induction count with
  | zero =>
    intro at' last byte out _ _ _
    unfold Predictor.tiffRow Encode.Bits.all
    dsimp only
    rfl
  | succ count ih =>
    intro at' last byte out hlen hbyte h16
    let bits := layout.bitsPerComponent
    have hv_lt : (Predictor.component data row (at' * bits) bits + last.headD 0) % 2 ^ bits < 2 ^ bits :=
      Nat.mod_lt _ (Nat.pow_pos (by decide))
    let v := (Predictor.component data row (at' * bits) bits + last.headD 0) % 2 ^ bits
    let last' := last.tail ++ [v]
    have hlen' : last'.length = layout.colors := by
      dsimp [last']; cases last with
      | nil => simp at hlen; omega
      | cons _ _ => simp at hlen ⊢; exact hlen
    have hfold_shift : ∀ (l : List Nat) (acc : List Nat) (lst : List Nat),
        (l.foldl (init := (acc, lst)) (fun (acc, lst) k =>
          let val := (Predictor.component data row ((at' + 1 + k) * bits) bits + lst.headD 0) % 2 ^ bits
          (acc ++ [val], lst.tail ++ [val]))).1 =
        acc ++ (l.foldl (init := ([], lst)) (fun (acc, lst) k =>
          let val := (Predictor.component data row ((at' + 1 + k) * bits) bits + lst.headD 0) % 2 ^ bits
          (acc ++ [val], lst.tail ++ [val]))).1 := by
      intro l; induction l with
      | nil => intro acc lst; simp
      | cons x xs ihl =>
        intro acc lst
        simp only [List.foldl_cons, List.nil_append]
        have h1 := ihl (acc ++ [(Predictor.component data row ((at' + 1 + x) * bits) bits + lst.headD 0) % 2 ^ bits])
          (lst.tail ++ [(Predictor.component data row ((at' + 1 + x) * bits) bits + lst.headD 0) % 2 ^ bits])
        have h2 := ihl [(Predictor.component data row ((at' + 1 + x) * bits) bits + lst.headD 0) % 2 ^ bits]
          (lst.tail ++ [(Predictor.component data row ((at' + 1 + x) * bits) bits + lst.headD 0) % 2 ^ bits])
        rw [h1, h2]
        simp [List.append_assoc]
    have hvals_eq :
        ((List.range (count + 1)).foldl (init := ([], last)) (fun (acc, lst) k =>
          let val := (Predictor.component data row ((at' + k) * bits) bits + lst.headD 0) % 2 ^ bits
          (acc ++ [val], lst.tail ++ [val]))).1 =
        v :: ((List.range count).foldl (init := ([], last')) (fun (acc, lst) k =>
          let val := (Predictor.component data row ((at' + 1 + k) * bits) bits + lst.headD 0) % 2 ^ bits
          (acc ++ [val], lst.tail ++ [val]))).1 := by
      rw [List.range_succ_eq_map, List.foldl_cons, Nat.add_zero, List.foldl_map]
      rw [show (fun (x : List Nat × List Nat) (k : Nat) =>
            (x.1 ++ [(Predictor.component data row ((at' + k.succ) * bits) bits + x.2.headD 0) % 2 ^ bits],
             x.2.tail ++ [(Predictor.component data row ((at' + k.succ) * bits) bits + x.2.headD 0) % 2 ^ bits])) =
          (fun (acc, lst) k =>
            let val := (Predictor.component data row ((at' + 1 + k) * bits) bits + lst.headD 0) % 2 ^ bits
            (acc ++ [val], lst.tail ++ [val])) by
        funext ⟨acc, lst⟩ k; simp only [show at' + k.succ = at' + 1 + k by omega]]
      exact hfold_shift (List.range count) [v] last'
    dsimp only
    change Predictor.tiffRow layout data row (count + 1) at' last byte out =
      ((((List.range (count + 1)).foldl (init := ([], last)) (fun (acc, lst) k =>
        let val := (Predictor.component data row ((at' + k) * bits) bits + lst.headD 0) % 2 ^ bits
        (acc ++ [val], lst.tail ++ [val]))).1).foldl
          (init := ({ count := (at' * bits) % 8, value := byte, output := out } : Encode.Bits))
          fun all v => all.add bits v).all
    rw [hvals_eq, List.foldl_cons]
    have hbits_mem : bits ∈ [1, 2, 4, 8, 16] := hbits
    have hbits_add : ({ count := (at' * bits) % 8, value := byte, output := out } : Encode.Bits).add bits v =
        if bits = 16 then
          { count := ((at' + 1) * bits) % 8, value := 0, output := (out.push (v / 256).toUInt8).push v.toUInt8 }
        else if (at' + 1) * bits % 8 = 0 then
          { count := 0, value := 0, output := out.push (byte <<< bits ||| v).toUInt8 }
        else
          { count := (at' + 1) * bits % 8, value := byte <<< bits ||| v, output := out } := by
      by_cases h16' : bits = 16
      · rw [ite_eq_left h16']
        have hb0 := h16 h16'
        subst hb0
        have hm0 : (at' * 16) % 8 = 0 := by omega
        have hm1 : ((at' + 1) * 16) % 8 = 0 := by omega
        have hstep1 : Encode.Bits.add.whole 16 v out 16 =
            Encode.Bits.add.whole 8 (v % 2 ^ 8) (out.push (v >>> 8).toUInt8) 15 := by
          rw [Encode.Bits.add.whole, ite_eq_right (by decide)]
        have hstep2 : Encode.Bits.add.whole 8 (v % 2 ^ 8) (out.push (v >>> 8).toUInt8) 15 =
            Encode.Bits.add.whole 0 ((v % 2 ^ 8) % 2 ^ 0) ((out.push (v >>> 8).toUInt8).push ((v % 2 ^ 8) >>> 0).toUInt8) 14 := by
          rw [Encode.Bits.add.whole, ite_eq_right (by decide)]
        have hstep3 : Encode.Bits.add.whole 0 ((v % 2 ^ 8) % 2 ^ 0)
            ((out.push (v >>> 8).toUInt8).push ((v % 2 ^ 8) >>> 0).toUInt8) 14 =
            { count := 0, value := 0, output := (out.push (v >>> 8).toUInt8).push ((v % 2 ^ 8) >>> 0).toUInt8 } := by
          rw [Encode.Bits.add.whole, ite_eq_left (by decide), Nat.pow_zero, Nat.mod_one]
        rw [h16']
        unfold Encode.Bits.add
        dsimp only
        rw [hm0, hm1, Nat.zero_add, Nat.zero_shiftLeft, Nat.zero_or, hstep1, hstep2, hstep3]
        have hhi : (v >>> 8).toUInt8 = (v / 256).toUInt8 := by rw [Nat.shiftRight_eq_div_pow]
        have hlo : ((v % 2 ^ 8) >>> 0).toUInt8 = v.toUInt8 := by
          rw [Nat.shiftRight_zero]; exact u8_eq (by simp)
        rw [hhi, hlo]
      · rw [ite_eq_right h16']
        have hsum_le : (at' * bits) % 8 + bits ≤ 8 := by
          rcases List.mem_cons.1 hbits_mem with h | h
          · rw [h]; omega
          rcases List.mem_cons.1 h with h | h
          · rw [h]; omega
          rcases List.mem_cons.1 h with h | h
          · rw [h]; omega
          rcases List.mem_cons.1 h with h | h
          · rw [h]; omega
          · exact absurd (by simpa using h) h16'
        have hpos_bits : 0 < bits := by
          rcases List.mem_cons.1 hbits_mem with h | h
          · rw [h]; decide
          rcases List.mem_cons.1 h with h | h
          · rw [h]; decide
          rcases List.mem_cons.1 h with h | h
          · rw [h]; decide
          rcases List.mem_cons.1 h with h | h
          · rw [h]; decide
          · exact absurd (by simpa using h) h16'
        have hmod_eq : ((at' + 1) * bits) % 8 = ((at' * bits) % 8 + bits) % 8 := by
          rw [Nat.succ_mul]; omega
        unfold Encode.Bits.add
        dsimp only
        by_cases hsum8 : (at' * bits) % 8 + bits = 8
        · have hm0 : (at' + 1) * bits % 8 = 0 := by omega
          rw [ite_eq_left hm0, hsum8]
          rw [Encode.Bits.add.whole, ite_eq_right (by decide)]
          rw [show (8 - 8 : Nat) = 0 by decide, Nat.shiftRight_zero, Nat.pow_zero, Nat.mod_one]
          rw [Encode.Bits.add.whole, ite_eq_left (by decide)]
        · have hlt8 : (at' * bits) % 8 + bits < 8 := by omega
          have hm_ne : (at' + 1) * bits % 8 ≠ 0 := by omega
          have hm_val : (at' + 1) * bits % 8 = (at' * bits) % 8 + bits := by omega
          rw [ite_eq_right hm_ne, hm_val]
          cases hk : (at' * bits) % 8 + bits with
          | zero => omega
          | succ k => rw [Encode.Bits.add.whole, ite_eq_left (by omega)]
    rw [hbits_add, Predictor.tiffRow]
    change (if bits = 16 then _ else _) = _
    by_cases h16' : bits = 16
    · rw [ite_eq_left h16', ite_eq_left h16']
      have := ih (at' + 1) last' 0 ((out.push (v / 256).toUInt8).push v.toUInt8) hlen'
        (by change 0 < 2 ^ ((at' + 1) * bits % 8); exact Nat.pow_pos (by decide)) (fun _ => rfl)
      change Predictor.tiffRow layout data row count (at' + 1) last' 0 ((out.push (v / 256).toUInt8).push v.toUInt8) =
        ((((List.range count).foldl (init := ([], last')) (fun (acc, lst) k =>
          let val := (Predictor.component data row ((at' + 1 + k) * bits) bits + lst.headD 0) % 2 ^ bits
          (acc ++ [val], lst.tail ++ [val]))).1).foldl
            (init := ({ count := (at' + 1) * bits % 8, value := 0, output := (out.push (v / 256).toUInt8).push v.toUInt8 } : Encode.Bits))
            fun all v => all.add bits v).all at this
      exact this
    · rw [ite_eq_right h16', ite_eq_right h16']
      have hsum_le : (at' * bits) % 8 + bits ≤ 8 := by
        rcases List.mem_cons.1 hbits_mem with h | h
        · rw [h]; omega
        rcases List.mem_cons.1 h with h | h
        · rw [h]; omega
        rcases List.mem_cons.1 h with h | h
        · rw [h]; omega
        rcases List.mem_cons.1 h with h | h
        · rw [h]; omega
        · exact absurd (by simpa using h) h16'
      have hmod_eq : ((at' + 1) * bits) % 8 = ((at' * bits) % 8 + bits) % 8 := by
        rw [Nat.succ_mul]; omega
      by_cases hm0 : (at' + 1) * bits % 8 = 0
      · rw [ite_eq_left hm0, ite_eq_left hm0]
        have := ih (at' + 1) last' 0 (out.push (byte <<< bits ||| v).toUInt8) hlen'
          (by change 0 < 2 ^ ((at' + 1) * bits % 8); exact Nat.pow_pos (by decide)) (fun h => absurd h h16')
        change Predictor.tiffRow layout data row count (at' + 1) last' 0 (out.push (byte <<< bits ||| v).toUInt8) =
          ((((List.range count).foldl (init := ([], last')) (fun (acc, lst) k =>
            let val := (Predictor.component data row ((at' + 1 + k) * bits) bits + lst.headD 0) % 2 ^ bits
            (acc ++ [val], lst.tail ++ [val]))).1).foldl
              (init := ({ count := (at' + 1) * bits % 8, value := 0, output := out.push (byte <<< bits ||| v).toUInt8 } : Encode.Bits))
              fun all v => all.add bits v).all at this
        rwa [hm0] at this
      · rw [ite_eq_right hm0, ite_eq_right hm0]
        have hm_val : (at' + 1) * bits % 8 = (at' * bits) % 8 + bits := by omega
        have hv_new : (byte <<< bits ||| v) < 2 ^ ((at' + 1) * bits % 8) := by
          rw [hm_val]
          exact Nat.or_lt_two_pow
            (by rw [Nat.shiftLeft_eq, Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right hbyte (Nat.pow_pos (by decide)))
            (Nat.lt_of_lt_of_le hv_lt (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..)))
        exact ih (at' + 1) last' (byte <<< bits ||| v) out hlen' hv_new (fun h => absurd h h16')

/-- Clean component-difference round-trip for TIFF predictor. -/
private theorem tiff_diff_undiff (colors bits : Nat) (orig : Nat → Nat)
    (hcolors : 0 < colors) (horig : ∀ i, orig i < 2 ^ bits) :
    ∀ (count at' : Nat) (last : List Nat),
      last.length = colors →
      (∀ j, j < colors → last[j]! = if colors ≤ at' + j then orig (at' + j - colors) else 0) →
      ((List.range count).foldl (init := ([], last)) (fun (acc, lst) k =>
        let i := at' + k
        let diff := if i < colors then orig i else (orig i + 2 ^ bits - orig (i - colors)) % 2 ^ bits
        let v := (diff + lst.headD 0) % 2 ^ bits
        (acc ++ [v], lst.tail ++ [v]))).1 =
      (List.range count).map (fun k => orig (at' + k)) := by
  intro count
  induction count with
  | zero => intro _ _ _ _; rfl
  | succ count ih =>
    intro at' last hlen hlast
    have hhead : last.headD 0 = if colors ≤ at' then orig (at' - colors) else 0 := by
      have h0 := hlast 0 hcolors
      rw [Nat.add_zero] at h0
      cases last with
      | nil => simp at hlen; omega
      | cons x xs => simpa using h0
    have hv_eq : ((if at' < colors then orig at' else (orig at' + 2 ^ bits - orig (at' - colors)) % 2 ^ bits) +
        last.headD 0) % 2 ^ bits = orig at' := by
      rw [hhead]
      by_cases hc : at' < colors
      · rw [ite_eq_left hc, ite_eq_right (by omega), Nat.add_zero]
        exact Nat.mod_eq_of_lt (horig at')
      · rw [ite_eq_right hc, ite_eq_left (by omega)]
        have h1 := horig at'
        have h2 := horig (at' - colors)
        rw [Nat.mod_add_mod]
        have : orig at' + 2 ^ bits - orig (at' - colors) + orig (at' - colors) = orig at' + 2 ^ bits := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt h1]
    have hlen' : (last.tail ++ [orig at']).length = colors := by
      cases last with
      | nil => simp at hlen; omega
      | cons _ xs => simp at hlen ⊢; exact hlen
    have hlast' : ∀ j, j < colors → (last.tail ++ [orig at'])[j]! =
        if colors ≤ (at' + 1) + j then orig ((at' + 1) + j - colors) else 0 := by
      intro j hj
      cases hls : last with
      | nil => simp [hls] at hlen; omega
      | cons x xs =>
        have hxs_len : xs.length = colors - 1 := by simp [hls] at hlen; omega
        by_cases hj_last : j < colors - 1
        · rw [List.tail_cons, getElem!_pos _ j (by rw [List.length_append, hxs_len]; simp; omega),
              List.getElem_append_left (by omega)]
          have h := hlast (j + 1) (by omega)
          rw [hls, getElem!_pos _ (j + 1) (by simp [hxs_len]; omega)] at h
          simpa [show at' + (j + 1) = (at' + 1) + j by omega] using h
        · have hj_eq : j = colors - 1 := by omega
          subst hj_eq
          rw [List.tail_cons, getElem!_pos _ (colors - 1) (by rw [List.length_append, hxs_len]; simp)]
          have hsub : xs.length ≤ colors - 1 := by omega
          rw [List.getElem_append_right hsub]
          simp [show colors - 1 - xs.length = 0 by omega,
                show colors ≤ at' + 1 + (colors - 1) by omega,
                show at' + 1 + (colors - 1) - colors = at' by omega]
    have hfold_shift : ∀ (l : List Nat) (acc : List Nat) (lst : List Nat),
        (l.foldl (init := (acc, lst)) (fun (acc, lst) k =>
          let i := at' + 1 + k
          let diff := if i < colors then orig i else (orig i + 2 ^ bits - orig (i - colors)) % 2 ^ bits
          let v := (diff + lst.headD 0) % 2 ^ bits
          (acc ++ [v], lst.tail ++ [v]))).1 =
        acc ++ (l.foldl (init := ([], lst)) (fun (acc, lst) k =>
          let i := at' + 1 + k
          let diff := if i < colors then orig i else (orig i + 2 ^ bits - orig (i - colors)) % 2 ^ bits
          let v := (diff + lst.headD 0) % 2 ^ bits
          (acc ++ [v], lst.tail ++ [v]))).1 := by
      intro l; induction l with
      | nil => intro acc lst; simp
      | cons x xs ihl =>
        intro acc lst; simp only [List.foldl_cons, List.nil_append]
        have h1 := ihl (acc ++ [((if at' + 1 + x < colors then orig (at' + 1 + x)
            else (orig (at' + 1 + x) + 2 ^ bits - orig (at' + 1 + x - colors)) % 2 ^ bits) + lst.headD 0) % 2 ^ bits])
          (lst.tail ++ [((if at' + 1 + x < colors then orig (at' + 1 + x)
            else (orig (at' + 1 + x) + 2 ^ bits - orig (at' + 1 + x - colors)) % 2 ^ bits) + lst.headD 0) % 2 ^ bits])
        have h2 := ihl [((if at' + 1 + x < colors then orig (at' + 1 + x)
            else (orig (at' + 1 + x) + 2 ^ bits - orig (at' + 1 + x - colors)) % 2 ^ bits) + lst.headD 0) % 2 ^ bits]
          (lst.tail ++ [((if at' + 1 + x < colors then orig (at' + 1 + x)
            else (orig (at' + 1 + x) + 2 ^ bits - orig (at' + 1 + x - colors)) % 2 ^ bits) + lst.headD 0) % 2 ^ bits])
        rw [h1, h2]; simp
    rw [List.range_succ_eq_map, List.foldl_cons, Nat.add_zero, List.foldl_map]
    dsimp only [List.nil_append]
    rw [hv_eq]
    rw [show (fun (x : List Nat × List Nat) (k : Nat) =>
          (x.1 ++ [((if at' + k.succ < colors then orig (at' + k.succ)
            else (orig (at' + k.succ) + 2 ^ bits - orig (at' + k.succ - colors)) % 2 ^ bits) + x.2.headD 0) % 2 ^ bits],
           x.2.tail ++ [((if at' + k.succ < colors then orig (at' + k.succ)
            else (orig (at' + k.succ) + 2 ^ bits - orig (at' + k.succ - colors)) % 2 ^ bits) + x.2.headD 0) % 2 ^ bits])) =
        (fun (acc, lst) k =>
          let i := at' + 1 + k
          let diff := if i < colors then orig i else (orig i + 2 ^ bits - orig (i - colors)) % 2 ^ bits
          let v := (diff + lst.headD 0) % 2 ^ bits
          (acc ++ [v], lst.tail ++ [v])) by
      funext ⟨acc, lst⟩ k; simp only [show at' + k.succ = at' + 1 + k by omega]]
    have hsh := hfold_shift (List.range count) [orig at'] (last.tail ++ [orig at'])
    rw [hsh, ih (at' + 1) (last.tail ++ [orig at']) hlen' hlast', List.singleton_append, List.map_cons]
    refine congrArg (orig at' :: ·) ?_
    rw [List.map_map]
    refine List.map_congr_left ?_
    intro k _
    change orig (at' + 1 + k) = orig (at' + Nat.succ k)
    congr 1; omega

/-- Repacking a row's components with `Encode.Bits` gives the row back when the unused trailing bits are 0. -/
private theorem bits_repack_row (layout : Predictor.Layout) (rowBuf : ByteArray)
    (hbits : layout.bitsPerComponent ∈ [1, 2, 4, 8, 16])
    (_hrow : layout.row ≠ 0)
    (hsz : rowBuf.size = layout.row)
    (hpad : rowBuf[layout.row - 1]!.toNat % 2 ^ (8 * layout.row - layout.columns * layout.colors * layout.bitsPerComponent) = 0) :
    let bits := layout.bitsPerComponent
    let count := layout.columns * layout.colors
    (((List.range count).map fun i => Predictor.component rowBuf 0 (i * bits) bits).foldl
      (init := ({} : Encode.Bits)) fun all v => all.add bits v).all = rowBuf := by
  let bits := layout.bitsPerComponent
  let count := layout.columns * layout.colors
  let vals := (List.range count).map fun i => Predictor.component rowBuf 0 (i * bits) bits
  have hbits_bounds : 0 < bits ∧ bits ≤ 16 := by
    have hmem : bits ∈ [1, 2, 4, 8, 16] := hbits
    rcases List.mem_cons.1 hmem with h | h; · rw [h]; decide
    rcases List.mem_cons.1 h with h | h; · rw [h]; decide
    rcases List.mem_cons.1 h with h | h; · rw [h]; decide
    rcases List.mem_cons.1 h with h | h; · rw [h]; decide
    have : bits = 16 := by simpa using h
    rw [this]; decide
  have hvals_lt : ∀ v ∈ vals, v < 2 ^ bits := by
    intro v hv
    simp only [vals, List.mem_map] at hv
    obtain ⟨i, _, rfl⟩ := hv
    exact component_lt rowBuf 0 (i * bits) bits hbits_bounds.2
  have hb := bitsHolds_foldl_same bits vals {} [] bitsHolds_empty hvals_lt
  rw [List.nil_append] at hb
  have hbs_len : (vals.flatMap (bitsBE bits)).length = count * bits := by
    rw [flatMap_bitsBE_length]; simp [vals, count]
  have hout_sz : (vals.foldl (init := ({} : Encode.Bits)) fun all v => all.add bits v).all.size = layout.row := by
    rw [bits_all_size hb, hbs_len]; rfl
  have hbit_eq : ∀ j, j < count * bits →
      bitBE rowBuf j = (vals.flatMap (bitsBE bits)).getD j false := by
    intro j hj
    have hbits_pos : 0 < bits := hbits_bounds.1
    let i := j / bits
    let r := j % bits
    have hi : i < count := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hr : r < bits := Nat.mod_lt _ hbits_pos
    have hj_eq : j = i * bits + r := by dsimp [i, r]; rw [Nat.mul_comm]; exact (Nat.div_add_mod j bits).symm
    rw [hj_eq, flatMap_bitsBE_getD bits vals i r (by simp [vals, hi]) hr]
    have hval_i : vals[i]'(by simp [vals, hi]) = Predictor.component rowBuf 0 (i * bits) bits := by
      simp [vals]
    rw [hval_i]
    unfold Predictor.component bitBE
    have hcb_le_row : count * bits ≤ layout.row * 8 := by
      change count * bits ≤ (count * bits + 7) / 8 * 8; omega
    have hi_byte_lt : (i * bits) / 8 < layout.row := by
      have : i * bits < count * bits := by
        calc i * bits < (i + 1) * bits := by rw [Nat.succ_mul]; omega
        _ ≤ count * bits := Nat.mul_le_mul_right bits hi
      omega
    have hmem : bits ∈ [1, 2, 4, 8, 16] := hbits
    rcases List.mem_cons.1 hmem with hb1 | hrest
    · rw [hb1] at hr hi_byte_lt ⊢
      have hr0 : r = 0 := by omega
      rw [hr0, Nat.add_zero, show i * 1 = i by omega, Nat.zero_add, ite_eq_right (by decide)]
      rw [Nat.testBit_mod_two_pow, show decide (0 < 1) = true by decide, Bool.true_and, Nat.testBit_shiftRight]
      rw [show 8 - i % 8 - 1 + 0 = 7 - i % 8 by omega]
      rw [getElem?_pos rowBuf (i / 8) (by rw [hsz]; simpa using hi_byte_lt), Option.getD_some,
          getElem!_pos rowBuf (i / 8) (by rw [hsz]; simpa using hi_byte_lt)]
    rcases List.mem_cons.1 hrest with hb2 | hrest
    · rw [hb2] at hr hi_byte_lt ⊢
      rw [Nat.zero_add, ite_eq_right (by decide)]
      have hd : (i * 2 + r) / 8 = (i * 2) / 8 := by omega
      have hm : (i * 2 + r) % 8 = (i * 2) % 8 + r := by omega
      rw [hd, hm, Nat.testBit_mod_two_pow, decide_eq_true (by omega : 2 - 1 - r < 2), Bool.true_and,
          Nat.testBit_shiftRight, show 8 - (i * 2) % 8 - 2 + (2 - 1 - r) = 7 - ((i * 2) % 8 + r) by omega]
      rw [getElem?_pos rowBuf _ (by rw [hsz]; exact hi_byte_lt), Option.getD_some,
          getElem!_pos rowBuf _ (by rw [hsz]; exact hi_byte_lt)]
    rcases List.mem_cons.1 hrest with hb4 | hrest
    · rw [hb4] at hr hi_byte_lt ⊢
      rw [Nat.zero_add, ite_eq_right (by decide)]
      have hd : (i * 4 + r) / 8 = (i * 4) / 8 := by omega
      have hm : (i * 4 + r) % 8 = (i * 4) % 8 + r := by omega
      rw [hd, hm, Nat.testBit_mod_two_pow, decide_eq_true (by omega : 4 - 1 - r < 4), Bool.true_and,
          Nat.testBit_shiftRight, show 8 - (i * 4) % 8 - 4 + (4 - 1 - r) = 7 - ((i * 4) % 8 + r) by omega]
      rw [getElem?_pos rowBuf _ (by rw [hsz]; exact hi_byte_lt), Option.getD_some,
          getElem!_pos rowBuf _ (by rw [hsz]; exact hi_byte_lt)]
    rcases List.mem_cons.1 hrest with hb8 | hrest
    · rw [hb8] at hr hi_byte_lt ⊢
      rw [Nat.zero_add, ite_eq_right (by decide)]
      have hd : (i * 8 + r) / 8 = (i * 8) / 8 := by omega
      have hm : (i * 8 + r) % 8 = r := by omega
      rw [hd, hm, Nat.testBit_mod_two_pow, decide_eq_true (by omega : 8 - 1 - r < 8), Bool.true_and,
          Nat.testBit_shiftRight, show 8 - (i * 8) % 8 - 8 + (8 - 1 - r) = 7 - r by omega]
      rw [getElem?_pos rowBuf _ (by rw [hsz]; exact hi_byte_lt), Option.getD_some,
          getElem!_pos rowBuf _ (by rw [hsz]; exact hi_byte_lt)]
    · have hb16 : bits = 16 := by simpa using hrest
      rw [hb16] at hr hi_byte_lt hcb_le_row ⊢
      have hi16_lt1 : (i * 16) / 8 + 1 < layout.row := by
        have : (i + 1) * 16 ≤ count * 16 := Nat.mul_le_mul_right 16 hi
        omega
      have hi16_lt0 : (i * 16) / 8 < rowBuf.size := by rw [hsz]; exact hi_byte_lt
      have hi16_lt1' : (i * 16) / 8 + 1 < rowBuf.size := by rw [hsz]; exact hi16_lt1
      rw [Nat.zero_add, ite_eq_left rfl]
      rw [getElem?_pos rowBuf _ hi16_lt0, getElem?_pos rowBuf _ hi16_lt1',
          Option.getD_some, Option.getD_some,
          show 256 * rowBuf[(i * 16) / 8].toNat + rowBuf[(i * 16) / 8 + 1].toNat =
              2 ^ 8 * rowBuf[(i * 16) / 8].toNat + rowBuf[(i * 16) / 8 + 1].toNat by rfl,
          Nat.testBit_two_pow_mul_add _ (rowBuf[(i * 16) / 8 + 1]'hi16_lt1').toNat_lt]
      by_cases hr8 : r < 8
      · rw [ite_eq_right (by omega : ¬(16 - 1 - r < 8))]
        have hd : (i * 16 + r) / 8 = (i * 16) / 8 := by omega
        have hm : (i * 16 + r) % 8 = r := by omega
        rw [hd, hm, getElem!_pos rowBuf _ hi16_lt0]
        congr 1; omega
      · rw [ite_eq_left (by omega : 16 - 1 - r < 8)]
        have hd : (i * 16 + r) / 8 = (i * 16) / 8 + 1 := by omega
        have hm : (i * 16 + r) % 8 = r - 8 := by omega
        rw [hd, hm, getElem!_pos rowBuf _ hi16_lt1']
        congr 1; omega
  let out := (vals.foldl (init := ({} : Encode.Bits)) fun all v => all.add bits v).all
  apply ByteArray.ext
  apply Array.ext
  · change out.size = rowBuf.size; rw [hout_sz, hsz]
  · intro b hb1 hb2
    change out[b]'hb1 = rowBuf[b]'hb2
    apply u8_eq
    apply Nat.eq_of_testBit_eq
    intro t
    by_cases ht : t < 8
    · let j := 8 * b + (7 - t)
      have hblt : b < layout.row := by rw [← hsz]; exact hb2
      have hL : out[b].toNat.testBit t = bitBE out j := by
        unfold bitBE
        rw [show j / 8 = b by omega, show j % 8 = 7 - t by omega, show 7 - (7 - t) = t by omega,
            getElem!_pos out b hb1]
      have hR : rowBuf[b].toNat.testBit t = bitBE rowBuf j := by
        unfold bitBE
        rw [show j / 8 = b by omega, show j % 8 = 7 - t by omega, show 7 - (7 - t) = t by omega,
            getElem!_pos rowBuf b hb2]
      rw [hL, hR]
      by_cases hj : j < count * bits
      · rw [hb.bits_eq j (by omega), hbit_eq j hj]
      · -- Trailing padding bit: 0 in both `out` (from `Bits.all`) and `rowBuf` (from `hpad`).
        have hb_last : b = layout.row - 1 := by
          have : 8 * layout.row < count * bits + 8 := by show 8 * ((count * bits + 7) / 8) < _; omega
          omega
        let left := 8 * layout.row - count * bits
        have ht_lt : t < left := by omega
        have hrow_zero : rowBuf[b].toNat.testBit t = false := by
          have hp := hpad
          rw [← hb_last, getElem!_pos rowBuf b hb2] at hp
          have : (rowBuf[b].toNat % 2 ^ left).testBit t = false := by rw [hp, Nat.zero_testBit]
          rw [Nat.testBit_mod_two_pow, decide_eq_true ht_lt, Bool.true_and] at this
          exact this
        have hout_zero : bitBE out j = false := by
          have hrow_def : layout.row = (count * bits + 7) / 8 := rfl
          have hc_ne : (vals.foldl (init := ({} : Encode.Bits)) fun all v => all.add bits v).count ≠ 0 := by
            have h1 := hb.len_eq; rw [hbs_len] at h1; have h2 := hb.count_lt; omega
          have hsz_out : (vals.foldl (init := ({} : Encode.Bits)) fun all v => all.add bits v).output.size = b := by
            have h1 := hb.len_eq; rw [hbs_len] at h1; have h2 := hb.count_lt; omega
          change bitBE (if (vals.foldl (init := ({} : Encode.Bits)) fun all v => all.add bits v).count = 0 then _ else _) j = false
          rw [ite_eq_right hc_ne, show j = 8 * (vals.foldl (init := ({} : Encode.Bits)) fun all v => all.add bits v).output.size + (7 - t) by omega,
              bitBE_push_byte _ _ _ (by omega), show 7 - (7 - t) = t by omega]
          have hshift : 8 - (vals.foldl (init := ({} : Encode.Bits)) fun all v => all.add bits v).count = left := by
            have h1 := hb.len_eq; rw [hbs_len] at h1; omega
          rw [hshift]
          have hmod_lt : ((vals.foldl (init := ({} : Encode.Bits)) fun all v => all.add bits v).value <<< left).toUInt8.toNat =
              (vals.foldl (init := ({} : Encode.Bits)) fun all v => all.add bits v).value <<< left := by
            apply Nat.mod_eq_of_lt
            rw [Nat.shiftLeft_eq]
            have hmul := Nat.mul_lt_mul_of_pos_right hb.value_lt (Nat.pow_pos (by decide) : 0 < 2 ^ left)
            rw [← Nat.pow_add, show _ + left = 8 by omega] at hmul
            exact hmul
          rw [hmod_lt, Nat.testBit_shiftLeft, decide_eq_false (by omega), Bool.false_and]
        rw [← hR, hrow_zero, hout_zero]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le out[b].toNat_lt (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le rowBuf[b].toNat_lt (Nat.pow_le_pow_right (by decide) (by omega)))]

private theorem encode_tiff_row_bits (layout : Predictor.Layout) (data : ByteArray) (row : Nat)
    (hbits : layout.bitsPerComponent ∈ [1, 2, 4, 8, 16]) :
    let bits := layout.bitsPerComponent
    let value (i : Nat) := Predictor.component data (row * layout.row) (i * bits) bits
    let differences := (List.range (layout.columns * layout.colors)).map fun i =>
      if i < layout.colors then value i else (value i + 2 ^ bits - value (i - layout.colors)) % 2 ^ bits
    let rowBuf := (differences.foldl (init := ({} : Encode.Bits)) fun all v => all.add bits v).all
    rowBuf.size = layout.row ∧
    BitsHolds (differences.foldl (init := ({} : Encode.Bits)) fun all v => all.add bits v)
      (differences.flatMap (bitsBE bits)) := by
  let bits := layout.bitsPerComponent
  let value (i : Nat) := Predictor.component data (row * layout.row) (i * bits) bits
  let differences := (List.range (layout.columns * layout.colors)).map fun i =>
    if i < layout.colors then value i else (value i + 2 ^ bits - value (i - layout.colors)) % 2 ^ bits
  have hle16 : bits ≤ 16 := by
    rcases List.mem_cons.1 hbits with h | h; · exact (by change bits = 1 at h; rw [h]; decide)
    rcases List.mem_cons.1 h with h | h; · exact (by change bits = 2 at h; rw [h]; decide)
    rcases List.mem_cons.1 h with h | h; · exact (by change bits = 4 at h; rw [h]; decide)
    rcases List.mem_cons.1 h with h | h; · exact (by change bits = 8 at h; rw [h]; decide)
    have : bits = 16 := by simpa using h
    rw [this]; decide
  have hd_lt : ∀ d ∈ differences, d < 2 ^ bits := by
    intro d hd
    simp only [differences, List.mem_map] at hd
    obtain ⟨i, _, rfl⟩ := hd
    by_cases hlt : i < layout.colors
    · rw [ite_eq_left hlt]; exact component_lt data (row * layout.row) (i * bits) bits hle16
    · rw [ite_eq_right hlt]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hb := bitsHolds_foldl_same bits differences {} [] bitsHolds_empty hd_lt
  rw [List.nil_append] at hb
  refine ⟨?_, hb⟩
  rw [bits_all_size hb, flatMap_bitsBE_length]
  simp [differences]
  rfl

private theorem encode_tiff_prefix_size (layout : Predictor.Layout) (data : ByteArray)
    (hbits : layout.bitsPerComponent ∈ [1, 2, 4, 8, 16]) (n : Nat) :
    ((List.range n).foldl (init := ByteArray.empty) fun output row =>
      let bits := layout.bitsPerComponent
      let value (i : Nat) := Predictor.component data (row * layout.row) (i * bits) bits
      let differences := (List.range (layout.columns * layout.colors)).map fun i =>
        if i < layout.colors then value i else (value i + 2 ^ bits - value (i - layout.colors)) % 2 ^ bits
      output ++ (differences.foldl (init := ({} : Encode.Bits)) fun all v => all.add bits v).all).size =
    n * layout.row := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ByteArray.size_append, ih, (encode_tiff_row_bits layout data n hbits).1, Nat.succ_mul]

private theorem encode_tiff_eq_append (layout : Predictor.Layout) (data : ByteArray) (k n : Nat) (h : k ≤ n) :
    let step := fun (output : ByteArray) (row : Nat) =>
      let bits := layout.bitsPerComponent
      let value (i : Nat) := Predictor.component data (row * layout.row) (i * bits) bits
      let differences := (List.range (layout.columns * layout.colors)).map fun i =>
        if i < layout.colors then value i else (value i + 2 ^ bits - value (i - layout.colors)) % 2 ^ bits
      output ++ (differences.foldl (init := ({} : Encode.Bits)) fun all v => all.add bits v).all
    ∃ suf : ByteArray, (List.range n).foldl step .empty = (List.range k).foldl step .empty ++ suf := by
  intro step
  induction n with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; exact ⟨.empty, (ba_append_empty _).symm⟩
  | succ n ih =>
    by_cases hkn : k = n + 1
    · subst hkn; exact ⟨.empty, (ba_append_empty _).symm⟩
    · obtain ⟨suf, hsuf⟩ := ih (by omega)
      let bits := layout.bitsPerComponent
      let value (i : Nat) := Predictor.component data (n * layout.row) (i * bits) bits
      let differences := (List.range (layout.columns * layout.colors)).map fun i =>
        if i < layout.colors then value i else (value i + 2 ^ bits - value (i - layout.colors)) % 2 ^ bits
      refine ⟨suf ++ (differences.foldl (init := ({} : Encode.Bits)) fun all v => all.add bits v).all, ?_⟩
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only [step]
      rw [hsuf, ba_append_assoc]

private theorem tiff_row_decode_eq (layout : Predictor.Layout) (data : ByteArray) (r rows : Nat)
    (hr : r < rows) (hrows : rows * layout.row = data.size)
    (hrow : layout.row ≠ 0)
    (hbits : layout.bitsPerComponent ∈ [1, 2, 4, 8, 16])
    (hpad : data[r * layout.row + layout.row - 1]!.toNat %
      2 ^ (8 * layout.row - layout.columns * layout.colors * layout.bitsPerComponent) = 0) :
    Predictor.tiffRow layout (Encode.tiff layout data) (r * layout.row)
      (layout.columns * layout.colors) 0 (List.replicate layout.colors 0) 0
      (data.extract 0 (r * layout.row)) =
    data.extract 0 ((r + 1) * layout.row) := by
  let bits := layout.bitsPerComponent
  let count := layout.columns * layout.colors
  have hcolors_pos : 0 < layout.colors := by
    by_cases h0 : layout.colors = 0
    · exfalso; apply hrow; simp [Predictor.Layout.row, h0]
    · exact Nat.pos_of_ne_zero h0
  have hle16 : bits ≤ 16 := by
    rcases List.mem_cons.1 hbits with h | h; · exact (by change bits = 1 at h; rw [h]; decide)
    rcases List.mem_cons.1 h with h | h; · exact (by change bits = 2 at h; rw [h]; decide)
    rcases List.mem_cons.1 h with h | h; · exact (by change bits = 4 at h; rw [h]; decide)
    rcases List.mem_cons.1 h with h | h; · exact (by change bits = 8 at h; rw [h]; decide)
    have : bits = 16 := by simpa using h
    rw [this]; decide
  let step := fun (output : ByteArray) (row : Nat) =>
    let value (i : Nat) := Predictor.component data (row * layout.row) (i * bits) bits
    let differences := (List.range count).map fun i =>
      if i < layout.colors then value i else (value i + 2 ^ bits - value (i - layout.colors)) % 2 ^ bits
    output ++ (differences.foldl (init := ({} : Encode.Bits)) fun all v => all.add bits v).all
  let pre := (List.range r).foldl step .empty
  let orig (i : Nat) := Predictor.component data (r * layout.row) (i * bits) bits
  let diffs := (List.range count).map fun i =>
    if i < layout.colors then orig i else (orig i + 2 ^ bits - orig (i - layout.colors)) % 2 ^ bits
  let rowEnc := (diffs.foldl (init := ({} : Encode.Bits)) fun all v => all.add bits v).all
  obtain ⟨suf, hsuf⟩ := encode_tiff_eq_append layout data (r + 1) rows (by omega)
  have hdiv : data.size / layout.row = rows := by
    rw [← hrows, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hrow)]
  have hrows_eq : Encode.tiff layout data = pre ++ rowEnc ++ suf := by
    unfold Encode.tiff
    rw [hdiv]
    change (List.range rows).foldl step .empty = pre ++ rowEnc ++ suf
    rw [hsuf, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hpre_sz : pre.size = r * layout.row := encode_tiff_prefix_size layout data hbits r
  have ⟨hrowEnc_sz, hrowEnc_bits⟩ := encode_tiff_row_bits layout data r hbits
  have hcomp_eq : ∀ i, i < count →
      Predictor.component (Encode.tiff layout data) (r * layout.row) (i * bits) bits =
        if i < layout.colors then orig i else (orig i + 2 ^ bits - orig (i - layout.colors)) % 2 ^ bits := by
    intro i hi
    rw [hrows_eq, ← hpre_sz]
    have hd_lt : (if i < layout.colors then orig i else (orig i + 2 ^ bits - orig (i - layout.colors)) % 2 ^ bits) < 2 ^ bits := by
      by_cases hc : i < layout.colors
      · rw [ite_eq_left hc]; exact component_lt data (r * layout.row) (i * bits) bits hle16
      · rw [ite_eq_right hc]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
    exact component_of_bitBE data pre rowEnc suf (diffs.flatMap (bitsBE bits)) bits i count
      hbits hrowEnc_sz
      (by rw [flatMap_bitsBE_length]; simp [diffs])
      (fun j hj => hrowEnc_bits.bits_eq j hj)
      hi _ hd_lt
      (fun j hj => by
        rw [flatMap_bitsBE_getD bits diffs i j (by simp [diffs, hi]) hj]
        simp [diffs])
  have hrow_eq := tiffRow_eq_bits layout (Encode.tiff layout data) (r * layout.row) hbits hcolors_pos
    count 0 (List.replicate layout.colors 0) 0 (data.extract 0 (r * layout.row))
    (by simp) (by simp) (fun _ => rfl)
  rw [hrow_eq]
  have hrec_vals :
      ((List.range count).foldl (init := ([], List.replicate layout.colors 0)) (fun (acc, lst) k =>
        let val := (Predictor.component (Encode.tiff layout data) (r * layout.row) ((0 + k) * bits) bits + lst.headD 0) % 2 ^ bits
        (acc ++ [val], lst.tail ++ [val]))).1 =
      (List.range count).map orig := by
    have h1 := tiff_diff_undiff layout.colors bits orig hcolors_pos
      (fun i => component_lt data (r * layout.row) (i * bits) bits hle16)
      count 0 (List.replicate layout.colors 0) (by simp)
      (fun j hj => by
        rw [getElem!_pos _ j (by simp [hj]), List.getElem_replicate, ite_eq_right (by omega)])
    have hfold_congr : ∀ (l : List Nat) (acc : List Nat × List Nat),
        (∀ k ∈ l, k < count) →
        l.foldl (fun (acc, lst) k =>
          let v := (Predictor.component (Encode.tiff layout data) (r * layout.row) ((0 + k) * bits) bits + lst.headD 0) % 2 ^ bits
          (acc ++ [v], lst.tail ++ [v])) acc =
        l.foldl (fun (acc, lst) k =>
          let i := 0 + k
          let diff := if i < layout.colors then orig i else (orig i + 2 ^ bits - orig (i - layout.colors)) % 2 ^ bits
          let v := (diff + lst.headD 0) % 2 ^ bits
          (acc ++ [v], lst.tail ++ [v])) acc := by
      intro l; induction l with
      | nil => intro acc _; rfl
      | cons k ks ihl =>
        intro ⟨a, lst⟩ hmem
        simp only [List.foldl_cons]
        have hk := hmem k (by simp)
        have hval : Predictor.component (Encode.tiff layout data) (r * layout.row) ((0 + k) * bits) bits =
            if 0 + k < layout.colors then orig (0 + k)
            else (orig (0 + k) + 2 ^ bits - orig (0 + k - layout.colors)) % 2 ^ bits := by
          rw [Nat.zero_add]; exact hcomp_eq k hk
        rw [hval]
        exact ihl _ (fun x hx => hmem x (by simp [hx]))
    have h := congrArg Prod.fst (hfold_congr (List.range count) ([], List.replicate layout.colors 0) (fun k hk => List.mem_range.1 hk))
    rw [h]
    simpa only [Nat.zero_add] using h1
  rw [hrec_vals]
  have hstop : (r + 1) * layout.row ≤ data.size := by
    rw [← hrows]; exact Nat.mul_le_mul_right _ (by omega : r + 1 ≤ rows)
  have hrowBuf_sz : (data.extract (r * layout.row) ((r + 1) * layout.row)).size = layout.row := by
    rw [ByteArray.size_extract, Nat.succ_mul] at *; omega
  have hcomp_shift : ∀ i, i < count →
      orig i = Predictor.component (data.extract (r * layout.row) ((r + 1) * layout.row)) 0 (i * bits) bits := by
    intro i hi
    have hcb_le_row : count * bits ≤ layout.row * 8 := by
      change count * bits ≤ (count * bits + 7) / 8 * 8; omega
    have hget_ext (k : Nat) (hk : k < layout.row) :
        (data.extract (r * layout.row) ((r + 1) * layout.row))[k]? = data[r * layout.row + k]? := by
      rw [getElem?_pos _ k (by rw [hrowBuf_sz]; exact hk),
          getElem?_pos data (r * layout.row + k) (by rw [Nat.succ_mul] at hstop; omega),
          ByteArray.getElem_extract]
    dsimp [orig]; unfold Predictor.component
    by_cases h16' : bits = 16
    · rw [ite_eq_left h16', ite_eq_left h16']
      have hi16_lt1 : (i * 16) / 8 + 1 < layout.row := by
        rw [h16'] at hcb_le_row
        have : (i + 1) * 16 ≤ count * 16 := Nat.mul_le_mul_right 16 hi
        omega
      have hi16_lt0 : (i * 16) / 8 < layout.row := by omega
      rw [Nat.zero_add, h16', hget_ext ((i * 16) / 8) hi16_lt0,
          hget_ext ((i * 16) / 8 + 1) hi16_lt1,
          show r * layout.row + ((i * 16) / 8 + 1) = r * layout.row + (i * 16) / 8 + 1 by omega]
    · rw [ite_eq_right h16', ite_eq_right h16']
      have hi_lt : (i * bits) / 8 < layout.row := by
        have hpos : 0 < bits := by
          rcases List.mem_cons.1 hbits with h | h; · exact (by change bits = 1 at h; rw [h]; decide)
          rcases List.mem_cons.1 h with h | h; · exact (by change bits = 2 at h; rw [h]; decide)
          rcases List.mem_cons.1 h with h | h; · exact (by change bits = 4 at h; rw [h]; decide)
          rcases List.mem_cons.1 h with h | h; · exact (by change bits = 8 at h; rw [h]; decide)
          have : bits = 16 := by simpa using h
          exact absurd this h16'
        have : i * bits < count * bits := by
          calc i * bits < (i + 1) * bits := by rw [Nat.succ_mul]; omega
          _ ≤ count * bits := Nat.mul_le_mul_right bits hi
        omega
      rw [Nat.zero_add, hget_ext ((i * bits) / 8) hi_lt]
  have hvals_eq_row : (List.range count).map orig =
      (List.range count).map fun i => Predictor.component (data.extract (r * layout.row) ((r + 1) * layout.row)) 0 (i * bits) bits := by
    apply List.map_congr_left
    intro i hi
    exact hcomp_shift i (List.mem_range.1 hi)
  have hfold_append_out : ∀ (l : List Nat) (b : Encode.Bits) (pfx : ByteArray),
      (l.foldl (init := ({ b with output := pfx ++ b.output } : Encode.Bits)) fun (all : Encode.Bits) v => all.add bits v).all =
      pfx ++ (l.foldl (init := b) fun (all : Encode.Bits) v => all.add bits v).all := by
    intro l; induction l with
    | nil =>
      intro b pfx
      simp only [List.foldl_nil]
      unfold Encode.Bits.all
      by_cases hc0 : b.count = 0
      · rw [ite_eq_left hc0, ite_eq_left hc0]
      · rw [ite_eq_right hc0, ite_eq_right hc0]
        apply ByteArray.ext; apply Array.toList_inj.1; simp [ByteArray.push]
    | cons v rest ih =>
      intro b pfx
      simp only [List.foldl_cons]
      have hadd_pfx : ({ b with output := pfx ++ b.output } : Encode.Bits).add bits v =
          { b.add bits v with output := pfx ++ (b.add bits v).output } := by
        unfold Encode.Bits.add
        have hwhole : ∀ (c val : Nat) (o : ByteArray) (f : Nat),
            Encode.Bits.add.whole c val (pfx ++ o) f =
            { Encode.Bits.add.whole c val o f with output := pfx ++ (Encode.Bits.add.whole c val o f).output } := by
          intro c val o f
          induction f generalizing c val o with
          | zero => rfl
          | succ f ihf =>
            unfold Encode.Bits.add.whole
            by_cases hlt : c < 8
            · rw [ite_eq_left hlt, ite_eq_left hlt]
            · rw [ite_eq_right hlt, ite_eq_right hlt]
              have heq_push : (pfx ++ o).push (val >>> (c - 8)).toUInt8 = pfx ++ o.push (val >>> (c - 8)).toUInt8 := by
                apply ByteArray.ext; apply Array.toList_inj.1; simp [ByteArray.push]
              rw [heq_push]
              exact ihf (c - 8) (val % 2 ^ (c - 8)) (o.push (val >>> (c - 8)).toUInt8)
        exact hwhole (b.count + bits) (b.value <<< bits ||| v) b.output (b.count + bits)
      rw [hadd_pfx]
      exact ih (b.add bits v) pfx
  rw [Nat.zero_mul, Nat.zero_mod, hvals_eq_row]
  have hpre_eq : ({ count := 0, value := 0, output := data.extract 0 (r * layout.row) } : Encode.Bits) =
      { ({} : Encode.Bits) with output := data.extract 0 (r * layout.row) ++ ({} : Encode.Bits).output } := by
    simp
  rw [hpre_eq, hfold_append_out]
  have hrepack := bits_repack_row layout (data.extract (r * layout.row) ((r + 1) * layout.row)) hbits hrow hrowBuf_sz
    (by
      have he := ba_extract_getElem! data (start := r * layout.row) (stop := (r + 1) * layout.row) (i := layout.row - 1)
        (by rw [Nat.succ_mul]; omega) hstop
      rw [he, show r * layout.row + (layout.row - 1) = r * layout.row + layout.row - 1 by omega]
      exact hpad)
  rw [hrepack]
  apply ByteArray.ext; apply Array.ext
  · change (data.extract 0 (r * layout.row) ++ data.extract (r * layout.row) ((r + 1) * layout.row)).size =
      (data.extract 0 ((r + 1) * layout.row)).size
    rw [ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract, ByteArray.size_extract, Nat.succ_mul]; omega
  · intro i h1 h2
    change (data.extract 0 (r * layout.row) ++ data.extract (r * layout.row) ((r + 1) * layout.row))[i]'h1 =
      (data.extract 0 ((r + 1) * layout.row))[i]'h2
    have hsz1 : (data.extract 0 (r * layout.row)).size = r * layout.row := by
      rw [ByteArray.size_extract, Nat.succ_mul] at *; omega
    by_cases hi : i < r * layout.row
    · rw [ByteArray.getElem_append_left (by omega), ByteArray.getElem_extract, ByteArray.getElem_extract]
    · rw [ByteArray.getElem_append_right (by omega), ByteArray.getElem_extract, ByteArray.getElem_extract]
      congr 1; omega

/-- spec 070 FR5, FR22: `Predictor.undo 2` (TIFF predictor) inverts `Encode.tiff` when each row has
zero padding bits after the last component. -/
theorem predictor_tiff_encode (layout : Predictor.Layout) (data : ByteArray)
    (hrow : layout.row ≠ 0)
    (hbits : [1, 2, 4, 8, 16].contains layout.bitsPerComponent = true)
    (hmod : data.size % layout.row = 0)
    (hpad : ∀ r < data.size / layout.row,
      data[r * layout.row + layout.row - 1]!.toNat %
        2 ^ (8 * layout.row - layout.columns * layout.colors * layout.bitsPerComponent) = 0) :
    Predictor.undo 2 layout (Encode.tiff layout data) = .ok data := by
  have hbits_mem : layout.bitsPerComponent ∈ [1, 2, 4, 8, 16] := by
    simpa [List.contains_iff_mem] using hbits
  unfold Predictor.undo
  have hcond : (decide (layout.row = 0) || ![1, 2, 4, 8, 16].contains layout.bitsPerComponent) = false := by
    rw [decide_eq_false hrow, show (!([1, 2, 4, 8, 16].contains layout.bitsPerComponent)) = false by rw [hbits]; rfl]
    rfl
  rw [ite_eq_right (by decide : (2 : Nat) ≠ 1), hcond, ite_eq_right Bool.false_ne_true, ite_eq_left rfl]
  let rows := data.size / layout.row
  have hmul : rows * layout.row = data.size := by
    dsimp [rows]; have := Nat.div_add_mod data.size layout.row; rw [Nat.mul_comm] at this; omega
  have henc_sz : (Encode.tiff layout data).size = rows * layout.row :=
    encode_tiff_prefix_size layout data hbits_mem rows
  have hrows_count : ((Encode.tiff layout data).size + layout.row - 1) / layout.row = rows := by
    rw [henc_sz, show rows * layout.row + layout.row - 1 = rows * layout.row + (layout.row - 1) by omega,
        Nat.div_eq_of_lt_le (Nat.le_add_right ..) (by rw [Nat.succ_mul]; omega)]
  rw [hrows_count]
  congr 1
  have hloop : ∀ (k : Nat), k ≤ rows →
      Predictor.tiff layout (Encode.tiff layout data) (rows - k) (k * layout.row) (data.extract 0 (k * layout.row)) =
        data.extract 0 (rows * layout.row) := by
    intro k hk
    induction hd : rows - k generalizing k with
    | zero =>
      have hk_eq : k = rows := by omega
      subst hk_eq; rfl
    | succ rem ih =>
      have hk_lt : k < rows := by omega
      rw [Predictor.tiff]
      rw [tiff_row_decode_eq layout data k rows hk_lt hmul hrow hbits_mem (hpad k hk_lt)]
      dsimp only
      rw [show k * layout.row + layout.row = (k + 1) * layout.row by rw [Nat.succ_mul]]
      exact ih (k + 1) (by omega) (by omega)
  have h := hloop 0 (Nat.zero_le rows)
  have hempty : data.extract 0 0 = .empty := by
    apply ByteArray.ext; apply Array.ext
    · change (data.extract 0 0).size = 0; rw [ByteArray.size_extract]; simp
    · intro i h1 _; change i < (data.extract 0 0).size at h1; rw [ByteArray.size_extract] at h1; omega
  rw [Nat.sub_zero, Nat.zero_mul, hempty, hmul, ba_extract_zero_size] at h
  exact h

/-! ## 5. LZW (ISO 32000-2, 7.4.4.2) -/

namespace LzwProof

/-- Code stream emitted by `Encode.lzwFrom`, as `(width, code)` pairs. -/
def lzwCodes (early later : Nat) :
    List UInt8 → Option Nat → Nat → Nat → Std.HashMap (Nat × UInt8) Nat → List (Nat × Nat)
  | [], none, width, _, _ => [(width, 257)]
  | [], some sequence, width, _, entries =>
    [(width, sequence), (Encode.lzwFrom.wider early width (entries.size + 1), 257)]
  | c :: rest, none, width, waited, entries =>
    lzwCodes early later rest (some c.toNat) width waited entries
  | c :: rest, some sequence, width, waited, entries =>
    match entries[(sequence, c)]? with
    | some longer => lzwCodes early later rest (some longer) width waited entries
    | none =>
      let isNew := entries.size < 4096 - 258
      let entries := if isNew then entries.insert (sequence, c) (258 + entries.size) else entries
      if entries.size = 4096 - 258 then
        if waited = later then
          (width, sequence) :: (12, 256) :: lzwCodes early later rest (some c.toNat) 9 0 {}
        else
          (width, sequence) :: lzwCodes early later rest (some c.toNat) 12 (waited + 1) entries
      else
        (width, sequence) ::
          lzwCodes early later rest (some c.toNat) (Encode.lzwFrom.wider early width entries.size) waited entries

private theorem lzwFrom_eq_foldl (early later : Nat) (rest : List UInt8)
    (sequence : Option Nat) (width waited : Nat) (entries : Std.HashMap (Nat × UInt8) Nat)
    (bits : Encode.Bits) :
    Encode.lzwFrom early later rest sequence width waited entries bits =
      (lzwCodes early later rest sequence width waited entries).foldl (fun b wc => b.add wc.1 wc.2) bits := by
  induction rest generalizing sequence width waited entries bits with
  | nil =>
    cases sequence with
    | none => simp [Encode.lzwFrom, lzwCodes]
    | some s => simp [Encode.lzwFrom, lzwCodes]
  | cons c rest ih =>
    cases sequence with
    | none => simp [Encode.lzwFrom, lzwCodes, ih]
    | some s =>
      simp only [Encode.lzwFrom, lzwCodes]
      cases entries[(s, c)]? with
      | some longer => exact ih (some longer) width waited entries bits
      | none =>
        dsimp only
        by_cases hfull : (if entries.size < 4096 - 258 then entries.insert (s, c) (258 + entries.size) else entries).size = 4096 - 258
        · rw [ite_eq_left hfull, ite_eq_left hfull]
          by_cases hwait : waited = later
          · rw [ite_eq_left hwait, ite_eq_left hwait]
            simp only [List.foldl_cons]
            exact ih (some c.toNat) 9 0 {} ((bits.add width s).add 12 256)
          · rw [ite_eq_right hwait, ite_eq_right hwait]
            simp only [List.foldl_cons]
            exact ih (some c.toNat) 12 (waited + 1) _ (bits.add width s)
        · rw [ite_eq_right hfull, ite_eq_right hfull]
          simp only [List.foldl_cons]
          exact ih (some c.toNat) _ waited _ (bits.add width s)

private theorem bitsHolds_foldl_codes (codes : List (Nat × Nat)) (b : Encode.Bits) (bs : List Bool)
    (hb : BitsHolds b bs) (hvalid : ∀ wc ∈ codes, wc.2 < 2 ^ wc.1) :
    BitsHolds (codes.foldl (fun b wc => b.add wc.1 wc.2) b)
      (bs ++ codes.flatMap fun wc => bitsBE wc.1 wc.2) := by
  induction codes generalizing b bs with
  | nil => simp [hb]
  | cons wc rest ih =>
    simp only [List.foldl_cons, List.flatMap_cons, ← List.append_assoc]
    exact ih (b.add wc.1 wc.2) (bs ++ bitsBE wc.1 wc.2)
      (bitsHolds_add hb (hvalid wc (by simp)))
      (fun x hx => hvalid x (by simp [hx]))

private theorem bits_all_bits_eq {b : Encode.Bits} {bs : List Bool} (hb : BitsHolds b bs)
    (i : Nat) (hi : i < bs.length) :
    bitBE b.all i = bs.getD i false := hb.bits_eq i hi

private theorem bitsAt_of_prefix {data : ByteArray} {allBits pre mid suf : List Bool} {w c : Nat}
    (hbits : ∀ i, i < allBits.length → bitBE data i = allBits.getD i false)
    (hlen : allBits.length ≤ 8 * data.size)
    (heq : allBits = pre ++ mid ++ suf)
    (hmid : mid = bitsBE w c)
    (hw : w ≤ 16) (hc : c < 2 ^ w) :
    Lzw.bitsAt data pre.length w = some c := by
  subst heq; subst hmid
  refine bitsAt_of_bitBE hbits hlen (by simp [bitsBE_length]) hw hc ?_
  intro j hj
  rw [List.getD_eq_getElem?_getD, List.append_assoc,
      List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [bitsBE_length]; exact hj),
      ← List.getD_eq_getElem?_getD, bitsBE_getD w c j hj]

private theorem ba_extract_of_append (pre mid suf : ByteArray) :
    (pre ++ mid ++ suf).extract pre.size (pre.size + mid.size) = mid := by
  apply ByteArray.ext; apply Array.ext
  · change ((pre ++ mid ++ suf).extract pre.size (pre.size + mid.size)).size = mid.size
    rw [ByteArray.size_extract, ByteArray.size_append, ByteArray.size_append]; omega
  · intro i h1 h2
    change ((pre ++ mid ++ suf).extract pre.size (pre.size + mid.size))[i]'h1 = mid[i]'h2
    have hsz : i < mid.size := h2
    rw [ByteArray.getElem_extract,
        ByteArray.getElem_append_left (by rw [ByteArray.size_append]; omega),
        ByteArray.getElem_append_right (Nat.le_add_right ..)]
    congr 1; omega

private theorem ba_extract_prefix_mono (out more : ByteArray) (s e : Nat) (he : e ≤ out.size) :
    (out ++ more).extract s e = out.extract s e := by
  apply ByteArray.ext; apply Array.ext
  · change ((out ++ more).extract s e).size = (out.extract s e).size
    rw [ByteArray.size_extract, ByteArray.size_extract, ByteArray.size_append]; omega
  · intro i h1 h2
    change ((out ++ more).extract s e)[i]'h1 = (out.extract s e)[i]'h2
    have hlt : s + i < e := by
      have : i < (out.extract s e).size := h2
      rw [ByteArray.size_extract] at this; omega
    rw [ByteArray.getElem_extract, ByteArray.getElem_extract,
        ByteArray.getElem_append_left (by omega)]

/-- `Lzw.copy` for a slice already completely inside `output`. -/
private theorem copy_eq_append (length start : Nat) (output : ByteArray)
    (h : start + length ≤ output.size) :
    Lzw.copy length start output = output ++ output.extract start (start + length) := by
  induction length generalizing start output with
  | zero =>
    unfold Lzw.copy
    have : output.extract start start = .empty := by
      apply ByteArray.ext; apply Array.ext
      · change (output.extract start start).size = 0; rw [ByteArray.size_extract]; omega
      · intro i h1 _; change i < (output.extract start start).size at h1; rw [ByteArray.size_extract] at h1; omega
    rw [Nat.add_zero, this, ba_append_empty]
  | succ length ih =>
    unfold Lzw.copy
    have hlt : start < output.size := by omega
    rw [ih (start + 1) (output.push output[start]!) (by rw [ByteArray.size_push]; omega)]
    have hext : (output.push output[start]!).extract (start + 1) (start + 1 + length) =
        output.extract (start + 1) (start + length + 1) := by
      rw [ba_push_eq_append, ba_extract_prefix_mono _ _ _ _ (by omega),
          show start + 1 + length = start + length + 1 by omega]
    rw [hext]
    apply ByteArray.ext; apply Array.ext
    · change (output.push output[start]! ++ output.extract (start + 1) (start + length + 1)).size =
        (output ++ output.extract start (start + (length + 1))).size
      rw [ByteArray.size_append, ByteArray.size_push, ByteArray.size_append,
          ByteArray.size_extract, ByteArray.size_extract]; omega
    · intro i h1 h2
      change (output.push output[start]! ++ output.extract (start + 1) (start + length + 1))[i]'h1 =
        (output ++ output.extract start (start + (length + 1)))[i]'h2
      by_cases hi : i < output.size
      · rw [ByteArray.getElem_append_left (by rw [ByteArray.size_push]; omega),
            ByteArray.getElem_append_left hi,
            ← getElem!_pos _ i (by rw [ByteArray.size_push]; omega),
            ba_getElem!_push_lt hi,
            getElem!_pos _ i hi]
      · by_cases hi0 : i = output.size
        · subst hi0
          rw [ByteArray.getElem_append_left (by rw [ByteArray.size_push]; omega),
              ← getElem!_pos _ output.size (by rw [ByteArray.size_push]; omega),
              ba_getElem!_push_eq, getElem!_pos output start hlt,
              ByteArray.getElem_append_right (Nat.le_refl _), ByteArray.getElem_extract]
          congr 1; omega
        · rw [ByteArray.getElem_append_right (by rw [ByteArray.size_push]; omega),
              ByteArray.getElem_append_right (by omega),
              ByteArray.getElem_extract, ByteArray.getElem_extract]
          congr 1; rw [ByteArray.size_push]; omega

/-- `Lzw.copy` for the self-referential KwKwK entry (`start + len = output.size`, `len > 0`). -/
private theorem copy_kwkwk (len start : Nat) (output : ByteArray)
    (hpos : 0 < len) (h : start + len = output.size) :
    Lzw.copy (len + 1) start output =
      output ++ output.extract start (start + len) ++ ⟨#[output[start]!]⟩ := by
  have h1 : Lzw.copy len start output = output ++ output.extract start (start + len) :=
    copy_eq_append len start output (by omega)
  have hstep : ∀ (k s : Nat) (o : ByteArray),
      Lzw.copy (k + 1) s o = (Lzw.copy k s o).push (Lzw.copy k s o)[s + k]! := by
    intro k; induction k with
    | zero => intro s o; simp [Lzw.copy]
    | succ k ih =>
      intro s o
      change Lzw.copy (k + 1) (s + 1) (o.push o[s]!) =
        (Lzw.copy k (s + 1) (o.push o[s]!)).push (Lzw.copy k (s + 1) (o.push o[s]!))[s + (k + 1)]!
      rw [ih (s + 1) (o.push o[s]!), show s + 1 + k = s + (k + 1) by omega]
  rw [hstep len start output, h1,
      show start + len = output.size by exact h,
      ba_getElem!_append_right (Nat.le_refl _), Nat.sub_self,
      ba_extract_getElem! output (start := start) (stop := output.size) (i := 0) (by omega) (Nat.le_refl _),
      Nat.add_zero, ba_push_eq_append]

/-- Decode a code number against a list-form dictionary (entries from 258 on). -/
def entryBytes (dict : List (List UInt8)) (code : Nat) : Option (List UInt8) :=
  if code < 256 then some [code.toUInt8]
  else if 258 ≤ code then dict[code - 258]?
  else none

private theorem entryBytes_append_lt {dict : List (List UInt8)} {extra : List UInt8}
    {code : Nat} {bs : List UInt8} (h : entryBytes dict code = some bs) :
    entryBytes (dict ++ [extra]) code = some bs := by
  unfold entryBytes at h ⊢
  by_cases h256 : code < 256
  · rw [ite_eq_left h256] at h ⊢; exact h
  · rw [ite_eq_right h256] at h ⊢
    by_cases h258 : 258 ≤ code
    · rw [ite_eq_left h258] at h ⊢
      have hlt : code - 258 < dict.length := by
        by_cases hc : code - 258 < dict.length
        · exact hc
        · rw [List.getElem?_eq_none (by omega)] at h; cases h
      rwa [List.getElem?_append_left hlt]
    · rw [ite_eq_right h258] at h; cases h

private theorem entryBytes_lt {dict : List (List UInt8)} {code : Nat} {bs : List UInt8}
    (h : entryBytes dict code = some bs) :
    code < 256 ∨ (258 ≤ code ∧ code < 258 + dict.length) := by
  unfold entryBytes at h
  by_cases h256 : code < 256
  · exact .inl h256
  · rw [ite_eq_right h256] at h
    by_cases h258 : 258 ≤ code
    · rw [ite_eq_left h258] at h
      have hlt : code - 258 < dict.length := by
        by_cases hc : code - 258 < dict.length
        · exact hc
        · rw [List.getElem?_eq_none (by omega)] at h; cases h
      exact .inr ⟨h258, by omega⟩
    · rw [ite_eq_right h258] at h; cases h

private theorem entryBytes_ne_clear {dict : List (List UInt8)} {code : Nat} {bs : List UInt8}
    (h : entryBytes dict code = some bs) : code ≠ 256 ∧ code ≠ 257 := by
  rcases entryBytes_lt h with h | ⟨h, _⟩ <;> exact ⟨by omega, by omega⟩

private theorem entryBytes_nonempty {dict : List (List UInt8)} {code : Nat} {bs : List UInt8}
    (hdict : ∀ e ∈ dict, 2 ≤ e.length) (h : entryBytes dict code = some bs) :
    0 < bs.length := by
  unfold entryBytes at h
  by_cases h256 : code < 256
  · rw [ite_eq_left h256] at h; injection h with h; subst h; simp
  · rw [ite_eq_right h256] at h
    by_cases h258 : 258 ≤ code
    · rw [ite_eq_left h258] at h
      have hmem : bs ∈ dict := List.mem_of_getElem? h
      have := hdict bs hmem; omega
    · rw [ite_eq_right h258] at h; cases h

private theorem entryBytes_inj {dict : List (List UInt8)}
    (hnodup : dict.Nodup) (hlen : ∀ e ∈ dict, 2 ≤ e.length)
    {c1 c2 : Nat} {bs : List UInt8}
    (h1 : entryBytes dict c1 = some bs) (h2 : entryBytes dict c2 = some bs) :
    c1 = c2 := by
  unfold entryBytes at h1 h2
  by_cases a : c1 < 256 <;> by_cases b : c2 < 256
  · rw [ite_eq_left a] at h1; rw [ite_eq_left b] at h2
    injection h1 with h1; injection h2 with h2
    have heq : c1.toUInt8 = c2.toUInt8 := by
      have := h1.trans h2.symm; injection this
    have hv := congrArg UInt8.toNat heq
    simpa [Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b] using hv
  · rw [ite_eq_left a] at h1; rw [ite_eq_right b] at h2
    injection h1 with h1; subst h1
    by_cases b2 : 258 ≤ c2
    · rw [ite_eq_left b2] at h2
      have := hlen _ (List.mem_of_getElem? h2); simp at this
    · rw [ite_eq_right b2] at h2; cases h2
  · rw [ite_eq_right a] at h1; rw [ite_eq_left b] at h2
    injection h2 with h2; subst h2
    by_cases a2 : 258 ≤ c1
    · rw [ite_eq_left a2] at h1
      have := hlen _ (List.mem_of_getElem? h1); simp at this
    · rw [ite_eq_right a2] at h1; cases h1
  · rw [ite_eq_right a] at h1; rw [ite_eq_right b] at h2
    by_cases a2 : 258 ≤ c1 <;> by_cases b2 : 258 ≤ c2
    · rw [ite_eq_left a2] at h1; rw [ite_eq_left b2] at h2
      have hi1 : c1 - 258 < dict.length := by
        by_cases hc : c1 - 258 < dict.length
        · exact hc
        · rw [List.getElem?_eq_none (by omega)] at h1; cases h1
      have hi2 : c2 - 258 < dict.length := by
        by_cases hc : c2 - 258 < dict.length
        · exact hc
        · rw [List.getElem?_eq_none (by omega)] at h2; cases h2
      rw [List.getElem?_eq_getElem hi1] at h1
      rw [List.getElem?_eq_getElem hi2] at h2
      injection h1 with h1; injection h2 with h2
      have heq_idx : c1 - 258 = c2 - 258 := by
        have haux : ∀ (l : List (List UInt8)) (i j : Nat) (hi : i < l.length) (hj : j < l.length),
            l.Nodup → l[i]'hi = l[j]'hj → i = j := by
          intro l; induction l with
          | nil => intro i _ hi; simp at hi
          | cons x xs ihl =>
            intro i j hi hj hnd hget
            rw [List.nodup_cons] at hnd
            cases i with
            | zero =>
              cases j with
              | zero => rfl
              | succ j =>
                simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hget
                exact absurd (hget ▸ List.getElem_mem (by simp at hj; omega)) hnd.1
            | succ i =>
              cases j with
              | zero =>
                simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hget
                exact absurd (hget.symm ▸ List.getElem_mem (by simp at hi; omega)) hnd.1
              | succ j =>
                simp only [List.getElem_cons_succ] at hget
                exact congrArg Nat.succ (ihl i j (by simp at hi; omega) (by simp at hj; omega) hnd.2 hget)
        exact haux dict (c1 - 258) (c2 - 258) hi1 hi2 hnodup (h1.trans h2.symm)
      omega
    · rw [ite_eq_right b2] at h2; cases h2
    · rw [ite_eq_right a2] at h1; cases h1
    · rw [ite_eq_right a2] at h1; cases h1

/-- Correspondence between the encoder's `HashMap` and its logical entry list `dict`. -/
structure DictValid (entries : Std.HashMap (Nat × UInt8) Nat) (dict : List (List UInt8)) : Prop where
  size_eq : entries.size = dict.length
  size_le : dict.length ≤ 4096 - 258
  nodup : dict.Nodup
  len_ge_two : ∀ e ∈ dict, 2 ≤ e.length
  fwd : ∀ (s : Nat) (c : UInt8) (v : Nat), entries[(s, c)]? = some v →
    ∃ bs, entryBytes dict s = some bs ∧ 258 ≤ v ∧ v < 258 + dict.length ∧ dict[v - 258]? = some (bs ++ [c])
  bwd : ∀ (k : Nat) (bs : List UInt8), dict[k]? = some bs →
    ∃ s c pre, bs = pre ++ [c] ∧ entryBytes dict s = some pre ∧ entries[(s, c)]? = some (258 + k)

private theorem dictValid_empty : DictValid {} [] where
  size_eq := Std.HashMap.size_empty
  size_le := by decide
  nodup := List.nodup_nil
  len_ge_two := by intro _ h; cases h
  fwd := by intro _ _ _ h; simp at h
  bwd := by intro _ _ h; cases h

private theorem dictValid_insert {entries : Std.HashMap (Nat × UInt8) Nat} {dict : List (List UInt8)}
    {s : Nat} {c : UInt8} {sBytes : List UInt8}
    (hd : DictValid entries dict)
    (hnone : entries[(s, c)]? = none)
    (hs : entryBytes dict s = some sBytes)
    (hlt : dict.length < 4096 - 258) :
    DictValid (entries.insert (s, c) (258 + entries.size)) (dict ++ [sBytes ++ [c]]) := by
  have hmem_false : (s, c) ∉ entries := by
    intro hmem
    have := Std.HashMap.getElem?_eq_some_getElem (m := entries) hmem
    rw [hnone] at this; cases this
  have hs_ne := entryBytes_nonempty hd.len_ge_two hs
  have hnot_in : (sBytes ++ [c]) ∉ dict := by
    intro hmem
    obtain ⟨k, hk, hgk⟩ := List.getElem_of_mem hmem
    have hg : dict[k]? = some (sBytes ++ [c]) := by rw [List.getElem?_eq_getElem hk, hgk]
    obtain ⟨s', c', pre', hsplit, hpre', hent'⟩ := hd.bwd k (sBytes ++ [c]) hg
    have ⟨hpre_eq, hc_eq⟩ : sBytes = pre' ∧ c = c' := by
      have hlen : [c].length = [c'].length := rfl
      have := List.append_inj hsplit (by
        have := congrArg List.length hsplit; simp at this ⊢; exact this)
      exact ⟨this.1, by simpa using this.2⟩
    subst hpre_eq; subst hc_eq
    have hs_eq : s = s' := entryBytes_inj hd.nodup hd.len_ge_two hs hpre'
    subst hs_eq
    rw [hnone] at hent'; cases hent'
  refine
    { size_eq := ?_
      size_le := by rw [List.length_append]; simp; omega
      nodup := List.nodup_append.2 ⟨hd.nodup, by simp, fun x hx y hy heq => by
        simp only [List.mem_singleton] at hy; subst hy; subst heq; exact hnot_in hx⟩
      len_ge_two := ?_
      fwd := ?_
      bwd := ?_ }
  · rw [Std.HashMap.size_insert, ite_eq_right hmem_false, hd.size_eq, List.length_append]; simp
  · intro e he
    rw [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hd.len_ge_two e he
    · rw [List.length_append]; simp; omega
  · intro s' c' v' hv'
    rw [Std.HashMap.getElem?_insert] at hv'
    by_cases hsc : ((s, c) == (s', c')) = true
    · rw [ite_eq_left hsc] at hv'
      have heq : (s, c) = (s', c') := eq_of_beq hsc
      have hs_eq : s = s' := congrArg Prod.fst heq
      have hc_eq : c = c' := congrArg Prod.snd heq
      subst hs_eq; subst hc_eq
      injection hv' with hv'
      refine ⟨sBytes, entryBytes_append_lt hs, ?_, ?_, ?_⟩
      · rw [← hv']; omega
      · rw [← hv', hd.size_eq, List.length_append]; simp
      · rw [← hv', Nat.add_sub_cancel_left, hd.size_eq,
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    · rw [ite_eq_right hsc] at hv'
      obtain ⟨bs, hbs, hlo, hhi, hget⟩ := hd.fwd s' c' v' hv'
      refine ⟨bs, entryBytes_append_lt hbs, hlo, ?_, ?_⟩
      · rw [List.length_append]; simp; omega
      · rw [List.getElem?_append_left (by omega)]; exact hget
  · intro k bs hk
    by_cases hlt_k : k < dict.length
    · rw [List.getElem?_append_left hlt_k] at hk
      obtain ⟨s', c', pre', hsplit, hpre', hent'⟩ := hd.bwd k bs hk
      refine ⟨s', c', pre', hsplit, entryBytes_append_lt hpre', ?_⟩
      rw [Std.HashMap.getElem?_insert]
      have hne : ¬(((s, c) == (s', c')) = true) := by
        intro heq
        have := eq_of_beq heq
        have hs_eq : s = s' := congrArg Prod.fst this
        have hc_eq : c = c' := congrArg Prod.snd this
        subst hs_eq; subst hc_eq
        rw [hnone] at hent'; cases hent'
      rw [ite_eq_right hne]; exact hent'
    · have hk_eq : k = dict.length := by
        by_cases he : k = dict.length; · exact he
        · rw [List.getElem?_eq_none (by rw [List.length_append]; simp; omega)] at hk; cases hk
      subst hk_eq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hk
      injection hk with hk; subst hk
      refine ⟨s, c, sBytes, rfl, entryBytes_append_lt hs, ?_⟩
      rw [Std.HashMap.getElem?_insert, ite_eq_left (beq_self_eq_true _), hd.size_eq]

/-- Correspondence between the decoder's `Array (Nat × Nat)` table and its logical entry list. -/
structure TableValid (tDict : List (List UInt8)) (table : Array (Nat × Nat)) (output : ByteArray) : Prop where
  size_eq : table.size = tDict.length
  entries : ∀ (k : Nat) (hk : k < table.size),
    (table[k]'hk).1 + (table[k]'hk).2 ≤ output.size ∧
    output.extract (table[k]'hk).1 ((table[k]'hk).1 + (table[k]'hk).2) = ⟨(tDict[k]'(by omega)).toArray⟩

private theorem tableValid_empty (output : ByteArray) : TableValid [] #[] output where
  size_eq := rfl
  entries := by intro k hk; simp at hk

private theorem tableValid_mono {tDict : List (List UInt8)} {table : Array (Nat × Nat)}
    {output more : ByteArray} (ht : TableValid tDict table output) :
    TableValid tDict table (output ++ more) where
  size_eq := ht.size_eq
  entries := fun k hk => by
    have ⟨hb, he⟩ := ht.entries k hk
    refine ⟨by rw [ByteArray.size_append]; omega, ?_⟩
    rw [ba_extract_prefix_mono output more _ _ hb, he]

private theorem tableValid_push {tDict : List (List UInt8)} {table : Array (Nat × Nat)}
    {output more : ByteArray} {pStart pLen : Nat} {pBytes : List UInt8} {firstByte : UInt8}
    (ht : TableValid tDict table output)
    (hp_end : pStart + pLen = output.size)
    (hp_ext : output.extract pStart output.size = ⟨pBytes.toArray⟩)
    (hmore_pos : 0 < more.size)
    (hmore_first : more[0]! = firstByte) :
    TableValid (tDict ++ [pBytes ++ [firstByte]]) (table.push (pStart, pLen + 1)) (output ++ more) := by
  have ht' := tableValid_mono (more := more) ht
  refine ⟨by rw [Array.size_push, ht.size_eq, List.length_append]; simp, ?_⟩
  intro k hk
  by_cases hlt : k < table.size
  · have hget : (table.push (pStart, pLen + 1))[k]'hk = table[k]'hlt := Array.getElem_push_lt hlt
    rw [hget]
    have ⟨hb, he⟩ := ht'.entries k hlt
    refine ⟨hb, ?_⟩
    rw [he, List.getElem_append_left (by rw [← ht.size_eq]; exact hlt)]
  · have hk_eq : k = table.size := by rw [Array.size_push] at hk; omega
    subst hk_eq
    have hget : (table.push (pStart, pLen + 1))[table.size]'hk = (pStart, pLen + 1) := by
      simp [Array.getElem_push_eq]
    rw [hget]
    dsimp only
    refine ⟨by rw [ByteArray.size_append]; omega, ?_⟩
    have hdict_k : (tDict ++ [pBytes ++ [firstByte]])[table.size]'(by rw [List.length_append, ← ht.size_eq]; simp) = pBytes ++ [firstByte] := by
      have hts : table.size = tDict.length := ht.size_eq
      rw [List.getElem_append_right (by omega)]
      simp only [hts, Nat.sub_self, List.getElem_cons_zero]
    rw [hdict_k]
    have hp_sz : pBytes.length = pLen := by
      have h1 := congrArg ByteArray.size hp_ext
      rw [ByteArray.size_extract] at h1
      have h2 : (⟨pBytes.toArray⟩ : ByteArray).size = pBytes.length := by simp [ByteArray.size]
      rw [h2] at h1; omega
    apply ByteArray.ext; apply Array.ext
    · change ((output ++ more).extract pStart (pStart + (pLen + 1))).size = (pBytes ++ [firstByte]).toArray.size
      rw [ByteArray.size_extract, ByteArray.size_append, List.size_toArray, List.length_append]; simp; omega
    · intro i h1 h2
      change ((output ++ more).extract pStart (pStart + (pLen + 1)))[i]'h1 = (pBytes ++ [firstByte]).toArray[i]'h2
      rw [ByteArray.getElem_extract]
      by_cases hi : i < pLen
      · rw [ByteArray.getElem_append_left (by omega)]
        have he := congrArg (fun (ba : ByteArray) => ba[i]!) hp_ext
        rw [ba_extract_getElem! output (start := pStart) (stop := output.size) (i := i) (by omega) (Nat.le_refl _)] at he
        rw [getElem!_pos output (pStart + i) (by omega)] at he
        rw [he]
        have hi_p : i < pBytes.length := by omega
        have he2 : (⟨pBytes.toArray⟩ : ByteArray)[i]! = pBytes[i]'hi_p := by
          rw [getElem!_pos _ i (by simp [ByteArray.size, hi_p])]
          change pBytes.toArray[i]'(by rw [List.size_toArray]; exact hi_p) = pBytes[i]'hi_p
          exact List.getElem_toArray _
        rw [he2]
        exact (List.getElem_append_left hi_p).symm
      · have hi_eq : i = pLen := by
          have hsz2 : i < (pBytes ++ [firstByte]).toArray.size := h2
          rw [List.size_toArray, List.length_append] at hsz2; simp at hsz2; omega
        subst hi_eq
        rw [ByteArray.getElem_append_right (by omega)]
        have hmore_idx : pStart + i - output.size = 0 := by omega
        have hm : more[pStart + i - output.size]'(by omega) = firstByte := by
          rw [← getElem!_pos more _ (by omega), hmore_idx, hmore_first]
        rw [hm]
        simp [show pBytes.length = i from hp_sz]

/-- Pending-entry invariant recording the exact `firstByte` of the pending `seq`. -/
structure LzwSync (early : Nat) (entries : Std.HashMap (Nat × UInt8) Nat) (dict : List (List UInt8))
    (table : Array (Nat × Nat)) (last : Option (Nat × Nat)) (output : ByteArray)
    (width : Nat) (firstByte : UInt8) : Prop where
  dict_ok : DictValid entries dict
  w_ge : 9 ≤ width
  w_le : width ≤ 12
  w_bound : width < 12 → 257 + dict.length + early < 2 ^ width
  table_ok : match last with
    | none => dict = [] ∧ table = #[] ∧ width = 9
    | some (pStart, pLen) =>
      pStart + pLen = output.size ∧ 0 < pLen ∧
      if table.size < 4096 - 258 then
        ∃ tDict pBytes,
          dict = tDict ++ [pBytes ++ [firstByte]] ∧
          TableValid tDict table output ∧
          output.extract pStart output.size = ⟨pBytes.toArray⟩
      else TableValid dict table output

private theorem lzwSync_code_lt {early width s : Nat} {entries : Std.HashMap (Nat × UInt8) Nat}
    {dict : List (List UInt8)} {table : Array (Nat × Nat)} {last : Option (Nat × Nat)}
    {output : ByteArray} {firstByte : UInt8} {sBytes : List UInt8}
    (h : LzwSync early entries dict table last output width firstByte)
    (hs : entryBytes dict s = some sBytes) :
    s < 2 ^ width := by
  rcases entryBytes_lt hs with h256 | ⟨_, hhi⟩
  · have : 512 ≤ 2 ^ width := by
      calc 512 = 2 ^ 9 := by decide
      _ ≤ 2 ^ width := Nat.pow_le_pow_right (by decide) h.w_ge
    omega
  · by_cases hw : width = 12
    · subst hw; have := h.dict_ok.size_le; change s < 2 ^ 12; rw [show 2 ^ 12 = 4096 by decide]; omega
    · have := h.w_le; have hb := h.w_bound (by omega); omega

/-- Table update performed by `Lzw.run` on each non-control code. -/
private def nextTable (table : Array (Nat × Nat)) (last : Option (Nat × Nat)) : Array (Nat × Nat) :=
  match last with
  | some (pStart, pLen) => if table.size < 4096 - 258 then table.push (pStart, pLen + 1) else table
  | none => table

private theorem match_last_eq_nextTable (table : Array (Nat × Nat)) (last : Option (Nat × Nat)) :
    (match last with
     | some (start, length) => if table.size < 4096 - 258 then table.push (start, length + 1) else table
     | none => table) = nextTable table last := by
  cases last <;> rfl

private theorem arr_getElem?_eq {α} (a : Array α) (i : Nat) (h : i < a.size) :
    a[i]? = some (a[i]'h) :=
  Array.getElem?_eq_getElem h

private theorem arr_getElem?_push_lt {α} (a : Array α) (x : α) (i : Nat) (h : i < a.size) :
    (a.push x)[i]? = some (a[i]'h) := by
  rw [Array.getElem?_push_lt h]

private theorem option_match_some {α β} {o : Option α} {x : α} (f : α → β) (g : β) (h : o = some x) :
    (match o with | some a => f a | none => g) = f x := by
  subst h; rfl

private theorem lzw_run_step_eq (encData : ByteArray) (early atMost fuel pos width s : Nat)
    (table : Array (Nat × Nat)) (last : Option (Nat × Nat)) (output : ByteArray)
    (hread : Lzw.bitsAt encData pos width = some s)
    (h257 : s ≠ 257) (h256 : s ≠ 256) (hlim : output.size ≤ atMost) :
    Lzw.run encData early atMost (fuel + 1) pos width table last output =
      let table' := nextTable table last
      let dWidth' := if 2 ^ width ≤ 258 + table'.size + early && width < 12 then width + 1 else width
      if s < 256 then
        Lzw.run encData early atMost fuel (pos + width) dWidth' table' (some (output.size, 1)) (output.push s.toUInt8)
      else match table'[s - 258]? with
        | some (fr, len) => Lzw.run encData early atMost fuel (pos + width) dWidth' table' (some (output.size, len)) (Lzw.copy len fr output)
        | none => .error (.wrong ⟨pos / 8, .data⟩) := by
  rw [Lzw.run.eq_def]
  dsimp only
  rw [hread]
  dsimp only
  rw [ite_eq_right h257, ite_eq_right h256, ite_eq_right (by omega : ¬(atMost < output.size))]
  cases last with
  | none => dsimp only [nextTable]; rfl
  | some p =>
    dsimp only [nextTable]
    by_cases ht : table.size < 4096 - 258
    · by_cases h256' : s < 256
      · rw [ite_eq_left h256', ite_eq_left h256']
        simp [ht]
      · rw [ite_eq_right h256', ite_eq_right h256']
        simp [ht]; cases (table.push (p.1, p.2 + 1))[s - 258]? <;> simp
    · by_cases h256' : s < 256
      · rw [ite_eq_left h256', ite_eq_left h256']
        simp [ht]
      · rw [ite_eq_right h256', ite_eq_right h256']
        simp [ht]; cases table[s - 258]? <;> simp

private theorem lzw_match_some {encData : ByteArray} {early atMost fuel pos errPos width : Nat}
    {table : Array (Nat × Nat)} {output : ByteArray} {idx : Nat} {entry : Nat × Nat}
    (hget : table[idx]? = some entry) :
    (match table[idx]? with
     | some (fr, len) => Lzw.run encData early atMost fuel pos width table (some (output.size, len)) (Lzw.copy len fr output)
     | none => .error (.wrong ⟨errPos / 8, .data⟩)) =
    Lzw.run encData early atMost fuel pos width table (some (output.size, entry.2)) (Lzw.copy entry.2 entry.1 output) := by
  rw [hget]

private theorem lzw_copy_of_entry {tDict : List (List UInt8)} {table : Array (Nat × Nat)}
    {output : ByteArray} {idx : Nat} {sBytes : List UInt8}
    (ht_ok : TableValid tDict table output)
    (hidx_lt : idx < table.size)
    (hdict_s : tDict[idx]'(by rw [← ht_ok.size_eq]; exact hidx_lt) = sBytes) :
    (table[idx]'hidx_lt).2 = sBytes.length ∧
    Lzw.copy (table[idx]'hidx_lt).2 (table[idx]'hidx_lt).1 output = output ++ ⟨sBytes.toArray⟩ := by
  have ⟨hfr_le, hfr_ext⟩ := ht_ok.entries idx hidx_lt
  have h1 := congrArg ByteArray.size hfr_ext
  rw [ByteArray.size_extract] at h1
  have h2 : (⟨(tDict[idx]'(by rw [← ht_ok.size_eq]; exact hidx_lt)).toArray⟩ : ByteArray).size = sBytes.length := by
    rw [hdict_s]; show sBytes.toArray.size = _; exact List.size_toArray
  rw [h2] at h1
  refine ⟨by omega, ?_⟩
  rw [copy_eq_append _ _ output hfr_le, hfr_ext, hdict_s]

/-- Single decoder step on a valid code `s` matching `LzwSync`. -/
private theorem lzw_run_step {encData : ByteArray} {early atMost fuel pos width s : Nat}
    {entries : Std.HashMap (Nat × UInt8) Nat} {dict : List (List UInt8)}
    {table : Array (Nat × Nat)} {last : Option (Nat × Nat)} {output : ByteArray}
    {sBytes : List UInt8}
    (hs : entryBytes dict s = some sBytes)
    (hsync : LzwSync early entries dict table last output width sBytes[0]!)
    (hread : Lzw.bitsAt encData pos width = some s)
    (hlim : output.size ≤ atMost) :
    let table' := nextTable table last
    let dWidth' := if 2 ^ width ≤ 258 + table'.size + early && width < 12 then width + 1 else width
    table'.size = dict.length ∧
    TableValid dict table' (output ++ ⟨sBytes.toArray⟩) ∧
    Lzw.run encData early atMost (fuel + 1) pos width table last output =
      Lzw.run encData early atMost fuel (pos + width) dWidth' table'
        (some (output.size, sBytes.length)) (output ++ ⟨sBytes.toArray⟩) := by
  have hs_ne := entryBytes_ne_clear hs
  have hs_pos := entryBytes_nonempty hsync.dict_ok.len_ge_two hs
  let table' := nextTable table last
  let dWidth' := if 2 ^ width ≤ 258 + table'.size + early && width < 12 then width + 1 else width
  have hbyte_case : ∀ (hs256 : s < 256),
      Lzw.run encData early atMost fuel (pos + width) dWidth' table' (some (output.size, 1)) (output.push s.toUInt8) =
      Lzw.run encData early atMost fuel (pos + width) dWidth' table' (some (output.size, sBytes.length)) (output ++ ⟨sBytes.toArray⟩) := by
    intro hs256
    have hsBytes_eq : sBytes = [s.toUInt8] := by
      unfold entryBytes at hs; rw [ite_eq_left hs256] at hs; exact (Option.some.inj hs).symm
    rw [hsBytes_eq, ba_push_eq_append]
    rfl
  have hmain : table'.size = dict.length ∧
      TableValid dict table' (output ++ ⟨sBytes.toArray⟩) ∧
      (if s < 256 then
         Lzw.run encData early atMost fuel (pos + width) dWidth' table' (some (output.size, 1)) (output.push s.toUInt8)
       else match table'[s - 258]? with
         | some (fr, len) =>
           Lzw.run encData early atMost fuel (pos + width) dWidth' table' (some (output.size, len)) (Lzw.copy len fr output)
         | none => .error (.wrong ⟨pos / 8, .data⟩)) =
      Lzw.run encData early atMost fuel (pos + width) dWidth' table' (some (output.size, sBytes.length)) (output ++ ⟨sBytes.toArray⟩) := by
    cases hlast : last with
    | none =>
      have htab_eq : table' = table := by simp [table', nextTable, hlast]
      rw [hlast] at hsync
      rcases hsync.table_ok with ⟨hd_nil, ht_nil, _⟩
      have htab_nil : table' = #[] := by rw [htab_eq, ht_nil]
      have hs256 : s < 256 := by
        rcases entryBytes_lt hs with h | ⟨_, h⟩
        · exact h
        · rw [hd_nil] at h; simp at h; omega
      refine ⟨by rw [htab_nil, hd_nil]; rfl, by rw [htab_nil, hd_nil]; exact tableValid_empty _, ?_⟩
      rw [ite_eq_left hs256]; exact hbyte_case hs256
    | some p =>
      rcases p with ⟨pStart, pLen⟩
      rw [hlast] at hsync
      obtain ⟨hp_end, hp_pos, htab⟩ := hsync.table_ok
      by_cases ht_lt : table.size < 4096 - 258
      · have htab_eq : table' = table.push (pStart, pLen + 1) := by simp [table', nextTable, hlast, ht_lt]
        rw [ite_eq_left ht_lt] at htab
        obtain ⟨tDict, pBytes, hdict_eq, ht_ok, hp_ext⟩ := htab
        have ht_sz' : table'.size = dict.length := by
          rw [htab_eq, Array.size_push, ht_ok.size_eq, hdict_eq, List.length_append]; simp
        have htv_new : TableValid dict table' (output ++ ⟨sBytes.toArray⟩) := by
          rw [htab_eq, hdict_eq]
          exact tableValid_push ht_ok hp_end hp_ext
            (by show 0 < sBytes.toArray.size; rw [List.size_toArray]; exact hs_pos)
            (by
              rw [getElem!_pos (⟨sBytes.toArray⟩ : ByteArray) 0 (by show 0 < sBytes.toArray.size; rw [List.size_toArray]; exact hs_pos),
                  getElem!_pos sBytes 0 hs_pos]
              change sBytes.toArray[0]'(by rw [List.size_toArray]; exact hs_pos) = sBytes[0]'hs_pos
              exact List.getElem_toArray _)
        refine ⟨ht_sz', htv_new, ?_⟩
        by_cases hs256 : s < 256
        · rw [ite_eq_left hs256]; exact hbyte_case hs256
        · rw [ite_eq_right hs256]
          have hs_bounds : 258 ≤ s ∧ s < 258 + dict.length := by
            rcases entryBytes_lt hs with h | h
            · exact absurd h hs256
            · exact h
          have hdict_s : dict[s - 258]? = some sBytes := by
            unfold entryBytes at hs; rw [ite_eq_right hs256, ite_eq_left hs_bounds.1] at hs; exact hs
          by_cases hkw : s - 258 = table.size
          · have hget_kw : table'[s - 258]? = some (pStart, pLen + 1) := by
              rw [htab_eq, hkw, getElem?_pos _ _ (by rw [Array.size_push]; omega), Array.getElem_push_eq]
            rw [hget_kw]
            let c0 := sBytes[0]!
            have hsBytes_kw : sBytes = pBytes ++ [c0] := by
              rw [hdict_eq, hkw, ht_ok.size_eq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hdict_s
              exact (Option.some.inj hdict_s).symm
            have hp_sz : pBytes.length = pLen := by
              have h1 := congrArg ByteArray.size hp_ext
              rw [ByteArray.size_extract] at h1
              have h2 : (⟨pBytes.toArray⟩ : ByteArray).size = pBytes.length := by simp [ByteArray.size]
              rw [h2] at h1; omega
            have hp_first : output[pStart]! = c0 := by
              have he := ba_extract_getElem! output (start := pStart) (stop := output.size) (i := 0) (by omega) (Nat.le_refl _)
              rw [Nat.add_zero] at he
              rw [← he, hp_ext]
              have hp_pos' : 0 < pBytes.length := by omega
              rw [getElem!_pos (⟨pBytes.toArray⟩ : ByteArray) 0 (by simp [ByteArray.size, hp_pos'])]
              have hl : pBytes[0]'hp_pos' = c0 := by
                have h := congrArg (fun l => l[0]!) hsBytes_kw
                rw [getElem!_pos (pBytes ++ [c0]) 0 (by rw [List.length_append]; omega),
                    List.getElem_append_left hp_pos'] at h
                exact h.symm
              rw [← hl]
              change pBytes.toArray[0]'(by rw [List.size_toArray]; exact hp_pos') = pBytes[0]'hp_pos'
              exact List.getElem_toArray _
            have hlen_eq : pLen + 1 = sBytes.length := by rw [hsBytes_kw, List.length_append]; simp [hp_sz]
            have hcopy_eq : Lzw.copy (pLen + 1) pStart output = output ++ ⟨sBytes.toArray⟩ := by
              have hck := copy_kwkwk pLen pStart output hp_pos hp_end
              have hext_eq : output.extract pStart (pStart + pLen) = ⟨pBytes.toArray⟩ := by
                rw [hp_end]; exact hp_ext
              rw [hck, hp_first, hext_eq, ba_append_assoc]
              refine congrArg (output ++ ·) ?_
              apply ByteArray.ext; apply Array.toList_inj.1
              have h1 : (⟨pBytes.toArray⟩ ++ ⟨#[c0]⟩ : ByteArray).data.toList = pBytes ++ [c0] := by
                change (pBytes.toArray.toList ++ [c0]) = pBytes ++ [c0]; simp
              have h2 : (⟨sBytes.toArray⟩ : ByteArray).data.toList = pBytes ++ [c0] := by
                change sBytes.toArray.toList = _; rw [hsBytes_kw]
              exact h1.trans h2.symm
            dsimp only
            rw [hcopy_eq, hlen_eq]
          · have hidx_lt : s - 258 < table.size := by
              have := ht_ok.size_eq; rw [hdict_eq, List.length_append] at hs_bounds; simp at hs_bounds; omega
            have hget := htab_eq ▸ arr_getElem?_push_lt table (pStart, pLen + 1) (s - 258) hidx_lt
            have hstep_m := lzw_match_some (encData := encData) (early := early) (atMost := atMost)
              (fuel := fuel) (pos := pos + width) (errPos := pos) (width := dWidth') (output := output) hget
            have htDict_s : tDict[s - 258]'(by rw [← ht_ok.size_eq]; exact hidx_lt) = sBytes := by
              rw [hdict_eq, List.getElem?_append_left (by rw [← ht_ok.size_eq]; exact hidx_lt),
                  List.getElem?_eq_getElem (by rw [← ht_ok.size_eq]; exact hidx_lt)] at hdict_s
              exact Option.some.inj hdict_s
            have ⟨hlen_eq, hcopy_eq⟩ := lzw_copy_of_entry ht_ok hidx_lt htDict_s
            rw [hcopy_eq, hlen_eq] at hstep_m
            exact hstep_m
      · have htab_eq : table' = table := by simp [table', nextTable, hlast, ht_lt]
        rw [ite_eq_right ht_lt] at htab
        have ht_sz' : table'.size = dict.length := by rw [htab_eq]; exact htab.size_eq
        refine ⟨ht_sz', by rw [htab_eq]; exact tableValid_mono htab, ?_⟩
        by_cases hs256 : s < 256
        · rw [ite_eq_left hs256]; exact hbyte_case hs256
        · rw [ite_eq_right hs256, htab_eq]
          have hs_bounds : 258 ≤ s ∧ s < 258 + dict.length := by
            rcases entryBytes_lt hs with h | h
            · exact absurd h hs256
            · exact h
          have hidx_lt : s - 258 < table.size := by rw [htab.size_eq]; omega
          have hget := arr_getElem?_eq table (s - 258) hidx_lt
          have hstep_m := lzw_match_some (encData := encData) (early := early) (atMost := atMost)
            (fuel := fuel) (pos := pos + width) (errPos := pos) (width := dWidth') (output := output) hget
          have hdict_s : dict[s - 258]'(by rw [← htab.size_eq]; exact hidx_lt) = sBytes := by
            unfold entryBytes at hs; rw [ite_eq_right hs256, ite_eq_left hs_bounds.1] at hs
            rw [List.getElem?_eq_getElem (by rw [← htab.size_eq]; exact hidx_lt)] at hs; exact Option.some.inj hs
          have ⟨hlen_eq, hcopy_eq⟩ := lzw_copy_of_entry htab hidx_lt hdict_s
          rw [hcopy_eq, hlen_eq] at hstep_m
          exact hstep_m
  refine ⟨hmain.1, hmain.2.1, ?_⟩
  rw [lzw_run_step_eq encData early atMost fuel pos width s table last output hread hs_ne.2 hs_ne.1 hlim]
  exact hmain.2.2

private theorem lzwCodes_valid_and_run (early later atMost : Nat) (hearly : early ≤ 1)
    (allBits : List Bool) (encData : ByteArray)
    (hbits : ∀ i, i < allBits.length → bitBE encData i = allBits.getD i false)
    (hlen : allBits.length ≤ 8 * encData.size) :
    ∀ (rest : List UInt8) (seq : Option Nat) (width waited : Nat)
      (entries : Std.HashMap (Nat × UInt8) Nat) (dict : List (List UInt8))
      (table : Array (Nat × Nat)) (last : Option (Nat × Nat)) (output : ByteArray)
      (pre suf : List Bool) (fuel : Nat),
      allBits = pre ++ (lzwCodes early later rest seq width waited entries).flatMap (fun wc => bitsBE wc.1 wc.2) ++ suf →
      (lzwCodes early later rest seq width waited entries).length < fuel →
      output.size + (match seq with | none => 0 | some s => (entryBytes dict s |>.getD []).length) + rest.length ≤ atMost →
      (match seq with
       | none => dict = [] ∧ table = #[] ∧ last = none ∧ width = 9 ∧ entries = {} ∧ output = .empty
       | some s =>
         ∃ sBytes, entryBytes dict s = some sBytes ∧
           LzwSync early entries dict table last output width sBytes[0]!) →
      let expected := output ++ (match seq with | none => .empty | some s => ⟨(entryBytes dict s |>.getD []).toArray⟩) ++ ⟨rest.toArray⟩
      Lzw.run encData early atMost fuel pre.length width table last output =
        .ok (expected, (pre.length + ((lzwCodes early later rest seq width waited entries).flatMap fun wc => bitsBE wc.1 wc.2).length + 7) / 8) := by
  intro rest
  induction rest with
  | nil =>
    intro seq width waited entries dict table last output pre suf fuel hsplit hfuel hlim hstate
    cases seq with
    | none =>
      rcases hstate with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      simp only [lzwCodes, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hsplit hfuel ⊢
      cases fuel with
      | zero => simp at hfuel
      | succ f =>
        unfold Lzw.run
        have hread := bitsAt_of_prefix hbits hlen hsplit rfl (by decide) (by decide)
        rw [hread]
        dsimp only
        rw [ite_eq_left rfl]
        have hempty : (⟨[].toArray⟩ : ByteArray) = .empty := rfl
        rw [hempty, ba_append_empty, ba_append_empty]
        simp [bitsBE_length]
    | some s =>
      obtain ⟨sBytes, hs, hsync⟩ := hstate
      have hs_lt : s < 2 ^ width := lzwSync_code_lt hsync hs
      let w2 := Encode.lzwFrom.wider early width (entries.size + 1)
      have hw2_ge : 9 ≤ w2 := by
        dsimp [w2, Encode.lzwFrom.wider]
        by_cases h : (2 ^ width ≤ 257 + (entries.size + 1) + early && width < 12) = true
        · rw [ite_eq_left h]; have := hsync.w_ge; omega
        · rw [ite_eq_right h]; exact hsync.w_ge
      have hw2_le : w2 ≤ 12 := by
        dsimp [w2, Encode.lzwFrom.wider]
        by_cases h : (2 ^ width ≤ 257 + (entries.size + 1) + early && width < 12) = true
        · rw [ite_eq_left h]; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega
        · rw [ite_eq_right h]; exact hsync.w_le
      have h257_lt : 257 < 2 ^ w2 := by
        calc 257 < 512 := by decide
        _ = 2 ^ 9 := by decide
        _ ≤ 2 ^ w2 := Nat.pow_le_pow_right (by decide) hw2_ge
      simp only [lzwCodes, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_cons, List.length_nil] at hsplit hfuel ⊢
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
      have hread1 := bitsAt_of_prefix hbits hlen (pre := pre) (mid := bitsBE width s) (suf := bitsBE w2 257 ++ suf)
        (by rw [hsplit]; dsimp only [w2]; simp only [List.append_assoc]) rfl (by have := hsync.w_le; omega) hs_lt
      have hread2 := bitsAt_of_prefix hbits hlen (pre := pre ++ bitsBE width s) (mid := bitsBE w2 257) (suf := suf)
        (by rw [hsplit]; dsimp only [w2]; simp only [List.append_assoc]) rfl (by omega) h257_lt
      rw [show (pre ++ bitsBE width s).length = pre.length + width by simp [bitsBE_length]] at hread2
      have hlim_out : output.size ≤ atMost := by simp [hs] at hlim; omega
      have ⟨ht_sz, _, hrun1⟩ := lzw_run_step (fuel := f + 1) hs hsync hread1 hlim_out
      have hdw : (if 2 ^ width ≤ 258 + (nextTable table last).size + early && width < 12 then width + 1 else width) = w2 := by
        rw [ht_sz]; dsimp [w2, Encode.lzwFrom.wider]; rw [hsync.dict_ok.size_eq]
        rw [show 258 + dict.length = 257 + (dict.length + 1) by omega]
      rw [hrun1, hdw]
      unfold Lzw.run
      rw [hread2]; dsimp only
      rw [ite_eq_left rfl, hs]
      have hempty : (⟨[].toArray⟩ : ByteArray) = .empty := rfl
      rw [hempty, ba_append_empty]
      simp only [bitsBE_length, List.length_append]
      congr 1; congr 1; congr 1; omega
  | cons c rest ih =>
    intro seq width waited entries dict table last output pre suf fuel hsplit hfuel hlim hstate
    cases seq with
    | none =>
      rcases hstate with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      simp only [lzwCodes] at hsplit hfuel ⊢
      have hsync : LzwSync early {} [] #[] none .empty 9 ([c.toNat.toUInt8])[0]! :=
        ⟨dictValid_empty, by decide, by decide, fun _ => by show 257 + ([] : List (List UInt8)).length + early < 512; simp; omega, ⟨rfl, rfl, rfl⟩⟩
      have hstep := ih (some c.toNat) 9 waited {} [] #[] none .empty pre suf fuel hsplit hfuel
        (by simp [entryBytes, c.toNat_lt] at hlim ⊢; omega)
        ⟨[c.toNat.toUInt8], by simp [entryBytes, c.toNat_lt], hsync⟩
      have hres : Lzw.run encData early atMost fuel pre.length 9 #[] none .empty =
          .ok (.empty ++ ⟨#[c]⟩ ++ ⟨rest.toArray⟩,
            (pre.length + ((lzwCodes early later rest (some c.toNat) 9 waited {}).flatMap fun wc => bitsBE wc.1 wc.2).length + 7) / 8) := by
        simpa [entryBytes, c.toNat_lt, u8_toUInt8_toNat] using hstep
      rw [hres, ba_empty_append, ba_empty_append]
      congr 1
    | some s =>
      obtain ⟨sBytes, hs, hsync⟩ := hstate
      have hs_pos := entryBytes_nonempty hsync.dict_ok.len_ge_two hs
      simp only [lzwCodes] at hsplit hfuel ⊢
      cases hent : entries[(s, c)]? with
      | some longer =>
        simp only [hent] at hsplit hfuel ⊢
        obtain ⟨bs, hbs, hlo, hhi, hget⟩ := hsync.dict_ok.fwd s c longer hent
        have hbs_eq : bs = sBytes := by rw [hs] at hbs; exact (Option.some.inj hbs).symm
        subst bs
        have hlong_eb : entryBytes dict longer = some (sBytes ++ [c]) := by
          unfold entryBytes; rw [ite_eq_right (by omega), ite_eq_left hlo, hget]
        have hfirst_eq : (sBytes ++ [c])[0]! = sBytes[0]! := by
          rw [getElem!_pos _ 0 (by rw [List.length_append]; omega),
              getElem!_pos _ 0 hs_pos, List.getElem_append_left hs_pos]
        have hstep := ih (some longer) width waited entries dict table last output pre suf fuel hsplit hfuel
          (by simp [hs, hlong_eb] at hlim ⊢; omega)
          ⟨sBytes ++ [c], hlong_eb, by rwa [hfirst_eq]⟩
        dsimp only at hstep ⊢
        rw [hlong_eb] at hstep
        have happ : (⟨sBytes.toArray⟩ : ByteArray) ++ ⟨(c :: rest).toArray⟩ =
            ⟨(sBytes ++ [c]).toArray⟩ ++ ⟨rest.toArray⟩ := by
          apply ByteArray.ext; apply Array.toList_inj.1
          change (sBytes.toArray.toList ++ (c :: rest).toArray.toList) = ((sBytes ++ [c]).toArray.toList ++ rest.toArray.toList)
          simp [List.append_assoc]
        have hs_eq : (entryBytes dict s).getD [] = sBytes := by rw [hs]; rfl
        rw [hs_eq]
        simpa [ba_append_assoc, happ] using hstep
      | none =>
        simp only [hent] at hsplit hfuel ⊢
        have hs_lt : s < 2 ^ width := lzwSync_code_lt hsync hs
        let isNew := entries.size < 4096 - 258
        let entries' := if isNew then entries.insert (s, c) (258 + entries.size) else entries
        let dict' := if dict.length < 4096 - 258 then dict ++ [sBytes ++ [c]] else dict
        have hdict'_ok : DictValid entries' dict' := by
          by_cases hnew : dict.length < 4096 - 258
          · dsimp [entries', dict', isNew]
            rw [ite_eq_left (by rw [hsync.dict_ok.size_eq]; exact hnew), ite_eq_left hnew]
            exact dictValid_insert hsync.dict_ok hent hs hnew
          · dsimp [entries', dict', isNew]
            rw [ite_eq_right (by rw [hsync.dict_ok.size_eq]; exact hnew), ite_eq_right hnew]
            exact hsync.dict_ok
        let table' := nextTable table last
        let dWidth' := if 2 ^ width ≤ 258 + table'.size + early && width < 12 then width + 1 else width
        let out' := output ++ ⟨sBytes.toArray⟩
        have happ : output ++ ⟨sBytes.toArray⟩ ++ ⟨(c :: rest).toArray⟩ =
            out' ++ ⟨[c.toNat.toUInt8].toArray⟩ ++ ⟨rest.toArray⟩ := by
          apply ByteArray.ext; apply Array.toList_inj.1
          dsimp [out']
          change (output.data.toList ++ sBytes.toArray.toList ++ (c :: rest).toArray.toList) =
            (output.data.toList ++ sBytes.toArray.toList ++ [c.toNat.toUInt8].toArray.toList ++ rest.toArray.toList)
          simp [List.append_assoc]
        have hout'_sz : out'.size = output.size + sBytes.length := by
          dsimp [out']; rw [ByteArray.size_append]; congr 1
        have hlim_out : output.size ≤ atMost := by simp [hs] at hlim; omega
        change allBits = pre ++ (if entries'.size = 4096 - 258 then
            if waited = later then (width, s) :: (12, 256) :: lzwCodes early later rest (some c.toNat) 9 0 {}
            else (width, s) :: lzwCodes early later rest (some c.toNat) 12 (waited + 1) entries'
          else (width, s) :: lzwCodes early later rest (some c.toNat) (Encode.lzwFrom.wider early width entries'.size) waited entries').flatMap (fun wc => bitsBE wc.1 wc.2) ++ suf at hsplit
        change (if entries'.size = 4096 - 258 then
            if waited = later then (width, s) :: (12, 256) :: lzwCodes early later rest (some c.toNat) 9 0 {}
            else (width, s) :: lzwCodes early later rest (some c.toNat) 12 (waited + 1) entries'
          else (width, s) :: lzwCodes early later rest (some c.toNat) (Encode.lzwFrom.wider early width entries'.size) waited entries').length < fuel at hfuel
        by_cases hfull : entries'.size = 4096 - 258
        · have hdict'_len : dict'.length = 4096 - 258 := by rw [← hdict'_ok.size_eq, hfull]
          have hnew_ge : 4096 - 258 - 1 ≤ dict.length := by
            by_cases hnew : dict.length < 4096 - 258
            · dsimp [dict'] at hdict'_len; rw [ite_eq_left hnew, List.length_append] at hdict'_len; simp at hdict'_len; omega
            · omega
          have hw12_eq : width = 12 := by
            by_cases hw12 : width < 12
            · have hb := hsync.w_bound hw12
              have hpow : 2 ^ width ≤ 2048 := Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : width ≤ 11)) (by decide)
              omega
            · have := hsync.w_le; omega
          have hdw_12 : dWidth' = 12 := by
            dsimp [dWidth']; rw [hw12_eq]
            rw [ite_eq_right (by simp)]
          by_cases hwait : waited = later
          · rw [ite_eq_left hfull, ite_eq_left hwait] at hsplit hfuel ⊢
            simp only [List.length_cons] at hfuel
            simp only [List.flatMap_cons] at hsplit ⊢
            obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
            have hread_s := bitsAt_of_prefix hbits hlen (pre := pre) (mid := bitsBE width s)
              (suf := bitsBE 12 256 ++ (lzwCodes early later rest (some c.toNat) 9 0 {}).flatMap (fun wc => bitsBE wc.1 wc.2) ++ suf)
              (by rw [hsplit]; simp only [List.append_assoc]) rfl (by omega) hs_lt
            have hread_256 := bitsAt_of_prefix hbits hlen (pre := pre ++ bitsBE width s) (mid := bitsBE 12 256)
              (suf := (lzwCodes early later rest (some c.toNat) 9 0 {}).flatMap (fun wc => bitsBE wc.1 wc.2) ++ suf)
              (by rw [hsplit]; simp only [List.append_assoc]) rfl (by decide) (by decide)
            rw [show (pre ++ bitsBE width s).length = pre.length + width by simp [bitsBE_length]] at hread_256
            have ⟨_, _, hrun1⟩ := lzw_run_step (fuel := f + 1) hs hsync hread_s hlim_out
            have hsync_rst : LzwSync early {} [] #[] none out' 9 ([c.toNat.toUInt8])[0]! :=
              ⟨dictValid_empty, by decide, by decide, fun _ => by change 257 + ([] : List (List UInt8)).length + early < 512; simp; omega, ⟨rfl, rfl, rfl⟩⟩
            have hstep := ih (some c.toNat) 9 0 {} [] #[] none out' (pre ++ bitsBE width s ++ bitsBE 12 256) suf f
              (by rw [hsplit]; simp only [List.append_assoc]) (by omega)
              (by
                dsimp only
                have hget_s : (entryBytes dict s).getD [] = sBytes := by rw [hs]; rfl
                have hc_eb : (entryBytes [] c.toNat).getD [] = [c.toNat.toUInt8] := by simp [entryBytes, c.toNat_lt]
                rw [hc_eb, hout'_sz]; dsimp only at hlim; rw [hget_s] at hlim
                simp only [List.length_cons, List.length_nil] at hlim ⊢; omega)
              ⟨[c.toNat.toUInt8], by simp [entryBytes, c.toNat_lt], hsync_rst⟩
            rw [show (pre ++ bitsBE width s ++ bitsBE 12 256).length = pre.length + width + 12 by simp [bitsBE_length, Nat.add_assoc]] at hstep
            rw [hrun1]
            change Lzw.run encData early atMost (f + 1) (pre.length + width) dWidth' table' (some (output.size, sBytes.length)) out' = _
            rw [hdw_12]
            unfold Lzw.run
            rw [hread_256]; dsimp only
            rw [ite_eq_right (by decide : (256 : Nat) ≠ 257), ite_eq_left rfl, hstep, hs]
            simp [entryBytes, c.toNat_lt, bitsBE_length, Nat.add_assoc, happ]
          · simp only [ite_eq_left hfull, ite_eq_right hwait, List.flatMap_cons, List.length_cons] at hsplit hfuel ⊢
            obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
            have hread_s := bitsAt_of_prefix hbits hlen (pre := pre) (mid := bitsBE width s)
              (suf := (lzwCodes early later rest (some c.toNat) 12 (waited + 1) entries').flatMap (fun wc => bitsBE wc.1 wc.2) ++ suf)
              (by rw [hsplit]; simp only [List.append_assoc]) rfl (by omega) hs_lt
            have ⟨ht'_sz, htv_dict, hrun1⟩ := lzw_run_step (fuel := f) hs hsync hread_s hlim_out
            have hsync' : LzwSync early entries' dict' table' (some (output.size, sBytes.length)) out' 12 ([c.toNat.toUInt8])[0]! := by
              refine ⟨hdict'_ok, by decide, by decide, fun h => absurd h (Nat.lt_irrefl _), hout'_sz.symm, hs_pos, ?_⟩
              by_cases hlt_t : table'.size < 4096 - 258
              · rw [ite_eq_left hlt_t]
                have hnew_d : dict.length < 4096 - 258 := by rw [← ht'_sz]; exact hlt_t
                have hdict'_eq : dict' = dict ++ [sBytes ++ [c]] := by dsimp [dict']; exact ite_eq_left hnew_d
                have hext : out'.extract output.size out'.size = ⟨sBytes.toArray⟩ := by
                  rw [hout'_sz]
                  have hsz_b : (⟨sBytes.toArray⟩ : ByteArray).size = sBytes.length := List.size_toArray
                  simpa [ba_append_empty, hsz_b] using ba_extract_append_exact output ⟨sBytes.toArray⟩ .empty
                refine ⟨dict, sBytes, by rw [hdict'_eq]; simp, htv_dict, hext⟩
              · rw [ite_eq_right hlt_t]
                have hdict'_eq : dict' = dict := by dsimp [dict']; exact ite_eq_right (by rw [← ht'_sz]; exact hlt_t)
                rw [hdict'_eq]; exact htv_dict
            have hstep := ih (some c.toNat) 12 (waited + 1) entries' dict' table' (some (output.size, sBytes.length)) out'
              (pre ++ bitsBE width s) suf f
              (by rw [hsplit]; simp only [List.append_assoc]) (by omega)
              (by
                dsimp only
                have hget_s : (entryBytes dict s).getD [] = sBytes := by rw [hs]; rfl
                have hc_eb : (entryBytes dict' c.toNat).getD [] = [c.toNat.toUInt8] := by simp [entryBytes, c.toNat_lt]
                rw [hc_eb, hout'_sz]; dsimp only at hlim; rw [hget_s] at hlim
                simp only [List.length_cons, List.length_nil] at hlim ⊢; omega)
              ⟨[c.toNat.toUInt8], by simp [entryBytes, c.toNat_lt], hsync'⟩
            rw [show (pre ++ bitsBE width s).length = pre.length + width by simp [bitsBE_length]] at hstep
            rw [hrun1]
            change Lzw.run encData early atMost f (pre.length + width) dWidth' table' (some (output.size, sBytes.length)) out' = _
            rw [hdw_12, hstep, hs]
            simp only [entryBytes, c.toNat_lt, ite_eq_left, Option.getD_some, happ]
            exact congrArg Except.ok (Prod.ext rfl (by
              dsimp only
              have : ∀ (k : Nat), k = (width + ((lzwCodes early later rest (some c.toNat) 12 (waited + 1) entries').flatMap (fun wc => bitsBE wc.1 wc.2)).length) →
                  (pre.length + width + ((lzwCodes early later rest (some c.toNat) 12 (waited + 1) entries').flatMap (fun wc => bitsBE wc.1 wc.2)).length + 7) / 8 =
                  (pre.length + k + 7) / 8 := by intro k hk; rw [hk]; congr 1; omega
              apply this
              rw [show (if entries.size < 4096 - 258 then entries.insert (s, c) (258 + entries.size) else entries) = entries' from rfl]
              simp only [List.flatMap_cons, List.length_append, bitsBE_length, ite_eq_left hfull]))
        · rw [ite_eq_right hfull] at hsplit hfuel ⊢
          simp only [List.flatMap_cons] at hsplit hfuel ⊢
          obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
          have hnew : dict.length < 4096 - 258 := by
            by_cases h : dict.length < 4096 - 258
            · exact h
            · exfalso; apply hfull
              dsimp [entries', isNew]; rw [ite_eq_right (by rw [hsync.dict_ok.size_eq]; exact h), hsync.dict_ok.size_eq]
              have := hsync.dict_ok.size_le; omega
          have hdict'_eq : dict' = dict ++ [sBytes ++ [c]] := by dsimp [dict']; exact ite_eq_left hnew
          have hdict'_sz : dict'.length = dict.length + 1 := by rw [hdict'_eq, List.length_append]; simp
          have hent'_sz : entries'.size = dict.length + 1 := by rw [hdict'_ok.size_eq, hdict'_sz]
          have hread_s := bitsAt_of_prefix hbits hlen (pre := pre) (mid := bitsBE width s)
            (suf := (lzwCodes early later rest (some c.toNat) (Encode.lzwFrom.wider early width entries'.size) waited entries').flatMap (fun wc => bitsBE wc.1 wc.2) ++ suf)
            (by rw [hsplit]; simp only [List.append_assoc]) rfl (by have := hsync.w_le; omega) hs_lt
          have ⟨ht'_sz, htv_dict, hrun1⟩ := lzw_run_step (fuel := f) hs hsync hread_s hlim_out
          have hdw_match : dWidth' = Encode.lzwFrom.wider early width entries'.size := by
            dsimp [dWidth', Encode.lzwFrom.wider]; rw [ht'_sz, hent'_sz]
            rw [show 258 + dict.length = 257 + (dict.length + 1) by omega]
          have hsync' : LzwSync early entries' dict' table' (some (output.size, sBytes.length)) out' dWidth' ([c.toNat.toUInt8])[0]! := by
            refine ⟨hdict'_ok, ?_, ?_, ?_, hout'_sz.symm, hs_pos, ?_⟩
            · dsimp [dWidth']
              by_cases hc : (2 ^ width ≤ 258 + table'.size + early && width < 12) = true
              · rw [ite_eq_left hc]; have := hsync.w_ge; omega
              · rw [ite_eq_right hc]; exact hsync.w_ge
            · dsimp [dWidth']
              by_cases hc : (2 ^ width ≤ 258 + table'.size + early && width < 12) = true
              · rw [ite_eq_left hc]; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; omega
              · rw [ite_eq_right hc]; exact hsync.w_le
            · intro hlt12
              rw [hdw_match] at hlt12 ⊢
              dsimp [Encode.lzwFrom.wider] at hlt12 ⊢
              rw [hent'_sz] at hlt12 ⊢
              by_cases hcond : (2 ^ width ≤ 257 + (dict.length + 1) + early && width < 12) = true
              · rw [ite_eq_left hcond] at hlt12 ⊢
                rw [hdict'_sz]
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                have hb := hsync.w_bound hcond.2
                have : 2 ^ (width + 1) = 2 * 2 ^ width := by rw [Nat.pow_succ]; omega
                omega
              · rw [ite_eq_right hcond] at hlt12 ⊢
                rw [hdict'_sz]
                have : ¬(2 ^ width ≤ 257 + (dict.length + 1) + early) := by
                  intro hle; apply hcond; simp [hlt12, hle]
                omega
            · rw [ite_eq_left (by rw [ht'_sz]; exact hnew)]
              have hext : out'.extract output.size out'.size = ⟨sBytes.toArray⟩ := by
                rw [hout'_sz]
                have hsz_b : (⟨sBytes.toArray⟩ : ByteArray).size = sBytes.length := List.size_toArray
                simpa [ba_append_empty, hsz_b] using ba_extract_append_exact output ⟨sBytes.toArray⟩ .empty
              refine ⟨dict, sBytes, by rw [hdict'_eq]; simp, htv_dict, hext⟩
          have hstep := ih (some c.toNat) dWidth' waited entries' dict' table' (some (output.size, sBytes.length)) out'
            (pre ++ bitsBE width s) suf f
            (by rw [hsplit, hdw_match]; simp only [List.append_assoc]) (by
              rw [← hdw_match] at hfuel; simp only [List.length_cons] at hfuel; omega)
            (by
              dsimp only
              have hget_s : (entryBytes dict s).getD [] = sBytes := by rw [hs]; rfl
              have hc_eb : (entryBytes dict' c.toNat).getD [] = [c.toNat.toUInt8] := by simp [entryBytes, c.toNat_lt]
              rw [hc_eb, hout'_sz]; dsimp only at hlim; rw [hget_s] at hlim
              simp only [List.length_cons, List.length_nil] at hlim ⊢; omega)
            ⟨[c.toNat.toUInt8], by simp [entryBytes, c.toNat_lt], hsync'⟩
          rw [show (pre ++ bitsBE width s).length = pre.length + width by simp [bitsBE_length]] at hstep
          rw [hrun1, hstep, ← hdw_match, hs]
          simp only [entryBytes, c.toNat_lt, bitsBE_length, List.length_append, ite_eq_left, Option.getD_some, happ]
          exact congrArg Except.ok (Prod.ext rfl (by
            dsimp only
            have : ∀ (k : Nat), k = (width + ((lzwCodes early later rest (some c.toNat) dWidth' waited entries').flatMap (fun wc => bitsBE wc.1 wc.2)).length) →
                (pre.length + width + ((lzwCodes early later rest (some c.toNat) dWidth' waited entries').flatMap (fun wc => bitsBE wc.1 wc.2)).length + 7) / 8 =
                (pre.length + k + 7) / 8 := by intro k hk; rw [hk]; congr 1; omega
            apply this
            rw [hdw_match]))

private theorem lzwCodes_all_valid (early later : Nat) (hearly : early ≤ 1)
    (rest : List UInt8) (seq : Option Nat) (width waited : Nat)
    (entries : Std.HashMap (Nat × UInt8) Nat) (dict : List (List UInt8))
    (table : Array (Nat × Nat)) (last : Option (Nat × Nat)) (output : ByteArray)
    (hstate : match seq with
       | none => dict = [] ∧ table = #[] ∧ last = none ∧ width = 9 ∧ entries = {} ∧ output = .empty
       | some s =>
         ∃ sBytes, entryBytes dict s = some sBytes ∧
           LzwSync early entries dict table last output width sBytes[0]!) :
    ∀ wc ∈ lzwCodes early later rest seq width waited entries, 9 ≤ wc.1 ∧ wc.1 ≤ 12 ∧ wc.2 < 2 ^ wc.1 := by
  induction rest generalizing seq width waited entries dict table last output with
  | nil =>
    cases seq with
    | none =>
      rcases hstate with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      intro wc hwc; simp only [lzwCodes, List.mem_singleton] at hwc; rw [hwc]; decide
    | some s =>
      obtain ⟨sBytes, hs, hsync⟩ := hstate
      intro wc hwc; simp only [lzwCodes, List.mem_cons] at hwc
      rcases hwc with rfl | hwc
      · exact ⟨hsync.w_ge, hsync.w_le, lzwSync_code_lt hsync hs⟩
      · have hwc' : wc = (Encode.lzwFrom.wider early width (entries.size + 1), 257) := by
          simpa using hwc
        rw [hwc']
        have hw2_ge : 9 ≤ Encode.lzwFrom.wider early width (entries.size + 1) := by
          dsimp [Encode.lzwFrom.wider]; by_cases h : (2 ^ width ≤ 257 + (entries.size + 1) + early && width < 12) = true
          · rw [ite_eq_left h]; have := hsync.w_ge; omega
          · rw [ite_eq_right h]; exact hsync.w_ge
        have hw2_le : Encode.lzwFrom.wider early width (entries.size + 1) ≤ 12 := by
          dsimp [Encode.lzwFrom.wider]; by_cases h : (2 ^ width ≤ 257 + (entries.size + 1) + early && width < 12) = true
          · rw [ite_eq_left h]; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega
          · rw [ite_eq_right h]; exact hsync.w_le
        refine ⟨hw2_ge, hw2_le, ?_⟩
        calc 257 < 512 := by decide
        _ = 2 ^ 9 := by decide
        _ ≤ 2 ^ Encode.lzwFrom.wider early width (entries.size + 1) := Nat.pow_le_pow_right (by decide) hw2_ge
  | cons c rest ih =>
    cases seq with
    | none =>
      rcases hstate with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      simp only [lzwCodes]
      have hsync : LzwSync early {} [] #[] none .empty 9 ([c.toNat.toUInt8])[0]! :=
        ⟨dictValid_empty, by decide, by decide, fun _ => by change 257 + ([] : List (List UInt8)).length + early < 512; simp; omega, ⟨rfl, rfl, rfl⟩⟩
      exact ih (some c.toNat) 9 waited {} [] #[] none .empty
        ⟨[c.toNat.toUInt8], by simp [entryBytes, c.toNat_lt], hsync⟩
    | some s =>
      obtain ⟨sBytes, hs, hsync⟩ := hstate
      have hs_pos := entryBytes_nonempty hsync.dict_ok.len_ge_two hs
      simp only [lzwCodes]
      cases hent : entries[(s, c)]? with
      | some longer =>
        obtain ⟨bs, hbs, hlo, hhi, hget⟩ := hsync.dict_ok.fwd s c longer hent
        have hbs_eq : bs = sBytes := by rw [hs] at hbs; injection hbs with h; exact h.symm
        subst bs
        have hlong_eb : entryBytes dict longer = some (sBytes ++ [c]) := by
          unfold entryBytes; rw [ite_eq_right (by omega), ite_eq_left hlo, hget]
        have hfirst_eq : (sBytes ++ [c])[0]! = sBytes[0]! := by
          rw [getElem!_pos _ 0 (by rw [List.length_append]; omega),
              getElem!_pos _ 0 hs_pos, List.getElem_append_left hs_pos]
        exact ih (some longer) width waited entries dict table last output
          ⟨sBytes ++ [c], hlong_eb, by rwa [hfirst_eq]⟩
      | none =>
        have hs_lt : s < 2 ^ width := lzwSync_code_lt hsync hs
        let entries' := if entries.size < 4096 - 258 then entries.insert (s, c) (258 + entries.size) else entries
        let dict' := if dict.length < 4096 - 258 then dict ++ [sBytes ++ [c]] else dict
        have hdict'_ok : DictValid entries' dict' := by
          by_cases hnew : dict.length < 4096 - 258
          · dsimp [entries', dict']
            rw [ite_eq_left (by rw [hsync.dict_ok.size_eq]; exact hnew), ite_eq_left hnew]
            exact dictValid_insert hsync.dict_ok hent hs hnew
          · dsimp [entries', dict']
            rw [ite_eq_right (by rw [hsync.dict_ok.size_eq]; exact hnew), ite_eq_right hnew]
            exact hsync.dict_ok
        by_cases hfull : entries'.size = 4096 - 258
        · rw [ite_eq_left hfull]
          by_cases hwait : waited = later
          · simp only [ite_eq_left hwait]
            intro wc hwc; simp only [List.mem_cons] at hwc
            rcases hwc with rfl | rfl | hwc
            · exact ⟨hsync.w_ge, hsync.w_le, hs_lt⟩
            · decide
            · have hsync_rst : LzwSync early {} [] #[] none (output ++ ⟨sBytes.toArray⟩) 9 ([c.toNat.toUInt8])[0]! :=
                ⟨dictValid_empty, by decide, by decide, fun _ => by change 257 + ([] : List (List UInt8)).length + early < 512; simp; omega, ⟨rfl, rfl, rfl⟩⟩
              exact ih (some c.toNat) 9 0 {} [] #[] none (output ++ ⟨sBytes.toArray⟩)
                ⟨[c.toNat.toUInt8], by simp [entryBytes, c.toNat_lt], hsync_rst⟩ wc hwc
          · simp only [ite_eq_right hwait]
            intro wc hwc; simp only [List.mem_cons] at hwc
            rcases hwc with rfl | hwc
            · exact ⟨hsync.w_ge, hsync.w_le, hs_lt⟩
            · let table' := nextTable table last
              have hsync' : LzwSync early entries' dict' table' (some (output.size, sBytes.length)) (output ++ ⟨sBytes.toArray⟩) 12 ([c.toNat.toUInt8])[0]! := by
                refine ⟨hdict'_ok, by decide, by decide, fun h => absurd h (Nat.lt_irrefl _), ?_⟩
                refine ⟨by rw [ByteArray.size_append]; show _ = _ + sBytes.toArray.size; rw [List.size_toArray], hs_pos, ?_⟩
                cases hlast : last with
                | none =>
                  have htab_eq : table' = #[] := by
                    rw [hlast] at hsync; rcases hsync.table_ok with ⟨_, ht_nil, _⟩
                    simp [table', nextTable, hlast, ht_nil]
                  rw [hlast] at hsync; rcases hsync.table_ok with ⟨hd_nil, _, _⟩
                  have hnew : ([] : List (List UInt8)).length < 4096 - 258 := by decide
                  have hdict'_eq : dict' = [sBytes ++ [c]] := by dsimp [dict']; rw [hd_nil]; exact ite_eq_left hnew
                  rw [htab_eq, ite_eq_left (by decide)]
                  refine ⟨[], sBytes, by rw [hdict'_eq]; simp, tableValid_empty _, (by simpa [ba_append_empty] using ba_extract_append_exact output ⟨sBytes.toArray⟩ .empty)⟩
                | some p =>
                  rcases p with ⟨pStart, pLen⟩
                  rw [hlast] at hsync; obtain ⟨hp_end, hp_pos, htab⟩ := hsync.table_ok
                  by_cases ht_lt : table.size < 4096 - 258
                  · have htab_eq : table' = table.push (pStart, pLen + 1) := by simp [table', nextTable, hlast, ht_lt]
                    rw [ite_eq_left ht_lt] at htab
                    obtain ⟨tDict, pBytes, hdict_eq, ht_ok, hp_ext⟩ := htab
                    have ht_sz' : table'.size = dict.length := by
                      rw [htab_eq, Array.size_push, ht_ok.size_eq, hdict_eq, List.length_append]; simp
                    have htv_new : TableValid dict table' (output ++ ⟨sBytes.toArray⟩) := by
                      rw [htab_eq, hdict_eq]
                      exact tableValid_push ht_ok hp_end hp_ext
                        (by show 0 < sBytes.toArray.size; rw [List.size_toArray]; exact hs_pos)
                        (by
                          rw [getElem!_pos (⟨sBytes.toArray⟩ : ByteArray) 0 (by show 0 < sBytes.toArray.size; rw [List.size_toArray]; exact hs_pos),
                              getElem!_pos sBytes 0 hs_pos]
                          change sBytes.toArray[0]'(by rw [List.size_toArray]; exact hs_pos) = sBytes[0]'hs_pos
                          exact List.getElem_toArray _)
                    by_cases hlt2 : table'.size < 4096 - 258
                    · rw [ite_eq_left hlt2]
                      have hdict'_eq : dict' = dict ++ [sBytes ++ [c]] := by dsimp [dict']; exact ite_eq_left (by omega)
                      refine ⟨dict, sBytes, by rw [hdict'_eq]; simp, htv_new, (by simpa [ba_append_empty] using ba_extract_append_exact output ⟨sBytes.toArray⟩ .empty)⟩
                    · rw [ite_eq_right hlt2]
                      have hdict'_eq : dict' = dict := by dsimp [dict']; exact ite_eq_right (by omega)
                      rw [hdict'_eq]; exact htv_new
                  · have htab_eq : table' = table := by simp [table', nextTable, hlast, ht_lt]
                    rw [ite_eq_right ht_lt] at htab
                    rw [htab_eq, ite_eq_right ht_lt]
                    have hdict'_eq : dict' = dict := by dsimp [dict']; exact ite_eq_right (by rw [← htab.size_eq]; exact ht_lt)
                    rw [hdict'_eq]; exact tableValid_mono htab
              exact ih (some c.toNat) 12 (waited + 1) entries' dict' table' (some (output.size, sBytes.length))
                (output ++ ⟨sBytes.toArray⟩) ⟨[c.toNat.toUInt8], by simp [entryBytes, c.toNat_lt], hsync'⟩ wc hwc
        · rw [ite_eq_right hfull]
          intro wc hwc; simp only [List.mem_cons] at hwc
          rcases hwc with rfl | hwc
          · exact ⟨hsync.w_ge, hsync.w_le, hs_lt⟩
          · have hnew : dict.length < 4096 - 258 := by
              by_cases h : dict.length < 4096 - 258; · exact h
              · exfalso; apply hfull; dsimp [entries']
                rw [ite_eq_right (by rw [hsync.dict_ok.size_eq]; exact h), hsync.dict_ok.size_eq]
                have := hsync.dict_ok.size_le; omega
            have hdict'_eq : dict' = dict ++ [sBytes ++ [c]] := by dsimp [dict']; exact ite_eq_left hnew
            have hdict'_sz : dict'.length = dict.length + 1 := by rw [hdict'_eq, List.length_append]; simp
            have hent'_sz : entries'.size = dict.length + 1 := by rw [hdict'_ok.size_eq, hdict'_sz]
            let w' := Encode.lzwFrom.wider early width entries'.size
            let table' := match last with
              | some (pStart, pLen) => if table.size < 4096 - 258 then table.push (pStart, pLen + 1) else table
              | none => table
            have hsync' : LzwSync early entries' dict' table' (some (output.size, sBytes.length)) (output ++ ⟨sBytes.toArray⟩) w' ([c.toNat.toUInt8])[0]! := by
              refine ⟨hdict'_ok, ?_, ?_, ?_, ?_⟩
              · dsimp [w', Encode.lzwFrom.wider]
                by_cases hc : (2 ^ width ≤ 257 + entries'.size + early && width < 12) = true
                · rw [ite_eq_left hc]; have := hsync.w_ge; omega
                · rw [ite_eq_right hc]; exact hsync.w_ge
              · dsimp [w', Encode.lzwFrom.wider]
                by_cases hc : (2 ^ width ≤ 257 + entries'.size + early && width < 12) = true
                · rw [ite_eq_left hc]; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; omega
                · rw [ite_eq_right hc]; exact hsync.w_le
              · intro hlt12
                dsimp [w', Encode.lzwFrom.wider] at hlt12 ⊢
                rw [hent'_sz] at hlt12 ⊢
                by_cases hcond : (2 ^ width ≤ 257 + (dict.length + 1) + early && width < 12) = true
                · rw [ite_eq_left hcond] at hlt12 ⊢
                  rw [hdict'_sz]
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                  have hb := hsync.w_bound hcond.2
                  have : 2 ^ (width + 1) = 2 * 2 ^ width := by rw [Nat.pow_succ]; omega
                  omega
                · rw [ite_eq_right hcond] at hlt12 ⊢
                  rw [hdict'_sz]
                  have : ¬(2 ^ width ≤ 257 + (dict.length + 1) + early) := by
                    intro hle; apply hcond; simp [hlt12, hle]
                  omega
              · refine ⟨by rw [ByteArray.size_append]; show _ = _ + sBytes.toArray.size; rw [List.size_toArray], hs_pos, ?_⟩
                cases hlast : last with
                | none =>
                  have htab_eq : table' = table := by simp [table', hlast]
                  rw [hlast] at hsync; rcases hsync.table_ok with ⟨hd_nil, ht_nil, _⟩
                  rw [htab_eq, ht_nil, ite_eq_left (by decide)]
                  refine ⟨[], sBytes, by rw [hdict'_eq, hd_nil]; simp, tableValid_empty _, (by simpa [ba_append_empty] using ba_extract_append_exact output ⟨sBytes.toArray⟩ .empty)⟩
                | some p =>
                  rcases p with ⟨pStart, pLen⟩
                  rw [hlast] at hsync; obtain ⟨hp_end, hp_pos, htab⟩ := hsync.table_ok
                  have ht_lt : table.size < 4096 - 258 := by
                    by_cases h : table.size < 4096 - 258
                    · exact h
                    · rw [ite_eq_right h] at htab; have := htab.size_eq; omega
                  have htab_eq : table' = table.push (pStart, pLen + 1) := by simp [table', hlast, ht_lt]
                  rw [ite_eq_left ht_lt] at htab
                  obtain ⟨tDict, pBytes, hdict_eq, ht_ok, hp_ext⟩ := htab
                  have ht_sz' : table'.size = dict.length := by
                    rw [htab_eq, Array.size_push, ht_ok.size_eq, hdict_eq, List.length_append]; simp
                  rw [ite_eq_left (by omega)]
                  have htv_new : TableValid dict table' (output ++ ⟨sBytes.toArray⟩) := by
                    rw [htab_eq, hdict_eq]
                    exact tableValid_push ht_ok hp_end hp_ext
                      (by show 0 < sBytes.toArray.size; rw [List.size_toArray]; exact hs_pos)
                      (by
                        rw [getElem!_pos (⟨sBytes.toArray⟩ : ByteArray) 0 (by show 0 < sBytes.toArray.size; rw [List.size_toArray]; exact hs_pos),
                            getElem!_pos sBytes 0 hs_pos]
                        change sBytes.toArray[0]'(by rw [List.size_toArray]; exact hs_pos) = sBytes[0]'hs_pos
                        exact List.getElem_toArray _)
                  refine ⟨dict, sBytes, by rw [hdict'_eq]; simp, htv_new, (by simpa [ba_append_empty] using ba_extract_append_exact output ⟨sBytes.toArray⟩ .empty)⟩
            exact ih (some c.toNat) w' waited entries' dict' table' (some (output.size, sBytes.length))
              (output ++ ⟨sBytes.toArray⟩) ⟨[c.toNat.toUInt8], by simp [entryBytes, c.toNat_lt], hsync'⟩ wc hwc

private theorem codes_bit_len_ge (codes : List (Nat × Nat))
    (h : ∀ wc ∈ codes, 9 ≤ wc.1) :
    9 * codes.length ≤ (codes.flatMap fun wc => bitsBE wc.1 wc.2).length := by
  induction codes with
  | nil => simp
  | cons wc rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, bitsBE_length]
    have h1 := h wc (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    omega

end LzwProof

/-- spec 070 FR5, FR22: `Lzw.decode` inverts `Encode.lzw` for `early ≤ 1` and data within `atMost`. -/
theorem lzw_encode (data : ByteArray) (early later atMost : Nat)
    (hearly : early ≤ 1) (hlim : data.size ≤ atMost) :
    Lzw.decode (Encode.lzw data early later) early atMost =
      .ok (data, (Encode.lzw data early later).size) := by
  let restCodes := LzwProof.lzwCodes early later data.toList none 9 0 {}
  let allCodes := (9, 256) :: restCodes
  let allBits := allCodes.flatMap fun wc => bitsBE wc.1 wc.2
  have henc_eq : Encode.lzw data early later =
      (allCodes.foldl (fun (b : Encode.Bits) wc => b.add wc.1 wc.2) {}).all := by
    unfold Encode.lzw
    rw [LzwProof.lzwFrom_eq_foldl]
    dsimp only [allCodes, restCodes]
    rw [List.foldl_cons]
  have hrest_valid : ∀ wc ∈ restCodes, 9 ≤ wc.1 ∧ wc.1 ≤ 12 ∧ wc.2 < 2 ^ wc.1 :=
    LzwProof.lzwCodes_all_valid early later hearly data.toList none 9 0 {} [] #[] none .empty
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hall_valid : ∀ wc ∈ allCodes, wc.2 < 2 ^ wc.1 := by
    intro wc hwc; simp only [allCodes, List.mem_cons] at hwc
    rcases hwc with rfl | hwc
    · decide
    · exact (hrest_valid wc hwc).2.2
  have hb : BitsHolds (allCodes.foldl (fun b wc => b.add wc.1 wc.2) {}) allBits := by
    have := LzwProof.bitsHolds_foldl_codes allCodes {} [] bitsHolds_empty hall_valid
    simpa [allBits] using this
  have hbits_enc : ∀ i, i < allBits.length → bitBE (Encode.lzw data early later) i = allBits.getD i false := by
    rw [henc_eq]; exact hb.bits_eq
  have henc_sz : (Encode.lzw data early later).size = (allBits.length + 7) / 8 := by
    rw [henc_eq]; exact bits_all_size hb
  have hlen_le : allBits.length ≤ 8 * (Encode.lzw data early later).size := by omega
  have hcodes_ge : 9 * allCodes.length ≤ allBits.length :=
    LzwProof.codes_bit_len_ge allCodes (fun wc hwc => by
      simp only [allCodes, List.mem_cons] at hwc
      rcases hwc with rfl | hwc
      · decide
      · exact (hrest_valid wc hwc).1)
  have hfuel : restCodes.length < 8 * (Encode.lzw data early later).size / 9 := by
    have : allCodes.length = restCodes.length + 1 := rfl
    omega
  unfold Lzw.decode
  rw [Lzw.run]
  have hread_start := LzwProof.bitsAt_of_prefix hbits_enc hlen_le
    (pre := []) (mid := bitsBE 9 256) (suf := restCodes.flatMap fun wc => bitsBE wc.1 wc.2)
    (by
      dsimp only [allBits, allCodes]
      rw [List.nil_append, List.flatMap_cons]) rfl (by decide) (by decide)
  rw [show ([] : List Bool).length = 0 from rfl] at hread_start
  rw [hread_start]
  dsimp only
  rw [ite_eq_right (by decide : (256 : Nat) ≠ 257), ite_eq_left rfl]
  have hrun := LzwProof.lzwCodes_valid_and_run early later atMost hearly allBits (Encode.lzw data early later)
    hbits_enc hlen_le data.toList none 9 0 {} [] #[] none .empty
    (bitsBE 9 256) [] (8 * (Encode.lzw data early later).size / 9)
    (by dsimp only [allBits, allCodes]; rw [List.flatMap_cons, List.append_nil]) hfuel
    (by simp [ba_toList_length]; exact hlim)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h9 : (bitsBE 9 256).length = 9 := bitsBE_length 9 256
  rw [h9] at hrun
  dsimp only at hrun
  have hba_eq : ByteArray.empty ++ ByteArray.empty ++ ⟨data.toList.toArray⟩ = data := by
    rw [ba_empty_append, ba_empty_append, ba_of_toList]
  have hbitlen : 9 + (restCodes.flatMap fun wc => bitsBE wc.1 wc.2).length = allBits.length := by
    simp [allBits, allCodes, h9]
  rw [hba_eq, hbitlen, ← henc_sz] at hrun
  rw [hrun]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [ite_eq_right (by omega : ¬(atMost < data.size))]

/-! ## 6. `Filter.undo` wrappers and `Pdf.filters_invert` -/

/-- spec 070 FR5, FR22: `Filter.undo` for `ASCIIHexDecode` inverts `Encode.asciiHex`. -/
theorem undo_asciiHex (place : Place) (limits : Limits) (parameters : Dictionary) (data : ByteArray) :
    undo place limits "ASCIIHexDecode" parameters (Encode.asciiHex data) = .ok data := by
  unfold undo undoOther
  rw [asciiHex_encode]
  rfl

/-- spec 070 FR5, FR22: `Filter.undo` for `ASCII85Decode` inverts `Encode.ascii85`. -/
theorem undo_ascii85 (place : Place) (limits : Limits) (parameters : Dictionary) (data : ByteArray) :
    undo place limits "ASCII85Decode" parameters ⟨(Encode.ascii85 data.toList).toArray⟩ = .ok data := by
  unfold undo undoOther
  rw [ascii85_encode]
  rfl

/-- spec 070 FR5, FR22: `Filter.undo` for `RunLengthDecode` inverts `Encode.runLength`. -/
theorem undo_runLength (place : Place) (limits : Limits) (parameters : Dictionary) (data : ByteArray)
    (hlim : data.size ≤ limits.data) :
    undo place limits "RunLengthDecode" parameters ⟨(Encode.runLength (data.size + 1) data.toList []).toArray⟩ = .ok data := by
  unfold undo undoOther
  rw [runLength_encode data limits.data hlim]
  rfl

/-- spec 070 FR5, FR22: `Filter.undo` for `LZWDecode` inverts `Encode.lzw` composed with any
predictor inverted by `Predictor.undo`. -/
theorem undo_lzw_with_predictor (place : Place) (limits : Limits) (parameters : Dictionary)
    (encoded data : ByteArray) (later : Nat)
    (hearly : number place Gen.FlateLzwParameters parameters Gen.FlateLzwParameters.EarlyChange ≤ 1)
    (hlim : encoded.size ≤ limits.data)
    (hpred : unpredicted place parameters encoded = .ok data) :
    undo place limits "LZWDecode" parameters
      (Encode.lzw encoded (number place Gen.FlateLzwParameters parameters Gen.FlateLzwParameters.EarlyChange) later) =
      .ok data := by
  unfold undo undoOther
  dsimp only
  rw [lzw_encode encoded _ later limits.data hearly hlim]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, MonadLiftT.monadLift, MonadLift.monadLift]
  rw [hpred]
  rfl

/-- spec 070 FR5, FR22: `Filter.undo` for `FlateDecode` inverts any standard zlib-compressed
stream composed with any predictor inverted by `Predictor.undo`. -/
theorem undo_flate_with_predictor (place : Place) (limits : Limits) (parameters : Dictionary)
    (encoded data : ByteArray) (bits : List Bool)
    (hcomp : Compression.Zlib.Compresses .standard [] encoded bits)
    (hlim : encoded.size ≤ limits.data)
    (hpred : unpredicted place parameters encoded = .ok data) :
    undo place limits "FlateDecode" parameters (Compression.pack bits) = .ok data := by
  unfold undo undoOther
  rw [flate_encode encoded bits limits hcomp hlim]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, MonadLiftT.monadLift, MonadLift.monadLift]
  rw [hpred]
  rfl

end Pdf.Filter

namespace Pdf

/-- spec 070 FR5, FR22: For the filters with an encoder in this sub-project or spec 062
(`ASCIIHexDecode`, `ASCII85Decode`, `RunLengthDecode`, `LZWDecode`, and `FlateDecode` with
predictor 1, TIFF predictor 2, and every PNG predictor `≥ 10`), decoding an encoding recovers
the original input bytes. -/
theorem filters_invert :
    (∀ (place : Place) (limits : Limits) (parameters : Dictionary) (data : ByteArray),
      Filter.undo place limits "ASCIIHexDecode" parameters (Filter.Encode.asciiHex data) = .ok data) ∧
    (∀ (place : Place) (limits : Limits) (parameters : Dictionary) (data : ByteArray),
      Filter.undo place limits "ASCII85Decode" parameters ⟨(Filter.Encode.ascii85 data.toList).toArray⟩ = .ok data) ∧
    (∀ (place : Place) (limits : Limits) (parameters : Dictionary) (data : ByteArray),
      data.size ≤ limits.data →
      Filter.undo place limits "RunLengthDecode" parameters
        ⟨(Filter.Encode.runLength (data.size + 1) data.toList []).toArray⟩ = .ok data) ∧
    (∀ (place : Place) (limits : Limits) (parameters : Dictionary) (data : ByteArray) (later : Nat),
      Filter.number place Gen.FlateLzwParameters parameters Gen.FlateLzwParameters.EarlyChange ≤ 1 →
      Filter.number place Gen.FlateLzwParameters parameters Gen.FlateLzwParameters.Predictor = 1 →
      data.size ≤ limits.data →
      Filter.undo place limits "LZWDecode" parameters
        (Filter.Encode.lzw data (Filter.number place Gen.FlateLzwParameters parameters Gen.FlateLzwParameters.EarlyChange) later) =
        .ok data) ∧
    (∀ (place : Place) (limits : Limits) (parameters : Dictionary) (data : ByteArray) (later : Nat),
      let n := Filter.number place Gen.FlateLzwParameters parameters
      let layout : Filter.Predictor.Layout :=
        { colors := n Gen.FlateLzwParameters.Colors, bitsPerComponent := n Gen.FlateLzwParameters.BitsPerComponent,
          columns := n Gen.FlateLzwParameters.Columns }
      n Gen.FlateLzwParameters.EarlyChange ≤ 1 →
      n Gen.FlateLzwParameters.Predictor = 2 →
      layout.row ≠ 0 →
      [1, 2, 4, 8, 16].contains layout.bitsPerComponent = true →
      data.size % layout.row = 0 →
      (∀ r < data.size / layout.row,
        data[r * layout.row + layout.row - 1]!.toNat %
          2 ^ (8 * layout.row - layout.columns * layout.colors * layout.bitsPerComponent) = 0) →
      (Filter.Encode.tiff layout data).size ≤ limits.data →
      Filter.undo place limits "LZWDecode" parameters
        (Filter.Encode.lzw (Filter.Encode.tiff layout data) (n Gen.FlateLzwParameters.EarlyChange) later) =
        .ok data) ∧
    (∀ (place : Place) (limits : Limits) (parameters : Dictionary) (data : ByteArray)
        (later : Nat) (type : Nat → Images.Gen.Png.FilterType),
      let n := Filter.number place Gen.FlateLzwParameters parameters
      let layout : Filter.Predictor.Layout :=
        { colors := n Gen.FlateLzwParameters.Colors, bitsPerComponent := n Gen.FlateLzwParameters.BitsPerComponent,
          columns := n Gen.FlateLzwParameters.Columns }
      n Gen.FlateLzwParameters.EarlyChange ≤ 1 →
      10 ≤ n Gen.FlateLzwParameters.Predictor →
      layout.row ≠ 0 →
      [1, 2, 4, 8, 16].contains layout.bitsPerComponent = true →
      data.size % layout.row = 0 →
      (Filter.Encode.png layout type data).size ≤ limits.data →
      Filter.undo place limits "LZWDecode" parameters
        (Filter.Encode.lzw (Filter.Encode.png layout type data) (n Gen.FlateLzwParameters.EarlyChange) later) =
        .ok data) ∧
    (∀ (place : Place) (limits : Limits) (parameters : Dictionary) (data : ByteArray) (bits : List Bool),
      Filter.number place Gen.FlateLzwParameters parameters Gen.FlateLzwParameters.Predictor = 1 →
      Compression.Zlib.Compresses .standard [] data bits →
      data.size ≤ limits.data →
      Filter.undo place limits "FlateDecode" parameters (Compression.pack bits) = .ok data) ∧
    (∀ (place : Place) (limits : Limits) (parameters : Dictionary) (data : ByteArray) (bits : List Bool),
      let n := Filter.number place Gen.FlateLzwParameters parameters
      let layout : Filter.Predictor.Layout :=
        { colors := n Gen.FlateLzwParameters.Colors, bitsPerComponent := n Gen.FlateLzwParameters.BitsPerComponent,
          columns := n Gen.FlateLzwParameters.Columns }
      n Gen.FlateLzwParameters.Predictor = 2 →
      layout.row ≠ 0 →
      [1, 2, 4, 8, 16].contains layout.bitsPerComponent = true →
      data.size % layout.row = 0 →
      (∀ r < data.size / layout.row,
        data[r * layout.row + layout.row - 1]!.toNat %
          2 ^ (8 * layout.row - layout.columns * layout.colors * layout.bitsPerComponent) = 0) →
      Compression.Zlib.Compresses .standard [] (Filter.Encode.tiff layout data) bits →
      (Filter.Encode.tiff layout data).size ≤ limits.data →
      Filter.undo place limits "FlateDecode" parameters (Compression.pack bits) = .ok data) ∧
    (∀ (place : Place) (limits : Limits) (parameters : Dictionary) (data : ByteArray)
        (bits : List Bool) (type : Nat → Images.Gen.Png.FilterType),
      let n := Filter.number place Gen.FlateLzwParameters parameters
      let layout : Filter.Predictor.Layout :=
        { colors := n Gen.FlateLzwParameters.Colors, bitsPerComponent := n Gen.FlateLzwParameters.BitsPerComponent,
          columns := n Gen.FlateLzwParameters.Columns }
      10 ≤ n Gen.FlateLzwParameters.Predictor →
      layout.row ≠ 0 →
      [1, 2, 4, 8, 16].contains layout.bitsPerComponent = true →
      data.size % layout.row = 0 →
      Compression.Zlib.Compresses .standard [] (Filter.Encode.png layout type data) bits →
      (Filter.Encode.png layout type data).size ≤ limits.data →
      Filter.undo place limits "FlateDecode" parameters (Compression.pack bits) = .ok data) := by
  refine ⟨Filter.undo_asciiHex, Filter.undo_ascii85, Filter.undo_runLength, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro place limits parameters data later he hp hlim
    refine Filter.undo_lzw_with_predictor place limits parameters data data later he hlim ?_
    unfold Filter.unpredicted; dsimp only
    rw [hp]
    exact Filter.predictor_none _ data
  · intro place limits parameters data later n layout he hp hrow hbits hmod hpad hlim
    refine Filter.undo_lzw_with_predictor place limits parameters _ data later he hlim ?_
    unfold Filter.unpredicted; dsimp only
    rw [show Filter.number place Gen.FlateLzwParameters parameters Gen.FlateLzwParameters.Predictor = 2 from hp]
    exact Filter.predictor_tiff_encode _ data hrow hbits hmod hpad
  · intro place limits parameters data later type n layout he hp hrow hbits hmod hlim
    refine Filter.undo_lzw_with_predictor place limits parameters _ data later he hlim ?_
    unfold Filter.unpredicted; dsimp only
    exact Filter.predictor_png_encode _ _ type data hp hrow hbits hmod
  · intro place limits parameters data bits hp hcomp hlim
    refine Filter.undo_flate_with_predictor place limits parameters data data bits hcomp hlim ?_
    unfold Filter.unpredicted; dsimp only
    rw [hp]
    exact Filter.predictor_none _ data
  · intro place limits parameters data bits n layout hp hrow hbits hmod hpad hcomp hlim
    refine Filter.undo_flate_with_predictor place limits parameters _ data bits hcomp hlim ?_
    unfold Filter.unpredicted; dsimp only
    rw [show Filter.number place Gen.FlateLzwParameters parameters Gen.FlateLzwParameters.Predictor = 2 from hp]
    exact Filter.predictor_tiff_encode _ data hrow hbits hmod hpad
  · intro place limits parameters data bits type n layout hp hrow hbits hmod hcomp hlim
    refine Filter.undo_flate_with_predictor place limits parameters _ data bits hcomp hlim ?_
    unfold Filter.unpredicted; dsimp only
    exact Filter.predictor_png_encode _ _ type data hp hrow hbits hmod

end Pdf
