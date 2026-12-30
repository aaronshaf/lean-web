import Wasm.Reader
import Wasm.Integers
import Wasm.Utf8

/-!
# Decoding values

Integers in LEB128, floating-point numbers, lists and names: a reader for each grammar of `5.1-binary.values`, with the theorem that it
accepts exactly what the grammar derives (spec 016 FR2).
-/

namespace Wasm.Binary

open Integers

/-! ## Integers -/

/-- `BuN`: seven bits in each byte, the lowest first. A byte from 0x80 on says that there are more. -/
def uN (N : Nat) : Reader (uN N) := fun a i =>
  if h : i < a.size then
    if 7 ≤ N ∨ a[i].toNat % 128 < 2 ^ N then
      if a[i].toNat < 128 then .ok (BitVec.ofNat N a[i].toNat) (i + 1)
      else if more : 7 < N then
        match uN (N - 7) a (i + 1) with
        | .ok m j => .ok (BitVec.ofNat N (128 * m.toNat + (a[i].toNat - 128))) j
        | .fail why place => .fail why place
      else .fail .integerTooLong i
    else .fail .integerTooLarge i
  else .fail .unexpectedEnd i
termination_by N

theorem toNat_small {N k : Nat} (h : k < 2 ^ N) : (BitVec.ofNat N k).toNat = k := by simpa using Nat.mod_eq_of_lt h

/-- Seven bits and the others are a number of the whole width. -/
theorem septet_fits {N m b : Nat} (h : 7 < N) (hm : m < 2 ^ (N - 7)) (hb : b < 128) : 128 * m + b < 2 ^ N := by
  have : 2 ^ N = 128 * 2 ^ (N - 7) := by
    rw [show (128 : Nat) = 2 ^ 7 from rfl, ← Nat.pow_add]
    congr 1
    omega
  omega

theorem small_byte {N : Nat} (h : 7 ≤ N) {b : Nat} (hb : b < 128) : b < 2 ^ N :=
  Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (show 0 < 2 by decide) h)

/-- spec 016 FR2: an unsigned number of any width, with every way to write it: no more bytes than the width needs, and no bit beyond it. -/
theorem reads_uN (n : Nat) (N : Nat) : Reads n (uN N) (Spec.BuN N) := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
  intro a i hi low v j
  unfold uN
  constructor
  · intro h
    split at h
    · next inside =>
      split at h
      · next fits =>
        split at h
        · next last =>
          obtain ⟨rfl, rfl⟩ := Read.ok.inj h
          have small : a[i].toNat < 2 ^ N := fits.elim (fun h => small_byte h last) (fun h => by rwa [Nat.mod_eq_of_lt last] at h)
          exact ⟨[a[i]], Span.cons.mpr ⟨inside, rfl, Span.nil.mpr rfl⟩, .byte .mk last small (uN.mk?_eq_some.mpr (toNat_small small))⟩
        · next more =>
          split at h
          · next wide =>
            split at h
            · next m k e =>
              obtain ⟨rfl, rfl⟩ := Read.ok.inj h
              obtain ⟨bs, s, g⟩ := (ih (N - 7) (by omega) a (i + 1) (by omega) (by omega) m k).mp e
              have b := a[i].toNat_lt
              have value : Int.toNat? (((2 ^ 7 * m.toNat : Nat) : Int) + ((a[i].toNat : Int) - ((2 ^ 7 : Nat) : Int))) =
                  some (128 * m.toNat + (a[i].toNat - 128)) := by
                rw [(equal_to_a_natural_number _).1]; omega
              exact ⟨[a[i]] ++ bs, Span.cons.mpr ⟨inside, rfl, s⟩, .uN (by omega) .mk g (by omega) wide value
                (uN.mk?_eq_some.mpr (toNat_small (septet_fits wide m.isLt (by omega))))⟩
            · cases h
          · cases h
      · cases h
    · cases h
  · rintro ⟨_, s, g⟩
    cases g with
    | @byte _ b _ _ gb last small is =>
      cases gb
      obtain ⟨inside, rfl, s'⟩ := Span.cons.mp s
      obtain rfl := Span.nil.mp s'
      have last : a[i].toNat < 128 := last
      rw [dite_eq_left inside, ite_eq_left (.inr (by rwa [Nat.mod_eq_of_lt last])), ite_eq_left last]
      congr 1
      exact BitVec.eq_of_toNat_eq (by rw [toNat_small small, uN.mk?_eq_some.mp is])
    | @uN _ m b _ bs k _ _ gb g big wide value is =>
      cases gb
      obtain ⟨inside, rfl, s'⟩ := Span.cons.mp s
      have big : ¬a[i].toNat < 128 := by have : a[i].toNat ≥ 128 := big; omega
      rw [dite_eq_left inside, ite_eq_left (.inl (by omega)), ite_eq_right big, dite_eq_left wide]
      simp only [(ih (N - 7) (by omega) a (i + 1) (by omega) (by omega) m j).mpr ⟨bs, s', g⟩]
      rw [(equal_to_a_natural_number _).1] at value
      have b := a[i].toNat_lt
      refine congrArg (Read.ok · j) (BitVec.eq_of_toNat_eq ?_)
      rw [toNat_small (septet_fits wide m.isLt (by omega)), uN.mk?_eq_some.mp is]
      omega

/-- The number that the last byte of one with a sign is: its bit 6 is the sign. -/
def lastSeptet (b : Byte) : Int := if b.toNat < 64 then b.toNat else b.toNat - 128

/-- `BsN`: the same, where the last byte has the sign. The bits of it that the width has no place for repeat the sign. -/
def sN (N : Nat) : Reader (sN N) := fun a i =>
  if h : i < a.size then
    if a[i].toNat < 128 then
      if 0 < N ∧ -(2 ^ (N - 1) : Int) ≤ lastSeptet a[i] ∧ lastSeptet a[i] < 2 ^ (N - 1) then .ok (BitVec.ofInt N (lastSeptet a[i])) (i + 1)
      else .fail .integerTooLarge i
    else if more : 7 < N then
      match sN (N - 7) a (i + 1) with
      | .ok m j => .ok (BitVec.ofInt N (128 * m.toInt + (a[i].toNat - 128))) j
      | .fail why place => .fail why place
    else .fail .integerTooLong i
  else .fail .unexpectedEnd i
termination_by N

theorem toInt_inside {N : Nat} {v : Int} (h : 0 < N) (low : -(2 ^ (N - 1) : Int) ≤ v) (high : v < 2 ^ (N - 1)) : (BitVec.ofInt N v).toInt = v :=
  BitVec.toInt_ofInt_eq_self h low high

/-- Seven bits and the others are a number of the whole width, with its sign. -/
theorem signed_septet_fits {N : Nat} {m b : Int} (h : 7 < N) (low : -(2 ^ (N - 7 - 1) : Int) ≤ m) (high : m < 2 ^ (N - 7 - 1)) (hb : 0 ≤ b) (hb' : b < 128) :
    -(2 ^ (N - 1) : Int) ≤ 128 * m + b ∧ 128 * m + b < 2 ^ (N - 1) := by
  have : (2 : Int) ^ (N - 1) = 128 * 2 ^ (N - 7 - 1) := by
    rw [show (128 : Int) = 2 ^ 7 from rfl, ← Int.pow_add]
    congr 1
    omega
  omega

/-- spec 016 FR2: a number with a sign of any width, with every way to write it. -/
theorem reads_sN (n : Nat) (N : Nat) : Reads n (sN N) (Spec.BsN N) := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
  intro a i hi low v j
  have power : ((2 ^ (N - 1) : Nat) : Int) = 2 ^ (N - 1) := Int.natCast_pow 2 (N - 1)
  unfold sN
  constructor
  · intro h
    split at h
    · next inside =>
      have b := a[i].toNat_lt
      split at h
      · next last =>
        split at h
        · next fits =>
          obtain ⟨rfl, rfl⟩ := Read.ok.inj h
          obtain ⟨wide, low, high⟩ := fits
          have value := sN.mk?_eq_some.mpr ⟨wide, toInt_inside wide low high⟩
          refine ⟨[a[i]], Span.cons.mpr ⟨inside, rfl, Span.nil.mpr rfl⟩, ?_⟩
          by_cases small : a[i].toNat < 64
          · have e : lastSeptet a[i] = a[i].toNat := ite_eq_left small
            rw [e] at value low high ⊢
            exact .byte .mk small wide (by omega) value
          · have e : lastSeptet a[i] = a[i].toNat - 128 := ite_eq_right small
            rw [e] at value low high ⊢
            exact .byte_2 .mk (by omega) last wide (by omega) value
        · cases h
      · next more =>
        split at h
        · next wide =>
          split at h
          · next m k e =>
            obtain ⟨rfl, rfl⟩ := Read.ok.inj h
            obtain ⟨bs, s, g⟩ := (ih (N - 7) (by omega) a (i + 1) (by omega) (by omega) m k).mp e
            have fits := signed_septet_fits wide (BitVec.le_toInt m) BitVec.toInt_lt (by omega : (0 : Int) ≤ a[i].toNat - 128) (by omega)
            exact ⟨[a[i]] ++ bs, Span.cons.mpr ⟨inside, rfl, s⟩, .sN (by omega) .mk g (by omega) wide
              (sN.mk?_eq_some.mpr ⟨by omega, toInt_inside (by omega) fits.1 fits.2⟩)⟩
          · cases h
        · cases h
    · cases h
  · rintro ⟨_, s, g⟩
    cases g with
    | @byte _ b _ _ gb small wide fits is =>
      cases gb
      obtain ⟨inside, rfl, s'⟩ := Span.cons.mp s
      obtain rfl := Span.nil.mp s'
      obtain ⟨_, is⟩ := sN.mk?_eq_some.mp is
      have e : lastSeptet a[i] = a[i].toNat := ite_eq_left small
      rw [dite_eq_left inside, ite_eq_left (by omega), e, ite_eq_left ⟨wide, by omega, by omega⟩]
      exact congrArg (Read.ok · _) (BitVec.toInt_inj.mp (by rw [toInt_inside wide (by omega) (by omega), is]))
    | @byte_2 _ b _ _ gb large last wide fits is =>
      cases gb
      obtain ⟨inside, rfl, s'⟩ := Span.cons.mp s
      obtain rfl := Span.nil.mp s'
      obtain ⟨_, is⟩ := sN.mk?_eq_some.mp is
      have last : a[i].toNat < 128 := last
      have e : lastSeptet a[i] = a[i].toNat - 128 := ite_eq_right (by omega)
      rw [dite_eq_left inside, ite_eq_left last, e, ite_eq_left ⟨wide, by omega, by omega⟩]
      exact congrArg (Read.ok · _) (BitVec.toInt_inj.mp (by rw [toInt_inside wide (by omega) (by omega), is]; rfl))
    | @sN _ m b _ bs _ _ gb g big wide is =>
      cases gb
      obtain ⟨inside, rfl, s'⟩ := Span.cons.mp s
      obtain ⟨_, is⟩ := sN.mk?_eq_some.mp is
      have big : a[i].toNat ≥ 128 := big
      have b := a[i].toNat_lt
      have fits := signed_septet_fits wide (BitVec.le_toInt m) BitVec.toInt_lt (by omega : (0 : Int) ≤ a[i].toNat - 128) (by omega)
      rw [dite_eq_left inside, ite_eq_right (by omega), dite_eq_left wide]
      simp only [(ih (N - 7) (by omega) a (i + 1) (by omega) (by omega) m j).mpr ⟨bs, s', g⟩]
      exact congrArg (Read.ok · _) (BitVec.toInt_inj.mp (by rw [toInt_inside (by omega) fits.1 fits.2, is]; rfl))

/-- `BiN`: the number without a sign that has the same bits. -/
theorem reads_iN (n : Nat) (N : Nat) : Reads n (sN N) (Spec.BiN N) := by
  refine (reads_sN n N).congr fun bs v => ?_
  constructor
  · intro g
    have wide : 1 ≤ N := by cases g <;> omega
    obtain ⟨k, e, small⟩ := inv_signed_fits (N := N) wide (i := v.toInt)
      (by have := BitVec.le_toInt v; rw [Int.natCast_pow]; exact this) (by have := BitVec.toInt_lt (x := v); rw [Int.natCast_pow]; exact this)
    refine .mk g e (uN.mk?_eq_some.mpr ?_)
    have same := ((signed_is_bijective wide).2.2 k v.toInt).mpr e
    have : Spec.signed_ N v.toNat = some v.toInt := signed_eq wide v
    exact (Option.some.inj ((((signed_is_bijective wide).2.2 _ _).mp this).symm.trans e))
  · rintro ⟨g, e, is⟩
    have wide : 1 ≤ N := by cases g <;> omega
    rename_i w k
    have same : v = w := by
      have a := ((signed_is_bijective wide).2.2 _ _).mpr e
      rw [← uN.mk?_eq_some.mp is, signed_eq wide] at a
      exact BitVec.toInt_inj.mp (Option.some.inj a)
    exact same ▸ g

/-! ## Bytes, one after the other -/

theorem reads_byte (n : Nat) : Reads n Reader.byte Spec.Bbyte :=
  Reads.byte.congr fun bs b => ⟨fun e => e ▸ .mk, fun g => by cases g; rfl⟩

/-- A sequence of bytes, each by the grammar for one: these are the bytes as they are. -/
theorem each_byte {bs : List Byte} {bss : List (List Byte)} : Each Spec.Bbyte bss bs ↔ bss = bs.map fun b => [b] := by
  induction bs generalizing bss with
  | nil => exact Each.nil
  | cons b bs ih =>
    rw [Each.cons]
    constructor
    · rintro ⟨_, rest, rfl, g, each⟩; cases g; rw [ih.mp each]; rfl
    · rintro rfl; exact ⟨[b], _, rfl, .mk, ih.mpr rfl⟩

theorem flatten_bytes (bs : List Byte) : (bs.map fun b => [b]).flatten = bs := by induction bs <;> simp_all

/-! ## Lists -/

def u32 : Reader U32 := uN 32
def u64 : Reader U64 := uN 64
def s33 : Reader S33 := sN 33

theorem reads_u32 (n : Nat) : Reads n u32 Spec.Bu32 := (reads_uN n 32).congr fun _ _ => ⟨.mk, fun g => by cases g; assumption⟩
theorem reads_u64 (n : Nat) : Reads n u64 Spec.Bu64 := (reads_uN n 64).congr fun _ _ => ⟨.mk, fun g => by cases g; assumption⟩
theorem reads_s33 (n : Nat) : Reads n s33 Spec.Bs33 := (reads_sN n 33).congr fun _ _ => ⟨.mk, fun g => by cases g; assumption⟩
theorem reads_i32 (n : Nat) : Reads n (sN 32) Spec.Bi32 := (reads_iN n 32).congr fun _ _ => ⟨.mk, fun g => by cases g; assumption⟩
theorem reads_i64 (n : Nat) : Reads n (sN 64) Spec.Bi64 := (reads_iN n 64).congr fun _ _ => ⟨.mk, fun g => by cases g; assumption⟩

/-- `Blist`: how many there are, and then each. A value takes at least one byte or is refused, so this ends with the bytes, however large the number is. -/
@[inline] def list {α : Type} (r : Reader α) : Reader (List α) := .bind u32 fun k => .times r k.toNat []

/-- spec 016 FR2: a list of what a grammar has. -/
theorem reads_list {α : Type} {n : Nat} {r : Reader α} {G : List Byte → α → Prop} (hr : Reads n r G) : Reads n (list r) (Spec.Blist G) :=
  ((reads_u32 n).bind fun k => hr.times k.toNat).congr fun _ _ =>
    ⟨by rintro ⟨_, _, _, rfl, g, bss, many, rfl, each⟩; exact .mk g many each.1 each.2,
      by rintro ⟨g, many, same, each⟩; exact ⟨_, _, _, rfl, g, _, many, rfl, same, each⟩⟩

/-- The bytes that a list of them has, all at once. -/
def byteList : Reader (List Byte) := .bind u32 fun k a i =>
  if i + k.toNat ≤ a.size then .ok (a.extract i (i + k.toNat)).data.toList (i + k.toNat) else .fail .unexpectedEnd a.size

theorem reads_byteList (n : Nat) : Reads n byteList (Spec.Blist Spec.Bbyte) := by
  refine ((reads_u32 n).bind (H := fun k bs vs => vs = bs ∧ bs.length = k.toNat) fun k => ?_).congr fun bs vs => ?_
  · intro a i hi low vs j
    dsimp only
    constructor
    · intro h
      split at h
      · next small =>
        obtain ⟨rfl, rfl⟩ := Read.ok.inj h
        have s := Span.extract small
        exact ⟨_, s, rfl, by have := s.2; omega⟩
      · cases h
    · rintro ⟨_, s, rfl, many⟩
      have small := s.le_size hi
      have place := s.2
      rw [many] at place
      subst place
      rw [ite_eq_left small, (Span.extract small).unique s]
  · constructor
    · rintro ⟨k, bs_1, bs_2, rfl, g, rfl, many⟩
      have each := each_byte (bs := vs).mpr rfl
      have l := Spec.Blist.mk g many each.1 fun b bs h => each.2 b bs h
      rwa [flatten_bytes] at l
    · rintro ⟨g, many, same, each⟩
      obtain rfl := each_byte.mp ⟨same, each⟩
      rw [flatten_bytes]
      exact ⟨_, _, _, rfl, g, rfl, many⟩

/-! ## Floating-point numbers -/

/-- `BfN`: the bytes of the number, the lowest first. -/
def fN (N : Nat) : Reader (fN N) := Reader.check (Reader.bytes (N / 8) .unexpectedEnd) (fun bs => Spec.inv_fbytes_ N bs.data.toList) .unexpectedEnd

theorem reads_fN (n : Nat) {N : Nat} (whole : 8 ∣ N) : Reads n (fN N) (Spec.BfN N) := by
  refine ((Reads.bytes (N / 8) .unexpectedEnd).check _ _).congr fun bs v => ?_
  constructor
  · rintro ⟨_, ⟨rfl, many⟩, e⟩
    have each := each_byte (bs := ByteArray.data ‹_› |>.toList).mpr rfl
    have g := Spec.BfN.mk whole many each.1 (fun b bs h => each.2 b bs h) e
    rwa [flatten_bytes] at g
  · intro g
    cases g with
    | @mk bs bss _ _ many same each e =>
      obtain rfl := each_byte.mp ⟨same, each⟩
      rw [flatten_bytes]
      exact ⟨⟨bs.toArray⟩, ⟨rfl, many⟩, e⟩

theorem reads_f32 (n : Nat) : Reads n (fN 32) Spec.Bf32 := (reads_fN n (by decide)).congr fun _ _ => ⟨.mk, fun g => by cases g; assumption⟩
theorem reads_f64 (n : Nat) : Reads n (fN 64) Spec.Bf64 := (reads_fN n (by decide)).congr fun _ _ => ⟨.mk, fun g => by cases g; assumption⟩

/-! ## Names -/

/-- What `$utf8` gives are the bytes that Lean has for a string of these characters. -/
theorem utf8_eq (name : Name) : (Spec.utf8 name).toByteArray = name.utf8Encode := by
  rw [List.utf8Encode_eq_toByteArray, Spec.utf8, Numbers.concat_eq, List.flatMap_def]; rfl

/-- `Bname`: a list of bytes that are characters in UTF-8. -/
def name : Reader Name := fun a i =>
  match u32 a i with
  | .ok k j =>
    if j + k.toNat ≤ a.size then
      match String.fromUTF8? (a.extract j (j + k.toNat)) with
      | some s => .ok s.toList (j + k.toNat)
      | none => .fail .utf8 j
    else .fail .lengthOutOfBounds j
  | .fail why place => .fail why place

theorem toByteArray_data (bs : List Byte) : bs.toByteArray.data.toList = bs := by simp

/-- spec 016 FR2: "names in UTF-8": a name is read exactly from the bytes that `$utf8` gives for it, with their number before them. So an
encoding that is too long, half of a surrogate pair and what comes after U+10FFFF are refused. -/
theorem reads_name (n : Nat) : Reads n name Spec.Bname := by
  intro a i hi low v j
  unfold name
  constructor
  · intro h
    split at h
    · next k m e =>
      obtain ⟨bs, s, g⟩ := (reads_u32 n a i hi low _ _).mp e
      split at h
      · next inside =>
        split at h
        · next text e' =>
          obtain ⟨rfl, rfl⟩ := Read.ok.inj h
          have s' := Span.extract inside
          have same : a.extract m (m + k.toNat) = text.toByteArray := by
            unfold String.fromUTF8? at e'
            split at e'
            · cases e'; rfl
            · cases e'
          have bytes : (a.extract m (m + k.toNat)).data.toList = Spec.utf8 text.toList := by
            have own : text.toByteArray = text.toList.utf8Encode := by rw [← String.toByteArray_ofList, String.ofList_toList]
            rw [same, own, ← utf8_eq, toByteArray_data]
          rw [bytes] at s'
          have many : (Spec.utf8 text.toList).length = k.toNat := by have := s'.2; omega
          have each := each_byte (bs := Spec.utf8 text.toList).mpr rfl
          have l := Spec.Blist.mk g many each.1 fun b bs h => each.2 b bs h
          rw [flatten_bytes] at l
          exact ⟨_, Span.append.mpr ⟨m, s, s'⟩, .mk l rfl⟩
        · cases h
      · cases h
    · cases h
  · rintro ⟨_, s, g⟩
    obtain ⟨l, rfl⟩ := g
    obtain ⟨g, many, same, each⟩ := l
    obtain rfl := each_byte.mp ⟨same, each⟩
    rw [flatten_bytes] at s
    obtain ⟨m, s, s'⟩ := Span.append.mp s
    have inside := s'.le_size (s.le_size hi)
    have place := s'.2
    rw [many] at place
    simp only [(reads_u32 n a i hi low _ _).mpr ⟨_, s, g⟩]
    rw [ite_eq_left (by omega)]
    have bytes : a.extract m (m + (Spec.utf8 v).length) = (Spec.utf8 v).toByteArray := by
      have here := Span.extract (a := a) (i := m) (n := (Spec.utf8 v).length) (by omega)
      have s'' := s'
      rw [s'.2] at s''
      exact ByteArray.ext (Array.toList_inj.mp ((here.unique s'').trans (toByteArray_data _).symm))
    have read : String.fromUTF8? v.utf8Encode = some (String.ofList v) := dite_eq_left ByteArray.isValidUTF8_utf8Encode
    rw [← many, bytes, utf8_eq, read]
    simp only [String.toList_ofList, s'.2]

end Wasm.Binary
