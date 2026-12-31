import Wasm.Binary.Modules
import Wasm.Integers

/-!
# What the sentences of the chapter on the binary format claim

The grammars are the generated relations, and `Wasm.Binary` reads exactly what they derive. The chapter's prose and its notes say what follows from them.
Each such claim is a theorem here, with its words, and `marks.txt` beside the corrections names it for the sentence.
-/

namespace Wasm.Sentences

open Binary

/-! ## One value for the same bytes -/

/-- spec 016 FR2: "the attribute grammar implicitly defines a *decoding* function": bytes are one module at most. -/
theorem module_is_unique {bs : List Byte} {m m' : Module} (g : Spec.Bmodule bs m) (g' : Spec.Bmodule bs m') : m = m' := by
  have e := decodeAll_iff (compact := false) (limits := {}) (a := ⟨bs.toArray⟩).mpr ⟨by simpa using module_iff.mp g, nofun⟩
  have e' := decodeAll_iff (compact := false) (limits := {}) (a := ⟨bs.toArray⟩).mpr ⟨by simpa using module_iff.mp g', nofun⟩
  exact Except.ok.inj (e.symm.trans e')

/-- An instruction, with all bytes that are left. -/
def oneInstr : Reading Instr :=
  ⟨fun a i => instr (a.size - i) a i, Spec.Binstr, fun _ a i hi _ v j => reads_instr (a.size - i) a i hi (by omega) v j⟩

/-- spec 016 FR2: "All variants of numeric instructions are represented by separate byte codes", and those of memory and vector instructions: no two
instructions have the same bytes. Nor does one begin with all bytes of another one, so an instruction ends by itself. -/
theorem instruction_is_unique {bs bs' more more' : List Byte} {v v' : Instr} (g : Spec.Binstr bs v) (g' : Spec.Binstr bs' v') (e : bs ++ more = bs' ++ more') :
    bs = bs' ∧ v = v' := reads_unique oneInstr.reads g g' e

/-- spec 016 FR2: "the size is not required for decoding": the contents of a section, and the code of a function, end by themselves. -/
theorem contents_end_by_themselves {α : Type} (r : Reading α) {bs bs' more more' : List Byte} {v v' : α} (g : r.derives bs v) (g' : r.derives bs' v')
    (e : bs ++ more = bs' ++ more') : bs = bs' ∧ v = v' := reads_unique r.reads g g' e

/-! ## Numbers -/

/-- A number out of groups of seven bits, the lowest first. -/
def ofGroups : List Byte → Nat
  | [] => 0
  | b :: bs => b.toNat % 128 + 128 * ofGroups bs

/-- The bytes that LEB128 has: bit 7 says that another one follows. -/
def Chain (bs : List Byte) : Prop := ∃ front last, bs = front ++ [last] ∧ last.toNat < 128 ∧ ∀ b ∈ front, 128 ≤ b.toNat

theorem Chain.one {b : Byte} (h : b.toNat < 128) : Chain [b] := ⟨[], b, rfl, h, nofun⟩

theorem Chain.more {b : Byte} {bs : List Byte} (h : 128 ≤ b.toNat) (c : Chain bs) : Chain (b :: bs) := by
  obtain ⟨front, last, rfl, small, large⟩ := c
  exact ⟨b :: front, last, rfl, small, fun c hc => (List.mem_cons.mp hc).elim (· ▸ h) (large c)⟩

theorem Chain.cases {b : Byte} {bs : List Byte} (c : Chain (b :: bs)) : bs = [] ∧ b.toNat < 128 ∨ 128 ≤ b.toNat ∧ Chain bs := by
  obtain ⟨front, last, e, small, large⟩ := c
  cases front with
  | nil => cases e; exact .inl ⟨rfl, small⟩
  | cons c front => cases e; exact .inr ⟨large _ (by simp), front, last, rfl, small, fun b hb => large b (by simp [hb])⟩

theorem Chain.length_pos {bs : List Byte} (c : Chain bs) : 0 < bs.length := by obtain ⟨_, _, rfl, _⟩ := c; simp

private theorem unsigned_has_format {N : Nat} {bs : List Byte} {v : uN N} (g : Spec.BuN N bs v) (h : 0 < N) :
    Chain bs ∧ v.toNat = ofGroups bs ∧ bs.length ≤ (N + 6) / 7 := by
  induction g with
  | byte g small fits is =>
    cases g
    have := uN.mk?_eq_some.mp is
    refine ⟨.one small, by simp only [ofGroups]; omega, ?_⟩
    simp only [List.length_singleton]; omega
  | uN _ g _ large wide sum is ih =>
    cases g
    obtain ⟨chain, value, short⟩ := ih (by omega)
    have := uN.mk?_eq_some.mp is
    have := ((Integers.equal_to_a_natural_number _).1 _).mp sum
    refine ⟨.more large chain, ?_, by simp only [List.singleton_append, List.length_cons]; omega⟩
    simp only [List.singleton_append, ofGroups, ← value]
    rename_i m _ _ _ _ _ _ _
    have bits := UInt8.toNat_lt ‹Byte›
    omega

/-- spec 016 FR2: "Unsigned integers are encoded in UnsignedLEB128 format. As an additional constraint, the total number of bytes encoding a uN value must not
exceed ceil(N/7) bytes": seven bits of the number in each byte, the lowest first. -/
theorem unsigned_format {N : Nat} {bs : List Byte} {v : uN N} (h : 0 < N) :
    Spec.BuN N bs v ↔ Chain bs ∧ v.toNat = ofGroups bs ∧ bs.length ≤ (N + 6) / 7 := by
  refine ⟨fun g => unsigned_has_format g h, ?_⟩
  induction bs generalizing N with
  | nil => rintro ⟨c, _⟩; have := c.length_pos; cases this
  | cons b bs ih =>
    rintro ⟨c, value, short⟩
    have fits := v.isLt
    rcases c.cases with ⟨rfl, small⟩ | ⟨large, c⟩
    · simp only [ofGroups] at value
      exact .byte .mk small (by omega) (uN.mk?_eq_some.mpr (by omega))
    · have := c.length_pos
      rw [List.length_cons] at short
      have wide : 7 < N := by omega
      have whole : 2 ^ N = 128 * 2 ^ (N - 7) := by rw [show N = 7 + (N - 7) by omega, Nat.pow_add, show 7 + (N - 7) - 7 = N - 7 by omega]
      simp only [ofGroups] at value
      have g := ih (N := N - 7) (v := BitVec.ofNat (N - 7) (ofGroups bs)) (by omega) ⟨c, toNat_small (by omega), by omega⟩
      have bits := b.toNat_lt
      exact .uN (bs := [b]) (n_1 := v.toNat) (by omega) .mk g large wide (((Integers.equal_to_a_natural_number _).1 _).mpr (by rw [toNat_small (by omega)]; omega))
        (uN.mk?_eq_some.mpr rfl)

/-- A number with a sign in two's complement, of so many bits. -/
def twosComplement (bits n : Nat) : Int := if n < 2 ^ (bits - 1) then n else n - (2 ^ bits : Nat)

theorem twosComplement_low {bits n : Nat} (h : n < 2 ^ (bits - 1)) : twosComplement bits n = n := ite_eq_left h
theorem twosComplement_high {bits n : Nat} (h : 2 ^ (bits - 1) ≤ n) : twosComplement bits n = n - (2 ^ bits : Nat) := ite_eq_right (by omega)

private theorem signed_has_format {N : Nat} {bs : List Byte} {v : sN N} (g : Spec.BsN N bs v) (h : 0 < N) :
    Chain bs ∧ v.toInt = twosComplement (7 * bs.length) (ofGroups bs) ∧ bs.length ≤ (N + 6) / 7 := by
  induction g with
  | byte g small _ fits is =>
    cases g
    have := (sN.mk?_eq_some.mp is).2
    refine ⟨.one (by omega), ?_, by simp only [List.length_singleton]; omega⟩
    rw [show ofGroups [_] = _ from rfl, List.length_singleton, twosComplement_low (by simp only [ofGroups]; omega)]; simp only [ofGroups]; omega
  | byte_2 g large small _ fits is =>
    cases g
    have := (sN.mk?_eq_some.mp is).2
    refine ⟨.one small, ?_, by simp only [List.length_singleton]; omega⟩
    rw [show ofGroups [_] = _ from rfl, List.length_singleton, twosComplement_high (by simp only [ofGroups]; omega)]; simp only [ofGroups]; omega
  | @sN N i n _ bs_1 c _ g _ large wide is ih =>
    cases g
    obtain ⟨chain, value, short⟩ := ih (by omega)
    have := (sN.mk?_eq_some.mp is).2
    refine ⟨.more large chain, ?_, by simp only [List.singleton_append, List.length_cons]; omega⟩
    have some_byte : 0 < bs_1.length := by obtain ⟨front, last, rfl, _⟩ := chain; simp
    have half : 2 ^ (7 * (bs_1.length + 1) - 1) = 128 * 2 ^ (7 * bs_1.length - 1) := by
      rw [show 7 * (bs_1.length + 1) - 1 = 7 + (7 * bs_1.length - 1) by omega, Nat.pow_add]
    have whole : 2 ^ (7 * (bs_1.length + 1)) = 128 * 2 ^ (7 * bs_1.length) := by
      rw [show 7 * (bs_1.length + 1) = 7 + 7 * bs_1.length by omega, Nat.pow_add]
    have bits := UInt8.toNat_lt n
    rw [List.singleton_append, List.length_cons]
    rcases Nat.lt_or_ge (ofGroups bs_1) (2 ^ (7 * bs_1.length - 1)) with low | high
    · rw [twosComplement_low low] at value
      rw [twosComplement_low (by rw [half]; simp only [ofGroups]; omega)]; simp only [ofGroups]; omega
    · rw [twosComplement_high high] at value
      rw [twosComplement_high (by rw [half]; simp only [ofGroups]; omega), whole]; simp only [ofGroups]; omega

/-- spec 016 FR2: "Signed integers are encoded in SignedLEB128 format, which uses a two's complement representation. As an additional constraint, the total
number of bytes encoding an sN value must not exceed ceil(N/7) bytes". -/
theorem signed_format {N : Nat} {bs : List Byte} {v : sN N} (h : 0 < N) :
    Spec.BsN N bs v ↔ Chain bs ∧ v.toInt = twosComplement (7 * bs.length) (ofGroups bs) ∧ bs.length ≤ (N + 6) / 7 := by
  refine ⟨fun g => signed_has_format g h, ?_⟩
  induction bs generalizing N with
  | nil => rintro ⟨c, _⟩; have := c.length_pos; cases this
  | cons b bs ih =>
    rintro ⟨c, value, short⟩
    have least := BitVec.le_toInt v
    have most := BitVec.toInt_lt (x := v)
    have least : -((2 ^ (N - 1) : Nat) : Int) ≤ v.toInt := by simpa using least
    have most : v.toInt < ((2 ^ (N - 1) : Nat) : Int) := by simpa using most
    have bits := b.toNat_lt
    rcases c.cases with ⟨rfl, small⟩ | ⟨large, c⟩
    · rcases Nat.lt_or_ge b.toNat 64 with low | high
      · rw [twosComplement_low (by simp only [ofGroups, List.length_singleton]; omega)] at value
        simp only [ofGroups] at value
        exact .byte .mk low h (by omega) (sN.mk?_eq_some.mpr ⟨h, by omega⟩)
      · rw [twosComplement_high (by simp only [ofGroups, List.length_singleton]; omega)] at value
        simp only [ofGroups, List.length_singleton] at value
        exact .byte_2 .mk high small h (by omega) (sN.mk?_eq_some.mpr ⟨h, by omega⟩)
    · have some_byte := c.length_pos
      rw [List.length_cons] at short value
      have wide : 7 < N := by omega
      have range : 2 ^ (N - 1) = 128 * 2 ^ (N - 7 - 1) := by rw [show N - 1 = 7 + (N - 7 - 1) by omega, Nat.pow_add]
      have half : 2 ^ (7 * (bs.length + 1) - 1) = 128 * 2 ^ (7 * bs.length - 1) := by
        rw [show 7 * (bs.length + 1) - 1 = 7 + (7 * bs.length - 1) by omega, Nat.pow_add]
      have whole : 2 ^ (7 * (bs.length + 1)) = 128 * 2 ^ (7 * bs.length) := by rw [show 7 * (bs.length + 1) = 7 + 7 * bs.length by omega, Nat.pow_add]
      have next : v.toInt = 128 * twosComplement (7 * bs.length) (ofGroups bs) + ((b.toNat : Int) - 128) := by
        rcases Nat.lt_or_ge (ofGroups bs) (2 ^ (7 * bs.length - 1)) with low | high
        · rw [twosComplement_low (by rw [half]; simp only [ofGroups]; omega)] at value
          rw [value, twosComplement_low low]; simp only [ofGroups]; omega
        · rw [twosComplement_high (by rw [half]; simp only [ofGroups]; omega), whole] at value
          rw [value, twosComplement_high high]; simp only [ofGroups]; omega
      have there : (BitVec.ofInt (N - 7) (twosComplement (7 * bs.length) (ofGroups bs))).toInt = twosComplement (7 * bs.length) (ofGroups bs) := by
        have two : 2 ^ (N - 7) = 2 * 2 ^ (N - 7 - 1) := by rw [show N - 7 = (N - 7 - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]; rfl
        rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le] <;> omega
      have g := ih (N := N - 7) (v := BitVec.ofInt (N - 7) (twosComplement (7 * bs.length) (ofGroups bs))) (by omega) ⟨c, there, by omega⟩
      exact .sN (bs := [b]) (by omega) .mk g large wide (sN.mk?_eq_some.mpr ⟨h, by rw [there, next]; omega⟩)

/-- spec 016 FR2: ""trailing zeros" are still allowed within these bounds. For example, 0x03 and 0x83 0x00 are both well-formed encodings for the value 3 as a u8.
Similarly, either of 0x7E and 0xFE 0x7F and 0xFE 0xFF 0x7F are well-formed encodings of the value -2 as an s16." -/
theorem trailing_zeros_are_allowed :
    (Spec.BuN 8 [0x03] 3 ∧ Spec.BuN 8 [0x83, 0x00] 3) ∧ Spec.BsN 16 [0x7E] (-2) ∧ Spec.BsN 16 [0xFE, 0x7F] (-2) ∧ Spec.BsN 16 [0xFE, 0xFF, 0x7F] (-2) :=
  ⟨⟨(Reads.whole (a := ⟨#[0x03]⟩) (reads_uN _ 8)).mp (by decide +kernel), (Reads.whole (a := ⟨#[0x83, 0x00]⟩) (reads_uN _ 8)).mp (by decide +kernel)⟩,
    (Reads.whole (a := ⟨#[0x7E]⟩) (reads_sN _ 16)).mp (by decide +kernel), (Reads.whole (a := ⟨#[0xFE, 0x7F]⟩) (reads_sN _ 16)).mp (by decide +kernel),
    (Reads.whole (a := ⟨#[0xFE, 0xFF, 0x7F]⟩) (reads_sN _ 16)).mp (by decide +kernel)⟩

/-- Bytes that a reader refuses are no string of its grammar. -/
theorem refused {α : Type} {r : Reader α} {G : List Byte → α → Prop} {a : ByteArray} (hr : Reads a.size r G) (h : ∃ why place, r a 0 = .fail why place) (v : α) :
    ¬G a.data.toList v := by
  intro g
  obtain ⟨_, _, h⟩ := h
  rw [hr.whole.mpr g] at h
  cases h

/-- spec 016 FR2: "any unused bits in these bytes must be 0 for positive values and 1 for negative ones. For example, 0x83 0x10 is malformed as a u8 encoding.
Similarly, both 0x83 0x3E and 0xFF 0x7B are malformed as s8 encodings." -/
theorem unused_bits_are_given (u : uN 8) (s : sN 8) : ¬Spec.BuN 8 [0x83, 0x10] u ∧ ¬Spec.BsN 8 [0x83, 0x3E] s ∧ ¬Spec.BsN 8 [0xFF, 0x7B] s :=
  ⟨refused (a := ⟨#[0x83, 0x10]⟩) (reads_uN _ 8) ⟨.integerTooLarge, 1, by decide +kernel⟩ u, refused (a := ⟨#[0x83, 0x3E]⟩) (reads_sN _ 8) ⟨.integerTooLarge, 1, by decide +kernel⟩ s,
    refused (a := ⟨#[0xFF, 0x7B]⟩) (reads_sN _ 8) ⟨.integerTooLarge, 1, by decide +kernel⟩ s⟩

/-- spec 016 FR2: "Unlike in some other formats, name strings are not 0-terminated": a name can have the character 0. -/
theorem names_are_not_terminated : Spec.Bname [0x03, 0x61, 0x00, 0x62] ['a', '\u0000', 'b'] :=
  (Reads.whole (a := ⟨#[0x03, 0x61, 0x00, 0x62]⟩) (reads_name _)).mp (by decide +kernel)

/-! ## Types -/

/-- spec 016 FR2: "Consequently, the byte 0x7F encodes the type I32, 0x7E encodes the type I64, and so forth. No other byte value is allowed as the encoding of a
number type." -/
theorem number_types_are_four {bs : List Byte} {t : NumType} :
    Spec.Bnumtype bs t ↔ (bs, t) ∈ [([0x7F], NumType.I32), ([0x7E], .I64), ([0x7D], .F32), ([0x7C], .F64)] := by
  constructor
  · intro g; cases g <;> simp
  · intro h
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .I32
    · exact .I64
    · exact .F32
    · exact .F64

/-- spec 016 FR2: "The heap type BOT cannot occur in a module." "The value type BOT cannot occur in a module." No bytes are one of them. -/
theorem no_type_is_bottom (bs : List Byte) : ¬Spec.Bheaptype bs .BOT ∧ (∀ null?, ¬Spec.Breftype bs (.REF null? .BOT)) ∧ ¬Spec.Bvaltype bs .BOT := by
  have heap : ∀ bs, ¬Spec.Bheaptype bs .BOT := by
    intro bs g
    cases g with
    | absheaptype g => cases g
  refine ⟨heap bs, fun null? g => ?_, fun g => ?_⟩
  · cases g with
    | REF_NULL g | REF g => exact heap _ g
    | REF_NULL_2 g => cases g
  · generalize e : ValType.BOT = t at g
    cases g with
    | numtype g => cases g <;> cases e
    | vectype g => cases g; cases e
    | @reftype t _ g => cases t; cases e

/-- spec 016 FR2: "the binary format for type constructors corresponds to the encodings of small negative sN values, such that they can unambiguously occur in the
same place as (positive) type indices": a type begins with a byte that is a number from -64 to -1, and an index with one that is none. -/
theorem types_begin_with_negative_numbers :
    (∀ b : Byte, isCode b = true → ∃ i : S33, Spec.Bs33 [b] i ∧ i.toInt = (b.toNat : Int) - 128 ∧ i.toInt < 0) ∧
      (∀ bs i, Spec.Bs33 bs i → i.toInt ≥ 0 → ∃ b rest, bs = b :: rest ∧ (!isCode b) = true) ∧
      (∀ bs t, Spec.Bstoragetype bs t → ∃ b rest, bs = b :: rest ∧ isCode b = true) ∧ (∀ bs t, Spec.Bvaltype bs t → ∃ b rest, bs = b :: rest ∧ isCode b = true) ∧
      (∀ bs t, Spec.Babsheaptype bs t → ∃ b rest, bs = b :: rest ∧ isCode b = true) ∧ ∀ bs t, Spec.Brectype bs t → ∃ b rest, bs = b :: rest ∧ isCode b = true := by
  have value : ∀ bs t, Spec.Bvaltype bs t → ∃ b rest, bs = b :: rest ∧ isCode b = true := by
    intro bs t g
    obtain ⟨b, rest, rfl, h⟩ := valtype_begins g
    exact ⟨b, rest, rfl, by simp only [isCode, Bool.and_eq_true, decide_eq_true_eq]; omega⟩
  refine ⟨fun b h => ?_, fun _ _ g positive => positive_begins g positive, fun bs t g => ?_, value, absheaptype_begins .heapType, fun bs t g => ?_⟩
  · simp only [isCode, Bool.and_eq_true, decide_eq_true_eq] at h
    have fits : sN.mk? 33 ((b.toNat : Int) - ((2 ^ 7 : Nat) : Int)) = some (BitVec.ofInt 33 ((b.toNat : Int) - 128)) :=
      sN.mk?_eq_some.mpr ⟨by omega, by rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le] <;> omega⟩
    refine ⟨_, .mk (.byte_2 .mk h.1 h.2 (by omega) (by omega) fits), ?_⟩
    have := (sN.mk?_eq_some.mp fits).2
    omega
  · cases g with
    | valtype g => exact value _ _ g
    | packtype g => cases g <;> exact ⟨_, _, rfl, rfl⟩
  · cases g with
    | REC => exact ⟨_, _, rfl, rfl⟩
    | REC_2 g =>
      obtain ⟨b, rest, rfl, h⟩ := subtype_begins g
      exact ⟨b, rest, rfl, by simp only [isCode, Bool.and_eq_true, decide_eq_true_eq]; omega⟩

/-- spec 016 FR2: "To avoid any loss in the range of allowed indices, it is treated as a 33 bit signed integer." -/
theorem every_index_has_a_sign (x : U32) : ∃ i : S33, i.toInt ≥ 0 ∧ Spec.s33_to_u32 i = some x := by
  have small := x.isLt
  have value : (BitVec.ofInt 33 (x.toNat : Int)).toInt = x.toNat := by rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le] <;> omega
  refine ⟨_, by rw [value]; omega, ?_⟩
  unfold Spec.s33_to_u32
  rw [value, ((Integers.equal_to_a_natural_number x.toNat).1 _).mpr rfl]
  exact uN.mk?_eq_some.mpr rfl

/-! ## Instructions -/

/-- Behind the byte `p` stands a number, and then `P`. -/
def Prefixed (p : Byte) (bs : List Byte) (P : List Byte → Prop) : Prop := ∃ k bs_1 rest, bs = p :: (bs_1 ++ rest) ∧ Spec.Bu32 bs_1 k ∧ P rest

/-- One byte, and then `P`. -/
def Coded (bs : List Byte) (P : List Byte → Prop) : Prop := ∃ b rest, bs = b :: rest ∧ P rest

def Nothing (bs : List Byte) : Prop := bs = []

theorem Prefixed.alone {p : Byte} {bs : List Byte} {k : U32} {P : List Byte → Prop} (g : Spec.Bu32 bs k) (h : P []) : Prefixed p ([p] ++ bs) P :=
  ⟨k, bs, [], by simp, g, h⟩

theorem Prefixed.one {p : Byte} {bs bs_1 : List Byte} {k : U32} {P : List Byte → Prop} (g : Spec.Bu32 bs k) (h : P bs_1) : Prefixed p ([p] ++ bs ++ bs_1) P :=
  ⟨k, bs, bs_1, by simp, g, h⟩

theorem Prefixed.two {p : Byte} {bs bs_1 bs_2 : List Byte} {k : U32} {P : List Byte → Prop} (g : Spec.Bu32 bs k) (h : P (bs_1 ++ bs_2)) :
    Prefixed p ([p] ++ bs ++ bs_1 ++ bs_2) P := ⟨k, bs, bs_1 ++ bs_2, by simp, g, h⟩

/-- spec 016 FR2: "Parametric instructions are represented by single byte codes, possibly followed by a type annotation." -/
theorem parametric_instructions {bs : List Byte} {v : Instr} (g : Spec.Binstr bs v) : match v with
    | .NOP | .UNREACHABLE | .DROP | .SELECT none => Coded bs Nothing
    | .SELECT (some ts) => Coded bs fun rest => Spec.Blist Spec.Bvaltype rest ts
    | _ => True := by
  cases g <;> first | trivial | exact ⟨_, _, rfl, rfl⟩ | exact ⟨_, _, rfl, ‹_›⟩

/-- spec 016 FR2: "For structured instructions, the instruction sequences forming nested blocks are delimited with explicit opcodes for END and ELSE." -/
theorem blocks_are_delimited {bs : List Byte} {v : Instr} (g : Spec.Binstr bs v) : match v with
    | .BLOCK t ins => ∃ bs_1 bss, bs = 0x02 :: (bs_1 ++ (bss.flatten ++ [0x0B])) ∧ Spec.Bblocktype bs_1 t ∧ Each Spec.Binstr bss ins
    | .LOOP t ins => ∃ bs_1 bss, bs = 0x03 :: (bs_1 ++ (bss.flatten ++ [0x0B])) ∧ Spec.Bblocktype bs_1 t ∧ Each Spec.Binstr bss ins
    | .IF_ELSE t ins others => ∃ bs_1 bss, Spec.Bblocktype bs_1 t ∧ Each Spec.Binstr bss ins ∧
        (bs = 0x04 :: (bs_1 ++ (bss.flatten ++ [0x0B])) ∧ others = [] ∨
          ∃ bss_2, bs = 0x04 :: (bs_1 ++ (bss.flatten ++ 0x05 :: (bss_2.flatten ++ [0x0B]))) ∧ Each Spec.Binstr bss_2 others)
    | .TRY_TABLE t cs ins => ∃ bs_1 bs_2 bss, bs = 0x1F :: (bs_1 ++ (bs_2 ++ (bss.flatten ++ [0x0B]))) ∧ Spec.Bblocktype bs_1 t ∧ Spec.Blist Spec.Bcatch bs_2 cs ∧
        Each Spec.Binstr bss ins
    | _ => True := by
  cases g with
  | BLOCK g same each | LOOP g same each => exact ⟨_, _, by simp, g, same, each⟩
  | IF_ELSE g same each => exact ⟨_, _, g, ⟨same, each⟩, .inl ⟨by simp, rfl⟩⟩
  | IF_ELSE_2 g same each same_2 each_2 => exact ⟨_, _, g, ⟨same, each⟩, .inr ⟨_, by simp, same_2, each_2⟩⟩
  | TRY_TABLE g g_1 same each => exact ⟨_, _, _, by simp, g, g_1, same, each⟩
  | _ => trivial

/-- spec 016 FR2: "The ELSE opcode 0x05 in the encoding of an IF instruction can be omitted if the following instruction sequence is empty." -/
theorem else_can_be_omitted {t : BlockType} {ins : List Instr} {bs : List Byte} {bss : List (List Byte)} (g : Spec.Bblocktype bs t) (each : Each Spec.Binstr bss ins) :
    Spec.Binstr (0x04 :: (bs ++ (bss.flatten ++ [0x05, 0x0B]))) (.IF_ELSE t ins []) ∧ Spec.Binstr (0x04 :: (bs ++ (bss.flatten ++ [0x0B]))) (.IF_ELSE t ins []) :=
  ⟨by simpa using Spec.Binstr.IF_ELSE_2 (in_2s := []) (bs_2s := []) g each.1 each.2 rfl nofun, by simpa using Spec.Binstr.IF_ELSE g each.1 each.2⟩

/-- spec 016 FR2: "Variable instructions are represented by byte codes followed by the encoding of the respective index." -/
theorem variable_instructions {bs : List Byte} {v : Instr} (g : Spec.Binstr bs v) : match v with
    | .LOCAL_GET x | .LOCAL_SET x | .LOCAL_TEE x => Coded bs fun rest => Spec.Blocalidx rest x
    | .GLOBAL_GET x | .GLOBAL_SET x => Coded bs fun rest => Spec.Bglobalidx rest x
    | _ => True := by
  cases g <;> first | trivial | exact ⟨_, _, rfl, ‹_›⟩

/-- spec 016 FR2: "Table instructions are represented either by a single byte or a one byte prefix followed by a variable-length unsigned integer." Their indices follow. -/
theorem table_instructions {bs : List Byte} {v : Instr} (g : Spec.Binstr bs v) : match v with
    | .TABLE_GET x | .TABLE_SET x => Coded bs fun rest => Spec.Btableidx rest x
    | .TABLE_SIZE x | .TABLE_GROW x | .TABLE_FILL x => Prefixed 0xFC bs fun rest => Spec.Btableidx rest x
    | .TABLE_COPY x y => Prefixed 0xFC bs fun rest => ∃ bs_1 bs_2, rest = bs_1 ++ bs_2 ∧ Spec.Btableidx bs_1 x ∧ Spec.Btableidx bs_2 y
    | .TABLE_INIT x y => Prefixed 0xFC bs fun rest => ∃ bs_1 bs_2, rest = bs_1 ++ bs_2 ∧ Spec.Belemidx bs_1 y ∧ Spec.Btableidx bs_2 x
    | .ELEM_DROP x => Prefixed 0xFC bs fun rest => Spec.Belemidx rest x
    | _ => True := by
  cases g <;> first
    | trivial | exact ⟨_, _, rfl, ‹_›⟩ | exact .one ‹_› ‹_› | (rename_i g_0 g_1 g_2; exact .two g_0 ⟨_, _, rfl, g_1, g_2⟩)

/-- spec 016 FR2: "Loads and stores are followed by the encoding of their memarg immediate". -/
theorem loads_and_stores {bs : List Byte} {v : Instr} (g : Spec.Binstr bs v) : match v with
    | .LOAD _ _ x ao | .STORE _ _ x ao => Coded bs fun rest => Spec.Bmemarg rest (x, ao)
    | _ => True := by
  cases g <;> first | trivial | exact ⟨_, _, rfl, ‹_›⟩

/-- spec 016 FR2: "which includes the memory index if bit 6 of the flags field containing alignment is set; the memory index defaults to 0 otherwise." -/
theorem bit_six_is_about_the_memory {bs : List Byte} {x : MemIdx} {ao : MemArg} (g : Spec.Bmemarg bs (x, ao)) :
    ∃ (flags : U32) (bs_1 rest : List Byte), bs = bs_1 ++ rest ∧ Spec.Bu32 bs_1 flags ∧ flags.toNat < 128 ∧ ao.ALIGN.toNat = flags.toNat % 64 ∧
      (flags.getLsbD 6 = false ∧ x = 0 ∧ Spec.Bu64 rest ao.OFFSET ∨
        flags.getLsbD 6 = true ∧ ∃ bs_2 bs_3, rest = bs_2 ++ bs_3 ∧ Spec.Bmemidx bs_2 x ∧ Spec.Bu64 bs_3 ao.OFFSET) := by
  have bit : ∀ n : U32, n.toNat < 128 → n.getLsbD 6 = decide (64 ≤ n.toNat) := by
    intro n small
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.lt_or_ge n.toNat 64 with h | h
    · rw [show n.toNat / 2 ^ 6 = 0 by omega]; simp [Nat.not_le.mpr h]
    · rw [show n.toNat / 2 ^ 6 = 1 by omega]; simp [h]
  cases g with
  | u64 g g' small => exact ⟨_, _, _, rfl, g, by omega, by simp only; omega, .inl ⟨by rw [bit _ (by omega)]; simpa using small, rfl, g'⟩⟩
  | u64_2 g g_1 g_2 large small is =>
    have := uN.mk?_eq_some.mp is
    exact ⟨_, _, _, List.append_assoc .., g, by omega, by simp only; omega, .inr ⟨by rw [bit _ (by omega)]; simpa using large, _, _, rfl, g_1, g_2⟩⟩

/-- spec 016 FR2: "Generic reference instructions are represented by single byte codes, others use prefixes and type operands." -/
theorem reference_instructions {bs : List Byte} {v : Instr} (g : Spec.Binstr bs v) : match v with
    | .REF_NULL t => Coded bs fun rest => Spec.Bheaptype rest t
    | .REF_FUNC x => Coded bs fun rest => Spec.Bfuncidx rest x
    | .REF_IS_NULL | .REF_AS_NON_NULL | .REF_EQ => Coded bs Nothing
    | .REF_TEST (.REF _ t) | .REF_CAST (.REF _ t) => Prefixed 0xFB bs fun rest => Spec.Bheaptype rest t
    | _ => True := by
  cases g <;> first | trivial | exact ⟨_, _, rfl, rfl⟩ | exact ⟨_, _, rfl, ‹_›⟩ | exact .one ‹_› ‹_›

/-- spec 016 FR2: "Aggregate instructions all use a prefix." -/
theorem aggregate_instructions {bs : List Byte} {v : Instr} (g : Spec.Binstr bs v) : match v with
    | .STRUCT_NEW _ | .STRUCT_NEW_DEFAULT _ | .STRUCT_GET _ _ _ | .STRUCT_SET _ _ | .ARRAY_NEW _ | .ARRAY_NEW_DEFAULT _ | .ARRAY_NEW_FIXED _ _ | .ARRAY_NEW_DATA _ _
    | .ARRAY_NEW_ELEM _ _ | .ARRAY_GET _ _ | .ARRAY_SET _ | .ARRAY_LEN | .ARRAY_FILL _ | .ARRAY_COPY _ _ | .ARRAY_INIT_DATA _ _ | .ARRAY_INIT_ELEM _ _ | .REF_I31
    | .I31_GET _ | .EXTERN_CONVERT_ANY | .ANY_CONVERT_EXTERN => Prefixed 0xFB bs fun _ => True
    | _ => True := by
  cases g <;> first | trivial | exact .alone ‹_› trivial | exact .one ‹_› trivial | (rename_i g_0 _ _; exact .two g_0 trivial)

/-- The conversions with the opcode `trunc_sat`. -/
def isSaturating : Instr → Bool
  | .CVTOP .I32 .F32 (.TRUNC_SAT _) | .CVTOP .I32 .F64 (.TRUNC_SAT _) | .CVTOP .I64 .F32 (.TRUNC_SAT _) | .CVTOP .I64 .F64 (.TRUNC_SAT _) => true
  | _ => false

/-- spec 016 FR2: "The CONST instructions are followed by the respective literal. All other numeric instructions are plain opcodes without any immediates. The saturating
truncation instructions all have a one byte prefix, whereas the actual opcode is encoded by a variable-length unsigned integer." -/
theorem numeric_instructions {bs : List Byte} {v : Instr} (g : Spec.Binstr bs v) : match v with
    | .CONST .I32 c => Coded bs fun rest => Spec.Bi32 rest c
    | .CONST .I64 c => Coded bs fun rest => Spec.Bi64 rest c
    | .CONST .F32 c => Coded bs fun rest => Spec.Bf32 rest c
    | .CONST .F64 c => Coded bs fun rest => Spec.Bf64 rest c
    | .UNOP _ _ | .BINOP _ _ | .TESTOP _ _ | .RELOP _ _ => Coded bs Nothing
    | .CVTOP t u op => if isSaturating (.CVTOP t u op) then Prefixed 0xFC bs Nothing else Coded bs Nothing
    | _ => True := by
  cases g <;> first | trivial | exact ⟨_, _, rfl, rfl⟩ | exact ⟨_, _, rfl, ‹_›⟩ | exact .alone ‹_› rfl

/-- spec 016 FR2: vector instructions "all have a one byte prefix, whereas the actual opcode is encoded by a variable-length unsigned integer. Vector loads and stores are followed
by the encoding of their memarg immediate. The CONST instruction for vectors is followed by 16 immediate bytes, which are converted into an u128 in littleendian byte order. The
SHUFFLE instruction is also followed by the encoding of 16 laneidx immediates. Lane instructions are followed by the encoding of a laneidx immediate. All other vector instructions
are plain opcodes without any immediates." -/
theorem vector_instructions {bs : List Byte} {v : Instr} (g : Spec.Binstr bs v) : match v with
    | .VLOAD _ _ x ao | .VSTORE _ x ao => Prefixed 0xFD bs fun rest => Spec.Bmemarg rest (x, ao)
    | .VLOAD_LANE _ _ x ao l | .VSTORE_LANE _ _ x ao l =>
      Prefixed 0xFD bs fun rest => ∃ bs_1 bs_2, rest = bs_1 ++ bs_2 ∧ Spec.Bmemarg bs_1 (x, ao) ∧ Spec.Blaneidx bs_2 l
    | .VCONST _ c => Prefixed 0xFD bs fun rest => rest.length = 16 ∧ Spec.inv_ibytes_ 128 rest = some c
    | .VSHUFFLE _ ls _ => Prefixed 0xFD bs fun rest => ∃ bss : List (List Byte), rest = bss.flatten ∧ ls.length = 16 ∧ Each Spec.Blaneidx bss ls
    | .VEXTRACT_LANE _ _ l _ | .VREPLACE_LANE _ l => Prefixed 0xFD bs fun rest => Spec.Blaneidx rest l
    | .VVUNOP _ _ | .VVBINOP _ _ | .VVTERNOP _ _ | .VVTESTOP _ _ | .VUNOP _ _ | .VBINOP _ _ | .VTERNOP _ _ | .VTESTOP _ _ | .VRELOP _ _ | .VSHIFTOP _ _ | .VBITMASK _
    | .VSWIZZLOP _ _ | .VEXTUNOP _ _ _ | .VEXTBINOP _ _ _ | .VEXTTERNOP _ _ _ | .VNARROW _ _ _ _ | .VCVTOP _ _ _ | .VSPLAT _ => Prefixed 0xFD bs Nothing
    | _ => True := by
  cases g with
  | VCONST_V128 g_0 many same each is =>
    obtain rfl := each_byte.mp ⟨same, each⟩
    exact .one g_0 (by rw [flatten_bytes]; exact ⟨many, is⟩)
  | VSHUFFLE_X_I8_16 _ _ _ _ g_0 many same as_many is each all =>
    obtain rfl := lanes_are same is all
    exact .one g_0 ⟨_, rfl, by omega, by omega, each⟩
  | _ => first
    | trivial | exact .alone ‹_› rfl | exact .one ‹_› ‹_› | (rename_i g_0 g_1 g_2; exact .two g_0 ⟨_, _, rfl, g_1, g_2⟩)
    | (rename_i g_0 g_1 _ g_2; exact .two g_0 ⟨_, _, rfl, g_1, g_2⟩) | (rename_i g_0 _ g_1; exact .one g_0 g_1)

/-! ## Limits and segments: numbers whose bits say something -/

/-- spec 016 FR2: "a limits pair is encoded as either the byte 0x00 followed by the encoding of a u64 value, or the byte 0x01 followed by two such encodings." "Limits are
encoded with a preceding flag indicating whether a maximum is present, and a flag for the address type": bit 0 is the one, and bit 2 the other. -/
theorem flags_of_limits {b : Byte} {bs : List Byte} {t : AddrType} {n : U64} {m? : Option U64} (g : Spec.Blimits (b :: bs) (t, .mk n m?)) :
    (b &&& 1 = 1 ↔ m? ≠ none) ∧ (b &&& 4 = 4 ↔ t = .I64) ∧ b &&& 0xFA = 0 ∧
      match m? with
      | none => Spec.Bu64 bs n
      | some m => ∃ bs_1 bs_2, bs = bs_1 ++ bs_2 ∧ Spec.Bu64 bs_1 n ∧ Spec.Bu64 bs_2 m := by
  cases g with
  | I32 g | I64 g => exact ⟨by decide, by decide, by decide, g⟩
  | I32_2 g_1 g_2 | I64_2 g_1 g_2 => exact ⟨iff_of_true rfl nofun, by decide, by decide, _, _, rfl, g_1, g_2⟩

/-- spec 016 FR2: "The initial integer can be interpreted as a bitfield. Bit 0 distinguishes a passive or declarative segment from an active segment, bit 1 indicates the presence of an
explicit table index for an active segment and otherwise distinguishes passive from declarative segments, bit 2 indicates the use of element type and element expressions instead of
element kind and element indices." -/
theorem bits_of_element_segments {bs : List Byte} {t : RefType} {es : List Expr} {mode : ElemMode} (g : Spec.Belem bs (.ELEM t es mode)) :
    ∃ (k : U32) (bs_1 rest : List Byte), bs = bs_1 ++ rest ∧ Spec.Bu32 bs_1 k ∧ k.toNat < 8 ∧
      (match k.getLsbD 0, k.getLsbD 1, mode with
        | false, false, .ACTIVE x _ => x = 0
        | false, true, .ACTIVE x _ => ∃ bs_2 more, rest = bs_2 ++ more ∧ Spec.Btableidx bs_2 x
        | true, false, .PASSIVE => True
        | true, true, .DECLARE => True
        | _, _, _ => False) ∧
      match k.getLsbD 2 with
      | false => t = .REF none .FUNC ∧ ∃ before bs_2 ys, rest = before ++ bs_2 ∧ Spec.Blist Spec.Bfuncidx bs_2 ys ∧ es = functions ys
      | true => ∃ before bs_2, rest = before ++ bs_2 ∧ Spec.Blist Spec.Bexpr bs_2 es := by
  cases g with
  | ELEM_REF_FUNC_ACTIVE_0 g_0 _ g_2 same each => exact ⟨_, _, _, List.append_assoc .., g_0, by decide, rfl, rfl, _, _, _, rfl, g_2, functions_iff.mp ⟨same, each⟩⟩
  | ELEM_PASSIVE g_0 kind g_2 same each => cases kind; exact ⟨_, _, _, List.append_assoc .., g_0, by decide, trivial, rfl, _, _, _, rfl, g_2, functions_iff.mp ⟨same, each⟩⟩
  | ELEM_ACTIVE g_0 g_1 _ kind g_4 same each =>
    cases kind
    exact ⟨_, _, _, by simp only [List.append_assoc]; rfl, g_0, by decide, ⟨_, _, rfl, g_1⟩, rfl, _, _, _, by simp only [← List.append_assoc]; rfl, g_4, functions_iff.mp ⟨same, each⟩⟩
  | ELEM_DECLARE g_0 kind g_2 same each => cases kind; exact ⟨_, _, _, List.append_assoc .., g_0, by decide, trivial, rfl, _, _, _, rfl, g_2, functions_iff.mp ⟨same, each⟩⟩
  | ELEM_REF_NULL_FUNC_ACTIVE_0 g_0 _ g_2 => exact ⟨_, _, _, List.append_assoc .., g_0, by decide, rfl, _, _, rfl, g_2⟩
  | ELEM_PASSIVE_2 g_0 _ g_2 | ELEM_DECLARE_2 g_0 _ g_2 => exact ⟨_, _, _, List.append_assoc .., g_0, by decide, trivial, _, _, rfl, g_2⟩
  | ELEM_ACTIVE_2 g_0 g_1 _ _ g_4 =>
    exact ⟨_, _, _, by simp only [List.append_assoc]; rfl, g_0, by decide, ⟨_, _, rfl, g_1⟩, _, _, by simp only [← List.append_assoc]; rfl, g_4⟩

/-- spec 016 FR2: "The initial integer can be interpreted as a bitfield. Bit 0 indicates a passive segment, bit 1 indicates the presence of an explicit memory index for an active
segment." -/
theorem bits_of_data_segments {bs data : List Byte} {mode : DataMode} (g : Spec.Bdata bs (.DATA data mode)) :
    ∃ (k : U32) (bs_1 rest : List Byte), bs = bs_1 ++ rest ∧ Spec.Bu32 bs_1 k ∧ k.toNat < 3 ∧
      match k.getLsbD 0, k.getLsbD 1, mode with
      | true, false, .PASSIVE => True
      | false, false, .ACTIVE x _ => x = 0
      | false, true, .ACTIVE x _ => ∃ bs_2 more, rest = bs_2 ++ more ∧ Spec.Bmemidx bs_2 x
      | _, _, _ => False := by
  cases g with
  | DATA_ACTIVE_0 g_0 _ _ => exact ⟨_, _, _, List.append_assoc .., g_0, by decide, rfl⟩
  | DATA_PASSIVE g_0 _ => exact ⟨_, _, _, rfl, g_0, by decide, trivial⟩
  | DATA_ACTIVE g_0 g_1 _ _ => exact ⟨_, _, _, by simp only [List.append_assoc]; rfl, g_0, by decide, _, _, rfl, g_1⟩

/-- spec 016 FR2: "The encoding of a table type cannot start with byte 0x40, hence decoding is unambiguous." -/
theorem table_types_do_not_begin_with_0x40 {b : Byte} {bs : List Byte} {t : TableType} (g : Spec.Btabletype (b :: bs) t) : b ≠ 0x40 := by
  generalize e : b :: bs = all at g
  obtain ⟨g, _⟩ := g
  obtain ⟨b', rest, rfl, low, _⟩ := reftype_begins g
  cases e
  rintro rfl
  revert low; decide

/-! ## Sections -/

/-- spec 016 FR2: "Every section is optional; an omitted section is equivalent to the section being present with empty contents." The contents of a section with a list are empty when
the list is. -/
theorem omitted_sections {α : Type} {G : List Byte → α → Prop} {N : Byte} :
    Spec.Bsection_ (Spec.Blist G) N.toNat [] [] ∧ Spec.Bsection_ (Spec.Blist G) N.toNat [N, 0x01, 0x00] [] := by
  have one : ∀ b : Byte, b.toNat < 128 → Spec.Bu32 [b] (BitVec.ofNat 32 b.toNat) := fun b h =>
    ⟨.byte .mk h (by omega) (uN.mk?_eq_some.mpr (toNat_small (by omega)))⟩
  exact ⟨.mk, .X (bs := [N]) (bs_1 := [0x01]) (bs_2 := [0x00]) (Byte.mk?_eq_some.mpr rfl) .mk (one 0x01 (by decide)) (.mk (bs_1s := []) (one 0x00 (by decide)) rfl rfl nofun) rfl⟩

/-- spec 016 FR2: "All sections can be empty" is not so for the start section and the data count section (`docs/spec-issues/wasm-words-beside-grammars.md`): their contents are
one value, which has a byte at least. -/
theorem sections_with_one_value :
    (∀ bs vs, Spec.Bstart bs vs → 0 < bs.length ∧ vs.length = 1) ∧ ∀ bs vs, Spec.Bdatacnt bs vs → 0 < bs.length ∧ vs.length = 1 := by
  have some_byte : ∀ {bs : List Byte} {n : U32}, Spec.Bu32 bs n → 0 < bs.length := fun ⟨g⟩ => ((unsigned_format (by decide)).mp g).1.length_pos
  exact ⟨fun _ _ ⟨⟨g⟩⟩ => ⟨some_byte g, rfl⟩, fun _ _ ⟨g⟩ => ⟨some_byte g, rfl⟩⟩

/-- spec 016 FR2: the table of section ids, "The following section ids are used", in the order that a module has them in, which is not that of the numbers. -/
theorem ids_of_sections : parts.map (·.id) = [1, 2, 3, 4, 5, 13, 6, 7, 8, 9, 12, 10, 11] := rfl

/-- spec 016 FR2: "Custom sections have the id 0. […] Their contents consist of a name further identifying the custom section, followed by an uninterpreted sequence of bytes for
custom use." -/
theorem custom_sections (bs : List Byte) (nm : Name) (more : List Byte) (len : U32) (bs_1 : List Byte) (g : Spec.Bname bs nm) (g' : Spec.Bu32 bs_1 len)
    (long : len.toNat = (bs ++ more).length) : Spec.Bcustomsec (0x00 :: (bs_1 ++ (bs ++ more))) := customsec_iff.mpr (.inr ⟨_, rfl, len, bs_1, bs, more, nm, rfl, g', g, long⟩)

/-- spec 016 FR2: "Any code for which the length of the resulting sequence is out of bounds of the maximum size of a list is malformed." "The module is malformed if a size does not match the
length of the respective function code." -/
theorem code_has_its_size {bs : List Byte} {c : Code} (g : Spec.Bcode bs c) :
    c.1.length < 2 ^ 32 ∧ ∃ (len : U32) (bs_1 bs_2 : List Byte), bs = bs_1 ++ bs_2 ∧ Spec.Bu32 bs_1 len ∧ Spec.Bfunc bs_2 c ∧ len.toNat = bs_2.length := by
  obtain ⟨g, g', long⟩ := g
  refine ⟨?_, _, _, _, rfl, g, g', long⟩
  obtain ⟨_, _, few⟩ := g'
  exact few

/-- spec 016 FR2: "Custom sections may be inserted at any place in this sequence, while other sections must occur at most once and in the prescribed order. All sections can be empty.": a module is its
preamble and `Sections`, which has a place for custom sections before, between and behind the others, and each other one once, in the order of `parts`. -/
theorem module_is_its_sections {bs : List Byte} {m : Module} :
    Spec.Bmodule bs m ↔ ∃ rest c, bs = magic ++ (version ++ rest) ∧ Sections parts rest c ∧ c.module = .ok m :=
  module_iff.trans ⟨sections_of_module, by rintro ⟨_, _, rfl, s, e⟩; exact module_of_sections s e⟩

/-- Why bytes are no module, if they are none. -/
def errorOf (bytes : ByteArray) : Option Binary.Error := match decode bytes with
  | .ok _ => none
  | .error e => some e

theorem errorOf_none {bytes : ByteArray} : errorOf bytes = none ↔ ∃ m, Spec.Bmodule bytes.data.toList m ∧ m.IsRelease := by
  unfold errorOf
  cases e : decode bytes with
  | ok m => exact iff_of_true rfl ⟨m, decode_iff.mp e⟩
  | error => exact iff_of_false nofun fun ⟨m, g⟩ => by rw [decode_iff.mpr g] at e; cases e

/-- The preamble, and what follows it. -/
def after (bs : List Byte) : ByteArray := ⟨(magic ++ (version ++ bs)).toArray⟩

/-- spec 016 FR2: a second section of a kind is refused, and one that comes too early, also where both are empty; custom ones can be anywhere. -/
theorem sections_are_there_once :
    errorOf (after [0x01, 0x01, 0x00, 0x01, 0x01, 0x00]) = some (.malformed .contentAfterLastSection 11) ∧
      errorOf (after [0x02, 0x01, 0x00, 0x01, 0x01, 0x00]) = some (.malformed .contentAfterLastSection 11) ∧
      errorOf (after [0x01, 0x01, 0x00, 0x02, 0x01, 0x00]) = none ∧
      errorOf (after [0x00, 0x01, 0x00, 0x00, 0x01, 0x00, 0x01, 0x01, 0x00, 0x00, 0x02, 0x00, 0xFF, 0x02, 0x01, 0x00, 0x00, 0x01, 0x00]) = none := by decide +kernel

/-- spec 016 FR2: "The lengths of lists produced by the (possibly empty) function and code section must match up. Similarly, the optional data count must match the length of the data segment list.
Furthermore, it must be present if any data index occurs in the code section." -/
theorem sections_fit_together {c : Contents} {m : Module} (e : c.module = .ok m) :
    c.typeidxs.length = c.codes.length ∧ (∀ n ∈ c.count?, n.toNat = c.datas.length) ∧ ((c.codes.any fun w => anyUsesData w.2) = true → c.count? ≠ none) := by
  obtain ⟨h_1, h_2, h_3, _⟩ := Contents.module_iff.mp e
  exact ⟨h_1, h_2, fun h => h_3.elim id fun no => by rw [no] at h; cases h⟩

end Wasm.Sentences
