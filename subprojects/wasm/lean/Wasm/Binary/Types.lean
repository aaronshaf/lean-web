import Wasm.Binary.Values
import Wasm.Reading
import Wasm.Gen.BinaryTypes

/-!
# Decoding types

A reader for each grammar of `5.2-binary.types`, with the theorem that it accepts exactly what the grammar derives (spec 016 FR2).

The code of a type is a negative number of seven bits, so that it can stand where the index of a type can, which is none. A first byte from 0x80 on
begins a number that is longer, and that is what is wrong with it.
-/

namespace Wasm.Binary

/-- What is wrong with a byte that is no code of a type. -/
def code (why : Malformed) (b : Byte) : Malformed := if b.toNat < 128 then why else .integerTooLong

/-! ## Values -/

def Bbyte : Reading Byte := ⟨Reader.byte, Spec.Bbyte, reads_byte⟩
def Bu32 : Reading U32 := ⟨u32, Spec.Bu32, reads_u32⟩
def Bu64 : Reading U64 := ⟨u64, Spec.Bu64, reads_u64⟩
def Bs33 : Reading S33 := ⟨s33, Spec.Bs33, reads_s33⟩
def Bname : Reading Name := ⟨name, Spec.Bname, reads_name⟩
def Bi32 : Reading I32 := ⟨_, Spec.Bi32, reads_i32⟩
def Bi64 : Reading I64 := ⟨_, Spec.Bi64, reads_i64⟩
def Bf32 : Reading F32 := ⟨_, Spec.Bf32, reads_f32⟩
def Bf64 : Reading F64 := ⟨_, Spec.Bf64, reads_f64⟩

/-- A list of what a grammar has. -/
def Blist {α : Type} (r : Reading α) : Reading (List α) := ⟨list r.read, Spec.Blist r.derives, fun n => reads_list (r.reads n)⟩

def Bbytes : Reading (List Byte) := ⟨byteList, Spec.Blist Spec.Bbyte, reads_byteList⟩

/-- The indices are numbers of 32 bits. -/
def Btypeidx : Reading TypeIdx := Bu32.of Spec.Btypeidx fun _ _ => ⟨.mk, fun ⟨g⟩ => g⟩
def Btagidx : Reading TagIdx := Bu32.of Spec.Btagidx fun _ _ => ⟨.mk, fun ⟨g⟩ => g⟩
def Bglobalidx : Reading GlobalIdx := Bu32.of Spec.Bglobalidx fun _ _ => ⟨.mk, fun ⟨g⟩ => g⟩
def Bmemidx : Reading MemIdx := Bu32.of Spec.Bmemidx fun _ _ => ⟨.mk, fun ⟨g⟩ => g⟩
def Btableidx : Reading TableIdx := Bu32.of Spec.Btableidx fun _ _ => ⟨.mk, fun ⟨g⟩ => g⟩
def Bfuncidx : Reading FuncIdx := Bu32.of Spec.Bfuncidx fun _ _ => ⟨.mk, fun ⟨g⟩ => g⟩
def Bdataidx : Reading DataIdx := Bu32.of Spec.Bdataidx fun _ _ => ⟨.mk, fun ⟨g⟩ => g⟩
def Belemidx : Reading ElemIdx := Bu32.of Spec.Belemidx fun _ _ => ⟨.mk, fun ⟨g⟩ => g⟩
def Blocalidx : Reading LocalIdx := Bu32.of Spec.Blocalidx fun _ _ => ⟨.mk, fun ⟨g⟩ => g⟩
def Bfieldidx : Reading FieldIdx := Bu32.of Spec.Bfieldidx fun _ _ => ⟨.mk, fun ⟨g⟩ => g⟩
def Blabelidx : Reading LabelIdx := Bu32.of Spec.Blabelidx fun _ _ => ⟨.mk, fun ⟨g⟩ => g⟩

/-- `Bexternidx` -/
def Bexternidx : Reading ExternIdx := .byFirst (G := Spec.Bexternidx)
  [⟨0x00, .map .FUNC Bfuncidx, by rintro _ _ ⟨x, g, rfl⟩; exact .FUNC g⟩,
    ⟨0x01, .map .TABLE Btableidx, by rintro _ _ ⟨x, g, rfl⟩; exact .TABLE g⟩,
    ⟨0x02, .map .MEM Bmemidx, by rintro _ _ ⟨x, g, rfl⟩; exact .MEM g⟩,
    ⟨0x03, .map .GLOBAL Bglobalidx, by rintro _ _ ⟨x, g, rfl⟩; exact .GLOBAL g⟩,
    ⟨0x04, .map .TAG Btagidx, by rintro _ _ ⟨x, g, rfl⟩; exact .TAG g⟩]
  (fun _ => .exportKind) (by
    intro bs v g
    cases g with
    | FUNC g | TABLE g | MEM g | GLOBAL g | TAG g => exact Complete.intro rfl (Reading.map_intro g))

/-! ## Types of values -/

/-- `Bnumtype` -/
def Bnumtype : Reading NumType := .byFirst (G := Spec.Bnumtype)
  [.byte 0x7C _ .F64, .byte 0x7D _ .F32, .byte 0x7E _ .I64, .byte 0x7F _ .I32] (code .numberType) (by
    intro bs v g
    cases g <;> exact Complete.intro rfl Reading.pure_intro)

/-- `Bvectype` -/
def Bvectype : Reading VecType := .byFirst (G := Spec.Bvectype) [.byte 0x7B _ .mk] (code .valueType) (by
    intro bs v g
    cases g
    exact Complete.intro rfl Reading.pure_intro)

/-- `Babsheaptype` -/
def Babsheaptype (why : Malformed) : Reading HeapType := .byFirst (G := Spec.Babsheaptype)
  [.byte 0x69 _ .EXN, .byte 0x6A _ .ARRAY, .byte 0x6B _ .STRUCT, .byte 0x6C _ .I31, .byte 0x6D _ .EQ, .byte 0x6E _ .ANY,
    .byte 0x6F _ .EXTERN, .byte 0x70 _ .FUNC, .byte 0x71 _ .NONE, .byte 0x72 _ .NOEXTERN, .byte 0x73 _ .NOFUNC, .byte 0x74 _ .NOEXN]
  (code why) (by
    intro bs v g
    cases g <;> exact Complete.intro rfl Reading.pure_intro)

/-- Whether a byte is a negative number of seven bits. -/
def isCode (b : Byte) : Bool := 64 ≤ b.toNat && b.toNat < 128

/-- The index of a type, as a number with a sign that is not negative. -/
def typeIndex : Reading U32 := .check Bs33 (fun x => if x.toInt ≥ 0 then Spec.s33_to_u32 x else none) .integerTooLong

theorem typeIndex_derives {bs : List Byte} {x : U32} :
    typeIndex.derives bs x ↔ ∃ i : S33, Spec.Bs33 bs i ∧ i.toInt ≥ 0 ∧ Spec.s33_to_u32 i = some x := by
  constructor
  · rintro ⟨i, g, e⟩
    dsimp only at e
    split at e
    · exact ⟨i, g, ‹_›, e⟩
    · cases e
  · rintro ⟨i, g, positive, e⟩
    exact ⟨i, g, by dsimp only; rw [ite_eq_left positive]; exact e⟩

/-- A number that is not negative begins with no code. -/
theorem positive_begins {bs : List Byte} {i : S33} (g : Spec.Bs33 bs i) (positive : i.toInt ≥ 0) :
    ∃ b rest, bs = b :: rest ∧ (!isCode b) = true := by
  obtain ⟨g⟩ := g
  cases g with
  | @byte _ n _ _ g small =>
    cases g
    exact ⟨_, _, rfl, by simp only [isCode, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega⟩
  | byte_2 g large last wide _ is =>
    cases g
    have := (sN.mk?_eq_some.mp is).2
    omega
  | sN _ g _ big =>
    cases g
    exact ⟨_, _, rfl, by simp only [isCode, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega⟩

theorem absheaptype_begins (why : Malformed) : Begins (Babsheaptype why).derives isCode := by
  intro bs v g
  cases (show Spec.Babsheaptype bs v from g) <;> exact ⟨_, _, rfl, rfl⟩

/-- `Bheaptype` -/
def Bheaptype : Reading HeapType :=
  (Reading.either isCode (Babsheaptype .heapType) (typeIndex.map .IDX) (absheaptype_begins _) (by
    rintro bs _ ⟨x, g, rfl⟩
    obtain ⟨i, g, positive, _⟩ := typeIndex_derives.mp g
    exact positive_begins g positive)).of Spec.Bheaptype (by
    intro bs v
    constructor
    · rintro (g | ⟨x, g, rfl⟩)
      · exact .absheaptype g
      · obtain ⟨i, g, positive, e⟩ := typeIndex_derives.mp g
        exact .IDX g positive e
    · rintro (g | ⟨g, positive, e⟩)
      · exact .inl g
      · exact .inr ⟨_, typeIndex_derives.mpr ⟨_, g, positive, e⟩, rfl⟩)

/-- The two references that say what they are to. -/
def isLongRef (b : Byte) : Bool := b == 0x63 || b == 0x64

/-- `Breftype`. `why` says what is wrong with a byte that begins none. -/
def Breftype (why : Malformed := .referenceType) : Reading RefType :=
  (Reading.either isLongRef
    (.byFirst (G := fun bs v => ∃ null? ht rest, bs = (if null? = none then 0x64 else 0x63) :: rest ∧ Spec.Bheaptype rest ht ∧ v = RefType.REF null? ht)
      [⟨0x63, Bheaptype.map (.REF (some .NULL)), by rintro _ _ ⟨ht, g, rfl⟩; exact ⟨some .NULL, ht, _, rfl, g, rfl⟩⟩,
        ⟨0x64, Bheaptype.map (.REF none), by rintro _ _ ⟨ht, g, rfl⟩; exact ⟨none, ht, _, rfl, g, rfl⟩⟩]
      (code why) (by
        rintro _ _ ⟨null?, ht, rest, rfl, g, rfl⟩
        rcases null? with _ | ⟨⟨⟩⟩ <;> exact Complete.intro rfl (Reading.map_intro g)))
    ((Babsheaptype why).map (.REF (some .NULL)))
    (by rintro _ _ ⟨null?, ht, rest, rfl, _⟩; rcases null? with _ | ⟨⟨⟩⟩ <;> exact ⟨_, _, rfl, rfl⟩)
    (by rintro bs _ ⟨ht, g, rfl⟩; cases (show Spec.Babsheaptype bs ht from g) <;> exact ⟨_, _, rfl, rfl⟩)).of Spec.Breftype (by
    intro bs v
    constructor
    · rintro (⟨null?, ht, rest, rfl, g, rfl⟩ | ⟨ht, g, rfl⟩)
      · rcases null? with _ | ⟨⟨⟩⟩
        · exact .REF g
        · exact .REF_NULL g
      · exact .REF_NULL_2 g
    · rintro (g | g | g)
      · exact .inl ⟨some .NULL, _, _, rfl, g, rfl⟩
      · exact .inl ⟨none, _, _, rfl, g, rfl⟩
      · exact .inr ⟨_, g, rfl⟩)

/-- The first bytes of a type of numbers. -/
def isNumber (b : Byte) : Bool := 0x7C ≤ b.toNat && b.toNat < 128

theorem numtype_begins {bs : List Byte} {t : NumType} (g : Spec.Bnumtype bs t) : ∃ b rest, bs = b :: rest ∧ isNumber b = true := by
  cases g <;> exact ⟨_, _, rfl, rfl⟩

/-- The first bytes of a reference: a code of a heap type, or one of the two longer forms. -/
theorem reftype_begins {bs : List Byte} {t : RefType} (g : Spec.Breftype bs t) :
    ∃ b rest, bs = b :: rest ∧ (0x63 ≤ b.toNat ∧ b.toNat ≤ 0x74) := by
  cases g with
  | REF_NULL | REF => exact ⟨_, _, rfl, by decide⟩
  | REF_NULL_2 g => cases g <;> exact ⟨_, _, rfl, by decide⟩

/-- `Bvaltype` -/
def Bvaltype (why : Malformed := .valueType) : Reading ValType :=
  (Reading.either isNumber (Bnumtype.map NumType.toValType)
    (Reading.either (· == 0x7B) (Bvectype.map VecType.toValType) ((Breftype why).map RefType.toValType)
      (by rintro _ _ ⟨_, g, rfl⟩; cases (show Spec.Bvectype _ _ from g); exact ⟨_, _, rfl, rfl⟩)
      (by
        rintro _ _ ⟨_, g, rfl⟩
        obtain ⟨b, rest, rfl, low, high⟩ := reftype_begins g
        exact ⟨b, rest, rfl, by simp only [Bool.not_eq_true', beq_eq_false_iff_ne]; rintro rfl; revert high; decide⟩))
    (by rintro _ _ ⟨_, g, rfl⟩; exact numtype_begins g)
    (by
      rintro _ _ (⟨_, g, rfl⟩ | ⟨_, g, rfl⟩)
      · cases (show Spec.Bvectype _ _ from g); exact ⟨_, _, rfl, rfl⟩
      · obtain ⟨b, rest, rfl, low, high⟩ := reftype_begins g
        exact ⟨b, rest, rfl, by simp only [isNumber, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega⟩)).of Spec.Bvaltype (by
    intro bs v
    constructor
    · rintro (⟨_, g, rfl⟩ | ⟨_, g, rfl⟩ | ⟨_, g, rfl⟩)
      · exact .numtype g
      · exact .vectype g
      · exact .reftype g
    · rintro (g | g | g)
      · exact .inl ⟨_, g, rfl⟩
      · exact .inr (.inl ⟨_, g, rfl⟩)
      · exact .inr (.inr ⟨_, g, rfl⟩))

theorem valtype_begins {bs : List Byte} {t : ValType} (g : Spec.Bvaltype bs t) :
    ∃ b rest, bs = b :: rest ∧ (0x63 ≤ b.toNat ∧ b.toNat ≤ 0x74 ∨ 0x7B ≤ b.toNat ∧ b.toNat ≤ 0x7F) := by
  cases g with
  | numtype g => cases g <;> exact ⟨_, _, rfl, by decide⟩
  | vectype g => cases g; exact ⟨_, _, rfl, by decide⟩
  | reftype g => obtain ⟨b, rest, rfl, h⟩ := reftype_begins g; exact ⟨b, rest, rfl, .inl h⟩

/-- `Bresulttype` -/
def Bresulttype : Reading ResultType :=
  (Blist Bvaltype).of Spec.Bresulttype fun _ _ => ⟨.mk, fun ⟨g⟩ => g⟩

/-! ## Types that are defined -/

/-- `Bmut` -/
def Bmut : Reading (Option Mut) := .byFirst (G := Spec.Bmut) [.byte 0x00 _ .mk, .byte 0x01 _ .MUT] (fun _ => .mutability) (by
  intro bs v g
  cases g <;> exact Complete.intro rfl Reading.pure_intro)

/-- `Bpacktype` -/
def Bpacktype : Reading PackType := .byFirst (G := Spec.Bpacktype) [.byte 0x77 _ .I16, .byte 0x78 _ .I8] (code .storageType) (by
  intro bs v g
  cases g <;> exact Complete.intro rfl Reading.pure_intro)

/-- `Bstoragetype` -/
def Bstoragetype : Reading StorageType :=
  (Reading.either (fun b => b == 0x77 || b == 0x78) (Bpacktype.map PackType.toStorageType) ((Bvaltype .storageType).map ValType.toStorageType)
    (by rintro _ _ ⟨_, g, rfl⟩; cases (show Spec.Bpacktype _ _ from g) <;> exact ⟨_, _, rfl, rfl⟩)
    (by
      rintro _ _ ⟨_, g, rfl⟩
      obtain ⟨b, rest, rfl, h⟩ := valtype_begins g
      refine ⟨b, rest, rfl, ?_⟩
      simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      constructor <;> · rintro rfl; revert h; decide)).of Spec.Bstoragetype (by
    intro bs v
    constructor
    · rintro (⟨_, g, rfl⟩ | ⟨_, g, rfl⟩)
      · exact .packtype g
      · exact .valtype g
    · rintro (g | g)
      · exact .inr ⟨_, g, rfl⟩
      · exact .inl ⟨_, g, rfl⟩)

/-- `Bfieldtype` -/
def Bfieldtype : Reading FieldType :=
  (Reading.map2 (fun zt mut? => FieldType.mk mut? zt) Bstoragetype Bmut).of Spec.Bfieldtype fun _ _ =>
    ⟨fun ⟨_, _, _, _, e, g_1, g_2, e'⟩ => e ▸ e' ▸ .mk g_1 g_2, by rintro ⟨g_1, g_2⟩; exact ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩⟩

/-- `Bcomptype` -/
def Bcomptype : Reading CompType := .byFirst (G := Spec.Bcomptype)
  [⟨0x5E, Bfieldtype.map .ARRAY, by rintro _ _ ⟨_, g, rfl⟩; exact .ARRAY g⟩,
    ⟨0x5F, (Blist Bfieldtype).map .STRUCT, by rintro _ _ ⟨_, g, rfl⟩; exact .STRUCT g⟩,
    ⟨0x60, .map2 .FUNC Bresulttype Bresulttype, by rintro _ _ ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩; exact .FUNC g_1 g_2⟩]
  (code .definitionType) (by
    intro bs v g
    cases g with
    | ARRAY g => exact Complete.intro rfl (Reading.map_intro g)
    | STRUCT g => exact Complete.intro rfl (Reading.map_intro g)
    | FUNC g_1 g_2 => exact Complete.intro rfl (Reading.map2_intro g_1 g_2))

theorem comptype_begins {bs : List Byte} {t : CompType} (g : Spec.Bcomptype bs t) :
    ∃ b rest, bs = b :: rest ∧ (0x5E ≤ b.toNat ∧ b.toNat ≤ 0x60) := by
  cases g <;> exact ⟨_, _, rfl, by decide⟩

/-- The types above one, and it. -/
def supertypes : Reading (List TypeUse × CompType) :=
  .map2 (fun xs ct => (xs.map TypeUse.IDX, ct)) (Blist Btypeidx) Bcomptype

/-- `Bsubtype` -/
def Bsubtype : Reading SubType :=
  (Reading.either (fun b => b == 0x4F || b == 0x50)
    (.byFirst (G := fun bs v => ∃ final? xs ct bs_1 bs_2, bs = (if final? = none then 0x50 else 0x4F) :: (bs_1 ++ bs_2) ∧
        Spec.Blist Spec.Btypeidx bs_1 xs ∧ Spec.Bcomptype bs_2 ct ∧ v = SubType.SUB final? (xs.map TypeUse.IDX) ct)
      [⟨0x4F, supertypes.map fun t => .SUB (some .FINAL) t.1 t.2, by
          rintro _ _ ⟨_, ⟨xs, ct, bs_1, bs_2, rfl, g_1, g_2, rfl⟩, rfl⟩; exact ⟨some .FINAL, xs, ct, bs_1, bs_2, rfl, g_1, g_2, rfl⟩⟩,
        ⟨0x50, supertypes.map fun t => .SUB none t.1 t.2, by
          rintro _ _ ⟨_, ⟨xs, ct, bs_1, bs_2, rfl, g_1, g_2, rfl⟩, rfl⟩; exact ⟨none, xs, ct, bs_1, bs_2, rfl, g_1, g_2, rfl⟩⟩]
      (code .definitionType) (by
        rintro _ _ ⟨final?, xs, ct, bs_1, bs_2, rfl, g_1, g_2, rfl⟩
        rcases final? with _ | ⟨⟨⟩⟩ <;> exact Complete.intro rfl (Reading.map_intro (Reading.map2_intro g_1 g_2))))
    (Bcomptype.map (.SUB (some .FINAL) []))
    (by rintro _ _ ⟨final?, xs, ct, bs_1, bs_2, rfl, _⟩; rcases final? with _ | ⟨⟨⟩⟩ <;> exact ⟨_, _, rfl, rfl⟩)
    (by rintro _ _ ⟨_, g, rfl⟩; cases (show Spec.Bcomptype _ _ from g) <;> exact ⟨_, _, rfl, rfl⟩)).of Spec.Bsubtype (by
    intro bs v
    constructor
    · rintro (⟨final?, xs, ct, bs_1, bs_2, rfl, g_1, g_2, rfl⟩ | ⟨_, g, rfl⟩)
      · rcases final? with _ | ⟨⟨⟩⟩
        · exact .SUB_IDX g_1 g_2
        · exact .SUB_FINAL_IDX g_1 g_2
      · exact .SUB_FINAL g
    · rintro (⟨g_1, g_2⟩ | ⟨g_1, g_2⟩ | g)
      · exact .inl ⟨some .FINAL, _, _, _, _, rfl, g_1, g_2, rfl⟩
      · exact .inl ⟨none, _, _, _, _, rfl, g_1, g_2, rfl⟩
      · exact .inr ⟨_, g, rfl⟩)

theorem subtype_begins {bs : List Byte} {t : SubType} (g : Spec.Bsubtype bs t) :
    ∃ b rest, bs = b :: rest ∧ (0x4F ≤ b.toNat ∧ b.toNat ≤ 0x60) := by
  cases g with
  | SUB_FINAL_IDX | SUB_IDX => exact ⟨_, _, rfl, by decide⟩
  | SUB_FINAL g => obtain ⟨b, rest, rfl, h⟩ := comptype_begins g; exact ⟨b, rest, rfl, by omega⟩

/-- `Brectype` -/
def Brectype : Reading RecType :=
  (Reading.either (· == 0x4E)
    (.byFirst (G := fun bs v => ∃ sts rest, bs = 0x4E :: rest ∧ Spec.Blist Spec.Bsubtype rest sts ∧ v = RecType.REC sts)
      [⟨0x4E, (Blist Bsubtype).map .REC, by
        rintro _ _ ⟨_, g, rfl⟩; exact ⟨_, _, rfl, g, rfl⟩⟩]
      (code .definitionType) (by rintro _ _ ⟨_, _, rfl, g, rfl⟩; exact Complete.intro rfl (Reading.map_intro g)))
    (Bsubtype.map fun st => .REC [st])
    (by rintro _ _ ⟨_, _, rfl, _⟩; exact ⟨_, _, rfl, rfl⟩)
    (by
      rintro _ _ ⟨_, g, rfl⟩
      obtain ⟨b, rest, rfl, h⟩ := subtype_begins g
      exact ⟨b, rest, rfl, by simp only [Bool.not_eq_true', beq_eq_false_iff_ne]; rintro rfl; revert h; decide⟩)).of Spec.Brectype (by
    intro bs v
    constructor
    · rintro (⟨_, _, rfl, g, rfl⟩ | ⟨_, g, rfl⟩)
      · exact .REC g
      · exact .REC_2 g
    · rintro (g | g)
      · exact .inl ⟨_, _, rfl, g, rfl⟩
      · exact .inr ⟨_, g, rfl⟩)

/-! ## Types of what a module can import -/

/-- `Blimits`: the first byte says which addresses there are, and whether there is a greatest size. -/
def Blimits : Reading (AddrType × Limits) := .byFirst (G := Spec.Blimits)
  [⟨0x00, Bu64.map fun n => (.I32, .mk n none), by rintro _ _ ⟨_, g, rfl⟩; exact .I32 g⟩,
    ⟨0x01, .map2 (fun n m => (.I32, .mk n (some m))) Bu64 Bu64, by rintro _ _ ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩; exact .I32_2 g_1 g_2⟩,
    ⟨0x04, Bu64.map fun n => (.I64, .mk n none), by rintro _ _ ⟨_, g, rfl⟩; exact .I64 g⟩,
    ⟨0x05, .map2 (fun n m => (.I64, .mk n (some m))) Bu64 Bu64, by rintro _ _ ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩; exact .I64_2 g_1 g_2⟩]
  (fun _ => .limitsFlags) (by
    intro bs v g
    cases g with
    | I32 g | I64 g => exact Complete.intro rfl (Reading.map_intro g)
    | I32_2 g_1 g_2 | I64_2 g_1 g_2 => exact Complete.intro rfl (Reading.map2_intro g_1 g_2))

/-- `Btagtype` -/
def Btagtype : Reading TagType := .byFirst (G := Spec.Btagtype) [⟨0x00, Btypeidx.map .IDX, by rintro _ _ ⟨_, g, rfl⟩; exact .mk g⟩]
  (fun _ => .tagAttribute) (by
    rintro bs v ⟨g⟩
    exact Complete.intro rfl (Reading.map_intro g))

/-- `Bglobaltype` -/
def Bglobaltype : Reading GlobalType :=
  (Reading.map2 (fun t mut? => GlobalType.mk mut? t) Bvaltype Bmut).of Spec.Bglobaltype fun _ _ =>
    ⟨fun ⟨_, _, _, _, e, g_1, g_2, e'⟩ => e ▸ e' ▸ .mk g_1 g_2, by rintro ⟨g_1, g_2⟩; exact ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩⟩

/-- `Bmemtype`: limits, or behind two more first bytes those of a shared memory, which always have a greatest size. -/
def Bmemtype : Reading MemType :=
  (Reading.either (fun b => b == 0x03 || b == 0x07)
    (.byFirst (G := fun bs v => ∃ (at_ : AddrType) (n m : U64) (bs_1 bs_2 : List Byte), bs = (if at_ = .I32 then 0x03 else 0x07) :: (bs_1 ++ bs_2) ∧
        Spec.Bu64 bs_1 n ∧ Spec.Bu64 bs_2 m ∧ v = MemType.PAGE at_ (.mk n (some m)) (some .SHARED))
      [⟨0x03, .map2 (fun n m => .PAGE .I32 (.mk n (some m)) (some .SHARED)) Bu64 Bu64, by
          rintro _ _ ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩; exact ⟨.I32, _, _, _, _, rfl, g_1, g_2, rfl⟩⟩,
        ⟨0x07, .map2 (fun n m => .PAGE .I64 (.mk n (some m)) (some .SHARED)) Bu64 Bu64, by
          rintro _ _ ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩; exact ⟨.I64, _, _, _, _, rfl, g_1, g_2, rfl⟩⟩]
      (fun _ => .limitsFlags) (by
        rintro _ _ ⟨at_, _, _, _, _, rfl, g_1, g_2, rfl⟩
        cases at_ <;> exact Complete.intro rfl (Reading.map2_intro g_1 g_2)))
    (Blimits.map fun t => MemType.PAGE t.1 t.2 none)
    (by rintro _ _ ⟨at_, _, _, _, _, rfl, _⟩; cases at_ <;> exact ⟨_, _, rfl, rfl⟩)
    (by rintro _ _ ⟨_, g, rfl⟩; cases (show Spec.Blimits _ _ from g) <;> exact ⟨_, _, rfl, rfl⟩)).of Spec.Bmemtype (by
    intro bs v
    constructor
    · rintro (⟨at_, _, _, _, _, rfl, g_1, g_2, rfl⟩ | ⟨_, g, rfl⟩)
      · cases at_
        · exact .PAGE_I32_SHARED g_1 g_2
        · exact .PAGE_I64_SHARED g_1 g_2
      · exact .PAGE g
    · rintro (g | ⟨g_1, g_2⟩ | ⟨g_1, g_2⟩)
      · exact .inr ⟨_, g, rfl⟩
      · exact .inl ⟨.I32, _, _, _, _, rfl, g_1, g_2, rfl⟩
      · exact .inl ⟨.I64, _, _, _, _, rfl, g_1, g_2, rfl⟩)

/-- `Btabletype`. `why` says what is wrong with a byte that begins none. -/
def Btabletype (why : Malformed := .referenceType) : Reading TableType :=
  (Reading.map2 (fun rt t => TableType.mk t.1 t.2 rt) (Breftype why) Blimits).of Spec.Btabletype fun _ _ =>
    ⟨fun ⟨_, _, _, _, e, g_1, g_2, e'⟩ => e ▸ e' ▸ .mk g_1 g_2, by rintro ⟨g_1, g_2⟩; exact ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩⟩

/-- `Bexterntype` -/
def Bexterntype : Reading ExternType := .byFirst (G := Spec.Bexterntype)
  [⟨0x00, Btypeidx.map fun x => .FUNC (.IDX x), by rintro _ _ ⟨_, g, rfl⟩; exact .FUNC_IDX g⟩,
    ⟨0x01, Btabletype.map .TABLE, by rintro _ _ ⟨_, g, rfl⟩; exact .TABLE g⟩,
    ⟨0x02, Bmemtype.map .MEM, by rintro _ _ ⟨_, g, rfl⟩; exact .MEM g⟩,
    ⟨0x03, Bglobaltype.map .GLOBAL, by rintro _ _ ⟨_, g, rfl⟩; exact .GLOBAL g⟩,
    ⟨0x04, Btagtype.map .TAG, by rintro _ _ ⟨_, g, rfl⟩; exact .TAG g⟩]
  (fun _ => .importKind) (by
    intro bs v g
    cases g with
    | FUNC_IDX g => exact Complete.intro rfl (Reading.map_intro g)
    | TABLE g => exact Complete.intro rfl (Reading.map_intro g)
    | MEM g => exact Complete.intro rfl (Reading.map_intro g)
    | GLOBAL g => exact Complete.intro rfl (Reading.map_intro g)
    | TAG g => exact Complete.intro rfl (Reading.map_intro g))

end Wasm.Binary
