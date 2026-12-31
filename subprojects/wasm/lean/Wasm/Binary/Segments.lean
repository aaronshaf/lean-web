import Wasm.Binary.Instructions
import Wasm.Gen.BinaryModules

/-!
# Decoding what the sections of a module have

A reader for each grammar of `5.4-binary.modules` that is about one thing in a section, with the theorem that it accepts exactly what the grammar
derives (spec 016 FR2). The sections and the module are in `Wasm.Binary.Modules`.
-/

namespace Wasm.Binary

variable {α β : Type}

/-- What is as long as the number before it says. -/
def sized (r : Reading α) : Reading α :=
  ⟨.bind u32 fun k => .sized k.toNat r.read, _, fun n => (reads_u32 n).bind fun k => (r.reads n).sized k.toNat⟩

theorem sized_derives {r : Reading α} {bs : List Byte} {v : α} :
    (sized r).derives bs v ↔ ∃ (len : U32) (bs_1 bs_2 : List Byte), bs = bs_1 ++ bs_2 ∧ Spec.Bu32 bs_1 len ∧ r.derives bs_2 v ∧ bs_2.length = len.toNat := Iff.rfl

/-- `Btype` -/
def Btype : Reading TypeDef := (Brectype.map .TYPE).of Spec.Btype fun _ _ => ⟨by rintro ⟨_, g, rfl⟩; exact .mk g, by rintro ⟨g⟩; exact ⟨_, g, rfl⟩⟩

/-- `Bimport` -/
def Bimport : Reading Import := (Reading.map3 .IMPORT Bname Bname Bexterntype).of Spec.Bimport fun _ _ =>
  ⟨by rintro ⟨_, _, _, _, _, _, rfl, g_1, g_2, g_3, rfl⟩; exact .mk g_1 g_2 g_3, by rintro ⟨g_1, g_2, g_3⟩; exact ⟨_, _, _, _, _, _, rfl, g_1, g_2, g_3, rfl⟩⟩

/-! ### Several imports at once -/

/-- `Bimportitem` -/
def Bimportitem : Reading (Name × ExternType) := (Reading.map2 (·, ·) Bname Bexterntype).of Spec.Bimportitem fun _ _ =>
  ⟨by rintro ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩; exact .mk g_1 g_2, by rintro ⟨g_1, g_2⟩; exact ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩⟩

/-- What stands behind the two names of several imports from one module, of which the second one is empty: names with types, or a type with names. -/
def several (nm_1 : Name) : Reading (List Import) := .byFirst (G := fun bs v =>
    (∃ items rest, bs = 0x7F :: rest ∧ Spec.Blist Spec.Bimportitem rest items ∧ v = items.map fun p => .IMPORT nm_1 p.1 p.2) ∨
      ∃ xt names bs_1 bs_2, bs = 0x7E :: (bs_1 ++ bs_2) ∧ Spec.Bexterntype bs_1 xt ∧ Spec.Blist Spec.Bname bs_2 names ∧ v = names.map fun nm_2 => .IMPORT nm_1 nm_2 xt)
  [⟨0x7F, (Blist Bimportitem).map fun items => items.map fun p => .IMPORT nm_1 p.1 p.2, by rintro _ _ ⟨_, g, rfl⟩; exact .inl ⟨_, _, rfl, g, rfl⟩⟩,
    ⟨0x7E, .map2 (fun xt names => names.map fun nm_2 => .IMPORT nm_1 nm_2 xt) Bexterntype (Blist Bname), by
      rintro _ _ ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩; exact .inr ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩⟩]
  (fun _ => .importKind) (by
    rintro _ _ (⟨_, _, rfl, g, rfl⟩ | ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩)
    · exact Complete.intro rfl (Reading.map_intro g)
    · exact Complete.intro rfl (Reading.map2_intro g_1 g_2))

/-- What stands behind two names. -/
def behindNames (nm_1 nm_2 : Name) : Reading (List Import) :=
  if nm_2 = [] then .either (fun b => b == 0x7F || b == 0x7E) (several nm_1) (Bexterntype.map fun xt => [.IMPORT nm_1 nm_2 xt])
    (by rintro _ _ (⟨_, _, rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩) <;> exact ⟨_, _, rfl, rfl⟩)
    (by rintro _ _ ⟨_, g, rfl⟩; cases (show Spec.Bexterntype _ _ from g) <;> exact ⟨_, _, rfl, rfl⟩)
  else Bexterntype.map fun xt => [.IMPORT nm_1 nm_2 xt]

theorem zipped {α β γ : Type} (l : List (α × β)) (f : α × β → γ) : (List.zip (l.map (·.1)) (l.map (·.2))).map f = l.map f := by
  induction l with
  | nil => rfl
  | cons p l ih => simp only [List.map_cons, List.zip_cons_cons, ih]

/-- `Bimports` -/
def Bimports : Reading (List Import) := ((Reading.map2 (·, ·) Bname Bname).bind fun p => behindNames p.1 p.2).of Spec.Bimports (by
  intro bs v
  constructor
  · rintro ⟨⟨nm_1, nm_2⟩, _, _, rfl, ⟨_, _, _, _, rfl, g_1, g_2, e⟩, g⟩
    cases e
    dsimp only at g
    unfold behindNames at g
    split at g
    · next h =>
      rcases g with (⟨items, _, rfl, g, rfl⟩ | ⟨xt, names, _, _, rfl, g_3, g_4, rfl⟩) | ⟨xt, g, rfl⟩
      · have := Spec.Bimports.IMPORT (nm_2s := items.map (·.1)) (xts := items.map (·.2)) g_1 g_2 (by simp) (by rw [zipped]; simpa using g) h
        rw [zipped] at this
        simpa using this
      · simpa using Spec.Bimports.IMPORT_2 g_1 g_2 g_3 g_4 h
      · exact .import_ (.mk g_1 g_2 g)
    · obtain ⟨xt, g, rfl⟩ := g
      exact .import_ (.mk g_1 g_2 g)
  · intro g
    cases g with
    | import_ g =>
      obtain ⟨g_1, g_2, g_3⟩ := g
      refine ⟨(_, _), _, _, rfl, ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩, ?_⟩
      dsimp only
      unfold behindNames
      split
      · exact .inr ⟨_, g_3, rfl⟩
      · exact ⟨_, g_3, rfl⟩
    | @IMPORT nm_1 nm_2s xts nm_e bs bs_1 bs_2 g_1 g_2 same g e =>
      refine ⟨(nm_1, nm_e), _, 0x7F :: bs_2, by simp, ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩, ?_⟩
      dsimp only
      unfold behindNames
      rw [ite_eq_left e]
      exact .inl (.inl ⟨_, _, rfl, g, by simp⟩)
    | @IMPORT_2 nm_1 xt nm_2s nm_e bs bs_1 bs_2 bs_3 g_1 g_2 g_3 g_4 e =>
      refine ⟨(nm_1, nm_e), _, 0x7E :: (bs_2 ++ bs_3), by simp, ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩, ?_⟩
      dsimp only
      unfold behindNames
      rw [ite_eq_left e]
      exact .inl (.inr ⟨_, _, _, _, rfl, g_3, g_4, rfl⟩))

/-- `Btable`: with a value for its elements, or with null. -/
def Btable : Reading Table :=
  (Reading.either (· == 0x40)
    (.byFirst (G := fun bs v => ∃ tt e bs_1 bs_2, bs = 0x40 :: 0x00 :: (bs_1 ++ bs_2) ∧ Spec.Btabletype bs_1 tt ∧ Spec.Bexpr bs_2 e ∧ v = Table.TABLE tt e)
      [⟨0x40, .map3 (fun _ => .TABLE) (exactly 0x00 .tableInitializer) Btabletype Bexpr, by
        rintro _ _ ⟨_, _, _, _, _, _, rfl, g_0, g_1, g_2, rfl⟩
        obtain rfl := exactly_derives.mp g_0
        exact ⟨_, _, _, _, by simp, g_1, g_2, rfl⟩⟩]
      (fun _ => .referenceType) (by
        rintro _ _ ⟨tt, e, bs_1, bs_2, rfl, g_1, g_2, rfl⟩
        exact Complete.intro rfl ⟨(), _, _, [0x00], _, _, by simp, exactly_derives.mpr rfl, g_1, g_2, rfl⟩))
    (Btabletype.map fun tt => .TABLE tt [.REF_NULL tt.reftype.heaptype])
    (by rintro _ _ ⟨_, _, _, _, rfl, _⟩; exact ⟨_, _, rfl, rfl⟩)
    (by
      rintro _ _ ⟨_, ⟨g, _⟩, rfl⟩
      obtain ⟨b, rest, rfl, low, _⟩ := reftype_begins g
      exact ⟨b, _, rfl, by simp only [Bool.not_eq_true', beq_eq_false_iff_ne]; rintro rfl; revert low; decide⟩)).of Spec.Btable (by
    intro bs v
    constructor
    · rintro (⟨tt, e, bs_1, bs_2, rfl, g_1, g_2, rfl⟩ | ⟨tt, g, rfl⟩)
      · exact .TABLE g_1 g_2
      · exact .TABLE_REF_NULL g rfl
    · rintro (⟨g, rfl⟩ | ⟨g_1, g_2⟩)
      · exact .inr ⟨_, g, rfl⟩
      · exact .inl ⟨_, _, _, _, by simp, g_1, g_2, rfl⟩)

/-- `Bmem` -/
def Bmem : Reading Mem := (Bmemtype.map .MEMORY).of Spec.Bmem fun _ _ => ⟨by rintro ⟨_, g, rfl⟩; exact .mk g, by rintro ⟨g⟩; exact ⟨_, g, rfl⟩⟩

/-- `Bglobal` -/
def Bglobal : Reading Global := (Reading.map2 .GLOBAL Bglobaltype Bexpr).of Spec.Bglobal fun _ _ =>
  ⟨by rintro ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩; exact .mk g_1 g_2, by rintro ⟨g_1, g_2⟩; exact ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩⟩

/-- `Bexport` -/
def Bexport : Reading Export := (Reading.map2 .EXPORT Bname Bexternidx).of Spec.Bexport fun _ _ =>
  ⟨by rintro ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩; exact .mk g_1 g_2, by rintro ⟨g_1, g_2⟩; exact ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩⟩

/-- `Bstart` -/
def Bstart : Reading (List Start) := (Bfuncidx.map fun x => [.START x]).of Spec.Bstart fun _ _ =>
  ⟨by rintro ⟨_, g, rfl⟩; exact .mk g, by rintro ⟨g⟩; exact ⟨_, g, rfl⟩⟩

/-- `Bdatacnt` -/
def Bdatacnt : Reading (List U32) := (Bu32.map fun n => [n]).of Spec.Bdatacnt fun _ _ =>
  ⟨by rintro ⟨_, g, rfl⟩; exact .mk g, by rintro ⟨g⟩; exact ⟨_, g, rfl⟩⟩

/-- `Btag` -/
def Btag : Reading Tag := (Btagtype.map .TAG).of Spec.Btag fun _ _ => ⟨by rintro ⟨_, g, rfl⟩; exact .mk g, by rintro ⟨g⟩; exact ⟨_, g, rfl⟩⟩

/-! ## Segments of elements and of data -/

/-- `Belemkind` -/
def Belemkind : Reading RefType := .byFirst (G := Spec.Belemkind) [.byte 0x00 _ .mk] (fun _ => .elementKind) (by
  intro bs v g
  cases g
  exact Complete.intro rfl Reading.pure_intro)

/-- What the indices of functions stand for: a reference to each. -/
def functions (ys : List FuncIdx) : List Expr := ys.map fun y => [.REF_FUNC y]

theorem functions_iff {es : List Expr} {ys : List FuncIdx} :
    (es.length = ys.length ∧ ∀ e y, (e, y) ∈ List.zip es ys → e = [Instr.REF_FUNC y]) ↔ es = functions ys := by
  constructor
  · rintro ⟨same, each⟩
    induction es generalizing ys with
    | nil => cases ys with
      | nil => rfl
      | cons => cases same
    | cons e es ih => cases ys with
      | nil => cases same
      | cons y ys =>
        rw [each e y (by simp), ih (ys := ys) (by simpa using same) fun e y h => each e y (by simp [h])]
        rfl
  · rintro rfl
    refine ⟨by simp [functions], fun e y h => ?_⟩
    unfold functions at h
    induction ys with
    | nil => cases h
    | cons y' ys ih =>
      rw [List.map_cons, List.zip_cons_cons, List.mem_cons] at h
      rcases h with h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl
      · exact ih h

/-- The references of a segment, as indices or as expressions. -/
def Bfunctions : Reading (List Expr) := (Blist Bfuncidx).map functions

/-- `Belem`, by the number that it begins with. -/
def Belem : Reading Elem := ByNumber.reading (G := Spec.Belem)
  [⟨0, .map2 (fun e es => .ELEM (.REF none .FUNC) es (.ACTIVE (BitVec.ofNat 32 0) e)) Bexpr Bfunctions, by
      rintro _ _ _ g_0 ⟨_, _, _, _, rfl, g_1, ⟨_, g_2, rfl⟩, rfl⟩
      rw [← List.append_assoc]; exact .ELEM_REF_FUNC_ACTIVE_0 g_0 g_1 g_2 (functions_iff.mpr rfl).1 (functions_iff.mpr rfl).2⟩,
    ⟨1, .map2 (fun rt es => .ELEM rt es .PASSIVE) Belemkind Bfunctions, by
      rintro _ _ _ g_0 ⟨_, _, _, _, rfl, g_1, ⟨_, g_2, rfl⟩, rfl⟩
      rw [← List.append_assoc]; exact .ELEM_PASSIVE g_0 g_1 g_2 (functions_iff.mpr rfl).1 (functions_iff.mpr rfl).2⟩,
    ⟨2, .map4 (fun x e rt es => .ELEM rt es (.ACTIVE x e)) Btableidx Bexpr Belemkind Bfunctions, by
      rintro _ _ _ g_0 ⟨_, _, _, _, _, _, _, _, rfl, g_1, g_2, g_3, ⟨_, g_4, rfl⟩, rfl⟩
      simpa only [List.append_assoc] using Spec.Belem.ELEM_ACTIVE g_0 g_1 g_2 g_3 g_4 (functions_iff.mpr rfl).1 (functions_iff.mpr rfl).2⟩,
    ⟨3, .map2 (fun rt es => .ELEM rt es .DECLARE) Belemkind Bfunctions, by
      rintro _ _ _ g_0 ⟨_, _, _, _, rfl, g_1, ⟨_, g_2, rfl⟩, rfl⟩
      rw [← List.append_assoc]; exact .ELEM_DECLARE g_0 g_1 g_2 (functions_iff.mpr rfl).1 (functions_iff.mpr rfl).2⟩,
    ⟨4, .map2 (fun e es => .ELEM (.REF (some .NULL) .FUNC) es (.ACTIVE (BitVec.ofNat 32 0) e)) Bexpr (Blist Bexpr), by
      rintro _ _ _ g_0 ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩
      rw [← List.append_assoc]; exact .ELEM_REF_NULL_FUNC_ACTIVE_0 g_0 g_1 g_2⟩,
    ⟨5, .map2 (fun rt es => .ELEM rt es .PASSIVE) Breftype (Blist Bexpr), by
      rintro _ _ _ g_0 ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩
      rw [← List.append_assoc]; exact .ELEM_PASSIVE_2 g_0 g_1 g_2⟩,
    ⟨6, .map4 (fun x e rt es => .ELEM rt es (.ACTIVE x e)) Btableidx Bexpr Breftype (Blist Bexpr), by
      rintro _ _ _ g_0 ⟨_, _, _, _, _, _, _, _, rfl, g_1, g_2, g_3, g_4, rfl⟩
      simpa only [List.append_assoc] using Spec.Belem.ELEM_ACTIVE_2 g_0 g_1 g_2 g_3 g_4⟩,
    ⟨7, .map2 (fun rt es => .ELEM rt es .DECLARE) Breftype (Blist Bexpr), by
      rintro _ _ _ g_0 ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩
      rw [← List.append_assoc]; exact .ELEM_DECLARE_2 g_0 g_1 g_2⟩]
  .elementFlags (by
    intro bs v g
    cases g with
    | ELEM_REF_FUNC_ACTIVE_0 g_0 g_1 g_2 same each => exact ByNumber.Complete.intro (List.append_assoc ..) g_0 rfl ⟨_, _, _, _, rfl, g_1, ⟨_, g_2, functions_iff.mp ⟨same, each⟩⟩, rfl⟩
    | ELEM_PASSIVE g_0 g_1 g_2 same each => exact ByNumber.Complete.intro (List.append_assoc ..) g_0 rfl ⟨_, _, _, _, rfl, g_1, ⟨_, g_2, functions_iff.mp ⟨same, each⟩⟩, rfl⟩
    | ELEM_ACTIVE g_0 g_1 g_2 g_3 g_4 same each =>
      exact ByNumber.Complete.intro (by simp only [List.append_assoc]; rfl) g_0 rfl ⟨_, _, _, _, _, _, _, _, by simp only [List.append_assoc], g_1, g_2, g_3, ⟨_, g_4, functions_iff.mp ⟨same, each⟩⟩, rfl⟩
    | ELEM_DECLARE g_0 g_1 g_2 same each => exact ByNumber.Complete.intro (List.append_assoc ..) g_0 rfl ⟨_, _, _, _, rfl, g_1, ⟨_, g_2, functions_iff.mp ⟨same, each⟩⟩, rfl⟩
    | ELEM_REF_NULL_FUNC_ACTIVE_0 g_0 g_1 g_2 => exact ByNumber.Complete.intro (List.append_assoc ..) g_0 rfl ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩
    | ELEM_PASSIVE_2 g_0 g_1 g_2 => exact ByNumber.Complete.intro (List.append_assoc ..) g_0 rfl ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩
    | ELEM_ACTIVE_2 g_0 g_1 g_2 g_3 g_4 =>
      exact ByNumber.Complete.intro (by simp only [List.append_assoc]; rfl) g_0 rfl ⟨_, _, _, _, _, _, _, _, by simp only [List.append_assoc], g_1, g_2, g_3, g_4, rfl⟩
    | ELEM_DECLARE_2 g_0 g_1 g_2 => exact ByNumber.Complete.intro (List.append_assoc ..) g_0 rfl ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩)

/-- `Bdata`, by the number that it begins with. -/
def Bdata : Reading Data := ByNumber.reading (G := Spec.Bdata)
  [⟨0, .map2 (fun e bs => .DATA bs (.ACTIVE (BitVec.ofNat 32 0) e)) Bexpr Bbytes, by
      rintro _ _ _ g_0 ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩
      rw [← List.append_assoc]; exact .DATA_ACTIVE_0 g_0 g_1 g_2⟩,
    ⟨1, Bbytes.map fun bs => .DATA bs .PASSIVE, by rintro _ _ _ g_0 ⟨_, g_1, rfl⟩; exact .DATA_PASSIVE g_0 g_1⟩,
    ⟨2, .map3 (fun x e bs => .DATA bs (.ACTIVE x e)) Bmemidx Bexpr Bbytes, by
      rintro _ _ _ g_0 ⟨_, _, _, _, _, _, rfl, g_1, g_2, g_3, rfl⟩
      simpa only [List.append_assoc] using Spec.Bdata.DATA_ACTIVE g_0 g_1 g_2 g_3⟩]
  .dataFlags (by
    intro bs v g
    cases g with
    | DATA_ACTIVE_0 g_0 g_1 g_2 => exact ByNumber.Complete.intro (List.append_assoc ..) g_0 rfl ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩
    | DATA_PASSIVE g_0 g_1 => exact ByNumber.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
    | DATA_ACTIVE g_0 g_1 g_2 g_3 => exact ByNumber.Complete.intro (by simp only [List.append_assoc]; rfl) g_0 rfl ⟨_, _, _, _, _, _, by simp only [List.append_assoc], g_1, g_2, g_3, rfl⟩)

/-! ## Code

Locals are written in groups, each with how many there are of a type. They stay in groups until it is known that they are not too many. -/

/-- A group of locals. -/
def Bgroup : Reading (U32 × ValType) := .map2 (·, ·) Bu32 Bvaltype

/-- How many locals some groups have. -/
def total (groups : List (U32 × ValType)) : Nat := groups.foldl (fun n g => n + g.1.toNat) 0

/-- The locals of a group. -/
def local_s (g : U32 × ValType) : List Local := List.replicate g.1.toNat (.LOCAL g.2)

/-- A function as it is written: its locals in groups, and its body. -/
abbrev Written := List (U32 × ValType) × Expr

/-- What is written, with each local. -/
def Written.code (w : Written) : Code := (w.1.flatMap local_s, w.2)

theorem total_eq (groups : List (U32 × ValType)) : total groups = (groups.flatMap local_s).length := by
  have more : ∀ (gs : List (U32 × ValType)) (n : Nat), gs.foldl (fun n g => n + g.1.toNat) n = n + (gs.flatMap local_s).length := by
    intro gs
    induction gs with
    | nil => simp
    | cons g gs ih => intro n; rw [List.foldl_cons, ih, List.flatMap_cons, List.length_append]; simp [local_s]; omega
  rw [total, more]; omega

/-- A function whose locals are fewer than 2^32. -/
def written : Reading Written :=
  .map2 (·, ·) ((Blist Bgroup).check (fun gs => if total gs < 2 ^ 32 then some gs else none) .tooManyLocals) Bexpr

/-- `Blist` of what stands for something else. -/
theorem list_map {G : List Byte → α → Prop} {f : α → β} {bs : List Byte} {ws : List β} :
    Spec.Blist (fun bs w => ∃ v, G bs v ∧ w = f v) bs ws ↔ ∃ vs, Spec.Blist G bs vs ∧ ws = vs.map f := by
  have each : ∀ (bss : List (List Byte)) (ws : List β), Each (fun bs w => ∃ v, G bs v ∧ w = f v) bss ws ↔ ∃ vs, Each G bss vs ∧ ws = vs.map f := by
    intro bss
    induction bss with
    | nil =>
      intro ws
      constructor
      · intro h; cases ws with
        | nil => exact ⟨[], Each.nil.mpr rfl, rfl⟩
        | cons => obtain ⟨_, _, e, _⟩ := Each.cons.mp h; cases e
      · rintro ⟨vs, h, rfl⟩; cases vs with
        | nil => exact Each.nil.mpr rfl
        | cons => obtain ⟨_, _, e, _⟩ := Each.cons.mp h; cases e
    | cons bs bss ih =>
      intro ws
      constructor
      · intro h; cases ws with
        | nil => cases Each.nil.mp h
        | cons w ws =>
          obtain ⟨_, _, e, ⟨v, g, rfl⟩, h⟩ := Each.cons.mp h
          cases e
          obtain ⟨vs, others, rfl⟩ := (ih ws).mp h
          exact ⟨v :: vs, Each.cons.mpr ⟨_, _, rfl, g, others⟩, rfl⟩
      · rintro ⟨vs, h, rfl⟩; cases vs with
        | nil => cases Each.nil.mp h
        | cons v vs =>
          obtain ⟨_, _, e, g, others⟩ := Each.cons.mp h
          cases e
          exact Each.cons.mpr ⟨_, _, rfl, ⟨v, g, rfl⟩, (ih _).mpr ⟨vs, others, rfl⟩⟩
  constructor
  · rintro ⟨g, many, same, all⟩
    obtain ⟨vs, h, rfl⟩ := (each _ _).mp ⟨same, all⟩
    exact ⟨vs, .mk g (by simpa using many) h.1 h.2, rfl⟩
  · rintro ⟨_, ⟨g, many, same, all⟩, rfl⟩
    have h := (each _ _).mpr ⟨_, ⟨same, all⟩, rfl⟩
    exact .mk g (by simpa using many) h.1 h.2

/-- spec 016 FR2: a function is what is written, with each local. -/
theorem func_is_written (bs : List Byte) (v : Code) : (written.map Written.code).derives bs v ↔ Spec.Bfunc bs v := by
  have same : ∀ bs ls, Spec.Blocals bs ls ↔ ∃ g, Bgroup.derives bs g ∧ ls = local_s g := by
    intro bs ls
    constructor
    · rintro ⟨g_1, g_2⟩; exact ⟨(_, _), ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩, rfl⟩; exact .mk g_1 g_2
  have : Spec.Blocals = fun bs ls => ∃ g, Bgroup.derives bs g ∧ ls = local_s g := funext fun bs => funext fun ls => propext (same bs ls)
  constructor
  · rintro ⟨_, ⟨groups, e, bs_1, _, rfl, ⟨_, g_1, few⟩, g_2, rfl⟩, rfl⟩
    dsimp only at few
    split at few
    · next few' =>
      cases few
      have all : Spec.Blist Spec.Blocals bs_1 (groups.map local_s) := by rw [this]; exact list_map.mpr ⟨groups, g_1, rfl⟩
      have c : Written.code (groups, e) = (Spec.concat_ (groups.map local_s), e) := by rw [Numbers.concat_eq, Written.code, List.flatMap_def]
      rw [c]
      exact .mk all g_2 (by rw [Numbers.concat_eq, ← List.flatMap_def, ← total_eq]; exact few')
    · cases few
  · rintro ⟨g_1, g_2, few⟩
    rw [this] at g_1
    obtain ⟨groups, gs, rfl⟩ := list_map.mp g_1
    rw [Numbers.concat_eq, ← List.flatMap_def, ← total_eq] at few
    exact ⟨(groups, _), ⟨groups, _, _, _, rfl, ⟨_, gs, ite_eq_left few⟩, g_2, rfl⟩, by rw [Numbers.concat_eq, ← List.flatMap_def]; rfl⟩

/-- `Bfunc` -/
def Bfunc : Reading Code := (written.map Written.code).of Spec.Bfunc func_is_written

/-- `Bcode`: a function behind the number of its bytes. -/
def Bcode : Reading Code := (sized Bfunc).of Spec.Bcode fun _ _ =>
  ⟨by rintro ⟨_, _, _, rfl, g_1, g_2, long⟩; exact .mk g_1 g_2 long.symm, by rintro ⟨g_1, g_2, long⟩; exact ⟨_, _, _, rfl, g_1, g_2, long.symm⟩⟩

/-- The same, with its locals in groups. -/
theorem code_is_written {bs : List Byte} {c : Code} : Spec.Bcode bs c ↔ ∃ w, (sized written).derives bs w ∧ c = Written.code w := by
  constructor
  · rintro ⟨g_1, g_2, long⟩
    obtain ⟨w, g, rfl⟩ := (func_is_written _ _).mpr g_2
    exact ⟨w, ⟨_, _, _, rfl, g_1, g, long.symm⟩, rfl⟩
  · rintro ⟨w, ⟨_, _, _, rfl, g_1, g_2, long⟩, rfl⟩
    exact .mk g_1 ((func_is_written _ _).mp ⟨w, g_2, rfl⟩) long.symm

end Wasm.Binary
